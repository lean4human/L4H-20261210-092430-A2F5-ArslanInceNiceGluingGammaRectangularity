-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Arith.NumericalSemigroups.ArslanInceNiceGluing

open Set

universe u

/-- The eligible exponents used in both gamma boxes have a greatest element. -/
private theorem greatest_admissible (F : ArslanInce.GeneratorFamily.{u}) (i : F.Index) :
    ∃ h, IsGreatest {k | ArslanInceTarget.Admissible F.gens F.first i k} h := by
  classical
  obtain ⟨N, hN⟩ := F.valid.cofinite
  have hzero : ArslanInceTarget.Admissible F.gens F.first i 0 := by
    constructor
    · rw [zero_mul]
      refine ⟨zero_mem _, ?_⟩
      rintro ⟨y, _, hy⟩
      have hpos := F.valid.positive F.first
      omega
    · intro c hc _
      rw [zero_mul] at hc
      funext j
      have hj : c j ≤ ArslanInceTarget.weight c :=
        Finset.single_le_sum (f := c) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      have hweight : ArslanInceTarget.weight c ≤ ArslanInceTarget.value F.gens c :=
        Finset.sum_le_sum fun k _ ↦ Nat.le_mul_of_pos_right _ (F.valid.positive k)
      have hcz : c j = 0 := by omega
      simp [ArslanInceTarget.pure, hcz]
  have hbound (k : ℕ) (hk : ArslanInceTarget.Admissible F.gens F.first i k) :
      k ≤ F.gens F.first + N := by
    have hmul := Nat.le_mul_of_pos_right k (F.valid.positive i)
    by_contra! hlarge
    have hsub : N ≤ k * F.gens i - F.gens F.first := by omega
    have hx : ∀ x ≥ N, x ∈ ArslanInceTarget.generated F.gens := hN
    exact hk.1.2 ⟨_, hx _ hsub, by omega⟩
  refine ⟨Nat.findGreatest (ArslanInceTarget.Admissible F.gens F.first i)
    (F.gens F.first + N), ?_, ?_⟩
  · exact Nat.findGreatest_spec (Nat.zero_le _) hzero
  · intro k hk
    exact Nat.le_findGreatest (hbound k hk) hk

/-- The submitted target quantifies the bounds that the cited module chooses. -/
private theorem gammaRectangular_iff_box (F : ArslanInce.GeneratorFamily.{u}) :
    ArslanInceTarget.GammaRectangular F.gens F.first ↔
      ArslanInce.apery (ArslanInce.generated F.gens) F.multiplicity = F.gammaBox := by
  let bounds (i : F.Index) : ℕ := Classical.choose (greatest_admissible F i)
  have hbounds (i : F.Index) :
      IsGreatest {k | ArslanInceTarget.Admissible F.gens F.first i k} (bounds i) :=
    Classical.choose_spec (greatest_admissible F i)
  change (∃ b : F.Index → ℕ,
      (∀ i, IsGreatest {k | ArslanInceTarget.Admissible F.gens F.first i k} (b i)) ∧
        ArslanInceTarget.apery (ArslanInceTarget.generated F.gens) (F.gens F.first) =
          ArslanInceTarget.gammaBox F.gens F.first b) ↔
    ArslanInceTarget.apery (ArslanInceTarget.generated F.gens) (F.gens F.first) =
      ArslanInceTarget.gammaBox F.gens F.first bounds
  constructor
  · rintro ⟨b, hb, he⟩
    have hb_eq : b = bounds := by
      funext i
      exact le_antisymm ((hbounds i).2 (hb i).1) ((hb i).2 (hbounds i).1)
    simpa only [hb_eq] using he
  · exact fun he ↦ ⟨bounds, hbounds, he⟩

theorem wishpool_solution : wishpool_target_prop.{u} := by
  intro ι finite g first p q a hpos hleast hmin hcofinite _hp hq hcop
    _hp_ne _hq_not_gen _hdisjoint ha hlength hbase
  by_cases hone : q = 1
  · rw [if_pos hone]
    exact hbase
  · rw [if_neg hone]
    let F : ArslanInce.GeneratorFamily.{u} :=
      ⟨ι, finite, g, first, ⟨hpos, hleast, hmin, hcofinite⟩⟩
    let w : ArslanInce.Nice F.gens p q := ⟨a, ha, hlength, hcop, hq⟩
    have hOld : F.gammaRectangular := (gammaRectangular_iff_box F).mp hbase
    have hGenerated :
        ArslanInce.generated (ArslanInce.gluingFamily F w).gens =
          ArslanInce.generated (ArslanInce.glued F.gens p q) := by
      rw [ArslanInce.gluingFamily, dite_eq_right hone] <;> rfl
    have hUpstream :
        ArslanInce.apery (ArslanInce.generated (ArslanInce.glued F.gens p q))
          (ArslanInce.gluingFamily F w).multiplicity =
            (ArslanInce.gluingFamily F w).gammaBox :=
      (ArslanInce.question_2_7 F p q w).mpr hOld
    rw [← hGenerated] at hUpstream
    have hGlued := (gammaRectangular_iff_box (ArslanInce.gluingFamily F w)).mpr hUpstream
    rw [ArslanInce.gluingFamily, dite_eq_right hone] at hGlued
    exact hGlued
