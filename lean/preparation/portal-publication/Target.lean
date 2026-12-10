import Mathlib

open scoped BigOperators
open Set

universe u

def ArslanInceTarget.weight {ι : Type*} [Fintype ι] (c : ι → ℕ) : ℕ :=
  ∑ i, c i

def ArslanInceTarget.value {ι : Type*} [Fintype ι] (g c : ι → ℕ) : ℕ :=
  ∑ i, c i * g i

noncomputable def ArslanInceTarget.pure {ι : Type*} (i : ι) (h : ℕ) : ι → ℕ := by
  classical
  exact fun j ↦ if j = i then h else 0

def ArslanInceTarget.generated {ι : Type*} (g : ι → ℕ) : AddSubmonoid ℕ :=
  AddSubmonoid.closure (Set.range g)

def ArslanInceTarget.apery (S : AddSubmonoid ℕ) (m : ℕ) : Set ℕ :=
  {x | x ∈ S ∧ ¬ ∃ y ∈ S, x = m + y}

/-- Admissible exponents give Apéry elements whose unique longest representation is pure. -/
def ArslanInceTarget.Admissible {ι : Type*} [Fintype ι] (g : ι → ℕ)
    (first i : ι) (h : ℕ) : Prop :=
  h * g i ∈ ArslanInceTarget.apery (ArslanInceTarget.generated g) (g first) ∧
    ∀ c : ι → ℕ, ArslanInceTarget.value g c = h * g i →
      h ≤ ArslanInceTarget.weight c → c = ArslanInceTarget.pure i h

def ArslanInceTarget.gammaBox {ι : Type*} [Fintype ι] (g : ι → ℕ)
    (first : ι) (bounds : ι → ℕ) : Set ℕ :=
  {x | ∃ c : ι → ℕ, c first = 0 ∧ (∀ i, c i ≤ bounds i) ∧ ArslanInceTarget.value g c = x}

def ArslanInceTarget.GammaRectangular {ι : Type*} [Fintype ι] (g : ι → ℕ)
    (first : ι) : Prop :=
  ∃ bounds : ι → ℕ,
    (∀ i, IsGreatest {h | ArslanInceTarget.Admissible g first i h} (bounds i)) ∧
      ArslanInceTarget.apery (ArslanInceTarget.generated g) (g first) =
        ArslanInceTarget.gammaBox g first bounds

def ArslanInceTarget.glued {ι : Type*} (g : ι → ℕ) (p q : ℕ) : ι ⊕ Unit → ℕ :=
  Sum.elim (fun i ↦ q * g i) (fun _ ↦ p)

/-- Arslan and İnce, Question 2.7. For q = 1, adjoining p leaves the same monoid. -/
def wishpool_target_prop : Prop :=
  ∀ (ι : Type u) [Fintype ι] (g : ι → ℕ) (first : ι) (p q : ℕ) (a : ι → ℕ),
    (∀ i, 0 < g i) →
    (∀ i, g first ≤ g i) →
    (∀ i c, ArslanInceTarget.value g c = g i → c = ArslanInceTarget.pure i 1) →
    (∃ N, ∀ x ≥ N, x ∈ ArslanInceTarget.generated g) →
    0 < p → 0 < q → Nat.Coprime p q →
    p ≠ 1 → q ∉ Set.range g → (∀ i, p ≠ q * g i) →
    ArslanInceTarget.value g a = p → q ≤ ArslanInceTarget.weight a →
    ArslanInceTarget.GammaRectangular g first →
      if q = 1 then ArslanInceTarget.GammaRectangular g first
      else ArslanInceTarget.GammaRectangular (ArslanInceTarget.glued g p q) (.inl first)
