-- Prove2me | Definitions.hex_e6.hex_43.Def_AR_Basic
-- name    : AR_Basic
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:23:05.709094+00:00
-- url     : https://prove2.me/theorems/e6434a2d-6904-5121-a529-992b379518ea
-- title:
--   Definitions from Basic: Halving, IsCover, PowMem, add, sum, SymbMem, half, ind, powMem_zero
-- statement:
--   Definitions used in the formal proof of Augmented rank criterion: `Halving`, `IsCover`, `PowMem`, `add`, `sum`, `SymbMem`, `half`, `ind`, `powMem_zero`. Each is stated in Lean exactly as in the source repository.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/AugmentedRank/AugmentedRank/Basic.lean

import Mathlib

open Finset

namespace AugmentedRank

variable {n : ℕ}

/-- The exponent vector of the square-free monomial `∏_{i ∈ e} xᵢ`. -/
def ind (e : Finset (Fin n)) : Fin n → ℕ := fun i => if i ∈ e then 1 else 0

/-- The coordinatewise ceiling of half, `H(v)ᵢ = ⌈vᵢ / 2⌉`. -/
def half (v : Fin n → ℕ) : Fin n → ℕ := fun i => (v i + 1) / 2

variable (E : Finset (Finset (Fin n)))

/-- `x^a ∈ I^t`: some product of `t` generators of `I` (repetitions allowed) divides `x^a`. -/
def PowMem (t : ℕ) (a : Fin n → ℕ) : Prop :=
  ∃ P : Multiset (Finset (Fin n)), (∀ e ∈ P, e ∈ E) ∧ Multiset.card P = t ∧ (P.map ind).sum ≤ a

/-- `C` is a vertex cover (transversal) of the family `E`. -/
def IsCover (C : Finset (Fin n)) : Prop := ∀ e ∈ E, ∃ i ∈ e, i ∈ C

/-- `x^a ∈ I^(t)`: every vertex cover has `a`-weight at least `t`. -/
def SymbMem (t : ℕ) (a : Fin n → ℕ) : Prop :=
  ∀ C, IsCover E C → t ≤ ∑ i ∈ C, a i

variable {E}

lemma powMem_zero (a : Fin n → ℕ) : PowMem E 0 a :=
  ⟨0, by simp, by simp, by simp⟩

lemma PowMem.add {s t : ℕ} {a b : Fin n → ℕ} (h₁ : PowMem E s a) (h₂ : PowMem E t b) :
    PowMem E (s + t) (a + b) := by
  obtain ⟨P, hP, hc, hs⟩ := h₁
  obtain ⟨Q, hQ, hc', hs'⟩ := h₂
  refine ⟨P + Q, fun e he => ?_, by simp [hc, hc'], ?_⟩
  · rcases Multiset.mem_add.1 he with h | h
    exacts [hP e h, hQ e h]
  · simpa using add_le_add hs hs'

lemma PowMem.sum {ι : Type*} (S : Finset ι) (t : ι → ℕ) (b : ι → Fin n → ℕ)
    (h : ∀ i ∈ S, PowMem E (t i) (b i)) : PowMem E (∑ i ∈ S, t i) (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using powMem_zero (E := E) 0
  | insert j S hj ih =>
    rw [sum_insert hj, sum_insert hj]
    exact (h j (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

/-- Halving property: `x^{2b} ∈ I^{2q+1} ⇒ x^b ∈ I^{q+1}`. -/
def Halving (E : Finset (Finset (Fin n))) : Prop :=
  ∀ (q : ℕ) (b : Fin n → ℕ), PowMem E (2 * q + 1) (2 • b) → PowMem E (q + 1) b

end AugmentedRank


