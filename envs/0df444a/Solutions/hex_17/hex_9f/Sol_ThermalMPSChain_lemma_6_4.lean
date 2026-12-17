-- Prove2me | solution 1 for ThermalMPSChain.lemma_6_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:44:54.28586+00:00
-- url     : https://prove2.me/submissions/bb055171-06c8-4b62-8e1e-66bc7ec716b8

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_7c.hex_34.Def_ThermalMPSChain_Stabilizer
set_option autoImplicit false

open scoped BigOperators Matrix Nat

open ThermalMPSChain
open Classical

namespace L64Aux

lemma sqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; simp

lemma key (n : ℕ) (c : ℝ) (p : Fin (n + 1) → Fin 4) (sp sm : Fin 6) (cp cm : ℝ)
    (h1 : ∀ a b, stabVec sp a * star (stabVec sp b) + stabVec sm a * star (stabVec sm b) =
      if a = b then 1 else 0)
    (h2 : ∀ a b, (cp : ℂ) * (stabVec sp a * star (stabVec sp b)) +
      (cm : ℂ) * (stabVec sm a * star (stabVec sm b)) = (c : ℂ) * pauli (p 0) a b) :
    1 + (c : ℂ) • pauliString p =
      pinFirst sp (1 + (cp : ℂ) • pauliString (Fin.tail p)) +
        pinFirst sm (1 + (cm : ℂ) • pauliString (Fin.tail p)) := by
  ext x y
  have hone : (1 : Op (n + 1)) x y =
      (if x 0 = y 0 then 1 else 0) * (1 : Op n) (Fin.tail x) (Fin.tail y) := by
    simp only [Matrix.one_apply]
    by_cases h0 : x 0 = y 0
    · by_cases ht : Fin.tail x = Fin.tail y
      · have hxy : x = y := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · exact h0
          · exact congrFun ht j
        simp [hxy]
      · have hxy : x ≠ y := fun hxy => ht (by rw [hxy])
        simp [hxy, ht]
    · have hxy : x ≠ y := fun hxy => h0 (by rw [hxy])
      simp [hxy, h0]
  have hP : pauliString p x y =
      pauli (p 0) (x 0) (y 0) * pauliString (Fin.tail p) (Fin.tail x) (Fin.tail y) := by
    simp only [pauliString]
    rw [Fin.prod_univ_succ]
    rfl
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pinFirst, hone, hP]
  have e1 := h1 (x 0) (y 0)
  have e2 := h2 (x 0) (y 0)
  linear_combination (-(1 : Op n) (Fin.tail x) (Fin.tail y)) * e1 +
    (-pauliString (Fin.tail p) (Fin.tail x) (Fin.tail y)) * e2

end L64Aux

open L64Aux in
/-- **Lemma 6.4.** arXiv:2602.13386v2, Lemma 6.4, p. 16.

On a chain of `n + 1` qubits, let `c ∈ [-1, 1]` and let `P = P₁ ⊗ P₂ ⊗ ⋯ ⊗ P_{n+1}` be a Pauli
string. Then there are two orthogonal single-qubit stabilizer states `|s₊⟩, |s₋⟩`, both
eigenvectors of `P₁`, and reals `c₊, c₋` with `|c₊| = |c₋| = |c|`, such that
`I + cP = ∑_± |s_±⟩⟨s_±| ⊗ (I + c_± P_{[2,n+1]})`, `P_{[2,n+1]} = P₂ ⊗ ⋯ ⊗ P_{n+1}`.

**Formalization Note.** The chain length is `n + 1 ≥ 1`. For a one-qubit chain, `P_{[2,1]}` is the
empty string, and `I + c_± P_{[2,1]}` is the `1 × 1` matrix `1 + c_±`. -/
theorem solution (n : ℕ) (c : ℝ) (hc : |c| ≤ 1) (p : Fin (n + 1) → Fin 4) :
    ∃ (sp sm : Fin 6) (cp cm : ℝ),
      (∑ x, star (stabVec sp x) * stabVec sm x = 0) ∧
      (∃ μ : ℂ, (pauli (p 0)).mulVec (stabVec sp) = μ • stabVec sp) ∧
      (∃ μ : ℂ, (pauli (p 0)).mulVec (stabVec sm) = μ • stabVec sm) ∧
      |cp| = |c| ∧ |cm| = |c| ∧
      1 + (c : ℂ) • pauliString p =
        pinFirst sp (1 + (cp : ℂ) • pauliString (Fin.tail p)) +
          pinFirst sm (1 + (cm : ℂ) • pauliString (Fin.tail p)) := by
  have hcases : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
  rcases hcases (p 0) with h | h | h | h
  · refine ⟨0, 1, c, c, ?_, ⟨1, ?_⟩, ⟨1, ?_⟩, rfl, rfl, key n c p 0 1 c c ?_ ?_⟩
    · simp [stabVec, Fin.sum_univ_two]
    · rw [h]; ext a; fin_cases a <;> simp [pauli, stabVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rw [h]; ext a; fin_cases a <;> simp [pauli, stabVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · intro a b; fin_cases a <;> fin_cases b <;> simp [stabVec]
    · intro a b; rw [h]; fin_cases a <;> fin_cases b <;> simp [stabVec, pauli]
  · refine ⟨2, 3, c, -c, ?_, ⟨1, ?_⟩, ⟨-1, ?_⟩, rfl, abs_neg c, key n c p 2 3 c (-c) ?_ ?_⟩
    · simp [stabVec, Fin.sum_univ_two]; field_simp; ring
    · rw [h]; ext a; fin_cases a <;> simp [pauli, stabVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rw [h]; ext a
      fin_cases a <;> simp [pauli, stabVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    · intro a b
      fin_cases a <;> fin_cases b <;> simp [stabVec] <;> field_simp <;> (try rw [sqrt2_sq]) <;> ring
    · intro a b; rw [h]
      fin_cases a <;> fin_cases b <;> simp [stabVec, pauli] <;> field_simp <;> (try rw [sqrt2_sq]) <;>
        ring
  · refine ⟨4, 5, c, -c, ?_, ⟨1, ?_⟩, ⟨-1, ?_⟩, rfl, abs_neg c, key n c p 4 5 c (-c) ?_ ?_⟩
    · simp [stabVec, Fin.sum_univ_two]; field_simp; ring_nf; simp [Complex.I_sq]
    · rw [h]; ext a
      fin_cases a <;> simp [pauli, stabVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring_nf <;>
        simp [Complex.I_sq]
    · rw [h]; ext a
      fin_cases a <;> simp [pauli, stabVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring_nf <;>
        simp [Complex.I_sq]
    · intro a b
      fin_cases a <;> fin_cases b <;> simp [stabVec] <;> field_simp <;> (try rw [sqrt2_sq]) <;> ring_nf <;>
        simp [Complex.I_sq] <;> ring
    · intro a b; rw [h]
      fin_cases a <;> fin_cases b <;> simp [stabVec, pauli] <;> field_simp <;> (try rw [sqrt2_sq]) <;>
        ring_nf <;> simp [Complex.I_sq] <;> ring
  · refine ⟨0, 1, c, -c, ?_, ⟨1, ?_⟩, ⟨-1, ?_⟩, rfl, abs_neg c, key n c p 0 1 c (-c) ?_ ?_⟩
    · simp [stabVec, Fin.sum_univ_two]
    · rw [h]; ext a; fin_cases a <;> simp [pauli, stabVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rw [h]; ext a; fin_cases a <;> simp [pauli, stabVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · intro a b; fin_cases a <;> fin_cases b <;> simp [stabVec]
    · intro a b; rw [h]; fin_cases a <;> fin_cases b <;> simp [stabVec, pauli]
