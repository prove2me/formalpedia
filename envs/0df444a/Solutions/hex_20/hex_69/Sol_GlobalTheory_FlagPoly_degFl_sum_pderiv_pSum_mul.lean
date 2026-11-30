-- Prove2me | solution 1 for GlobalTheory.FlagPoly.degFl_sum_pderiv_pSum_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:18:35.508813+00:00
-- url     : https://prove2.me/submissions/5b548dad-4107-469a-b59f-cff4cdfb2689

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_6c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftFunctionalPowerSum
import Theorems.hex_23.hex_70.Thm_GlobalTheory_FlagPoly_pderiv_pSum_single
import Theorems.hex_8d.hex_5a.Thm_Formalism_DegreeFormula_PPowSum_degFl_C_mul
import Theorems.hex_8b.hex_20.Thm_Formalism_DegreeFormula_PPowSum_degFl_add
import Theorems.hex_b1.hex_75.Thm_Formalism_DegreeFormula_PPowSum_degFl_zero
import Theorems.hex_17.hex_8e.Thm_Formalism_DegreeFormula_degreePowerSumMulEqZero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagPoly
theorem _root_.solution (s : Finset (Fin N)) (k : ℕ) (Q : Pol ι N) (τ σ : ι)
    (hk : 1 ≤ k) :
    degFl ι N (∑ i ∈ s, pderiv (τ, i) (pSum σ k * Q)) =
      if τ = σ then (k : ℝ) * degFl ι N ((∑ i ∈ s, X (τ, i) ^ (k - 1)) * Q) else 0 := by
  have h1 : (∑ i ∈ s, pderiv (τ, i) (pSum σ k * Q)) =
      (∑ i ∈ s, pderiv (τ, i) (pSum σ k : Pol ι N)) * Q +
        pSum σ k * ∑ i ∈ s, pderiv (τ, i) Q := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  have h2 : degFl ι N (pSum σ k * ∑ i ∈ s, pderiv (τ, i) Q) = 0 :=
    degreePowerSumMulEqZero ι N σ k _ hk
  rw [h1, PPowSum.degFl_add, h2, add_zero]
  simp only [pderiv_pSum_single]
  split_ifs with h
  · rw [← Finset.mul_sum, mul_assoc, PPowSum.degFl_C_mul]
  · simp [PPowSum.degFl_zero]
end GlobalTheory.FlagPoly
