-- Prove2me | solution 1 for GlobalTheory.FlagPoly.shF_totF_powerComb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:18:44.557988+00:00
-- url     : https://prove2.me/submissions/9867c6a5-b9ab-4496-b2ae-e0873cefc0a7

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_ac.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftFunctionalDecomposition
import Theorems.hex_57.hex_3b.Thm_GlobalTheory_FlagPoly_degFl_pderiv_powerComb
import Theorems.hex_f9.hex_79.Thm_Formalism_DegreeFormula_PPowSum_degFlPowerSum
import Theorems.hex_8d.hex_5a.Thm_Formalism_DegreeFormula_PPowSum_degFl_C_mul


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
namespace GlobalTheory.FlagPoly
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (j : ℕ) (Q : ι → ℕ → Pol ι N) (τ : ι), 1 ≤ N → shF j τ (∑ σ : ι, ∑ k ∈ Finset.Icc 1 N, pSum σ k * Q σ k) = ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * degFl ι N (pLow j τ (k - 1) * Q τ k) ∧ totF τ (∑ σ : ι, ∑ k ∈ Finset.Icc 1 N, pSum σ k * Q σ k) = (N : ℝ) * degFl ι N (Q τ 1) := by
  intro ι _ _ N j Q τ hN
  refine ⟨degFl_pderiv_powerComb Q τ _, ?_⟩
  unfold totF
  rw [degFl_pderiv_powerComb Q τ Finset.univ, Finset.sum_eq_single 1]
  · have : (∑ i : Fin N, X (τ, i) ^ (1 - 1) : Pol ι N) = C (N : ℝ) := by simp
    rw [this, PPowSum.degFl_C_mul]
    simp
  · intro k hk hk1
    have hk2 : 1 ≤ k - 1 := by have := (Finset.mem_Icc.mp hk).1; omega
    rw [PPowSum.degFlPowerSum ι N τ (k - 1) _ hk2, mul_zero]
  · intro h
    exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩) h
end GlobalTheory.FlagPoly
