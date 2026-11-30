-- Prove2me | solution 1 for GlobalTheory.FlagPoly.CoinvTop.exists_eq_sum_pSum_mul_of_isHomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:31:00.311671+00:00
-- url     : https://prove2.me/submissions/b873ef8d-ea88-477a-8d7d-8b6d851c418b

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_e1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighDegreeInPowerSumIdealStatement
import Definitions.hex_0d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSumDecompositionHomogeneous
import Theorems.hex_41.hex_c7.Thm_GlobalTheory_FlagPoly_CoinvTop_homogeneousComponent_mul_of_left
import Theorems.hex_e6.hex_24.Thm_P2M_GlobalTheory_FlagPoly_CoinvTop_pSum_isHomogeneous__9a35060f84f5
import Theorems.hex_8f.hex_27.Thm_GlobalTheory_FlagPoly_CoinvTop_monomial_mem_pSumIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.CoinvTop
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagPoly.CoinvTop
theorem _root_.solution :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (F : Pol ι N), F.IsHomogeneous (dimFl ι N + 1) →
      ∃ Q : ι → ℕ → Pol ι N, (∀ τ k, 1 ≤ k → k ≤ N → (Q τ k).IsHomogeneous (dimFl ι N + 1 - k)) ∧
        F = ∑ τ : ι, ∑ k ∈ Finset.Icc 1 N, pSum τ k * Q τ k := by
  intro ι _ _ N F hF
  have hmem : F ∈ pSumIdeal ι N := by
    rw [F.as_sum]
    refine Ideal.sum_mem _ fun m hm => monomial_mem_pSumIdeal m _ ?_
    have h1 := hF (mem_support_iff.1 hm)
    have h2 : Finsupp.weight (1 : ι × Fin N → ℕ) m = ∑ x, m x := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
      simp
    omega
  obtain ⟨Q, hQ⟩ := hmem
  refine ⟨fun τ k => if k ≤ dimFl ι N + 1 then homogeneousComponent (dimFl ι N + 1 - k) (Q τ k) else 0, ?_, ?_⟩
  · intro τ k _ _
    dsimp only
    split_ifs
    · exact homogeneousComponent_isHomogeneous _ _
    · exact isHomogeneous_zero _ _ _
  · have h : homogeneousComponent (dimFl ι N + 1) F = F := by
      rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ F).2 hF), if_pos rfl]
    rw [← h, hQ]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun k _ => ?_
    rw [homogeneousComponent_mul_of_left _ (pSum_isHomogeneous' τ k)]
    split_ifs <;> simp
end GlobalTheory.FlagPoly.CoinvTop
