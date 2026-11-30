-- Prove2me | solution 1 for GlobalTheory.norm_iteratedFDeriv_comp_smul_le_seminorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:29:12.266292+00:00
-- url     : https://prove2.me/submissions/7cdbac86-d043-4ac9-b1ce-c9b6fbd7f025

import Mathlib
import Definitions.hex_88.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzContinuousAtOfPointwiseOfBounded
import Definitions.hex_ea.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseCompactSupportSchwartz

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SchwartzMap Filter Topology
open scoped ContDiff
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (ψ : SchwartzMap V ℂ) {t : ℝ} (ht : |t| ≤ 1) (i : ℕ) (x : V) :
    ‖iteratedFDeriv ℝ i (fun y : V => ψ (t • y)) x‖ ≤ SchwartzMap.seminorm ℝ 0 i ψ := by
  have e : (fun y : V => ψ (t • y)) = ψ ∘ (t • ContinuousLinearMap.id ℝ V) := by
    funext y; simp
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ (ψ.smooth ⊤) x
    (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h1 : ∏ _j : Fin i, ‖(t • ContinuousLinearMap.id ℝ V)‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => by
      refine (norm_smul_le _ _).trans ?_
      rw [Real.norm_eq_abs]
      exact mul_le_one₀ ht (norm_nonneg _) ContinuousLinearMap.norm_id_le)
  refine (mul_le_of_le_one_right (norm_nonneg _) h1).trans ?_
  exact SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ ψ i _
end GlobalTheory
