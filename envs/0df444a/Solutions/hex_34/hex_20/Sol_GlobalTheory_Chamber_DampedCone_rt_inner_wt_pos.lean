-- Prove2me | solution 1 for GlobalTheory.Chamber.DampedCone.rt_inner_wt_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:51:52.230185+00:00
-- url     : https://prove2.me/submissions/8fd86e54-697a-4d7c-93d4-2d370150c367

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_7f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormula
import Theorems.hex_8a.hex_1e.Thm_GlobalTheory_Chamber_DampedCone_pr_mem
import Theorems.hex_c8.hex_ef.Thm_GlobalTheory_Chamber_DampedCone_vec_inner_wt_pos
import Theorems.hex_91.hex_fa.Thm_GlobalTheory_Chamber_DampedCone_rt_inner
import Theorems.hex_67.hex_b0.Thm_GlobalTheory_Chamber_vecSpan_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.DampedCone
variable {k : ℕ}
namespace GlobalTheory.Chamber.DampedCone
theorem _root_.solution {P Q : Finset (SV k)} (h : IsPar P) {u : SV k} (hu : u ∈ P) (hQ : Q ⊆ P.erase u) :
    0 < ⟪rt P u, wt Q u⟫_ℝ := by
  rw [wt, inner_sub_right, rt_inner u (vecSpan_mono hQ (pr_mem _ _)), sub_zero, real_inner_comm]
  exact vec_inner_wt_pos h (erase_subset _ _) (by simp [hu])
end GlobalTheory.Chamber.DampedCone
