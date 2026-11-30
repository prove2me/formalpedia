-- Prove2me | solution 1 for GlobalTheory.Chamber.DampedCone.wt_inner_of_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:21:29.112996+00:00
-- url     : https://prove2.me/submissions/45939b9a-a14c-4074-a6f2-4404b2369fe0

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_7f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormula
import Theorems.hex_8a.hex_1e.Thm_GlobalTheory_Chamber_DampedCone_pr_mem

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
theorem _root_.solution {Q : Finset (SV k)} (u : SV k) {x : A0 k} (hx : x ∈ (aP Q)ᗮ) :
    ⟪wt Q u, x⟫_ℝ = ⟪vec u, x⟫_ℝ := by
  rw [wt, inner_sub_left, Submodule.inner_right_of_mem_orthogonal (pr_mem _ _) hx, sub_zero]
end GlobalTheory.Chamber.DampedCone
