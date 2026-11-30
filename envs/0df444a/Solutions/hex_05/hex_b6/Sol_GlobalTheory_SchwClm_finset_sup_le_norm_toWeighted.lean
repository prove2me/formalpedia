-- Prove2me | solution 1 for GlobalTheory.SchwClm.finset_sup_le_norm_toWeighted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:53:38.211801+00:00
-- url     : https://prove2.me/submissions/fbb69fb5-082e-4dbe-8c0d-3f322d11c158

import Mathlib
import Definitions.hex_61.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivApply
import Definitions.hex_ad.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralEqOfDerivs
import Theorems.hex_c8.hex_dc.Thm_GlobalTheory_SchwClm_seminorm_le_norm_weightedDeriv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.SchwClm
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace GlobalTheory.SchwClm
theorem _root_.solution (s : Finset (ℕ × ℕ)) (f : SchwartzMap V ℂ) :
    s.sup (schwartzSeminormFamily ℂ V ℂ) f ≤ ‖toWeighted s f‖ := by
  refine Seminorm.finset_sup_apply_le (norm_nonneg _) fun i hi => ?_
  rw [SchwartzMap.schwartzSeminormFamily_apply]
  exact (seminorm_le_norm_weightedDeriv i.1 i.2 f).trans
    (norm_le_pi_norm (toWeighted s f) ⟨i, hi⟩)
end GlobalTheory.SchwClm
