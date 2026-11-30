-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_abs_height_le_cfe5ebddb226
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:06:29.431216+00:00
-- url     : https://prove2.me/submissions/c8fe2057-c182-4600-a4e3-49c627901c2c

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_8f.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PFibreConstantClosedForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial MeasureTheory Finset
open scoped InnerProductSpace
noncomputable section
open GroundTheory.Heights₂.Heights.FlagBundles.FibreConstantClosedForm
namespace GroundTheory.Heights₂.Heights.FlagBundles.FibreConstantClosedForm
theorem _root_.solution (n : Sphere2) : |height n| ≤ 1 := by
  have h1 : ‖(n : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp n.2
  have h2 := PiLp.norm_apply_le (n : E3) 2
  rw [h1, Real.norm_eq_abs] at h2
  exact h2
end GroundTheory.Heights₂.Heights.FlagBundles.FibreConstantClosedForm
