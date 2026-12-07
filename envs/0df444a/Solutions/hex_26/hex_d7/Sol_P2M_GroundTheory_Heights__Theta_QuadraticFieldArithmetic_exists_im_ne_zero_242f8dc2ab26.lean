-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_QuadraticFieldArithmetic_exists_im_ne_zero_242f8dc2ab26
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:09:30.42316+00:00
-- url     : https://prove2.me/submissions/de22e7e0-b9e0-4b3e-86a5-74e34746eaa7

import Mathlib
import Definitions.hex_90.hex_b4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticConductor
import Definitions.hex_04.hex_ba.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_CfunOmStatements
import Definitions.hex_b4.hex_6c.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_EqOneOrNegOneOfMemTorsion
import Theorems.hex_44.hex_88.Thm_P2M_GroundTheory_Heights__Theta_QuadraticFieldArithmetic_im_ne_zero_06af08c537ef

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.QuadraticFieldArithmetic
open NumberField Module Polynomial
variable {K : Type} [Field K] {d : ℕ} {x : K}
namespace GroundTheory.Heights₂.Theta.QuadraticFieldArithmetic
theorem _root_.solution (hd : 0 < d) (hx : x ^ 2 = -(d : K)) (σ : K →+* ℂ) :
    ∃ y : K, (σ y).im ≠ 0 :=
  ⟨x, im_ne_zero hd hx σ⟩
end GroundTheory.Heights₂.Theta.QuadraticFieldArithmetic
