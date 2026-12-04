-- Prove2me | solution 1 for GroundTheory.Automorphic.MultiplicityOne.whittakerOne_eq_whittaker_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:49:00.724808+00:00
-- url     : https://prove2.me/submissions/07cec125-c7bd-4bac-a946-9c7cf75044f8

import Mathlib
import Definitions.hex_31.hex_4c.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Equivariance
import Definitions.hex_b4.hex_91.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Functional
import Theorems.hex_ec.hex_9b.Thm_GroundTheory_Automorphic_MultiplicityOne_retract_coe
import Theorems.hex_04.hex_59.Thm_GroundTheory_Automorphic_MultiplicityOne_whittaker_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.MultiplicityOne
open Reduction AutomorphicForm RightCosetSpace CuspidalSpectrum FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n
namespace GroundTheory.Automorphic.MultiplicityOne
theorem _root_.solution (ϕ : normOneGL K n → ℂ) (x : normOneGL K n) :
    whittakerOne ϕ x = whittaker (lift ϕ) (x : AdelicGLn.AdelicGL K n) := by
  rw [whittaker_lift, retract_coe]
end GroundTheory.Automorphic.MultiplicityOne
