-- Prove2me | solution 1 for GroundTheory.Automorphic.MultiplicityOne.whittaker_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:38:09.660159+00:00
-- url     : https://prove2.me/submissions/797c625a-819b-4d95-aeeb-8397c5dd341b

import Mathlib
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_a2.hex_d4.Def_GroundTheory_AutomorphicForms_MultiplicityOne_NormOne
import Theorems.hex_62.hex_20.Thm_GroundTheory_Automorphic_MultiplicityOne_retract_mul_left
import Theorems.hex_9b.hex_66.Thm_GroundTheory_Automorphic_FourierWhittaker_measurableSet_vecDomain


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
set_option linter.unusedSectionVars false
open Reduction AutomorphicForm RightCosetSpace CuspidalSpectrum FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n
namespace GroundTheory.Automorphic.MultiplicityOne
theorem _root_.solution (ϕ : normOneGL K n → ℂ) (g : AdelicGLn.AdelicGL K n) :
    whittaker (lift ϕ) g = whittakerOne ϕ (retract g) := by
  unfold whittaker whittakerOne
  refine setIntegral_congr_fun measurableSet_vecDomain fun X _ => ?_
  show ϕ (retract ((uOne X : AdelicGLn.AdelicGL K n) * g)) * _ = _
  rw [retract_mul_left]
end GroundTheory.Automorphic.MultiplicityOne
