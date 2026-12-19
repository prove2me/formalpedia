-- Prove2me | solution 1 for PositivityTheory.TfC.CuspProjectionOrthogonality.isometry_toLp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T01:44:34.570811+00:00
-- url     : https://prove2.me/submissions/022e233e-df20-484f-8e8a-3a10526e2f49

import Definitions.hex_27.hex_ad.Def_GroundTheory_AutomorphicForms_L2LocalComponents
import Definitions.hex_36.hex_75.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteLevelGroups
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_1b.hex_88.Def_GroundTheory_AutomorphicForms_SmoothRep
import Definitions.hex_79.hex_01.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Smooth
import Definitions.hex_12.hex_51.Def_Development_WeilBound_CuspidalAdmissibility_OccLocSpan
import Definitions.hex_d8.hex_d5.Def_Development_WeilBound_CuspidalAdmissibility_CuspProjectionOrthogonality
import Theorems.hex_e3.hex_8c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_norm_toLp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open PositivityTheory PositivityTheory.TfC PositivityTheory.TfC.CuspProjectionOrthogonality
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace PositivityTheory.TfC.CuspProjectionOrthogonality
theorem _root_.solution (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] :
    Isometry (toLp μ) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_toLp μ)
end PositivityTheory.TfC.CuspProjectionOrthogonality
