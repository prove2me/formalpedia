-- Prove2me | solution 1 for UpperTheory.Esk.upper_half_plane_measure_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:29:05.185121+00:00
-- url     : https://prove2.me/submissions/70152e98-949b-4885-9ccc-ffaf09b47e63

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_e5.hex_52.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_UpperHalfPlaneCoordinatesProof
import Theorems.hex_e0.hex_fe.Thm_UpperTheory_Esk_UpperHalfPlaneCoordinates_cont_pt
import Theorems.hex_a2.hex_0d.Thm_UpperTheory_Esk_UpperHalfPlaneCoordinates_meas_pres
import Theorems.hex_82.hex_41.Thm_UpperTheory_Esk_UpperHalfPlaneCoordinates_bij

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace UpperTheory.Esk
theorem _root_.solution : UpperTheory.Esk.UpperHalfPlaneMeasureCoordinates :=
  ⟨UpperTheory.Esk.UpperHalfPlaneCoordinates.meas_pres, UpperTheory.Esk.UpperHalfPlaneCoordinates.bij, UpperTheory.Esk.UpperHalfPlaneCoordinates.cont_pt⟩
end UpperTheory.Esk
