-- Prove2me | solution 1 for UpperTheory.Esk.UpperHalfPlaneCoordinates.hS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:14:35.132835+00:00
-- url     : https://prove2.me/submissions/33c1ae0f-9efd-4fbe-b811-4710e9371e7a

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_e5.hex_52.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_UpperHalfPlaneCoordinatesProof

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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.UpperHalfPlaneCoordinates
namespace UpperTheory.Esk.UpperHalfPlaneCoordinates
theorem _root_.solution : MeasurableSet {z : ℂ | z.im ≠ 0} :=
  (isOpen_ne_fun Complex.continuous_im continuous_const).measurableSet
end UpperTheory.Esk.UpperHalfPlaneCoordinates
