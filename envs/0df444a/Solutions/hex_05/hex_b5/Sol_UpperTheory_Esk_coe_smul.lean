-- Prove2me | solution 1 for UpperTheory.Esk.coe_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:57:04.632319+00:00
-- url     : https://prove2.me/submissions/3d13a19d-b5d8-422e-a747-f458eb317b2d

import Mathlib
import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk
namespace UpperTheory.Esk
theorem _root_.solution (g : GL (Fin 2) ℝ) (z : P) : (g • z).1 = num g z.1 / den g z.1 := rfl
end UpperTheory.Esk
