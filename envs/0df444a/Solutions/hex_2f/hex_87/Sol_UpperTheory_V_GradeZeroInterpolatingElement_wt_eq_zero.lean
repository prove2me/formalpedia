-- Prove2me | solution 1 for UpperTheory.V.GradeZeroInterpolatingElement.wt_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:37:29.179839+00:00
-- url     : https://prove2.me/submissions/0538277f-69c2-4910-9046-e221df8ce14b

import Mathlib
import Definitions.hex_26.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_MapRepApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial
open UpperTheory UpperTheory.V UpperTheory.V.GradeZeroInterpolatingElement
namespace UpperTheory.V.GradeZeroInterpolatingElement
theorem _root_.solution (i j : Fin 4) : wt i j = 0 ↔ i = j := by revert i j; decide
end UpperTheory.V.GradeZeroInterpolatingElement
