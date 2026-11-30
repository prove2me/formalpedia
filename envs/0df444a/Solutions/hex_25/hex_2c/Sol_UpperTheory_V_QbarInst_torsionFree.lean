-- Prove2me | solution 1 for UpperTheory.V.QbarInst.torsionFree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:36:36.594003+00:00
-- url     : https://prove2.me/submissions/0dc78542-3a65-4723-ad08-703cd679d0be

import Mathlib
import Definitions.hex_7b.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_QbarInst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.QbarInst
namespace UpperTheory.V.QbarInst
theorem _root_.solution : Module.IsTorsionFree ℚ (AlgebraicClosure ℚ) := inferInstance
end UpperTheory.V.QbarInst
