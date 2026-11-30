-- Prove2me | solution 1 for UpperTheory.V.KT.Cell.smul_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:02:31.832857+00:00
-- url     : https://prove2.me/submissions/c0a7c9dd-c483-4c87-97dc-9850a8410e25

import Mathlib
import Definitions.hex_31.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulStrictMono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.KT
variable (L : Type) [Field L] [NumberField L] (N : ℕ)
variable {L N}
variable (L N)
variable {L N}
variable (L N)
variable {L N}
namespace UpperTheory.V.KT
namespace Cell
theorem _root_.solution (g : Gm L N) (F : Cell L N) : (g • F).1 = (fun h => g • h) '' F.1 := rfl
end Cell
end UpperTheory.V.KT
