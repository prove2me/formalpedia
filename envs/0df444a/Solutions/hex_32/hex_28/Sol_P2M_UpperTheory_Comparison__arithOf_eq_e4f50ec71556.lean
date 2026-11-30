-- Prove2me | solution 1 for P2M_UpperTheory_Comparison__arithOf_eq_e4f50ec71556
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:50:02.819258+00:00
-- url     : https://prove2.me/submissions/4e522c68-b2e5-4cff-afd3-817c0ca10980

import Definitions.hex_fc.hex_6d.Def_Development_AutomorphicArithmetic_PrimitiveCosets_WindowInequalityOfArtinInputs
import Definitions.hex_f2.hex_51.Def_Formalism_SharpRestriction_GlobalSchurBounds_TieGlobal
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_c4.hex_fc.Def_Development_AutomorphicArithmetic_PrimitiveCosets_LevelGmLeOnFamilyScales

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Comparison₂
open Formalism.HC Formalism.MainNotions Formalism.BasicNotions
namespace UpperTheory.Comparison₂
theorem _root_.solution {φ : Frame} (H : HostRaw φ) : arithOf H = arith H := rfl
end UpperTheory.Comparison₂
