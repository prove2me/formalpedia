-- Prove2me | Definitions.hex_ff.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RatCoordConjEqStCoord
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_RatCoordConjEqStCoord
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:52:51.618944+00:00
-- url     : https://prove2.me/theorems/ff4b6c96-c59a-5b59-8998-d097dea3fb26
-- title:
--   Rat Coord Conj Eq St Coord
-- statement:
--   Definitions and structural lemmas for Rat Coord Conj Eq St Coord, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RatCoordConjEqStCoord.lean

import Mathlib
import Definitions.hex_d7.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTerm
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_87.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RatCoordCont
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf Formalism.L2.SG.LoopTieOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LoopVol
end GlobalTheory.LoopVol


