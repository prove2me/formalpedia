-- Prove2me | Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabiliserHaarRootCoordinatesLeLebesgue
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabiliserHaarRootCoordinatesLeLebesgue
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T01:37:29.946782+00:00
-- url     : https://prove2.me/theorems/69f8b366-c052-5b20-8903-145a7c9885bf
-- title:
--   Stabiliser Haar Root Coordinates Le Lebesgue
-- statement:
--   Definitions and structural lemmas for Stabiliser Haar Root Coordinates Le Lebesgue, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabiliserHaarRootCoordinatesLeLebesgue.lean

import Mathlib
import Definitions.hex_d7.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTerm
import Definitions.hex_e1.hex_10.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBPin
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_87.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RatCoordCont
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_ff.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RatCoordConjEqStCoord
import Definitions.hex_e2.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemRootsPointMatrixIffSameBlockStatement
import Definitions.hex_22.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreimageReindexScaleComplexLeStatement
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
open MeasureTheory
namespace GlobalTheory.LoopVol
end GlobalTheory.LoopVol


