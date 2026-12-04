-- Prove2me | Definitions.hex_23.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalIdentificationEqOfGlobalLatticesEq
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalIdentificationEqOfGlobalLatticesEq
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T02:18:51.224961+00:00
-- url     : https://prove2.me/theorems/235d27ef-d947-5ff1-a917-2f8feb92d728
-- title:
--   Local Identification Eq Of Global Lattices Eq
-- statement:
--   Definitions and structural lemmas for Local Identification Eq Of Global Lattices Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalIdentificationEqOfGlobalLatticesEq.lean

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_00.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IoEqOfGraph
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Unfold.IotaLocal
end GlobalTheory.Unfold.IotaLocal


