-- Prove2me | Definitions.hex_0f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalAdaptedIsometryFrameUpperTriangularExpansio
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalAdaptedIsometryFrameUpperTriangularExpansio
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T21:29:44.180303+00:00
-- url     : https://prove2.me/theorems/0ff2f535-2442-5803-8241-f9c1b1077fda
-- title:
--   Local Adapted Isometry Frame Upper Triangular Expansio
-- statement:
--   Definitions and structural lemmas for Local Adapted Isometry Frame Upper Triangular Expansio, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalAdaptedIsometryFrameUpperTriangularExpansio.lean

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Sloc.AdaptExpand
variable {D : D7}
end GlobalTheory.Sloc.AdaptExpand


