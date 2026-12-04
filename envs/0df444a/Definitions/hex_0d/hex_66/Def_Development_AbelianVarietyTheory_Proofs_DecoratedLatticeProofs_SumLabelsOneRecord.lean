-- Prove2me | Definitions.hex_0d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SumLabelsOneRecord
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SumLabelsOneRecord
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:17:12.138998+00:00
-- url     : https://prove2.me/theorems/0d66f5b9-cd90-53a1-8c8a-5cd096c9ccfb
-- title:
--   Sum Labels One Record
-- statement:
--   Definitions and structural lemmas for Sum Labels One Record, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SumLabelsOneRecord.lean

import Mathlib
import Definitions.hex_10.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KloostermanCosetSumLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt Formalism.MainNotions.KappaEndpoints Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.KappaOffDiagonal Formalism.L2.SG.RowsConc
noncomputable section
open scoped Classical
open Formalism.MainNotions Formalism.MainNotions.KTwoCosetCount Formalism.MainNotions.MinorIntegralityTorus
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Core.Deg
end GlobalTheory.Core.Deg


