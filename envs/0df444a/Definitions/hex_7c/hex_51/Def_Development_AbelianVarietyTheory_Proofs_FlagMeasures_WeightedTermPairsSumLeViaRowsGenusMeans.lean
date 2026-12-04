-- Prove2me | Definitions.hex_7c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightedTermPairsSumLeViaRowsGenusMeans
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightedTermPairsSumLeViaRowsGenusMeans
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:47:09.032893+00:00
-- url     : https://prove2.me/theorems/7c5176c1-2496-5e43-b8bf-52297da800f2
-- title:
--   Weighted Term Pairs Sum Le Via Rows Genus Means
-- statement:
--   Definitions and structural lemmas for Weighted Term Pairs Sum Le Via Rows Genus Means, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WeightedTermPairsSumLeViaRowsGenusMeans.lean

import Mathlib
import Definitions.hex_8e.hex_98.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PerRowC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.KappaEndpoints Formalism.L2.SG.RowsConc GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TypeAsm.PairsSum
end GlobalTheory.TypeAsm.PairsSum


