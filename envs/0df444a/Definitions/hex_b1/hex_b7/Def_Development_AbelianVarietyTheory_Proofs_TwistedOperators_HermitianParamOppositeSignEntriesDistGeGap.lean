-- Prove2me | Definitions.hex_b1.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianParamOppositeSignEntriesDistGeGap
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianParamOppositeSignEntriesDistGeGap
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T15:56:12.27925+00:00
-- url     : https://prove2.me/theorems/b1b7ff8c-4852-59f8-a229-b295710d9728
-- title:
--   Hermitian Param Opposite Sign Entries Dist Ge Gap
-- statement:
--   Definitions and structural lemmas for Hermitian Param Opposite Sign Entries Dist Ge Gap, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermitianParamOppositeSignEntriesDistGeGap.lean

import Mathlib
import Definitions.hex_d4.hex_db.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SignatureAndNodeGaps
import Definitions.hex_13.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainParIffStepGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.IndefR.Links Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.WeilSignShift (NcGapGt NcGapGe minSig lamS lamT StepGap)
open GlobalTheory.IndefiniteRowSideFullHecke.SignatureAndNodeGaps GlobalTheory.Chain.ItPairCompare
namespace GlobalTheory.Chain.ParOfSizes
section HC
variable {R : Ranks} (P : HCParam R) {h₀ : ℝ}
end HC
end GlobalTheory.Chain.ParOfSizes
end


