-- Prove2me | Definitions.hex_f7.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodBoundLastLog
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodBoundLastLog
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T20:47:30.358458+00:00
-- url     : https://prove2.me/theorems/f7aa3a1c-ecbd-54e8-8b44-40f52d18fde3
-- title:
--   Period Bound Last Log
-- statement:
--   Definitions and structural lemmas for Period Bound Last Log, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodBoundLastLog.lean

import Mathlib
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_bf.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientGramPosSemidefAndNormAtPlace
import Definitions.hex_20.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetOperatorBoundAtEmbeddingOfComplexOpNormSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColRows
open scoped ComplexOrder Matrix
noncomputable section
namespace GlobalTheory.LastPeriod
open GlobalTheory.IndefiniteRowSideFullHecke.OrthogonalNormSquareSum GlobalTheory.ColNorms GlobalTheory.PeriodClassSum
end GlobalTheory.LastPeriod
end


