-- Prove2me | Definitions.hex_fd.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightBaseParEqNegLowestKType
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightBaseParEqNegLowestKType
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:41:36.521778+00:00
-- url     : https://prove2.me/theorems/fdbddf1c-88ed-53b6-8079-cc1d218198d2
-- title:
--   Highest Weight Base Par Eq Neg Lowest KType
-- statement:
--   Definitions and structural lemmas for Highest Weight Base Par Eq Neg Lowest KType, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HighestWeightBaseParEqNegLowestKType.lean

import Mathlib
import Definitions.hex_b5.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingMulRight
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_StepUnfold
import Definitions.hex_0a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDefiniteOfAllPlus
import Definitions.hex_a3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairwiseFlatMapBand
import Definitions.hex_45.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHCTypeWConj
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open GlobalTheory.ChiGrid GlobalTheory.RowReal GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RowReal.BaseWeights
end GlobalTheory.RowReal.BaseWeights
namespace GlobalTheory.RowReal
open GlobalTheory.RowReal.BaseWeights
end GlobalTheory.RowReal


