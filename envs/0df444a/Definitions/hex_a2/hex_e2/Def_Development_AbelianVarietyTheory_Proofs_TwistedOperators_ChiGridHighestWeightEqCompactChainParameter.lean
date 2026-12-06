-- Prove2me | Definitions.hex_a2.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChiGridHighestWeightEqCompactChainParameter
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChiGridHighestWeightEqCompactChainParameter
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:43:28.963374+00:00
-- url     : https://prove2.me/theorems/a2e2c723-abd0-57ab-b217-c9e8a533b951
-- title:
--   Chi Grid Highest Weight Eq Compact Chain Parameter
-- statement:
--   Definitions and structural lemmas for Chi Grid Highest Weight Eq Compact Chain Parameter, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ChiGridHighestWeightEqCompactChainParameter.lean

import Mathlib
import Definitions.hex_b5.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingMulRight
import Definitions.hex_b0.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqBotOrTopOfTensor
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.ChiGrid GlobalTheory.RowReal
open Formalism.BasicNotions.TH Formalism.L2.Theta
namespace GlobalTheory.RowReal.WeightsX
open GlobalTheory.SignedHC
end GlobalTheory.RowReal.WeightsX
namespace GlobalTheory.RowReal
open GlobalTheory.SignedHC GlobalTheory.RowReal.WeightsX
end GlobalTheory.RowReal


