-- Prove2me | Definitions.hex_d4.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MonotoneTwoBlockIndicator
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_MonotoneTwoBlockIndicator
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T07:54:11.046343+00:00
-- url     : https://prove2.me/theorems/d41fd406-33b5-51a4-9c27-4885f805b014
-- title:
--   Monotone Two Block Indicator
-- statement:
--   Definitions and structural lemmas for Monotone Two Block Indicator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MonotoneTwoBlockIndicator.lean

import Mathlib
import Definitions.hex_3b.hex_fd.Def_Formalism_JacquetSubsetSums_JacquetSubsetSum
import Definitions.hex_e4.hex_ce.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RadicalNoFixedVectors
import Definitions.hex_c9.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPermMatrixRepParabolicDoubleCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial NumberField Formalism.CyclotomicNorms Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.IndefiniteRowSideFullHecke.CuspValueComparison GlobalTheory.IndefiniteRowSideFullHecke.RadicalNoFixedVectors GlobalTheory.Parabolic GlobalTheory.FiniteGL
namespace GlobalTheory.GoodNoFixed
end GlobalTheory.GoodNoFixed


