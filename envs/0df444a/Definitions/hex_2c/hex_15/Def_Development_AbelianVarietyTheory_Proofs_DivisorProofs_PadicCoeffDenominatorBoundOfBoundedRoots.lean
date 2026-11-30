-- Prove2me | Definitions.hex_2c.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicCoeffDenominatorBoundOfBoundedRoots
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicCoeffDenominatorBoundOfBoundedRoots
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T18:56:42.444424+00:00
-- url     : https://prove2.me/theorems/2c154cdd-a1d3-4a61-9a2c-4c57efb0526b
-- title:
--   Padic Coeff Denominator Bound Of Bounded Roots
-- statement:
--   Definitions and structural lemmas for Padic Coeff Denominator Bound Of Bounded Roots, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicCoeffDenominatorBoundOfBoundedRoots.lean

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_b8.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormMultisetSumLeOfForallLeUltrametric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
namespace GlobalTheory
open Polynomial
end GlobalTheory


