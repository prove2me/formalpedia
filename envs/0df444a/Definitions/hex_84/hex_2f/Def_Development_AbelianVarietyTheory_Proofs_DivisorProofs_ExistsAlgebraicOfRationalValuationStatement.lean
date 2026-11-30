-- Prove2me | Definitions.hex_84.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgebraicOfRationalValuationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgebraicOfRationalValuationStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:37:57.303193+00:00
-- url     : https://prove2.me/theorems/842fa0a4-d28a-5163-b609-eeb8f03b9bf7
-- title:
--   Exists Algebraic Of Rational Valuation Statement
-- statement:
--   Definitions and structural lemmas for Exists Algebraic Of Rational Valuation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAlgebraicOfRationalValuationStatement.lean

import Mathlib
import Definitions.hex_6f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgebraicOfRationalValuation
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF IsTauOf)
open ModularForm (E₄ E₆)
open GlobalTheory.LatVal (Sz)
open GlobalTheory.CMVal (latDisc)


