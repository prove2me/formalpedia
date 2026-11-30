-- Prove2me | Definitions.hex_a4.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QExpansionValuationBoundRingClosureStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_QExpansionValuationBoundRingClosureStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:41:33.203957+00:00
-- url     : https://prove2.me/theorems/a4db7213-c014-5f68-b401-f07a0b484b57
-- title:
--   QExpansion Valuation Bound Ring Closure Statement
-- statement:
--   Definitions and structural lemmas for QExpansion Valuation Bound Ring Closure Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QExpansionValuationBoundRingClosureStatement.lean

import Mathlib
import Definitions.hex_e1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QExpansionValuationBoundRingClosure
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


