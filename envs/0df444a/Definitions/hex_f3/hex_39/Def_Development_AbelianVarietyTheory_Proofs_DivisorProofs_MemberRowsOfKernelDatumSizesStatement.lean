-- Prove2me | Definitions.hex_f3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemberRowsOfKernelDatumSizesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemberRowsOfKernelDatumSizesStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:43:21.283988+00:00
-- url     : https://prove2.me/theorems/f3397ad7-8c7c-5ee7-bbca-8e0c127dcf72
-- title:
--   Member Rows Of Kernel Datum Sizes Statement
-- statement:
--   Definitions and structural lemmas for Member Rows Of Kernel Datum Sizes Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemberRowsOfKernelDatumSizesStatement.lean

import Mathlib
import Definitions.hex_e7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemberRowsOfKernelDatumSizes
import Definitions.hex_8c.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerSizes
import Definitions.hex_1f.hex_55.Def_Formalism_LocalToGlobal_Divisibility_NumbersLink
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColRows
open scoped ComplexOrder


