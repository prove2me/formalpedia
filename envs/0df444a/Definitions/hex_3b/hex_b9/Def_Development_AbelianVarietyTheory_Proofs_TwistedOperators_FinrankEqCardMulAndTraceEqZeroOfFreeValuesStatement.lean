-- Prove2me | Definitions.hex_3b.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinrankEqCardMulAndTraceEqZeroOfFreeValuesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinrankEqCardMulAndTraceEqZeroOfFreeValuesStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T12:32:35.731883+00:00
-- url     : https://prove2.me/theorems/3bb95e43-79f3-5f6d-a587-9e92e42d31c7
-- title:
--   Finrank Eq Card Mul And Trace Eq Zero Of Free Values Statement
-- statement:
--   Definitions and structural lemmas for Finrank Eq Card Mul And Trace Eq Zero Of Free Values Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FinrankEqCardMulAndTraceEqZeroOfFreeValuesStatement.lean

import Mathlib
import Definitions.hex_0c.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinrankEqCardMulAndTraceEqZeroOfFreeValues
import Definitions.hex_99.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FactTypePrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Datum (InfFam)
open GlobalTheory.DefFree GlobalTheory.DefLift Polynomial
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar


