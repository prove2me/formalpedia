-- Prove2me | Definitions.hex_c1.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRealLieOperatorThetaQuotientLineStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRealLieOperatorThetaQuotientLineStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T17:49:13.558629+00:00
-- url     : https://prove2.me/theorems/c17b493a-e57f-5ba7-9d2e-c648d66880c6
-- title:
--   Exists Real Lie Operator Theta Quotient Line Statement
-- statement:
--   Definitions and structural lemmas for Exists Real Lie Operator Theta Quotient Line Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRealLieOperatorThetaQuotientLineStatement.lean

import Mathlib
import Definitions.hex_f6.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRealLieOperatorThetaQuotientLine
import Mathlib
import Definitions.hex_3b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRtensOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels


