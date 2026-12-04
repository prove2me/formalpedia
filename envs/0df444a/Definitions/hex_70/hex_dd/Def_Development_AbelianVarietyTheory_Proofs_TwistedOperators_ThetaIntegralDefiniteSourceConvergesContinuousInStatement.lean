-- Prove2me | Definitions.hex_70.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaIntegralDefiniteSourceConvergesContinuousInStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaIntegralDefiniteSourceConvergesContinuousInStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T16:01:50.63401+00:00
-- url     : https://prove2.me/theorems/70ddc527-e67c-5027-bb54-e63e351def3b
-- title:
--   Theta Integral Definite Source Converges Continuous In Statement
-- statement:
--   Definitions and structural lemmas for Theta Integral Definite Source Converges Continuous In Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaIntegralDefiniteSourceConvergesContinuousInStatement.lean

import Mathlib
import Definitions.hex_29.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaIntegralDefiniteSourceConvergesContinuousIn
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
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
open scoped Pointwise TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Grid GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle GlobalTheory.ConstRatio


