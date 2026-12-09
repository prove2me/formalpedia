-- Prove2me | Definitions.hex_0c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDefiniteUnitaryQuotientEqClassSumStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDefiniteUnitaryQuotientEqClassSumStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-09T20:44:14.915392+00:00
-- url     : https://prove2.me/theorems/0cea6fa5-490d-5339-bd44-ee5e0ba8af85
-- title:
--   Integral Definite Unitary Quotient Eq Class Sum Statement
-- statement:
--   Definitions and structural lemmas for Integral Definite Unitary Quotient Eq Class Sum Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralDefiniteUnitaryQuotientEqClassSumStatement.lean

import Mathlib
import Definitions.hex_4d.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDefiniteUnitaryQuotientEqClassSum
import Mathlib
import Definitions.hex_55.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict
attribute [local instance] Formalism.BasicNotions.Host.cmStar


