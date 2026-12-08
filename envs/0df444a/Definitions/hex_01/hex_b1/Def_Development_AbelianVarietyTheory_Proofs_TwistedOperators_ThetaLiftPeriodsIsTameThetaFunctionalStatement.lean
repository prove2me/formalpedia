-- Prove2me | Definitions.hex_01.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftPeriodsIsTameThetaFunctionalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftPeriodsIsTameThetaFunctionalStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-08T02:03:13.546875+00:00
-- url     : https://prove2.me/theorems/01b1576a-7bd3-5cf0-a31a-59440000dfa9
-- title:
--   Theta Lift Periods Is Tame Theta Functional Statement
-- statement:
--   Definitions and structural lemmas for Theta Lift Periods Is Tame Theta Functional Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaLiftPeriodsIsTameThetaFunctionalStatement.lean

import Mathlib
import Definitions.hex_b3.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftPeriodsIsTameThetaFunctional
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc


