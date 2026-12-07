-- Prove2me | Definitions.hex_46.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergOperatorEigenOfThetaVectorAtPlaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergOperatorEigenOfThetaVectorAtPlaceStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-07T22:17:50.600248+00:00
-- url     : https://prove2.me/theorems/467ad4c9-59c6-50c6-bbd3-db7f362b6959
-- title:
--   Heisenberg Operator Eigen Of Theta Vector At Place Statement
-- statement:
--   Definitions and structural lemmas for Heisenberg Operator Eigen Of Theta Vector At Place Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeisenbergOperatorEigenOfThetaVectorAtPlaceStatement.lean

import Mathlib
import Definitions.hex_6e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergOperatorEigenOfThetaVectorAtPlace
import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin


