-- Prove2me | Definitions.hex_ab.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedCoordinatePoincareSumHalfWittEqBumpStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedCoordinatePoincareSumHalfWittEqBumpStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-08T04:17:21.293461+00:00
-- url     : https://prove2.me/theorems/ab0ece7e-1ea2-5110-96ff-d4a0430c3c8e
-- title:
--   Mixed Coordinate Poincare Sum Half Witt Eq Bump Statement
-- statement:
--   Definitions and structural lemmas for Mixed Coordinate Poincare Sum Half Witt Eq Bump Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MixedCoordinatePoincareSumHalfWittEqBumpStatement.lean

import Mathlib
import Definitions.hex_51.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedCoordinatePoincareSumHalfWittEqBump
import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_19.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittExtensionSumMulMiddleCoordinate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory.BumpMix


