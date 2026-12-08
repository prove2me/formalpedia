-- Prove2me | Definitions.hex_51.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedCoordinatePoincareSumHalfWittEqBump
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedCoordinatePoincareSumHalfWittEqBump
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-08T03:19:00.915536+00:00
-- url     : https://prove2.me/theorems/5173a404-0b4b-5e8b-8013-10042c18679e
-- title:
--   Mixed Coordinate Poincare Sum Half Witt Eq Bump
-- statement:
--   Definitions and structural lemmas for Mixed Coordinate Poincare Sum Half Witt Eq Bump, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MixedCoordinatePoincareSumHalfWittEqBump.lean

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_19.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittExtensionSumMulMiddleCoordinate
import Definitions.hex_04.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaSeriesSchwartzBruhatContinuousSchrodinger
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
namespace GlobalTheory.BumpMixSum
variable {D : D7}
end GlobalTheory.BumpMixSum
end


