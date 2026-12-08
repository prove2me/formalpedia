-- Prove2me | Definitions.hex_32.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PoincareSumHalfWittHeisenbergLevelOfZeroCore
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_PoincareSumHalfWittHeisenbergLevelOfZeroCore
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T04:19:52.939161+00:00
-- url     : https://prove2.me/theorems/32761afe-2f2c-5321-9303-08995e1e8771
-- title:
--   Poincare Sum Half Witt Heisenberg Level Of Zero Core
-- statement:
--   Definitions and structural lemmas for Poincare Sum Half Witt Heisenberg Level Of Zero Core, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PoincareSumHalfWittHeisenbergLevelOfZeroCore.lean

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_19.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittExtensionSumMulMiddleCoordinate
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_d6.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedCoordinateTsumLeOfThetaLevelMultiple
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
open scoped Topology
namespace GlobalTheory.BumpMixLevel
variable {D : D7}
end GlobalTheory.BumpMixLevel


