-- Prove2me | Definitions.hex_27.hex_48.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselStepZeroLineComponentAdjointMemLattice
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselStepZeroLineComponentAdjointMemLattice
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:57:35.088489+00:00
-- url     : https://prove2.me/theorems/2748c762-5d25-59ad-b706-ade942f2e7ce
-- title:
--   Bessel Step Zero Line Component Adjoint Mem Lattice
-- statement:
--   Definitions and structural lemmas for Bessel Step Zero Line Component Adjoint Mem Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselStepZeroLineComponentAdjointMemLattice.lean

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_75.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselFirstStepAdjointLineComponentMemLatOStatement
import Definitions.hex_7c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StarAdjointMemHatLatticeStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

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
set_option maxHeartbeats 1000000
namespace GlobalTheory.LineZero
variable {D : D7}
noncomputable def mulL {k m n : ℕ} (A : Mx D k m) : Mx D m n →+ Mx D k n where
  toFun y := A * y
  map_zero' := Matrix.mul_zero _
  map_add' y y' := Matrix.mul_add _ _ _
end GlobalTheory.LineZero
namespace GlobalTheory.LineZero
variable {D : D7}
end GlobalTheory.LineZero


