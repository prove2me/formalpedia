-- Prove2me | Definitions.hex_73.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StarAdjointMemHatLattice
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_StarAdjointMemHatLattice
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:17:51.590514+00:00
-- url     : https://prove2.me/theorems/73d5aaf1-d8df-552b-825a-cdfe403b926e
-- title:
--   Star Adjoint Mem Hat Lattice
-- statement:
--   Definitions and structural lemmas for Star Adjoint Mem Hat Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/StarAdjointMemHatLattice.lean

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_f0.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselStepLineComponentMemHomLatticeStatement
import Definitions.hex_6c.hex_62.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianSkewAdjointMemAdjointHomLattice
import Definitions.hex_71.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemCompletedGridArrowLatticeIffIntegralFrameMatr
import Definitions.hex_77.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StarSmulMemSpanModulusDivConjugateLatticeStatement
import Definitions.hex_ff.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValuationAAModulusDivConjLeCosetExponentStatement
import Definitions.hex_e0.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentSumScalarSmulMemCompletedModulusStatement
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
namespace GlobalTheory.LineDepthZero
set_option maxHeartbeats 1000000
end GlobalTheory.LineDepthZero


