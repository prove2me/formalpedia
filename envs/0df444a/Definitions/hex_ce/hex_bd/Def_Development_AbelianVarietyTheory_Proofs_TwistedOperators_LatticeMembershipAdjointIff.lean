-- Prove2me | Definitions.hex_ce.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeMembershipAdjointIff
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeMembershipAdjointIff
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:12:16.5375+00:00
-- url     : https://prove2.me/theorems/cebdfe5e-0948-5980-9215-c0bf5dac9644
-- title:
--   Lattice Membership Adjoint Iff
-- statement:
--   Definitions and structural lemmas for Lattice Membership Adjoint Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeMembershipAdjointIff.lean

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_ab.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridLatticesCompactSelfDualSplittingStatement
import Definitions.hex_9c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IncAdjYZeroMemLatOIff
import Definitions.hex_72.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InverseDifferentPowCompletionTrivialAtSplitPlace
import Definitions.hex_1a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodIdealZpowCompletionAdeleConjIff
import Definitions.hex_12.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_JZeroMulMemLatticeIff
import Definitions.hex_e3.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StaircaseLatticeIsotropicLineIdealIffStatement
import Definitions.hex_5d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselCoreLatticeMeetsLineOfZIdealStatement
import Definitions.hex_4b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModulusIdealOffS0TrivialStatement
import Definitions.hex_86.hex_38.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StaircaseIdealsCompletionEqOfModulusUnitStatement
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
noncomputable section
namespace GlobalTheory.LastGen
open GlobalTheory.SeeSaw GlobalTheory.SeeSaw.LastPrim
end GlobalTheory.LastGen
namespace GlobalTheory.AscFin
end GlobalTheory.AscFin


