-- Prove2me | Definitions.hex_49.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitLocalFrameOddLevel
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitLocalFrameOddLevel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:15:28.785602+00:00
-- url     : https://prove2.me/theorems/491eba77-a3f3-5a20-b6a5-afac139e4c8e
-- title:
--   Split Local Frame Odd Level
-- statement:
--   Definitions and structural lemmas for Split Local Frame Odd Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitLocalFrameOddLevel.lean

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_a1.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceHermitianFrameProperties
import Definitions.hex_83.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSplitPointBesselStaircaseLatticeFrameStatement
import Definitions.hex_65.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselStepBasePointScaledCoordinatesStatement
import Definitions.hex_bc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitFrameOddLatticeLeftStatement
import Definitions.hex_a8.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitFrameOddLatticeRightStatement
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
open ValuativeRel
namespace GlobalTheory.AscFin.FrameBF
end GlobalTheory.AscFin.FrameBF


