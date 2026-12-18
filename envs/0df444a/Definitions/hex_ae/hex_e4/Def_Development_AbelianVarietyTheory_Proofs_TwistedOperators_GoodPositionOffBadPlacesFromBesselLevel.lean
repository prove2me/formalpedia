-- Prove2me | Definitions.hex_ae.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodPositionOffBadPlacesFromBesselLevel
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodPositionOffBadPlacesFromBesselLevel
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-17T22:44:01.148011+00:00
-- url     : https://prove2.me/theorems/aee47f3e-aa92-5d31-ad23-4d2ba4b6bfb7
-- title:
--   Good Position Off Bad Places From Bessel Level
-- statement:
--   Definitions and structural lemmas for Good Position Off Bad Places From Bessel Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GoodPositionOffBadPlacesFromBesselLevel.lean

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_ab.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridLatticesCompactSelfDualSplittingStatement
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PsiPrimitiveStandardFramesBesselLevelStatement
import Definitions.hex_ce.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeColumnsOffFiniteSetStatement
import Definitions.hex_79.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StandardLatticeOffS0Statement
import Definitions.hex_ee.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeMembershipAdjointIffStatement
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
namespace GlobalTheory.GoodPosBF
end GlobalTheory.GoodPosBF


