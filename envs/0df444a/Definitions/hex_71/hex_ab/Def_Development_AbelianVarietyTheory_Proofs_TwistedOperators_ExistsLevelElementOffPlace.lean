-- Prove2me | Definitions.hex_71.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLevelElementOffPlace
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLevelElementOffPlace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:25:40.533744+00:00
-- url     : https://prove2.me/theorems/71abd0cf-6005-5aa7-89ee-6f8038c9b244
-- title:
--   Exists Level Element Off Place
-- statement:
--   Definitions and structural lemmas for Exists Level Element Off Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLevelElementOffPlace.lean

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_a1.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceHermitianFrameProperties
import Definitions.hex_99.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitLocalFrameDiagonalStatement
import Definitions.hex_00.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FramedCongruenceElementMemPrincipalCongruenceStatement
import Definitions.hex_92.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceTuplesOneOrbitModUniformizerPowerStatement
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
namespace GlobalTheory.CosetFJ
end GlobalTheory.CosetFJ


