-- Prove2me | Definitions.hex_e2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGoodGridFramesOfDepthFixed
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGoodGridFramesOfDepthFixed
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T03:52:22.056935+00:00
-- url     : https://prove2.me/theorems/e232ca17-cab2-58e0-bcf3-dfdd047aee3a
-- title:
--   Exists Good Grid Frames Of Depth Fixed
-- statement:
--   Definitions and structural lemmas for Exists Good Grid Frames Of Depth Fixed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGoodGridFramesOfDepthFixed.lean

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_27.hex_31.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsStandardAuxiliaryFramesAllRowGridsStatement
import Definitions.hex_3f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StandardAuxiliaryFramesFitGridEndsStatement
import Definitions.hex_8d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StandardAuxiliaryFramesGoodRowGridsStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_27.Thm_Formalism_MainNotions_ColumnSystems_Pf_intAt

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
namespace GlobalTheory.AscFin
end GlobalTheory.AscFin


