-- Prove2me | Definitions.hex_ae.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulMemIdVOfLines
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulMemIdVOfLines
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:23:05.923597+00:00
-- url     : https://prove2.me/theorems/aee4c74f-6682-5e44-91a5-5971ed0befef
-- title:
--   Mul Mem Id VOf Lines
-- statement:
--   Definitions and structural lemmas for Mul Mem Id VOf Lines, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MulMemIdVOfLines.lean

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_f3.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LineLatAt
import Definitions.hex_13.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FractionalIdealCompletionPropertiesAtPlaceStatement
import Definitions.hex_9c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PrimAtOfMonoId
import Definitions.hex_74.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PsiUnipotentTrivialOnLevel
import Definitions.hex_e6.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_JacobiToBesselFlatMapSupportProof
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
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
namespace GlobalTheory.UniStepFB
open GlobalTheory.FinPl GlobalTheory.FinPlLoc
variable {D : D7}
end GlobalTheory.UniStepFB
namespace GlobalTheory.UniStepFB
open GlobalTheory.FinPl GlobalTheory.FinPlLoc
variable {D : D7}
end GlobalTheory.UniStepFB
namespace GlobalTheory.UniStepFB
open GlobalTheory.FinPl GlobalTheory.FinPlLoc
variable {D : D7}
end GlobalTheory.UniStepFB
namespace GlobalTheory.UniStepFB
open GlobalTheory.FinPl GlobalTheory.FinPlLoc
variable {D : D7}
end GlobalTheory.UniStepFB
namespace GlobalTheory.UniStepFB
variable {D : D7}
end GlobalTheory.UniStepFB


