-- Prove2me | Definitions.hex_ce.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdditiveCharacterSuperdiagTrivial
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdditiveCharacterSuperdiagTrivial
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:01:00.349112+00:00
-- url     : https://prove2.me/theorems/ce675850-11e7-5c3b-b413-f0f97adc5787
-- title:
--   Additive Character Superdiag Trivial
-- statement:
--   Definitions and structural lemmas for Additive Character Superdiag Trivial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdditiveCharacterSuperdiagTrivial.lean

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_1c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FractionalIdealCompletionPropertiesAtPlace
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_70.hex_df.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CmHostFractionalIdealPartitionOfUnity
import Definitions.hex_40.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PsiPrimitiveStandardFramesBesselLevel
import Definitions.hex_13.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FractionalIdealCompletionPropertiesAtPlaceStatement
import Definitions.hex_c2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselJacobiSuperdiagonalEntriesAtPlaceStatement
import Definitions.hex_71.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InvAAMultipleDepthLatticeMapsCompletionStatement
import Definitions.hex_9c.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselStepDepthLatticeMulVecMemCompletionStatement
import Definitions.hex_57.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemCompletionOfMemModulusAndConjQuotientsStatement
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
end


