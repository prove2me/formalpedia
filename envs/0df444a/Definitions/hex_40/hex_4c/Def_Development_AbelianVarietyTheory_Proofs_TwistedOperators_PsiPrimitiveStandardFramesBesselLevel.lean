-- Prove2me | Definitions.hex_40.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PsiPrimitiveStandardFramesBesselLevel
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_PsiPrimitiveStandardFramesBesselLevel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:21:30.424093+00:00
-- url     : https://prove2.me/theorems/404c97b7-a44c-5eb1-9562-e51b095b9320
-- title:
--   Psi Primitive Standard Frames Bessel Level
-- statement:
--   Definitions and structural lemmas for Psi Primitive Standard Frames Bessel Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PsiPrimitiveStandardFramesBesselLevel.lean

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_1c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FractionalIdealCompletionPropertiesAtPlace
import Definitions.hex_72.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InverseDifferentPowCompletionTrivialAtSplitPlace
import Definitions.hex_78.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TmulOneMemIntAt
import Definitions.hex_f5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FractionalIdealCompletionLocallyPrincipal
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_9c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PrimAtOfMonoId
import Definitions.hex_ac.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColumnMemLatticeIffIdealStatement
import Definitions.hex_d2.hex_62.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FractionalIdealCompletionMulModulusOffExceptionaStatement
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
namespace GlobalTheory.AscFin.PrimStd
open GlobalTheory.SeeSaw (idV FI dI)
open scoped Pointwise
end GlobalTheory.AscFin.PrimStd


