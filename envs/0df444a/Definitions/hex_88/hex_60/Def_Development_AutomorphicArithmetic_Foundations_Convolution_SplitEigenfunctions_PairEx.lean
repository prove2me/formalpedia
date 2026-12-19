-- Prove2me | Definitions.hex_88.hex_60.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_PairEx
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_PairEx
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T02:46:36.378115+00:00
-- url     : https://prove2.me/theorems/8860a65f-7552-5cc3-a8cd-5ca99c3256ac
-- title:
--   Pair Ex
-- statement:
--   Definitions and structural lemmas for Pair Ex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/PairEx.lean

import Definitions.hex_a7.hex_df.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_ProdBd
import Definitions.hex_bb.hex_6b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_IILaws
import Definitions.hex_2a.hex_84.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_DerCurve
import Definitions.hex_46.hex_7b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CoefZero
import Definitions.hex_a0.hex_bd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_MeanZero
import Definitions.hex_78.hex_3a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_UnitsCpt
import Definitions.hex_76.hex_16.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_WeilRepresentation_Stable
import Definitions.hex_e7.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_SpanCont
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.H UpperTheory.V.Z.Bc
open UpperTheory.V.Af.Smo (Eig EigAt)
open UpperTheory.ConvolutionTheory.RankTwoDescent
namespace UpperTheory.ConvolutionTheory.RankTwoDescent
section SlopeTestRemainingChoices
variable {E : Type} [Field E] [NumberField E]
end SlopeTestRemainingChoices
end UpperTheory.ConvolutionTheory.RankTwoDescent


