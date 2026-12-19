-- Prove2me | Definitions.hex_2a.hex_84.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_DerCurve
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_DerCurve
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T01:22:24.352476+00:00
-- url     : https://prove2.me/theorems/2a84e7f9-b157-59a3-a7ff-2c5d758afde5
-- title:
--   Der Curve
-- statement:
--   Definitions and structural lemmas for Der Curve, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/DerCurve.lean

import Definitions.hex_93.hex_89.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_MeanLaws
import Definitions.hex_d8.hex_6b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_UILaws
import Definitions.hex_bb.hex_6b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_IILaws
import Definitions.hex_03.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_ContinuousAdelicGL2OfContinuousEntries
import Definitions.hex_d6.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaBounds_ExValCont
import Definitions.hex_de.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieSkewAdjointL2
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.H UpperTheory.V.Z.Bc UpperTheory.ConvolutionTheory.R2.Ff
open UpperTheory.V.Af.Smo (Eig EigAt)
open UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical
namespace UpperTheory.ConvolutionTheory.RankTwoDescent
section SlopeTestRemainingChoices
variable {E : Type} [Field E] [NumberField E]
variable [IsTotallyComplex E]
end SlopeTestRemainingChoices
end UpperTheory.ConvolutionTheory.RankTwoDescent


