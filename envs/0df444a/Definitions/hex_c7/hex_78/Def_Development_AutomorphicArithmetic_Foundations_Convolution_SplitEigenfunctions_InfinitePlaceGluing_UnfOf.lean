-- Prove2me | Definitions.hex_c7.hex_78.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_InfinitePlaceGluing_UnfOf
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_InfinitePlaceGluing_UnfOf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T01:17:28.918989+00:00
-- url     : https://prove2.me/theorems/c7781fea-6888-543b-932f-4f8c3ec7f254
-- title:
--   Unf Of
-- statement:
--   Definitions and structural lemmas for Unf Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/InfinitePlaceGluing/UnfOf.lean

import Definitions.hex_d6.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_Entire
import Definitions.hex_f7.hex_4b.Def_Development_AutomorphicArithmetic_WhittakerHecke_IdeleCoveringLintegralEqConstMulHaar
import Definitions.hex_43.hex_7d.Def_Development_AutomorphicArithmetic_WhittakerHecke_UnfoldedIntegrandMeasurableIntegrableOfReGtFour
import Definitions.hex_d1.hex_40.Def_Development_AutomorphicArithmetic_WhittakerHecke_IntegralTsumIdeleCoveringEqConstMul
import Definitions.hex_88.hex_8e.Def_Development_AutomorphicArithmetic_WhittakerHecke_IntegralUnfoldedIntegrandEqZetaIntegral
import Definitions.hex_af.hex_c9.Def_Development_AutomorphicArithmetic_WhittakerHecke_SetIntegralRestrictMulThetaKernelEqUnfolded
import Definitions.hex_9d.hex_81.Def_Development_AutomorphicArithmetic_WhittakerHecke_TsumUnfoldedIntegrandIdeleCoveringEqExpMul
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical ENNReal NNReal
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)
open UpperTheory.ConvolutionTheory.RankTwoDescent


