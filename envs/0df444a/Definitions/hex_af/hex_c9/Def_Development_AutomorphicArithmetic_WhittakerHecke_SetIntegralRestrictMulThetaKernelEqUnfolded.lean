-- Prove2me | Definitions.hex_af.hex_c9.Def_Development_AutomorphicArithmetic_WhittakerHecke_SetIntegralRestrictMulThetaKernelEqUnfolded
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_SetIntegralRestrictMulThetaKernelEqUnfolded
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T01:12:17.870345+00:00
-- url     : https://prove2.me/theorems/afc91a17-7994-5bf2-a35e-4cd7d0f4996e
-- title:
--   Set Integral Restrict Mul Theta Kernel Eq Unfolded
-- statement:
--   Definitions and structural lemmas for Set Integral Restrict Mul Theta Kernel Eq Unfolded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/SetIntegralRestrictMulThetaKernelEqUnfolded.lean

import Definitions.hex_55.hex_69.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_Aa
import Definitions.hex_9e.hex_d2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_MeasMul
import Definitions.hex_e8.hex_df.Def_Development_AutomorphicArithmetic_WhittakerHecke_MeasurePreservingIdeleScaleAndConjOnMaximalCompa
import Definitions.hex_3f.hex_d1.Def_Development_AutomorphicArithmetic_WhittakerHecke_MaximalCompactIntegralUnipotentNormFinite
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


