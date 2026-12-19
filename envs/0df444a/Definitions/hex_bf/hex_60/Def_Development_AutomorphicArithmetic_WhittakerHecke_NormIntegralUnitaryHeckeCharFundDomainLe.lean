-- Prove2me | Definitions.hex_bf.hex_60.Def_Development_AutomorphicArithmetic_WhittakerHecke_NormIntegralUnitaryHeckeCharFundDomainLe
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_NormIntegralUnitaryHeckeCharFundDomainLe
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T00:55:46.6599+00:00
-- url     : https://prove2.me/theorems/bf604f6e-8070-5e40-9c76-2c62f462c9be
-- title:
--   Norm Integral Unitary Hecke Char Fund Domain Le
-- statement:
--   Definitions and structural lemmas for Norm Integral Unitary Hecke Char Fund Domain Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/NormIntegralUnitaryHeckeCharFundDomainLe.lean

import Definitions.hex_d6.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_Entire
import Definitions.hex_a2.hex_78.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_BddInt
import Definitions.hex_3c.hex_14.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_KkCpt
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
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)


