-- Prove2me | Definitions.hex_36.hex_f0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_WeilRepresentation_HatSt
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_WeilRepresentation_HatSt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T12:12:31.831717+00:00
-- url     : https://prove2.me/theorems/36f0491d-5278-565e-80e0-d2ea374df221
-- title:
--   Hat St
-- statement:
--   Definitions and structural lemmas for Hat St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/WeilRepresentation/HatSt.lean

import Definitions.hex_48.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_Smooth
import Definitions.hex_47.hex_fe.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaReindexing_HatN
import Definitions.hex_64.hex_28.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaReindexing_IntegralMulLeftAdele
import Definitions.hex_b2.hex_98.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaReindexing_QuaternaryFourierEqAdelic
import Definitions.hex_ba.hex_8d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaReindexing_ThetaSq
import Definitions.hex_47.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaReindexing_IntegralScale
import Definitions.hex_e4.hex_d8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaReindexing_HatMem
import Definitions.hex_2e.hex_0a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaReindexing_Sl2InductionUnipotentWeyl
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
open UpperTheory.ConvolutionTheory.R2


