-- Prove2me | Definitions.hex_36.hex_28.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CoefPer
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CoefPer
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T02:14:37.580714+00:00
-- url     : https://prove2.me/theorems/36284f97-b2c4-5aa7-9dfd-d605026c1a35
-- title:
--   Coef Per
-- statement:
--   Definitions and structural lemmas for Coef Per, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/CoefPer.lean

import Definitions.hex_fe.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_QuadraticFormRationalPoints
import Definitions.hex_c6.hex_49.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_ContInfPart
import Definitions.hex_34.hex_5e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_Fub3
import Definitions.hex_97.hex_12.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_SwapInt
import Definitions.hex_7b.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_PerContAlt
import Definitions.hex_3c.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_ContinuousEntry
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Ff
open scoped Classical
open UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.Cp


