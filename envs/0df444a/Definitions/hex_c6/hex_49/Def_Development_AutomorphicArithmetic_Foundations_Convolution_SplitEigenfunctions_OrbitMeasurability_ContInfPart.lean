-- Prove2me | Definitions.hex_c6.hex_49.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_ContInfPart
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_ContInfPart
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T02:05:45.163297+00:00
-- url     : https://prove2.me/theorems/c6494887-fead-5a51-9a48-7bf43f92877e
-- title:
--   Cont Inf Part
-- statement:
--   Definitions and structural lemmas for Cont Inf Part, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/OrbitMeasurability/ContInfPart.lean

import Definitions.hex_ec.hex_fe.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_PerCont
import Definitions.hex_98.hex_67.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_LatSum
import Definitions.hex_78.hex_3a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_UnitsCpt
import Definitions.hex_ea.hex_9c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_SzLaws
import Definitions.hex_9c.hex_31.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_ContinuousPrN
import Definitions.hex_2e.hex_c0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_AbLower
import Definitions.hex_1e.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_HermitianMatrixBasisOne
import Definitions.hex_31.hex_3f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_ZDom
import Definitions.hex_67.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaBounds_ActCont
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Ff UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.Cp
open scoped Classical ENNReal
namespace UpperTheory.ConvolutionTheory.RankTwoDescent.Cp
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
end UpperTheory.ConvolutionTheory.RankTwoDescent.Cp


