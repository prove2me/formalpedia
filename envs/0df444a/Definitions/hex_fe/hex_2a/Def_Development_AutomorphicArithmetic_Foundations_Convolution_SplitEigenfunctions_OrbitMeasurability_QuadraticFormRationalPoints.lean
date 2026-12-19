-- Prove2me | Definitions.hex_fe.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_QuadraticFormRationalPoints
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_QuadraticFormRationalPoints
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T02:03:20.236103+00:00
-- url     : https://prove2.me/theorems/fe2a2b37-8320-5e25-917c-d31c4b4e0ca7
-- title:
--   Quadratic Form Rational Points
-- statement:
--   Definitions and structural lemmas for Quadratic Form Rational Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/OrbitMeasurability/QuadraticFormRationalPoints.lean

import Definitions.hex_ec.hex_fe.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_PerCont
import Definitions.hex_12.hex_4f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_HermitianStandardVector
import Definitions.hex_1e.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_HermitianMatrixBasisOne
import Definitions.hex_03.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_ContinuousAdelicGL2OfContinuousEntries
import Definitions.hex_31.hex_c3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_ContinuousQuaternaryQuadraticForm
import Definitions.hex_21.hex_4f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_EqAmOfBarEq
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Ff UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical
namespace UpperTheory.ConvolutionTheory.RankTwoDescent.Cp
variable {E : Type} [Field E] [NumberField E]
variable (E) in

noncomputable def jE : G1 ℚ →* G1 E := Matrix.SpecialLinearGroup.map (am E)
end UpperTheory.ConvolutionTheory.RankTwoDescent.Cp


