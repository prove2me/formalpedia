-- Prove2me | Definitions.hex_7b.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_PerContAlt
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_PerContAlt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T02:10:09.432271+00:00
-- url     : https://prove2.me/theorems/7bc57e1e-206c-5ccc-be69-083b23ae59d3
-- title:
--   Per Cont Alt
-- statement:
--   Definitions and structural lemmas for Per Cont Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/OrbitMeasurability/PerContAlt.lean

import Definitions.hex_ec.hex_fe.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_PerCont
import Definitions.hex_fe.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_QuadraticFormRationalPoints
import Definitions.hex_5c.hex_24.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_BddE
import Definitions.hex_31.hex_3f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_ZDom
import Definitions.hex_ea.hex_9c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_SzLaws
import Definitions.hex_8f.hex_d8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_VolD
import Definitions.hex_4e.hex_d5.Def_GroundTheory_AutomorphicForms_CompactFormulaCountable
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
namespace UpperTheory.ConvolutionTheory.RankTwoDescent.Cp
variable {E : Type} [Field E] [NumberField E]
end UpperTheory.ConvolutionTheory.RankTwoDescent.Cp


