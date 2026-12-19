-- Prove2me | Definitions.hex_2b.hex_73.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_SpecialLinearCosets_EqOfBelowSelf
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_SpecialLinearCosets_EqOfBelowSelf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T00:44:09.797059+00:00
-- url     : https://prove2.me/theorems/2b734945-4892-52b5-bd9d-ef31e7e44b02
-- title:
--   Eq Of Below Self
-- statement:
--   Definitions and structural lemmas for Eq Of Below Self, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/SpecialLinearCosets/EqOfBelowSelf.lean

import Definitions.hex_e7.hex_dd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_SpecialLinearCosets_GoodU
import Definitions.hex_e8.hex_de.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_SpecialLinearCosets_TendstoPowZeroOfValuation
import Definitions.hex_85.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_SgLaws
import Definitions.hex_eb.hex_85.Def_GroundTheory_GlobalFields_SemilocalAlgebras_LocalDegree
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.H UpperTheory.ConvolutionTheory.R2.I
open scoped Classical
namespace UpperTheory.ConvolutionTheory.R2.I.PlaceCoordinates
open GroundTheory.Global.SemiLocal GroundTheory.Global.AdeleBaseChange
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end UpperTheory.ConvolutionTheory.R2.I.PlaceCoordinates


