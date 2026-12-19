-- Prove2me | Definitions.hex_59.hex_b7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_InfinitePlaceGluing_ContInfGL2
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_InfinitePlaceGluing_ContInfGL2
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T00:53:29.112787+00:00
-- url     : https://prove2.me/theorems/59b7ed8e-cd7b-50db-a56b-6a25c8d95dfb
-- title:
--   Cont Inf GL2
-- statement:
--   Definitions and structural lemmas for Cont Inf GL2, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/InfinitePlaceGluing/ContInfGL2.lean

import Definitions.hex_d6.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_Entire
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)
open scoped ComplexOrder
namespace UpperTheory.ConvolutionTheory.RankTwoDescent
def wr (k r : ℕ) (y : ℝ) : ℝ := y ^ k * ((1 + y) ^ r)⁻¹
variable {E : Type} [Field E] [NumberField E]
end UpperTheory.ConvolutionTheory.RankTwoDescent
open UpperTheory.ConvolutionTheory.RankTwoDescent
end


