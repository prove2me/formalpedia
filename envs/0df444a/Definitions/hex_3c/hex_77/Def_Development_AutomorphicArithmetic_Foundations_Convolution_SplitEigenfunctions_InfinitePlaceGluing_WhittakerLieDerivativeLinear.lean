-- Prove2me | Definitions.hex_3c.hex_77.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_InfinitePlaceGluing_WhittakerLieDerivativeLinear
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_InfinitePlaceGluing_WhittakerLieDerivativeLinear
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T01:13:06.553087+00:00
-- url     : https://prove2.me/theorems/3c7717b3-9862-5f77-8e63-ad6dc74a506b
-- title:
--   Whittaker Lie Derivative Linear
-- statement:
--   Definitions and structural lemmas for Whittaker Lie Derivative Linear, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/InfinitePlaceGluing/WhittakerLieDerivativeLinear.lean

import Definitions.hex_d6.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_Entire
import Definitions.hex_a5.hex_80.Def_Development_AutomorphicArithmetic_WhittakerHecke_WhittakerPeriodAddSmulAndNormLe
import Definitions.hex_de.hex_00.Def_Development_AutomorphicArithmetic_WhittakerHecke_HasDerivAtWhittakerPeriodOneParameter
import Definitions.hex_88.hex_34.Def_Development_AutomorphicArithmetic_WhittakerHecke_ArchimedeanConjugateCurveOneParameterSubgroup
import Definitions.hex_49.hex_23.Def_Development_AutomorphicArithmetic_WhittakerHecke_WhittakerCoeffLieDerivUnipotentEqMul
import Definitions.hex_2c.hex_f8.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsSmoothLieActionMemCuspidalTranslates
import Definitions.hex_8f.hex_d0.Def_Development_AutomorphicArithmetic_WhittakerHecke_LieActionPreservesFixedAtPlace
import Definitions.hex_79.hex_02.Def_Development_AutomorphicArithmetic_WhittakerHecke_LieActionPreservesSatakeEigenAtPlace
import Definitions.hex_9d.hex_1e.Def_Development_AutomorphicArithmetic_WhittakerHecke_LieActionPreservesRightInvarianceFiniteAdelic
import Definitions.hex_19.hex_d1.Def_Development_AutomorphicArithmetic_WhittakerHecke_ConjLieElementEmbedRotationEqTrigMatrix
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.TA
open UpperTheory.ConvolutionTheory.R2.G (FS2 nE)
open scoped Classical
noncomputable section
namespace UpperTheory.ConvolutionTheory.RankTwoDescent.SH
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
def Q (D : Dat ℚ E) (L N : ℕ) (f : Sm E 2) (X : Lie E 2) : Prop :=
  (∀ (y : (A ℚ)ˣ) x, Wo D (lie E 2 X f).1 (em E (aE y) * infGL E 2 x) ≠ 0 → ∀ v, Bad N v → Dv L v ((y : A ℚ) - 1)) ∧
  ∀ t ∈ UU, (∀ v, Dv L v ((t : A ℚ) - 1)) → ∀ (y : (A ℚ)ˣ) x,
    Wo D (lie E 2 X f).1 (em E (aE (y * t)) * infGL E 2 x) = Wo D (lie E 2 X f).1 (em E (aE y) * infGL E 2 x)
end UpperTheory.ConvolutionTheory.RankTwoDescent.SH
end


