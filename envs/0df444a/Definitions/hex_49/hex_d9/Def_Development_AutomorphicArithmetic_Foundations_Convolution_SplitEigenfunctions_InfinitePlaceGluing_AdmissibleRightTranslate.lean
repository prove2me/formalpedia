-- Prove2me | Definitions.hex_49.hex_d9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_InfinitePlaceGluing_AdmissibleRightTranslate
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_InfinitePlaceGluing_AdmissibleRightTranslate
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T01:11:09.562278+00:00
-- url     : https://prove2.me/theorems/49d94400-6003-580c-bbf6-9e7bb099e34c
-- title:
--   Admissible Right Translate
-- statement:
--   Definitions and structural lemmas for Admissible Right Translate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/InfinitePlaceGluing/AdmissibleRightTranslate.lean

import Definitions.hex_d6.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_Entire
import Definitions.hex_7f.hex_ca.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_ThetaLiftEqAnisotropicPart
import Definitions.hex_fd.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_ThInf
import Definitions.hex_a5.hex_80.Def_Development_AutomorphicArithmetic_WhittakerHecke_WhittakerPeriodAddSmulAndNormLe
import Definitions.hex_72.hex_a4.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsBoundCuspFormOfUnitaryCentralCharacter
import Definitions.hex_bf.hex_3a.Def_Development_AutomorphicArithmetic_WhittakerHecke_IntegralUnipotentCoordinatesEqZeroOfCuspidal
import Definitions.hex_88.hex_34.Def_Development_AutomorphicArithmetic_WhittakerHecke_ArchimedeanConjugateCurveOneParameterSubgroup
import Definitions.hex_49.hex_23.Def_Development_AutomorphicArithmetic_WhittakerHecke_WhittakerCoeffLieDerivUnipotentEqMul
import Definitions.hex_94.hex_b8.Def_Development_AutomorphicArithmetic_WhittakerHecke_WhittakerCoeffNeZeroFiniteAdeleMemCompact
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
section SlopeTestRemainingChoices
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
end SlopeTestRemainingChoices
section Main
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
def Adm' (D : Dat ℚ E) (ω : HChar ℚ) (φ : GL (Fin 2) (A E) → ℂ) : Prop :=
  admitted D ω φ ∧ ∀ g, ∫ b in fundamentalSet E, φ (gl (nU b) * g) ∂(adeleMeasure E) = 0
end Main


