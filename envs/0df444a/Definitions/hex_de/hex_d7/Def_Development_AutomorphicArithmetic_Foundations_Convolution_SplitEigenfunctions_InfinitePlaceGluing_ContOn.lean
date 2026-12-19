-- Prove2me | Definitions.hex_de.hex_d7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_InfinitePlaceGluing_ContOn
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_InfinitePlaceGluing_ContOn
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T01:04:44.378272+00:00
-- url     : https://prove2.me/theorems/ded7e987-35b6-5e9f-acc6-a75316f3c045
-- title:
--   Cont On
-- statement:
--   Definitions and structural lemmas for Cont On, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/InfinitePlaceGluing/ContOn.lean

import Definitions.hex_c2.hex_b8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_NzCont
import Definitions.hex_f6.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_TrTranslate
import Definitions.hex_62.hex_97.Def_Development_AutomorphicArithmetic_WhittakerHecke_EqZeroOfOrthogonalEvenHomogeneousTrig
import Definitions.hex_83.hex_12.Def_Development_AutomorphicArithmetic_WhittakerHecke_EqZeroAtOneOfFourierIntegralEqZero
import Definitions.hex_3b.hex_19.Def_Development_AutomorphicArithmetic_WhittakerHecke_IntegrableAndContinuousMellinIntegralOfRapidDeca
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
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)
open UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.Nz
section
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
noncomputable def GG (D : Dat ℚ E) (χ : HChar ℚ) (k : ℕ) (s : ℂ) (φ : GL (Fin 2) (A E) → ℂ) (y : ℝ) : ℂ :=
  Wo D φ (em E (aE (iy y))) * ((χ.1 (iy y) : ℂˣ) : ℂ) * (y : ℂ) ^ k * ((|y| : ℝ) : ℂ) ^ (s - 2)
end


