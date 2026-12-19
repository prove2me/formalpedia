-- Prove2me | Definitions.hex_f0.hex_2a.Def_Development_AutomorphicArithmetic_WhittakerHecke_LintegralIdeleRatPolyDecayMulNormRpowLtTop
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_LintegralIdeleRatPolyDecayMulNormRpowLtTop
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T01:01:21.507686+00:00
-- url     : https://prove2.me/theorems/f02ad03b-bdbd-5f11-8428-a849b065e49f
-- title:
--   Lintegral Idele Rat Poly Decay Mul Norm Rpow Lt Top
-- statement:
--   Definitions and structural lemmas for Lintegral Idele Rat Poly Decay Mul Norm Rpow Lt Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/LintegralIdeleRatPolyDecayMulNormRpowLtTop.lean

import Definitions.hex_55.hex_69.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_Aa
import Definitions.hex_f7.hex_af.Def_GroundTheory_GlobalFields_TateThesis_GlobalZeta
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical ENNReal NNReal
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)
noncomputable def hInf (x : ℝ) (r : ℕ) (a : (InfiniteAdeleRing ℚ)ˣ) : ℝ :=
  ∏ w : InfinitePlace ℚ, ‖(a : InfiniteAdeleRing ℚ) w‖ ^ x / (1 + ‖(a : InfiniteAdeleRing ℚ) w‖) ^ r


