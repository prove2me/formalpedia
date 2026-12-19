-- Prove2me | Definitions.hex_db.hex_fb.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_InfinitePlaceGluing_OneAddXNe
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_InfinitePlaceGluing_OneAddXNe
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T00:58:23.468703+00:00
-- url     : https://prove2.me/theorems/dbfbdbfd-2a20-5d7c-8e29-7ae94e44b40b
-- title:
--   One Add XNe
-- statement:
--   Definitions and structural lemmas for One Add XNe, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/InfinitePlaceGluing/OneAddXNe.lean

import Definitions.hex_d6.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_Entire
import Definitions.hex_69.hex_6e.Def_Development_AutomorphicArithmetic_WhittakerHecke_SatakeParamMulEqCentralCharPowInertiaDeg
import Definitions.hex_f9.hex_56.Def_Development_AutomorphicArithmetic_WhittakerHecke_GoodPrimeSplitOrInertOfQuadratic
import Definitions.hex_c4.hex_10.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsRatHeightOneSpectrumNormVEqPrimeBadIffDvd
import Definitions.hex_33.hex_ec.Def_Development_AutomorphicArithmetic_WhittakerHecke_FalseOfLandauNonnegEulerFactorsEntire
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
open scoped Classical ComplexOrder
namespace UpperTheory.ConvolutionTheory.RankTwoDescent.A.LanSer
open PowerSeries
noncomputable def hh (τ : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => τ
  | n + 2 => τ * hh τ (n + 1) - hh τ n
noncomputable def gg (τ : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => τ ^ 2
  | n + 2 => gg τ n + hh τ (n + 2) ^ 2
noncomputable def Gs (τ : ℝ) : PowerSeries ℂ := mk fun k => (gg τ k : ℂ)
noncomputable def Qs (τ : ℝ) : PowerSeries ℂ := mk fun k => ((hh τ k ^ 2 : ℝ) : ℂ)
noncomputable def Dp (τ : ℝ) : PowerSeries ℂ := (1 - X) ^ 2 * (1 - C ((τ : ℂ) ^ 2 - 2) * X + X ^ 2)
end UpperTheory.ConvolutionTheory.RankTwoDescent.A.LanSer


