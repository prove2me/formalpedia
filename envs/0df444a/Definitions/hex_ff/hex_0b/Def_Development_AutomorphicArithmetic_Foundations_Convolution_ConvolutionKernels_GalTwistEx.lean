-- Prove2me | Definitions.hex_ff.hex_0b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_GalTwistEx
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_GalTwistEx
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T23:15:27.233028+00:00
-- url     : https://prove2.me/theorems/ff0bba86-38a0-5b07-8aa0-13e46e8975fe
-- title:
--   Gal Twist Ex
-- statement:
--   Definitions and structural lemmas for Gal Twist Ex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/GalTwistEx.lean

import Definitions.hex_ca.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_CuspDecayHeights_CuspDecay
import Definitions.hex_a1.hex_88.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTransport
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.CuspidalProjection PositivityTheory.Rg.Tf.Core
open scoped InnerProductSpace
namespace UpperTheory.ConvolutionTheory.K
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def kv (μ : Measure (G1 K n)) [μ.IsHaarMeasure] (a : CC K n) (x : G1 K n) : L2 μ :=
  (InnerProductSpace.toDual ℂ (L2 μ)).symm (rconvCLM (Gam K n) μ a x)
def Kern2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G1 K n)) [μ.IsHaarMeasure] (θ : Twist μ)
    (a g : CC K n), PolyBd μ a → CuspDecay μ a → PolyBd μ (ccStar g) → CuspDecay μ (ccStar g) →
    ∃ N : ℕ, ∀ N' : ℕ, ∃ C : ℝ, ∀ (f : CC K n) (M : L2 μ →L[ℂ] L2 μ) (Z : ℝ), 1 ≤ Z →
      M ∘L Pc μ = Pc μ ∘L M → Rop μ f = Rop μ a ∘L M ∘L Rop μ g →
      (∀ x : G1 K n, Z < qht x → twK θ f x = 0) →
      ‖twInt θ f - cuspTr μ θ f‖ ≤
        C * Z ^ N * ‖M ∘L (ContinuousLinearMap.id ℂ (L2 μ) - Pc μ)‖ + C * (Z ^ N')⁻¹ * ‖M‖
def IsGal {μ : Measure (G1 K n)} [μ.IsHaarMeasure] (σ : K ≃+* K) (θ : Twist μ) : Prop :=
  ∀ g : G1 K n, ((θ.e g : G1 K n) : AdelicGLn.AdelicGL K n) =
    Matrix.GeneralLinearGroup.map (Formalism.L2.Host.CT.adMap σ) (g : AdelicGLn.AdelicGL K n)
def GalTwistEx : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G1 K n)) [μ.IsHaarMeasure] (σ : K ≃+* K),
    ∃ θ : Twist μ, IsGal σ θ
end UpperTheory.ConvolutionTheory.K


