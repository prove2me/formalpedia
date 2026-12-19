-- Prove2me | Definitions.hex_f4.hex_fe.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_DefsTw
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_DefsTw
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T01:52:28.999727+00:00
-- url     : https://prove2.me/theorems/f4fe1d5d-ad66-5510-b58d-a7a41f4b8609
-- title:
--   Defs Tw
-- statement:
--   Definitions and structural lemmas for Defs Tw, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/DefsTw.lean

import Definitions.hex_ad.hex_9f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_LocalRepresentationL2
import Definitions.hex_9c.hex_4e.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_CuspDecayHeights_HeightLe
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
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open GlobalTheory.CuspRep (CuspSub GA Af Ad finGL locGL)
open UpperTheory.ConvolutionTheory.C UpperTheory.V
namespace UpperTheory.ConvolutionTheory.Dp
def TwUnitary : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
    (θ : PositivityTheory.Rg.Tf.Core.Twist μ), (∀ v, ‖θ.U v‖ = ‖v‖) ∧ Function.Surjective θ.U ∧
      ∀ g v, θ.U (rightRegularRep (rationalGLOne K n) μ g v) = rightRegularRep (rationalGLOne K n) μ (θ.e g) (θ.U v)
def TwCls : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
    (θ : PositivityTheory.Rg.Tf.Core.Twist μ), ∀ φ ∈ centralCuspForms K n, ∀ ψ ∈ centralCuspForms K n,
      (θ.U (clsL μ ψ) = clsL μ φ ↔ ∀ x : normOneGL K n, ψ.1 x = φ.1 (θ.e x : normOneGL K n))
def TwSummand : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
    (θ : PositivityTheory.Rg.Tf.Core.Twist μ) (V : Submodule ℂ (LL μ)), IsSummand μ V ↔ IsSummand μ (V.map θ.U.toLinearMap)
def GalCentral : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (n : ℕ) (σ : E ≃+* E) (s : Ad E ≃+* Ad E),
    UpperTheory.CBC.IsGalAd σ s → (∀ s', UpperTheory.CBC.IsGalAd σ s' → s' = s) ∧
      ∀ t, Matrix.GeneralLinearGroup.map s.toRingHom (centralSection E n t) = centralSection E n t
def ConjCarries : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (n : ℕ) (μ : Measure (normOneGL E n)) [μ.IsHaarMeasure]
    (θ : PositivityTheory.Rg.Tf.Core.Twist μ) (σ : E ≃+* E) (s : Ad E ≃+* Ad E), UpperTheory.CBC.IsGalAd σ s →
    (∀ g : normOneGL E n, ((θ.e g : normOneGL E n) : GA E n) = Matrix.GeneralLinearGroup.map s.toRingHom (g : GA E n)) →
    ∀ (π π' : CuspSub E n) (V' : Submodule ℂ (LL μ)),
      (UpperTheory.CBC.Cusp.cx π').space =
        (fun f : GA E n → ℂ => fun g => f (Matrix.GeneralLinearGroup.map s.toRingHom g)) '' (UpperTheory.CBC.Cusp.cx π).space →
      (Carries μ π' V' ↔ Carries μ π (V'.map θ.U.toLinearMap))
def ConjIff : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (n : ℕ) (μ : Measure (normOneGL E n)) [μ.IsHaarMeasure]
    (θ : PositivityTheory.Rg.Tf.Core.Twist μ) (σ : E ≃+* E) (s : Ad E ≃+* Ad E), UpperTheory.CBC.IsGalAd σ s →
    (∀ g : normOneGL E n, ((θ.e g : normOneGL E n) : GA E n) = Matrix.GeneralLinearGroup.map s.toRingHom (g : GA E n)) →
    ∀ (π : CuspSub E n) (V : Submodule ℂ (LL μ)), Carries μ π V →
      ((UpperTheory.CBC.Cusp.cx π).ConjIso σ ↔ V.map θ.U.toLinearMap = V)
end UpperTheory.ConvolutionTheory.Dp


