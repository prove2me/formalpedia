-- Prove2me | Definitions.hex_a0.hex_01.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_SiegelWeil__SiegelEisensteinDoublingOfContinuation_c99562c91e881998
-- name    : P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_SiegelWeil__SiegelEisensteinDoublingOfContinuation_c99562c91e881998
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T11:40:20.182575+00:00
-- url     : https://prove2.me/theorems/a00115a2-3690-5a76-97a3-43b8e12d888f
-- title:
--   Siegel Eisenstein Doubling Of Continuation
-- statement:
--   Definitions and structural lemmas for Siegel Eisenstein Doubling Of Continuation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/PublishedTheorems/SiegelWeil₂/SiegelEisensteinDoublingOfContinuation.lean

import Mathlib
import Definitions.hex_18.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinSimplePoleOfDoublingMethod_eea702fa33a2d0b6
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompanionTheory.Hypotheses₂
open GlobalTheory.Eis
def EisConvFar {D : D7} (V : HSp D) (Φ : ℂ → GA D (dblSp V) → ℂ) : Prop :=
  ∃ t : ℝ, ∀ s : ℂ, t < s.re → LeftInv (siegelQ V) (Φ s) ∧ ∀ g, EisConv V (Φ s) g
def SiegelEisensteinDoublingContinuation : Prop :=
  ∀ (D : D7) (V : HSp D), 0 < V.rank → ∀ a : GL (Fin V.rank) (AE D), IsMaj V a →
    HasIwasawa D.sp.cm.sig (dblSp V).gram (Khat V a) →
    ∀ (μ : (AE D)ˣ →* Circle) (b : ℕ), IsHeckeChar D μ → ResEta D μ b →
    ∀ (s₁ : ℂ) (φ : GA D (dblSp V) → ℂ), φ ∈ degPS V a μ s₁ →
      (EisConvFar V (flat V a φ s₁) ∧ ∀ g, Continues (eisSer V (flat V a φ s₁) g)) ∧
        ∀ s₀, ∃ k, EisRegularAt V (flat V a φ s₁) s₀ k
def SiegelEisensteinDoublingPole : Prop :=
  ∀ (D : D7) (V : HSp D), 0 < V.rank → ∀ a : GL (Fin V.rank) (AE D), IsMaj V a →
    HasIwasawa D.sp.cm.sig (dblSp V).gram (Khat V a) →
    ∀ (μ : (AE D)ˣ →* Circle) (b : ℕ), IsHeckeChar D μ → ResEta D μ b →
    ∀ (s₁ : ℂ) (φ : GA D (dblSp V) → ℂ), φ ∈ degPS V a μ s₁ → V.rank < b →
      EisConvFar V (flat V a φ s₁) ∧ ∀ g, PoleLE (eisSer V (flat V a φ s₁) g) (((b : ℂ) - V.rank) / 2) 1
def SiegelEisDoubling : Prop := SiegelEisensteinDoublingContinuation ∧ SiegelEisensteinDoublingPole
end GlobalTheory.CompanionTheory.Hypotheses₂
end


