-- Prove2me | Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
-- name    : Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T15:42:41.609478+00:00
-- url     : https://prove2.me/theorems/a6847d31-4590-55d9-bac2-bbb66f4aa9df
-- title:
--   Hecke Eta
-- statement:
--   Definitions and structural lemmas for Hecke Eta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/ThetaIdempotents/HeckeEta.lean

import Definitions.hex_be.hex_c6.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_MapsExist
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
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
open scoped Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
namespace PositivityTheory.Rg.Rsw
def HeckeEta : Prop := ∀ (D : D7) (k : ℕ), ∃ χ : (AE D)ˣ →* Circle, IsHeckeChar D χ ∧ ResEta D χ k
def RightId : Prop :=
  ∀ (U : Set ℂ) (h g : ℂ → ℂ) (c σ : ℝ), IsOpen U → IsRightDomain U → DifferentiableOn ℂ h U →
    DifferentiableOn ℂ g {z : ℂ | c < z.re} → (∀ z : ℂ, σ < z.re → h z = g z) → ∀ z ∈ U, c < z.re → h z = g z
def PoleReal : Prop :=
  ∀ (h : ℂ → ℂ) (d : Polynomial ℂ) (s₀ ε : ℝ), 0 < ε → d ≠ 0 → DifferentiableOn ℂ h (Metric.closedBall (s₀ : ℂ) ε) →
    (∀ z ∈ Metric.sphere (s₀ : ℂ) ε, DifferentiableAt ℂ h z) →
    (∀ z ∈ Metric.closedBall (s₀ : ℂ) ε, z ≠ s₀ → d.eval z ≠ 0) →
    ((∃ B : ℝ, ∀ᶠ σ : ℝ in 𝓝[>] s₀, ‖((σ - s₀ : ℝ) : ℂ) * (h σ / d.eval (σ : ℂ))‖ ≤ B) →
      (∀ k : ℕ, 2 ≤ k → ∮ z in C((s₀ : ℂ), ε), (z - s₀) ^ (k - 1) * (h z / d.eval z) = 0) ∧
      Tendsto (fun σ : ℝ => ((σ - s₀ : ℝ) : ℂ) * (h σ / d.eval (σ : ℂ))) (𝓝[>] s₀)
        (𝓝 ((2 * Real.pi * Complex.I)⁻¹ * ∮ z in C((s₀ : ℂ), ε), (z - s₀) ^ (1 - 1) * (h z / d.eval z)))) ∧
    ((∃ B : ℝ, ∀ᶠ σ : ℝ in 𝓝[>] s₀, ‖h σ / d.eval (σ : ℂ)‖ ≤ B) →
      ∀ k : ℕ, 1 ≤ k → ∮ z in C((s₀ : ℂ), ε), (z - s₀) ^ (k - 1) * (h z / d.eval z) = 0)
end PositivityTheory.Rg.Rsw
end


