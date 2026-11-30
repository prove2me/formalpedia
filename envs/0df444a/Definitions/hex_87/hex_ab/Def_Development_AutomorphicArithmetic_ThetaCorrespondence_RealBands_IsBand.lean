-- Prove2me | Definitions.hex_87.hex_ab.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_IsBand
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_IsBand
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T07:52:41.111344+00:00
-- url     : https://prove2.me/theorems/87ab7181-8b2c-57f1-9628-f494e9037fb6
-- title:
--   Is Band
-- statement:
--   Definitions and structural lemmas for Is Band, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/IsBand.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace UpperTheory.Lit.Cusp
variable {G : Type} [Group G] [TopologicalSpace G]
def conv [MeasurableSpace G] (μ : Measure G) (f h : G → ℂ) (x : G) : ℂ := ∫ g, f g * h (g⁻¹ * x) ∂μ
structure IsRay (N : Set G) (a : ℝ → G) (H : G → ℝ) : Prop where

  cont : Continuous a

  add : ∀ s t, a (s + t) = a s * a t

  norm : ∀ t, ∀ m ∈ N, (a t)⁻¹ * m * a t ∈ N

  contH : Continuous H

  inv : ∀ g, ∀ m ∈ N, H (g * m) = H g

  move : ∀ g t, H (g * a t) = H g + t

  bdd : ∀ D : Set G, IsCompact D → ∃ c : ℝ, ∀ g ∈ D, ∀ x, |H (g⁻¹ * x) - H x| ≤ c

  cpt : ∃ C : Set G, IsCompact C ∧ ∀ x, ∃ k ∈ C, ∀ t, ∃ m ∈ N, k * a t * k⁻¹ * x = x * a t * m
def IsEig (N : Set G) (a : ℝ → G) (s C : ℝ) (h : G → ℂ) : Prop :=
  Continuous h ∧ (∀ g, ‖h g‖ ≤ C) ∧ (∀ g, ∀ m ∈ N, h (g * m) = h g) ∧
    ∀ g t, h (g * a t) = Complex.exp ((s * t : ℝ) * Complex.I) * h g
def OpLe [MeasurableSpace G] (μ : Measure G) (N : Set G) (a : ℝ → G) (f : G → ℂ) (s r : ℝ) : Prop :=
  ∀ C h, IsEig N a s C h → ∀ x, ‖conv μ f h x‖ ≤ r * C
def Kills [MeasurableSpace G] (μ : Measure G) (N : Set G) (a : ℝ → G) (f : G → ℂ) : Prop :=
  ∀ s C h, IsEig N a s C h → ∀ x, conv μ f h x = 0
def IsBand (N : Set G) (H : G → ℝ) (h : G → ℂ) : Prop :=
  Continuous h ∧ (∃ C, ∀ g, ‖h g‖ ≤ C) ∧ (∀ g, ∀ m ∈ N, h (g * m) = h g) ∧ ∃ R : ℝ, ∀ g, h g ≠ 0 → |H g| ≤ R
example : IsRay ({1} : Set (Multiplicative ℝ)) Multiplicative.ofAdd Multiplicative.toAdd where
  cont := continuous_ofAdd
  add := fun _ _ => rfl
  norm := fun t m hm => by simp_all
  contH := continuous_toAdd
  inv := fun g m hm => by simp_all
  move := fun _ _ => rfl
  bdd := fun D hD => by
    obtain ⟨c, hc⟩ := (hD.image (continuous_toAdd.abs)).bddAbove
    exact ⟨c, fun g hg x => by simpa using hc ⟨g, hg, rfl⟩⟩
  cpt := ⟨{1}, isCompact_singleton, fun x => ⟨1, rfl, fun t => ⟨1, rfl, by simp [mul_comm]⟩⟩⟩
end UpperTheory.Lit.Cusp
end


