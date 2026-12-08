-- Prove2me | Definitions.hex_08.hex_dd.Def_ZilberPinkHeights_MixedShimuraBounds_Models_Heights
-- name    : ZilberPinkHeights_MixedShimuraBounds_Models_Heights
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:10:44.215199+00:00
-- url     : https://prove2.me/theorems/08dd448a-60be-531c-9748-88456379c8d1
-- title:
--   Heights statement for mixed models
-- statement:
--   A statement that for small mixed data, a subgroup, coordinate map and model exist with explicit Ackermann bounds on model size, equations and optimal-subvariety heights.
-- source:
--   alpo.ge/statements_only, ZilberPinkHeights.lean:385

import Mathlib
import Definitions.hex_5b.hex_f8.Def_Common_MixedShimuraBounds_Index
import Definitions.hex_49.hex_09.Def_Common_MixedShimuraBounds_Small
import Definitions.hex_26.hex_b1.Def_ZilberPinkHeights_MixedShimuraBounds_Models_Eqns
import Definitions.hex_a8.hex_4f.Def_ZilberPinkHeights_MixedShimuraBounds_Models_HeightsAtMost
import Definitions.hex_f4.hex_5d.Def_ZilberPinkHeights_MixedShimuraBounds_Models_Model
import Definitions.hex_8e.hex_7d.Def_ZilberPinkHeights_MixedShimuraBounds_Models_ackermannBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ZilberPinkHeights
namespace MixedShimuraBounds.Models
open Matrix MvPolynomial
variable {n : ℕ} (D : Common.MixedShimura.Datum n) (μ₀ : Fin n → ℂ) (Λ : Subgroup (GL (Fin n) ℤ)) {κ : Type} [Fintype κ] (θ : (Fin n → ℂ) → κ → ℂ)

def Heights : Prop := ∀ (n : ℕ) (D : Common.MixedShimura.Datum n) (μ₀ : Fin n → ℂ) (N s : ℕ), μ₀ ∈ Common.MixedShimura.periodPoints D → Common.MixedShimuraBounds.Small D s → 0 < N → N ≤ s →
  ∃ (Λ : Subgroup (GL (Fin n) ℤ)) (κ : Type) (_ : Fintype κ) (θ : (Fin n → ℂ) → κ → ℂ), Common.MixedShimuraBounds.Index D μ₀ Λ (ackermannBound s) ∧
    (∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) ∧ Model D μ₀ Λ θ (ackermannBound s) ∧
      Eqns D μ₀ Λ θ (fun ω => ackermannBound (ω + s)) ∧ HeightsAtMost D μ₀ Λ θ fun b => ackermannBound (b + s)


