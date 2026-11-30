-- Prove2me | Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
-- name    : GleasonFinite_Gleason_Piron
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T08:58:54.306995+00:00
-- url     : https://prove2.me/theorems/79dfc028-203e-4184-b665-cacbf50faef6
-- title:
--   Piron
-- statement:
--   Definitions and structural lemmas for Piron, from Zayn Blore (zblore/gleason-finite-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Gleason's theorem in finite-dimensional complex Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean

module
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Ring.Pow
set_option autoImplicit false
@[expose] public section
@[expose] public section
open Matrix Real
open scoped Matrix InnerProductSpace ComplexConjugate
namespace Gleason
noncomputable def latitude (p s : EuclideanSpace ℝ (Fin 3)) : ℝ := ⟪p, s⟫_ℝ ^ 2
def northern (p : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {s | ‖s‖ = 1 ∧ 0 ≤ ⟪p, s⟫_ℝ}
def equator (p : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {s | ‖s‖ = 1 ∧ ⟪p, s⟫_ℝ = 0}
noncomputable def coldest (p s : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (‖p - ⟪p, s⟫_ℝ • s‖⁻¹ : ℝ) • (p - ⟪p, s⟫_ℝ • s)
def descent (p s : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {t | t ∈ northern p ∧ ⟪t, coldest p s⟫_ℝ = 0}
noncomputable def lift (p v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (‖p + v‖⁻¹ : ℝ) • (p + v)
section Lift
variable {p v w : EuclideanSpace ℝ (Fin 3)}
end Lift
noncomputable def tangent (e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (z : ℂ) :
    EuclideanSpace ℝ (Fin 3) :=
  z.re • e₁ + z.im • e₂
section Tangent
variable {p e₁ e₂ : EuclideanSpace ℝ (Fin 3)} (he : Orthonormal ℝ ![p, e₁, e₂])
include he
end Tangent
noncomputable def spiral (z₀ : ℂ) (θ : ℝ) (k : ℕ) : ℂ :=
  z₀ * (((Real.cos θ)⁻¹ : ℝ) : ℂ) ^ k * Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I)
structure IsDescentChain (p s t : EuclideanSpace ℝ (Fin 3)) (n : ℕ)
    (c : ℕ → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The chain starts at `s`. -/
  head : c 0 = s
  /-- The chain ends at `t`. -/
  last : c n = t
  /-- Every point is in the northern hemisphere and is not the pole. -/
  mem : ∀ i, i ≤ n → c i ∈ northern p ∧ c i ≠ p
  /-- Each point lies on the descent through the previous one. -/
  step : ∀ i, i < n → c (i + 1) ∈ descent p (c i)
section Spiral
variable {p e₁ e₂ : EuclideanSpace ℝ (Fin 3)} (he : Orthonormal ℝ ![p, e₁, e₂])
include he
end Spiral
end Gleason
end


