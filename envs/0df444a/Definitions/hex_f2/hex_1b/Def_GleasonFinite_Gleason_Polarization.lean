-- Prove2me | Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
-- name    : GleasonFinite_Gleason_Polarization
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T08:16:23.731226+00:00
-- url     : https://prove2.me/theorems/f21bc7b4-026c-5a5a-b825-93407138db35
-- title:
--   Polarization
-- statement:
--   Definitions and structural lemmas for Polarization, from Zayn Blore (zblore/gleason-finite-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Gleason's theorem in finite-dimensional complex Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean

module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Complex.Basic
set_option autoImplicit false
@[expose] public section
@[expose] public section
open Matrix
open scoped ComplexConjugate
namespace Gleason
variable {N : ℕ}
structure IsQuadraticLike (q : EuclideanSpace ℂ (Fin N) → ℝ) : Prop where
  /-- `q (c • v) = ‖c‖² q v`. -/
  smul : ∀ (c : ℂ) (v : EuclideanSpace ℂ (Fin N)), q (c • v) = ‖c‖ ^ 2 * q v
  /-- The parallelogram law. -/
  parallelogram : ∀ u v : EuclideanSpace ℂ (Fin N), q (u + v) + q (u - v) = 2 * q u + 2 * q v
  /-- `0 ≤ q`. -/
  nonneg : ∀ v : EuclideanSpace ℂ (Fin N), 0 ≤ q v
  /-- `q v ≤ ‖v‖²`. -/
  le_normSq : ∀ v : EuclideanSpace ℂ (Fin N), q v ≤ ‖v‖ ^ 2
def polar (q : EuclideanSpace ℂ (Fin N) → ℝ) (u v : EuclideanSpace ℂ (Fin N)) : ℝ :=
  q (u + v) - q (u - v)
noncomputable def sesq (q : EuclideanSpace ℂ (Fin N) → ℝ) (u v : EuclideanSpace ℂ (Fin N)) : ℂ :=
  ((polar q u v : ℝ) : ℂ) / 4 - Complex.I * ((polar q u (Complex.I • v) : ℝ) : ℂ) / 4
noncomputable def polarMatrix (q : EuclideanSpace ℂ (Fin N) → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k => sesq q (EuclideanSpace.single j (1:ℂ)) (EuclideanSpace.single k (1:ℂ))
namespace IsQuadraticLike
variable {q : EuclideanSpace ℂ (Fin N) → ℝ} (hq : IsQuadraticLike q)
include hq
end IsQuadraticLike
end Gleason
end


