-- Prove2me | Definitions.hex_e0.hex_6d.Def_Def_SymQStabHull
-- name    : Def_SymQStabHull
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-10T07:50:08.317473+00:00
-- url     : https://prove2.me/theorems/e06d174a-3c40-5b24-b3e0-263e051d3cf8
-- title:
--   The convex-hull engine for the symmetric q-stability lift (fractional points and the splitting perturbation)
-- statement:
--   Shared definitions for the convex-hull lifting step of Section 4.1: the fractional points of a bounded function and the splitting perturbation. Transcribed from the upstream donors QStab/Stage1/Hull.lean (Hull.fracPts, Hull.pert).
-- source:
--   https://arxiv.org/abs/2612.11578

import Mathlib
import Definitions.hex_c7.hex_6a.Def_SymQStabSpec

/-!
# SymQStab: the convex-hull engine (Section 4.1, Lemma 4.3)

This module carries the **shared interfaces** of the convex-hull lifting step: the *fractional points*
of a bounded function and the *perturbation* used to split a non-Boolean bounded function into a convex
combination of two functions with fewer fractional points.

Only definitions live here; the proofs are platform theorem cards:

* `SymQStab.Hull.split` - the splitting lemma (a balanced bounded function with at least two fractional
  points is a proper convex combination of two balanced bounded functions with strictly fewer fractional
  points);
* `SymQStab.Hull.concaveLift` - the induction on the number of fractional points that lifts an inequality
  from balanced Boolean inputs to balanced bounded inputs.

The upstream donors are `QStab/Stage1/Hull.lean` (upstream `Hull.fracPts` at line 44 and
`Hull.pert` at line 109) and `YuQ9/Reduction/SortHull.lean` (upstream `QStab.Hull.exists_split`
and the convex-hull combinators `hull_concave_ineq` / `hull_convex_ineq`).
-/

namespace SymQStab.Hull

/-- The **fractional points** of a bounded function `f`: those `x` with `|f x| < 1`.
A bounded function with no fractional point is Boolean. -/
noncomputable def fracPts {N : ℕ} (f : (Fin N → Bool) → ℝ) : Finset (Fin N → Bool) :=
  Finset.univ.filter (fun x => |f x| < 1)

/-- The **perturbation** `f + t (1_x - 1_y)`: it moves the value at `x` up by `t` and the value at `y`
down by `t`, leaving every other value alone, so it preserves the balance of `f`. -/
noncomputable def pert {N : ℕ} (f : (Fin N → Bool) → ℝ) (x y : Fin N → Bool) (t : ℝ)
    (z : Fin N → Bool) : ℝ :=
  f z + t * ((if z = x then 1 else 0) - (if z = y then 1 else 0))

end SymQStab.Hull


