-- Prove2me | Definitions.hex_bf.hex_ec.Def_wcc_smooth_development
-- name    : wcc_smooth_development
-- status  : Definition
-- author  : @BishopWolf
-- created : 2026-12-05T17:54:06.783065+00:00
-- url     : https://prove2.me/theorems/bfec3bc2-7831-5c7d-8671-4551df97de37
-- title:
--   Developments with a smooth unit normal
-- statement:
--   A vacuum development of initial data $(h,k)$ in which the Cauchy surface carries a smooth unit normal field: a chart region $U$ with a smooth Lorentzian metric satisfying the vacuum Einstein equations, a smooth embedded Cauchy hypersurface, and a smooth future-directed unit normal $n$ orthogonal to the slice, with $h$ the induced metric and $k$ the second fundamental form of $n$.

/-
Copyright (c) 2026 Alex Vergara Gil.
Released under Apache 2.0 license as described in the file LICENSE.

# Developments with a smooth unit normal

The target `WeakCosmicCensorship.gauss_codazzi_constraints` states that the data
induced on a Cauchy surface of a vacuum development satisfy the Hamiltonian and
momentum constraints.  Its `Development` structure supplies the unit normal of
the slice only through an existential field with pointwise conditions (unit norm
and orthogonality to the Jacobian columns), so the second fundamental form it
determines is fixed only up to multiplication by a pointwise sign function.
The second fundamental form is linear in the normal, and the momentum constraint
is first order in that form, so the data of the target do not determine the
quantity whose vanishing it asserts.

This module supplies the interface the statement needs: a development that
carries the unit normal as a smooth field, together with its unit norm and its
orthogonality to the slice, and the induced metric and second fundamental form
read off from that field.  A smooth normal exists for a chart-level slice -- the
cofactor of the three Jacobian columns is orthogonal to the slice and smooth, and
normalising it preserves smoothness -- so the structure is not vacuous.
-/

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open scoped Matrix
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship

/-- A vacuum development of the initial data `(h, k)` whose slice carries a **smooth**
unit normal field.

It differs from `Development` in exactly one respect: the normal is data of the structure,
constrained to be smooth, rather than the witness of a pointwise existential.  Everything else
-- the spacetime, the vacuum equation, the embedding and the Cauchy condition -- is as before. -/
structure SmoothDevelopment (h k : Field3) where
  /-- The chart region of the spacetime. -/
  U : Set Coords
  /-- The metric, in coordinates. -/
  g : MetricField
  /-- A future-directed timelike vector field, orienting the spacetime. -/
  T : Coords → Coords
  /-- The embedding of the slice. -/
  ι : Coords3 → Coords
  /-- The unit normal of the slice, carried as a smooth field. -/
  n : Coords3 → Coords
  /-- The chart is a smooth Lorentzian spacetime on `U`. -/
  spacetime : IsSpacetime U g
  /-- The vacuum Einstein equations hold on `U`. -/
  vacuum : IsVacuum U g
  /-- The spacetime is time oriented by `T`. -/
  timeOrient : ContinuousOn T U ∧ ∀ x ∈ U, IsTimelikeVec g x (T x)
  /-- The embedding is smooth. -/
  ι_smooth : ContDiff ℝ (⊤ : ℕ∞) ι
  /-- The embedding is injective. -/
  ι_inj : Function.Injective ι
  /-- The embedding is an immersion. -/
  ι_immersion : ∀ x : Coords3, ∀ v : Coords3, v ≠ 0 → (jac34 ι x).mulVec v ≠ 0
  /-- The slice lies in the chart region. -/
  ι_maps : ∀ x, ι x ∈ U
  /-- The slice is a Cauchy hypersurface. -/
  cauchy : IsCauchyHypersurface U g (ι '' univ)
  /-- The normal field is smooth. -/
  n_smooth : ContDiff ℝ (⊤ : ℕ∞) n
  /-- The normal field is unit and timelike. -/
  n_unit : ∀ x, gip g (ι x) (n x) (n x) = -1
  /-- The normal field is orthogonal to every Jacobian column. -/
  n_orth : ∀ x b, ∑ A : Fin 4, ∑ B : Fin 4,
    g (ι x) A B * n x A * jac34 ι x B b = 0
  /-- The first datum is the induced metric. -/
  induced : ∀ x a b, h x a b = inducedMetric g ι x a b
  /-- The second datum is the second fundamental form of the normal field. -/
  second : ∀ x a b, k x a b = secondFundForm g ι n x a b

/-- The constraint statement for developments with a smooth normal: the data induced on a slice
of a vacuum development satisfy the Hamiltonian and the momentum constraint. -/
def SmoothDevelopment.constraints (h k : Field3) : Prop :=
  SmoothDevelopment h k → HamiltonianConstraint h k ∧ MomentumConstraint h k

end WeakCosmicCensorship


