-- Prove2me | Definitions.hex_e7.hex_42.Def_WCC_SmoothDevelopment
-- name    : WCC_SmoothDevelopment
-- status  : Definition
-- author  : @BishopWolf
-- created : 2026-12-05T23:13:01.901818+00:00
-- url     : https://prove2.me/theorems/e74256bf-91d9-5db8-8284-ea060df3260c
-- title:
--   A Cauchy development with a smooth unit normal
-- statement:
--   The Cauchy development of an initial-data pair used in the weak-cosmic-censorship development, with the unit normal to the slice carried as a smooth field of the structure instead of a pointwise existential. A smooth development records the region $U$, the vacuum Lorentzian metric $g$, the time-orientation field $T$, a smooth embedding $\iota:\mathbb{R}^3\to\mathbb{R}^4$ of the slice whose image is a Cauchy hypersurface, and a smooth unit normal $n$ that is orthogonal to the slice; the data are the induced first fundamental form $h_{ab} = g_{AB}\partial_a\iota^A\partial_b\iota^B$ and the second fundamental form $k_{ab} = -g_{AB}(\partial_a\partial_b\iota^A + \Gamma^A{}_{CD}\partial_a\iota^C\partial_b\iota^D)n^B$. Carrying $n$ as a field with its own smoothness is what makes $k$ a differentiable field: the pointwise existential leaves $n$ free to be flipped at each point, and the momentum constraint differentiates $k$.
-- source:
--   Wald, General Relativity (1984), ch. 10 (initial value formulation); the weak-cosmic-censorship development of this repository

/-
Copyright (c) 2026 Alex Vergara Gil.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open scoped Matrix
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship

/-!
# A development with a smooth unit normal

`Development` in `Definitions.Def_wcc_spacetime` carries the unit normal only as an
existential `∃ n, …` inside its `induced` field: at each point `x` the normal satisfies
`g(n x, n x) = -1` and is orthogonal to the slice, and the second fundamental form is
`k = secondFundForm g ι n`. That pins the normal pointwise only, and `n` and `-n` both
satisfy the two conditions, so `k` is determined only up to a pointwise sign. The
momentum constraint differentiates `k`, so it cannot follow from `Development`.

`SmoothDevelopment` fixes the choice: the normal is a field of the structure, with its own
smoothness, so the second fundamental form it defines has the derivatives the constraint
equations need, and the same configuration determines `h`, `k` and `n` once and for all.
-/

/-- A Cauchy development of a pair `(h, k)` in which the unit normal to the slice is a
smooth field of the structure rather than a pointwise existential. -/
structure SmoothDevelopment (h k : Field3) where
  /-- The region of spacetime covered by the development. -/
  U : Set Coords
  /-- The spacetime metric. -/
  g : MetricField
  /-- The time-orientation vector field. -/
  T : Coords → Coords
  /-- The embedding of the slice. -/
  ι : Coords3 → Coords
  /-- The unit normal to the slice, carried as a field. -/
  n : Coords3 → Coords
  /-- The metric is a Lorentzian metric on `U`. -/
  spacetime : IsSpacetime U g
  /-- The development is a vacuum development. -/
  vacuum : IsVacuum U g
  /-- `T` is a continuous timelike vector field on `U`. -/
  timeOrient : ContinuousOn T U ∧ ∀ x ∈ U, IsTimelikeVec g x (T x)
  /-- The embedding is smooth. -/
  ι_smooth : ContDiff ℝ (⊤ : ℕ∞) ι
  /-- The embedding is injective. -/
  ι_inj : Function.Injective ι
  /-- The embedding is an immersion. -/
  ι_immersion : ∀ x : Coords3, ∀ v : Coords3, v ≠ 0 → (jac34 ι x).mulVec v ≠ 0
  /-- The slice lies in `U`. -/
  ι_maps : ∀ x, ι x ∈ U
  /-- The slice is a Cauchy hypersurface. -/
  cauchy : IsCauchyHypersurface U g (ι '' univ)
  /-- The normal is a smooth field. -/
  n_smooth : ContDiff ℝ (⊤ : ℕ∞) n
  /-- The normal is unit timelike. -/
  n_unit : ∀ x, gip g (ι x) (n x) (n x) = -1
  /-- The normal is orthogonal to the slice. -/
  n_orth : ∀ x b, ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * n x A * jac34 ι x B b = 0
  /-- The first fundamental form is the induced metric. -/
  h_eq : ∀ x a b, h x a b = inducedMetric g ι x a b
  /-- The second fundamental form is the one defined by the normal. -/
  k_eq : ∀ x a b, k x a b = secondFundForm g ι n x a b

end WeakCosmicCensorship


