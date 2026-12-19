-- Prove2me | Definitions.hex_58.hex_ef.Def_KrennGu_EqSystem
-- name    : KrennGu_EqSystem
-- status  : Definition
-- author  : @labuka
-- created : 2026-12-18T20:27:47.932222+00:00
-- url     : https://prove2.me/theorems/58ef6406-e84d-56d4-a527-5c983c6d8e3f
-- title:
--   The Krenn--Gu equation system
-- statement:
--   Let $N$ be the number of vertices and $D$ the number of colours. A weighting $W$ assigns to every edge $\{u,v\}$ of $K_N$ and every pair of endpoint colours $(a,b)$ a scalar $W_{uv}^{ab}\in F$, with $W_{uv}^{ab}=W_{vu}^{ba}$. The Krenn--Gu equation system $\mathcal E(N,D)$ requires, for every vertex colouring $\iota:V\to\{0,\dots,D-1\}$,
--
--   $$\sum_{P\in\mathrm{PM}(K_N)}\ \prod_{\{u,v\}\in P}W_{uv}^{\iota(u)\iota(v)}=\begin{cases}1&\iota\text{ constant},\\0&\text{otherwise.}\end{cases}$$
--
--   This file defines endpoint-coloured edges $(u,v,a,b)$ with a canonical vertex order, weightings, the recursive perfect-matching sum over a list of vertices, and the system $\mathcal E(N,D)$ over any semiring. It also proves the symmetry of the edge constructor.
--
--   Solutions of this system describe edge-coloured weighted graphs whose perfect-matching amplitudes form a GHZ state.
-- source:
--   Krenn--Gu formalization notes (November 2026), equation system (Part 0). Equation system as in arXiv:2611.26300.

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finsupp.Lex
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

set_option autoImplicit false

namespace KrennGu

/-! ### Part 0: Exact `arXiv:2611.26300` Definitions (Generalized to Any Field `F`) -/

/-- Canonical unordered edge with endpoint colors, matching `arXiv:2611.26300`. -/
structure EdgeN (N D : ℕ) where
  u : Fin N
  v : Fin N
  cu : Fin D
  cv : Fin D
  deriving DecidableEq

/-- Canonical constructor symmetrizing `(u, cu)` and `(v, cv)` by vertex order. -/
def mkEdge {N D : ℕ} (u v : Fin N) (cu cv : Fin D) : EdgeN N D :=
  if u.val ≤ v.val then ⟨u, v, cu, cv⟩ else ⟨v, u, cv, cu⟩

lemma mkEdge_symm {N D : ℕ} (u v : Fin N) (cu cv : Fin D) (huv : u ≠ v) :
    mkEdge u v cu cv = mkEdge v u cv cu := by
  dsimp [mkEdge]
  have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
  by_cases h : u.val ≤ v.val
  · have h' : ¬ v.val ≤ u.val := by omega
    simp [h, h']
  · have h' : v.val ≤ u.val := by omega
    simp [h, h']

/-- Effective edge weights on `K_N` with `D` colors. -/
abbrev WeightsN (N D : ℕ) (α : Type*) := EdgeN N D → α

/-- Recursive perfect-matching sum on a vertex list (exact match to `arXiv:2611.26300`). -/
def pmSumListAux {α : Type*} [Semiring α] {N D : ℕ} (W : WeightsN N D α)
    (ι : Fin N → Fin D) : ℕ → List (Fin N) → α
  | 0, _ => 1
  | 1, _ => 0
  | _ + 2, [] => 1
  | _ + 2, [_] => 0
  | n + 2, v :: vs =>
      (vs.map (fun u => W (mkEdge v u (ι v) (ι u)) * pmSumListAux W ι n (vs.erase u))).sum

/-- Perfect-matching sum on a list of vertices. -/
def pmSumList {α : Type*} [Semiring α] {N D : ℕ} (W : WeightsN N D α)
    (ι : Fin N → Fin D) (L : List (Fin N)) : α :=
  pmSumListAux W ι L.length L

/-- Perfect-matching sum on `K_N`. -/
def pmSumN {α : Type*} [Semiring α] (N D : ℕ) (W : WeightsN N D α)
    (ι : Fin N → Fin D) : α :=
  pmSumList W ι (List.finRange N)

/-- Predicate testing whether all vertices inherit the same color. -/
def allEqual {N D : ℕ} (ι : Fin N → Fin D) : Prop :=
  ∀ u v : Fin N, ι u = ι v

instance {N D : ℕ} (ι : Fin N → Fin D) : Decidable (allEqual ι) :=
  inferInstanceAs (Decidable (∀ u v : Fin N, ι u = ι v))

/-- The monochromatic quantum graph (Krenn-Gu) equation system. -/
def EqSystemN {α : Type*} [Semiring α] (N D : ℕ) (W : WeightsN N D α) : Prop :=
  ∀ ι : Fin N → Fin D, pmSumN N D W ι = if allEqual ι then (1 : α) else 0

/-! ### Part 1: Elementary `MvPolynomial` Divisibility Helpers (No UFD Needed!) -/

end KrennGu


