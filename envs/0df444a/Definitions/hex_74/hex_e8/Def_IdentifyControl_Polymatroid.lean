-- Prove2me | Definitions.hex_74.hex_e8.Def_IdentifyControl_Polymatroid
-- name    : IdentifyControl_Polymatroid
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:46:22.516528+00:00
-- url     : https://prove2.me/theorems/74e82ffc-0d58-540f-bc07-a89843a56ca5
-- title:
--   Base polyhedron $B(f)$, connected components of a polymatroid, matroid base vectors
-- statement:
--   For a polymatroid rank function $f:2^E\to\mathbb R$ (submodular, monotone, normalized; the published `PolyContract.IsRankFunction`), the **base polyhedron** is $B(f)=\{x\in\mathbb R^E_{\ge0}: x(T)\le f(T)\ \forall T\subseteq E,\ x(E)=f(E)\}$.
--
--   $T\subseteq E$ is a **separator** if $f(T)+f(E\setminus T)=f(E)$. Elements $e,e'$ lie in the **same connected component** if every separator containing $e$ contains $e'$; the component $E_i\ni e$ is the class of $e$. These classes are exactly the parts of the paper's unique partition $\{E_1,\dots,E_k\}$ of $E$ into connected polymatroids with $f(T)=\sum_i f(E_i\cap T)$ (each part is a separator, and by submodularity every separator is a union of parts); the definition does not presuppose that partition.
--
--   For a matroid $M$ on $E$ (Mathlib's `Matroid`), $X=\{\chi_B: B\text{ a base of }M\}$.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control: On the Controllability of Combinatorial Optimization Problems, arXiv:2602.16311v1, §2, pp. 5–6 (PDF 6–7); §5, p. 15 (PDF 16); Theorem 5.3, p. 16 (PDF 17)

import Mathlib
import Definitions.hex_7a.hex_5f.Def_PolyContract_IsRankFunction

set_option autoImplicit false

namespace IdentifyControl

open scoped BigOperators

/-- The **base polyhedron** `B(f) = {x ∈ ℝ^E_{≥0} : x(T) ≤ f(T) for all T ⊆ E, x(E) = f(E)}` of
the polymatroid `(E, f)` (arXiv:2602.16311v1, §2, pp. 5–6 (PDF 6–7)).

**Formalization Note** The page prints `x ∈ ℝ_+`; it means `x ∈ ℝ^E_+`. The rank-function axioms
are the published `PolyContract.IsRankFunction` (submodular, normalized, monotone), imposed as a
hypothesis where needed. -/
def baseP {E : Type} [Fintype E] (f : Finset E → ℝ) : Set (E → ℝ) :=
  {x | (∀ e, 0 ≤ x e) ∧ (∀ T : Finset E, ∑ e ∈ T, x e ≤ f T) ∧
    ∑ e, x e = f Finset.univ}

/-- A **separator** of `(E, f)`: `T ⊆ E` with `f(T) + f(E ∖ T) = f(E)` (the condition in the
definition of a connected polymatroid, arXiv:2602.16311v1, §5, p. 15 (PDF 16)). -/
def IsSeparator {E : Type} [Fintype E] [DecidableEq E] (f : Finset E → ℝ) (T : Finset E) : Prop :=
  f T + f (Finset.univ \ T) = f Finset.univ

/-- **Same connected component** of the polymatroid `(E, f)`: every separator that contains `e`
also contains `e'`.

**Formalization Note** arXiv:2602.16311v1, §5, p. 15 (PDF 16): "Every polymatroid `(E, f)` has a
unique partition into connected polymatroids, i.e. a unique partition `{E₁, …, E_k}` of `E` such
that `(Eᵢ, f)` is connected for all `i` and `f(T) = ∑ᵢ f(Eᵢ ∩ T)` for all `T ⊆ E`." The parts
`Eᵢ` of that partition are exactly the classes of this relation (each `Eᵢ` is a separator, and by
submodularity every separator is a union of parts), so the partition is defined here without
assuming its existence: the components are the classes `componentOf f e`. The relation is
reflexive, transitive, and symmetric because complements of separators are separators. -/
def SameComponent {E : Type} [Fintype E] [DecidableEq E] (f : Finset E → ℝ) (e e' : E) : Prop :=
  ∀ T : Finset E, IsSeparator f T → e ∈ T → e' ∈ T

/-- The **connected component** `Eᵢ ∋ e` of the polymatroid `(E, f)`: the part of the partition
`{E₁, …, E_k}` of `E` induced by the connected components that contains `e`
(arXiv:2602.16311v1, §5, p. 15 (PDF 16)). -/
noncomputable def componentOf {E : Type} [Fintype E] [DecidableEq E] (f : Finset E → ℝ) (e : E) :
    Finset E :=
  open Classical in Finset.univ.filter (fun e' => SameComponent f e e')

/-- The **incidence vectors of the bases** of a matroid `M` on the ground set `E`
(arXiv:2602.16311v1, Theorem 5.3, p. 16 (PDF 17)): `X = {χ_B : B a base of M}`.

**Formalization Note** `M` is Mathlib's `Matroid E`; the statements using it require
`M.E = Set.univ` (the matroid's ground set is all of `E`). -/
noncomputable def basesX {E : Type} (M : Matroid E) : Set (E → ℝ) :=
  {x | ∃ B : Set E, M.IsBase B ∧ x = fun e => open Classical in if e ∈ B then 1 else 0}

end IdentifyControl


