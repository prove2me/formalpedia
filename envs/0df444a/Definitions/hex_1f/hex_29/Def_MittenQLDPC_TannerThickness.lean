-- Prove2me | Definitions.hex_1f.hex_29.Def_MittenQLDPC_TannerThickness
-- name    : MittenQLDPC_TannerThickness
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:37:57.746343+00:00
-- url     : https://prove2.me/theorems/1f296c1b-c316-57e8-952c-ee3d23ff026e
-- title:
--   Tanner graph of a CSS code and planar thickness $\theta$ (Definition 28)
-- statement:
--   `tannerGraph H_X H_Z`: vertices the qubits and the stabilizer generators (rows of $H_X$ and of $H_Z$), an edge between a qubit and each generator whose support contains it. `HasPlanarDecomposition T t`: $E=E_1\sqcup\dots\sqcup E_t$ with every $(V,E_i)$ planar (published combinatorial `IsPlanar`). `planarThickness T` $=\theta(T)$, the least such $t$ (Lean `sInf`; for finite graphs the set is nonempty).
-- source:
--   arXiv:2607.28795v2, Definition 28, p. 89; Proposition 5, p. 89

import Mathlib
import Definitions.hex_76.hex_99.Def_LeanPool_K5MinorFreeChoosability_Planar_Embedding

set_option autoImplicit false

open Matrix

noncomputable section

/-!
# Tanner graph of a CSS code and planar thickness (Definition 28)

Bhardwaj et al., arXiv:2607.28795v2, Appendix J.2, Definition 28 (p. 89), Proposition 5 (p. 89).

* `tannerGraph HX HZ`: vertices are the qubits `n` and the stabilizer generators, the rows of `H_X`
  and of `H_Z` (`n ⊕ (mX ⊕ mZ)`); qubit `q` is adjacent to generator `α` iff `q` is in the support of
  `α` (`H α q ≠ 0`). It is a simple bipartite graph.
* Planarity is the published combinatorial notion `LeanPool.K5MinorFreeChoosability.IsPlanar`
  (a rotation system with zero Euler defect, componentwise; isolated vertices allowed).
* `HasPlanarDecomposition T t`: the edge set of `T` is the disjoint union of the edge sets of `t`
  planar graphs `(V, E_i)` on the full vertex set `V`.
* `planarThickness T = θ(T)`: the least such `t` (Definition 28). (Lean's `sInf` of an empty set of
  naturals is `0`; for a finite graph the set is nonempty — e.g. one layer per edge.)
-/

namespace MittenQLDPC

open LeanPool.K5MinorFreeChoosability

/-- The Tanner graph of the CSS code `(H_X, H_Z)`: qubits ⊔ (X-generators ⊔ Z-generators), an edge
between a qubit and each generator whose support contains it. -/
def tannerGraph {n mX mZ : Type*} (HX : Matrix mX n (ZMod 2)) (HZ : Matrix mZ n (ZMod 2)) :
    SimpleGraph (n ⊕ (mX ⊕ mZ)) :=
  SimpleGraph.fromRel fun u v =>
    match u, v with
    | Sum.inl q, Sum.inr (Sum.inl α) => HX α q ≠ 0
    | Sum.inl q, Sum.inr (Sum.inr α) => HZ α q ≠ 0
    | _, _ => False

/-- The edges of `T` split as `E = E₁ ⊔ … ⊔ E_t` with every `(V, E_i)` planar. -/
def HasPlanarDecomposition {V : Type*} (T : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ H : Fin t → SimpleGraph V, (∀ e, e ∈ T.edgeSet ↔ ∃ i, e ∈ (H i).edgeSet) ∧
    (∀ i j, i ≠ j → Disjoint (H i).edgeSet (H j).edgeSet) ∧ ∀ i, IsPlanar (H i)

/-- Planar thickness `θ(T)`: the least `t` with a decomposition into `t` planar layers
(Definition 28). -/
def planarThickness {V : Type*} (T : SimpleGraph V) : ℕ :=
  sInf {t : ℕ | HasPlanarDecomposition T t}

end MittenQLDPC


