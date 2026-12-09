-- Prove2me | Definitions.hex_c7.hex_56.Def_FMS1_Even_Lower_PD
-- name    : FMS1_Even_Lower_PD
-- status  : Definition
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:26:35.375965+00:00
-- url     : https://prove2.me/theorems/c756fe15-0978-5436-8449-e8be52a26ea2
-- title:
--   The graph $P^{\Delta}$ on $\ell+3$ vertices: a path $v_0\cdots v_\ell$ with two extra vertices $w_0,w_\ell$
-- statement:
--   This bundle defines the graph $P^{\Delta}$ used for the lower bound when $k$ is even, together with its target pair.
--
--   **Vertices and indices.** The vertex set is `Fin (ℓ+3)`: the value $j\le\ell$ stands for $v_j$, the value $\ell+1$ for $w_0$, and the value $\ell+2$ for $w_\ell$. The index `pidx ℓ x` of a vertex is
--   $$\mathrm{pidx}(v_j)=j,\qquad \mathrm{pidx}(w_0)=0,\qquad \mathrm{pidx}(w_\ell)=\ell .$$
--
--   **Edges.** `PD ℓ` is the simple graph in which two distinct vertices $x,y$ are adjacent iff
--   $$|\mathrm{pidx}(x)-\mathrm{pidx}(y)|=1\quad\text{or}\quad \mathrm{pidx}(x)=\mathrm{pidx}(y)=0 .$$
--   For $\ell\ge2$ this is the path $v_0v_1\cdots v_\ell$, plus $w_0$ joined to $v_0$ and $v_1$, plus $w_\ell$ joined to $v_{\ell-1}$.
--
--   **Target pair.** `pdV ℓ` $=v_\ell$ (value $\ell$) and `pdW ℓ` $=w_\ell$ (value $\ell+2$); both have index $\ell$, so for $\ell\ge1$ they are not adjacent in $P^{\Delta}$.
--
--   The docstring matches the graph with the figure of the path with a triangle in the paper. $P^{\Delta}$ is the starting graph of the even-$k$ lower bound in the Lean proof of Theorem 1.2, where the pair $v_\ell w_\ell$ is shown to be added late.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic

/-!
# Support definition `evl.pd`: the graph `P^Δ` on `ℓ + 3` vertices

Vertices `Fin (ℓ + 3)`: `j ≤ ℓ` is `v_j`, `ℓ + 1` is `w_0`, `ℓ + 2` is `w_ℓ`.
The *index* `pidx ℓ x` is `j` for `v_j`, `0` for `w_0`, `ℓ` for `w_ℓ` (so `w_j = v_j` for `0 < j < ℓ`).
Edges: two distinct vertices are adjacent iff their indices differ by exactly one, or both have
index `0` (the edge `v_0 w_0`). This is the path `v_0 ⋯ v_ℓ`, plus `w_0` joined to `v_0, v_1`, plus
`w_ℓ` joined to `v_{ℓ-1}` (main.tex Fig. `fig_pathtriangle`; library survey def.p_delta §1).
`pdV ℓ = v_ℓ` and `pdW ℓ = w_ℓ` are the target pair.
-/

namespace Cycbp

/-- The index of a vertex of `P^Δ`: `v_j ↦ j`, `w_0 ↦ 0`, `w_ℓ ↦ ℓ`. -/
def pidx (ℓ : ℕ) (x : Fin (ℓ + 3)) : ℕ :=
  if x.val ≤ ℓ then x.val else if x.val = ℓ + 1 then 0 else ℓ

/-- The graph `P^Δ` on `Fin (ℓ + 3)`. -/
def PD (ℓ : ℕ) : SimpleGraph (Fin (ℓ + 3)) where
  Adj x y := x ≠ y ∧ (pidx ℓ x + 1 = pidx ℓ y ∨ pidx ℓ y + 1 = pidx ℓ x ∨
    (pidx ℓ x = 0 ∧ pidx ℓ y = 0))
  symm := ⟨fun x y h => ⟨h.1.symm, by omega⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

/-- `v_ℓ`. -/
def pdV (ℓ : ℕ) : Fin (ℓ + 3) := ⟨ℓ, by omega⟩

/-- `w_ℓ`. -/
def pdW (ℓ : ℕ) : Fin (ℓ + 3) := ⟨ℓ + 2, by omega⟩

end Cycbp


