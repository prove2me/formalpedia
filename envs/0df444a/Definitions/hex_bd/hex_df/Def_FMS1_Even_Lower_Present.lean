-- Prove2me | Definitions.hex_bd.hex_df.Def_FMS1_Even_Lower_Present
-- name    : FMS1_Even_Lower_Present
-- status  : Definition
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:27:26.054647+00:00
-- url     : https://prove2.me/theorems/bddf9985-433c-570a-9a64-947e60ed95f9
-- title:
--   Vertex helpers and two explicit paths in $P^{\Delta}$ joining $v_\ell$ to $w_\ell$
-- statement:
--   This bundle provides helper functions on raw vertex values of $P^{\Delta}$ (vertex set `Fin (ℓ+3)`, with $v_j=j$ for $j\le\ell$, $w_0=\ell+1$, $w_\ell=\ell+2$), used to exhibit paths that place the pair $v_\ell w_\ell$ in the final graph.
--
--   1. **`pdMk ℓ a`**: the vertex with value $\min(a,\ell+2)$, turning a natural number into a vertex.
--   2. **`pdPi ℓ a`**: the index map `pidx` on raw values: $a$ if $a\le\ell$, $0$ if $a=\ell+1$, and $\ell$ otherwise.
--   3. **`gA ℓ t`**: the sequence $v_\ell,v_{\ell-1},\dots,v_0,w_0$, i.e. value $\ell-t$ for $t\le\ell$ and $\ell+1$ for $t>\ell$.
--   4. **`gBe ℓ t`** (for even $\ell$): the sequence $w_\ell,v_{\ell-1},\dots,v_1,w_0,v_\ell$, i.e. $\ell+2$ at $t=0$, $\ell-t$ for $0<t<\ell$, $\ell+1$ at $t=\ell$, and $\ell$ for $t>\ell$.
--   5. **`gBo ℓ t`** (for odd $\ell$): the sequence $w_\ell,v_{\ell-1},\dots,v_1,w_0,v_0,v_\ell$, i.e. as `gBe` up to $t=\ell$, then $0$ at $t=\ell+1$ and $\ell$ for $t>\ell+1$.
--
--   All values past the end of a sequence repeat its last entry.
--
--   According to the module header, these paths are used to show that $v_\ell w_\ell$ is an edge of the final graph of the $C_k$-process on $P^{\Delta}$ when $\ell\ge k^2$, which the even-$k$ lower bound needs.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn
import Definitions.hex_c7.hex_56.Def_FMS1_Even_Lower_PD

/-!
# Support `evl.present`: `v_ℓ w_ℓ` is an edge of the final graph of `P^Δ` (`ℓ ≥ k²`)

The final graph `F = proc k (PD ℓ) (runTime k (PD ℓ))` is closed (`proc_runTime_stable`) and
contains `P^Δ` (`proc_mono`). By `closed_path_adj_odd`: `v_ℓ ~ u` with `u = v_0` (ℓ odd; path
`v_ℓ … v_0`) or `u = w_0` (ℓ even; path `v_ℓ … v_1 v_0 w_0`); then the odd path
`w_ℓ v_{ℓ−1} … v_1 w_0 v_ℓ` (ℓ even) or `w_ℓ v_{ℓ−1} … v_1 w_0 v_0 v_ℓ` (ℓ odd) in `F` gives
`v_ℓ ~ w_ℓ`. Replaces the paper's appeal to Theorem 4.2(iii).
-/

namespace Cycbp

/-- The vertex with value `min a (ℓ+2)`. -/
def pdMk (ℓ a : ℕ) : Fin (ℓ + 3) := ⟨min a (ℓ + 2), by omega⟩

/-- `pidx` on raw values. -/
def pdPi (ℓ a : ℕ) : ℕ := if a ≤ ℓ then a else if a ≤ ℓ + 1 then 0 else ℓ

/-- First path: `v_ℓ, v_{ℓ-1}, …, v_0, w_0`. -/
def gA (ℓ t : ℕ) : ℕ := if t ≤ ℓ then ℓ - t else ℓ + 1

/-- Second path, `ℓ` even: `w_ℓ, v_{ℓ-1}, …, v_1, w_0, v_ℓ`. -/
def gBe (ℓ t : ℕ) : ℕ := if t = 0 then ℓ + 2 else if t < ℓ then ℓ - t else if t = ℓ then ℓ + 1 else ℓ

/-- Second path, `ℓ` odd: `w_ℓ, v_{ℓ-1}, …, v_1, w_0, v_0, v_ℓ`. -/
def gBo (ℓ t : ℕ) : ℕ :=
  if t = 0 then ℓ + 2 else if t < ℓ then ℓ - t else if t = ℓ then ℓ + 1 else if t = ℓ + 1 then 0
  else ℓ

end Cycbp


