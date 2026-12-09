-- Prove2me | Definitions.hex_25.hex_4d.Def_Cycbp_CyclePend
-- name    : Cycbp_CyclePend
-- status  : Definition
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:54:52.911474+00:00
-- url     : https://prove2.me/theorems/254dce00-82a3-5058-84a2-3f2af9788168
-- title:
--   A labelled $k$-cycle in a graph, vertices off the cycle, the condition $\beta\not\equiv\pm1 \pmod k$, and landing paths
-- statement:
--   This bundle provides the vocabulary for a graph that contains a $k$-cycle together with vertices attached to it. Throughout, $k>0$, $c:\mathrm{Fin}\,k\to V$ labels cycle vertices, and integers are read modulo $k$.
--
--   1. **`cyc hk c x`** $=c_x$ is the vertex $c(x \bmod k)$, for $x\in\mathbb Z$.
--   2. **`CycOf hk c G`**: $G$ contains the $k$-cycle $c_0c_1\cdots c_{k-1}c_0$, stated as $c_x\sim_G c_{x+1}$ for every $x\in\mathbb Z$.
--   3. **`Off c u`**: the vertex $u$ is not on the cycle, i.e. $c_i\neq u$ for all $i$.
--   4. **`NotPM1 k β`**: the integer $\beta$ avoids the eight values
--   $$1-2k,\ 1-k,\ 1,\ 1+k,\ -1-k,\ -1,\ k-1,\ 2k-1;$$
--   for $-2k\le\beta<2k$ this says $\beta\not\equiv\pm1\pmod k$.
--   5. **`Land hk x ℓ s`** (for a graph $H$ and labelling $c$): landing data from $x$ to the cycle vertex $c_s$, namely $1\le\ell$, $\ell+3\le k$, and a simple path $x=a_0,a_1,\dots,a_\ell=c_s$ in $H$ on $\ell+1$ vertices (`IsPathFn H (ℓ+1) a x (c_s)`) whose vertices $a_0,\dots,a_{\ell-1}$ are all off the cycle.
--
--   According to the module header, these notions serve the lemmas on the four moves and the two-step walk and the theorem on a cycle with a vertex attached.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_dc.hex_40.Def_Cycbp_ChordP

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} {k : ℕ}

/-- The cycle vertex `c_x`. -/
def cyc (hk : 0 < k) (c : Fin k → V) (x : ℤ) : V := c (cv hk x)

/-- `G` contains the `k`-cycle `c_0 c_1 ⋯ c_{k-1} c_0`. -/
def CycOf (hk : 0 < k) (c : Fin k → V) (G : SimpleGraph V) : Prop :=
  ∀ x : ℤ, G.Adj (cyc hk c x) (cyc hk c (x + 1))

/-- `u` is off the cycle. -/
def Off (c : Fin k → V) (u : V) : Prop := ∀ i, c i ≠ u

section Cyc

variable (hk : 0 < k) {c : Fin k → V} (hc : Function.Injective c)

/-! ## The four moves -/

variable {G : SimpleGraph V} (hcyc : CycOf hk c G)
include hc hcyc

end Cyc

/-! ## The two-step walk -/

/-- `β ≢ ±1 (mod k)`, for `-2k ≤ β < 2k`. -/
def NotPM1 (k : ℕ) (β : ℤ) : Prop :=
  β ≠ 1 - 2 * k ∧ β ≠ 1 - k ∧ β ≠ 1 ∧ β ≠ 1 + k ∧ β ≠ -1 - k ∧ β ≠ -1 ∧ β ≠ k - 1 ∧ β ≠ 2 * k - 1

section Walk

variable (hk : 0 < k) {c : Fin k → V} (hc : Function.Injective c) {H : SimpleGraph V}
  (hcyc : CycOf hk c H)
include hc hcyc

/-! ## Theorem "a cycle with a vertex attached" -/

omit hc hcyc in
/-- Landing data: a path `x = a_0, …, a_ℓ = c_s` with `a_0, …, a_{ℓ-1}` off `C`, `1 ≤ ℓ ≤ k-3`. -/
def Land (x : V) (ℓ : ℕ) (s : ℤ) : Prop :=
  1 ≤ ℓ ∧ ℓ + 3 ≤ k ∧ ∃ a : ℕ → V, IsPathFn H (ℓ + 1) a x (cyc hk c s) ∧ ∀ t, t < ℓ → Off c (a t)

end Walk

end Cycbp


