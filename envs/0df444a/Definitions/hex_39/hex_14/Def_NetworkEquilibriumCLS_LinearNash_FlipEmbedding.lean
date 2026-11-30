-- Prove2me | Definitions.hex_39.hex_14.Def_NetworkEquilibriumCLS_LinearNash_FlipEmbedding
-- name    : NetworkEquilibriumCLS_LinearNash_FlipEmbedding
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:20:13.24692+00:00
-- url     : https://prove2.me/theorems/3914b392-4f9f-57b7-bec5-2c97d42f8f28
-- title:
--   Two-phase Circuit-Flip value embedding LocalOpt
-- statement:
--   **The Circuit-Flip value used to embed LocalOpt into Circuit-Flip.** This is the cost function of the intermediate problem in the proof of Johnson, Papadimitriou & Yannakakis, *How easy is local search?*, JCSS 37 (1988), Theorem 1 (pp.86–87), in a simplified two-phase form: all neighbourhoods are single bit flips, and only states that encode a local optimum of the original problem can be locally optimal.
--
--   Fix $n$, a potential $P:\{0,1\}^*\to\mathbb N$ with $P<2^n$, and a neighbour map $G$ on $n$-bit strings. A state is a string $s=u\,w\,f$ of length $2n+1$ with $u,w\in\{0,1\}^n$ and a phase bit $f$. Let the target of $u$ be
--   $$T(u)=\begin{cases}G(u) & \text{if } P(G(u))<P(u),\\ u&\text{otherwise,}\end{cases}$$
--   and say $w$ lies between $u$ and $T(u)$ (the band condition) if $w_i\in\{u_i,T(u)_i\}$ for every $i$. The committed point is $c=u$ if $f=0$ and $c=w$ if $f=1$. The value of $s$ is
--   $$V(s)=\sum_{i<n}2^i\,\mathrm{vec}_i(s)\;+\;2^n\Big([f=0\wedge \text{band}] + 2\,[f=0] + 4\,\big(2^n-1-P(c)\big)\Big),$$
--   where the progress vector is
--   1. $\mathrm{vec}_i=[u_i=w_i]$ if $f=1$;
--   2. $\mathrm{vec}_i=[w_i=T(u)_i]$ if $f=0$ and $w$ lies between $u$ and $T(u)$;
--   3. $\mathrm{vec}_i=[w_i\in\{u_i,T(u)_i\}]$ otherwise.
--
--   Starting from $u\,u\,0$, single flips that increase $V$ move $w$ to $T(u)$, then switch to phase $1$, then move $u$ to $w$, then switch back to phase $0$. Each round strictly decreases the potential $P$ of the committed point.
--
--   **Formalization Note** The parts of a state are read with `List.getD` (`uF`, `wF`, `fB`), and `uL`, `wL` are the parts as lists. `bv v` is $\sum_i 2^i[v_i]$.
-- source:
--   Johnson, Papadimitriou, Yannakakis, How easy is local search?, JCSS 37 (1988), proof of Theorem 1, pp.86-87 (intermediate problem Q with flip neighbourhood and cost c_Q); simplified two-phase variant

import Mathlib
import Definitions.hex_39.hex_50.Def_NetworkEquilibriumCLS_LinearNash_CircuitFlip

namespace NetworkEquilibriumCLS.LinearNash.FlipEmbed

/-- `Σᵢ 2ⁱ [vᵢ]`, the number named by an `n`-bit vector. -/
def bv {n : ℕ} (v : Fin n → Bool) : ℕ := ∑ i, if v i then 2 ^ (i : ℕ) else 0

variable (n : ℕ) (P : List Bool → ℕ) (G : List Bool → List Bool)

/-- The three parts of a state `s = u w f` of length `2n+1`. -/
def uF (s : List Bool) : Fin n → Bool := fun i => s.getD i false
def wF (s : List Bool) : Fin n → Bool := fun i => s.getD (n + i) false
def fB (s : List Bool) : Bool := s.getD (2 * n) false
def uL (s : List Bool) : List Bool := List.ofFn (uF n s)
def wL (s : List Bool) : List Bool := List.ofFn (wF n s)

/-- The target of the `w`-phase: `G u` if it strictly decreases the potential `P`, else `u`. -/
def T (u : List Bool) : List Bool := if P (G u) < P u then G u else u
def TF (s : List Bool) : Fin n → Bool := fun i => (T P G (uL n s)).getD i false

/-- `w` lies between `u` and its target. -/
def band (s : List Bool) : Bool :=
  decide (∀ i : Fin n, wF n s i = uF n s i ∨ wF n s i = TF n P G s i)

/-- The low-order progress vector. -/
def vec (s : List Bool) : Fin n → Bool := fun i =>
  if fB n s then uF n s i == wF n s i
  else if band n P G s then wF n s i == TF n P G s i
  else (wF n s i == uF n s i) || (wF n s i == TF n P G s i)

/-- The committed point: `u` in phase `f = 0`, `w` in phase `f = 1`. -/
def cL (s : List Bool) : List Bool := if fB n s then wL n s else uL n s

/-- The high-order part: band bit, phase bit, and `2ⁿ − 1 − P(committed point)`. -/
def hi (s : List Bool) : ℕ :=
  (if !fB n s && band n P G s then 1 else 0) + 2 * (if fB n s then 0 else 1) +
    4 * (2 ^ n - 1 - P (cL n s))

/-- The Circuit-Flip value of the state `s`. -/
def V (s : List Bool) : ℕ := bv (vec n P G s) + 2 ^ n * hi n P G s

end NetworkEquilibriumCLS.LinearNash.FlipEmbed


