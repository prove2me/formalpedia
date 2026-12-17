-- Prove2me | Definitions.hex_23.hex_73.Def_RandRegSparse_ExcessLoss
-- name    : RandRegSparse_ExcessLoss
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T22:36:39.216021+00:00
-- url     : https://prove2.me/theorems/2373a29b-fff7-5696-93bf-cd762c3fe123
-- title:
--   The slice $\Sigma_t$, the extreme point $D^\star(t)$ and the excess loss $F_a$
-- statement:
--   For $t\in[0,n/p]$: $\Sigma_t=\{x\in[0,1/p]^n:\sum_jx_j=t\}$. With $k(t)=\lfloor tp\rfloor$ and $r(t)=t-k(t)/p$, $D^\star(t)=\mathbf 1_{[k(t)]}/p+r(t)e_{k(t)+1}$ if $k(t)<n$ and $\mathbf 1_{[n]}/p$ if $k(t)=n$ (3.11). For $a>0$, $F_a(D)=E_{G\sim G(n,n,d)}[(L(G,D)-a)^+]$ (3.12).
--
--   **Formalization Note** With $0$-based indices the first $k$ coordinates are the indices $<k$ and $e_{k+1}$ is index $k$. One formula covers both cases of (3.11): when $k(t)=n$ there is no index $n$.
-- source:
--   Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network Designs, arXiv:2606.14995v2, Section 3.4, eqs. (3.11)–(3.12), p. 14

import Mathlib
import Definitions.hex_70.hex_0b.Def_RandRegSparse_Flexibility
import Definitions.hex_a7.hex_e4.Def_RandRegSparse_BipartiteConfig

/-!
# The slice `Σ_t`, the extreme point `D⋆(t)` and the excess loss `F_a` (eqs. (3.11)–(3.12))

Li, Niu, Wei and Xu, *Optimality of Random Regular Graphs in Sparse Network Designs*,
arXiv:2606.14995v2, Section 3.4, p. 14.

**Formalization Note.**
* `slice n p t = Σ_t = {x ∈ [0, 1/p]ⁿ : ∑_j x_j = t}`.
* `dStar n p t = D⋆(t)`: with `k = ⌊t p⌋` and `r = t − k/p`, the entries with index `< k` (the
  paper's first `k` coordinates) are `1/p`, the entry with index `k` (the paper's coordinate `k+1`)
  is `r`, the rest are `0`. When `k(t) = n` (that is `t = n/p`) there is no index `k`, and the
  vector is `1_{[n]}/p`, the second case of (3.11).
* `excessLoss n d a D = F_a(D) = E_{G∼G(n,n,d)}[(L(G, D) − a)^+]`.
-/

namespace RandRegSparse

/-- The fixed-total-demand slice `Σ_t`. -/
def slice (n : ℕ) (p t : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ j, x j ∈ Set.Icc (0 : ℝ) (1 / p)) ∧ ∑ j, x j = t}

/-- The canonical extreme point `D⋆(t)` of `Σ_t` (3.11). -/
noncomputable def dStar (n : ℕ) (p t : ℝ) : Fin n → ℝ :=
  fun j =>
    if (j : ℕ) < ⌊t * p⌋₊ then 1 / p
    else if (j : ℕ) = ⌊t * p⌋₊ then t - (⌊t * p⌋₊ : ℝ) / p
    else 0

/-- The positive-part excess loss `F_a(D)` (3.12). -/
noncomputable def excessLoss (n d : ℕ) (a : ℝ) (D : Fin n → ℝ) : ℝ :=
  bcmE (fun σ : BiConfig n d => max (flexLoss σ.Adj D - a) 0)

end RandRegSparse


