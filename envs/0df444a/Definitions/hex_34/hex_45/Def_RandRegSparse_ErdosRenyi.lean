-- Prove2me | Definitions.hex_34.hex_45.Def_RandRegSparse_ErdosRenyi
-- name    : RandRegSparse_ErdosRenyi
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T22:34:19.943037+00:00
-- url     : https://prove2.me/theorems/34459fcd-9473-5f2e-807f-a0cccf16669f
-- title:
--   The Erdős–Rényi design $\mathrm{ER}_n$, $F_\lambda$ and the fixed point $t^*$
-- statement:
--   $\mathrm{ER}_n$ with average degree $d$: each pair of the $n$ stations is an edge independently with probability $d/n$ (p. 28). A graph $G$ has probability $(d/n)^{|E(G)|}(1-d/n)^{\binom n2-|E(G)|}$. $P_{G,D}$ is the joint law with an independent $D\sim\mathcal D_p$.
--
--   $F_\lambda(t)=(\lambda t+1)e^{-\lambda t}+t-1$, and $t^*(\lambda)$ is the smallest fixed point in $(0,1)$ of $t=\exp(-\lambda e^{-\lambda t})$.
--
--   **Formalization Note** $t^*$ is the infimum of the fixed points in $(0,1)$. For $\lambda>0$ the set is nonempty, because $\exp(-\lambda e^{-\lambda t})-t$ is positive at $0$ and negative at $1$, and the infimum is attained.
-- source:
--   Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network Designs, arXiv:2606.14995v2, Corollary 4.8, p. 21; Section A.1.1, p. 28

import Mathlib
import Definitions.hex_b0.hex_e2.Def_SparseMatchingDesign_expectation

/-!
# The Erdős–Rényi design `ER_n` and the limit `F_λ(t*)` (Corollary 4.8)

Li, Niu, Wei and Xu, *Optimality of Random Regular Graphs in Sparse Network Designs*,
arXiv:2606.14995v2, Corollary 4.8 (p. 21) and the edge-probability convention of Section A.1.1
(p. 28).

**Formalization Note.**
* `ER_n` with average degree `d`: each of the `C(n, 2)` pairs is an edge independently with
  probability `d/n` (p. 28). `erWeight n π G = π^{|E(G)|} (1 − π)^{|E(Gᶜ)|}` is the probability of
  the graph `G` (`Gᶜ` holds the non-edges among distinct pairs). For `n < d` the number `d/n`
  exceeds `1`; the statements are limits as `n → ∞`, where `d/n ∈ [0, 1]`.
* `erJointProb n d p A = P_{G,D}{A(G, supp D)}` with `G ∼ ER_n` and `D ∼ D_p` independent.
* `FLam λ t = (λt + 1)e^{−λt} + t − 1` and `tStar λ` = the smallest fixed point in `(0, 1)` of
  `t = exp(−λ exp(−λt))`, defined as the infimum of the fixed points in `(0, 1)`. For `λ > 0` the
  function `t ↦ exp(−λe^{−λt}) − t` is positive at `0` and negative at `1`, so the set is nonempty,
  and its closure avoids `0` and `1`, so the infimum is attained (the smallest fixed point).
-/

namespace RandRegSparse

open scoped Classical

/-- The probability of the graph `G` under `ER_n` with edge probability `π`. -/
noncomputable def erWeight (n : ℕ) (π : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  π ^ G.edgeFinset.card * (1 - π) ^ Gᶜ.edgeFinset.card

/-- `P_{G,D}{A(G, supp D)}` for `G ∼ ER_n` (edge probability `d/n`) and `D ∼ D_p` independent. -/
noncomputable def erJointProb (n : ℕ) (d p : ℝ)
    (A : SimpleGraph (Fin n) → Finset (Fin n) → Prop) : ℝ :=
  ∑ G : SimpleGraph (Fin n), erWeight n (d / n) G *
    SparseMatchingDesign.expectation n p (fun S => if A G S then 1 else 0)

/-- `F_λ(t) = (λt + 1) exp(−λt) + t − 1`. -/
noncomputable def FLam (lam t : ℝ) : ℝ :=
  (lam * t + 1) * Real.exp (-(lam * t)) + t - 1

/-- `t*`: the smallest fixed point in `(0, 1)` of `t = exp(−λ exp(−λt))`. -/
noncomputable def tStar (lam : ℝ) : ℝ :=
  sInf {t : ℝ | t ∈ Set.Ioo 0 1 ∧ t = Real.exp (-(lam * Real.exp (-(lam * t))))}

end RandRegSparse


