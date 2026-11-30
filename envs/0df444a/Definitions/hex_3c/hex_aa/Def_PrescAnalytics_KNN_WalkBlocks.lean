-- Prove2me | Definitions.hex_3c.hex_aa.Def_PrescAnalytics_KNN_WalkBlocks
-- name    : PrescAnalytics_KNN_WalkBlocks
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T11:32:48.375521+00:00
-- url     : https://prove2.me/theorems/3caa264e-89a5-4023-8af8-1ba31990bfe7
-- title:
--   Etemadi blocks, quantile radii and lexicographic threshold sets for the kNN strong law
-- statement:
--   Vocabulary for the proof of the strong pointwise consistency of $k$-nearest-neighbour regression (Walk 2010, Theorem 5), following Etemadi's blocking method.
--
--   Fix parameters $C>0$, $0<\delta<1$, $\alpha>1$, $\varepsilon>0$ and the neighbourhood sizes $k_N=\min\{\lceil CN^\delta\rceil,N-1\}$.
--
--   1. **Blocks.** $n_j=\lfloor\alpha^j\rfloor$ (`blk`), $K_j=k_{n_{j+1}}$ (`blkK`), the largest neighbourhood size used for $N\in[n_j,n_{j+1}]$, and the mass level $p_j=(1+\varepsilon)K_j/n_j$ (`blkMass`).
--   2. **Quantile radius.** For a probability measure $\nu$ on $\mathbb R^d$, a point $x$ and $p\in\mathbb R$, $r_p(x)=\inf\{r\ge0:\nu(\bar B(x,r))\ge p\}$ (`qRad`).
--   3. **Tie index.** With $r=r_p(x)$, $t_{p,n}(x)=\big\lceil n\,(p-\nu(B(x,r)))/\nu(S(x,r))\big\rceil$ (`tIdx`), where $B$, $\bar B$, $S$ are the open ball, closed ball and sphere; it splits the boundary mass so that $n\,\nu(B(x,r))+t\,\nu(S(x,r))\in[np,np+1]$.
--   4. **Lexicographic threshold sets.** A sample with distance $d$ and index $i$ lies below $(r,t)$ if $d<r$, or $d=r$ and $i<t$ (`InLex`). This is the order in which the $k$NN rule with lower-index-first tie breaking selects neighbours. `InBlk` is this predicate for the block-$j$ threshold $(r_{p_j}(x),t_{p_j,n_j}(x))$ under $\mu_X$, with $d=\|x-x^i\|$.
--   5. **Block quantities.** `blkMean` is $E W_j=\sum_{i<n_{j+1}}E[g(Y);\ \text{sample } i \text{ below the threshold}]$; `blkBad` is the Chebyshev/union bound $\sum_{i<n_{j+1}}E\big[(\mathbb I[g(Y)>K_j]+g(Y)^2\mathbb I[g(Y)\le K_j]/(\varepsilon K_j)^2);\ \text{below the threshold}\big]$; `BlkGood` is the good event of block $j$: at least $K_j$ of the first $n_j$ samples are below the threshold, all samples $i<n_{j+1}$ below it have $g(y^i)\le K_j$, and their sum of $g(y^i)$ is below $E W_j+\varepsilon K_j$.
-- source:
--   Walk (2010), Strong laws of large numbers and nonparametric estimation, Theorem 5, p. 24 (proof via Etemadi's monotonicity argument, Walk 2008, J. Multivariate Anal. 99); Bertsimas–Kallus arXiv:1402.5481v4 p. 47

import Mathlib
import Definitions.hex_c0.hex_ca.Def_PrescAnalytics_KNN_Basic

namespace PrescAnalytics.KNN

open MeasureTheory ProbabilityTheory Filter Topology

/-! Block and threshold vocabulary for the proof of the kNN strong law (Walk 2010, Theorem 5):
Etemadi blocks `n_j = ⌊α^j⌋`, the largest neighbourhood size `K_j = k_{n_{j+1}}` in block `j`,
the mass level `p_j = (1+ε) K_j / n_j`, the `p`-quantile radius of the distance to a query point,
the tie index that splits the mass on the boundary sphere, and lexicographic `(distance, index)`
threshold sets. -/

/-- Etemadi block endpoints `n_j = ⌊α^j⌋`. -/
noncomputable def blk (α : ℝ) (j : ℕ) : ℕ := ⌊α ^ j⌋₊

/-- `K_j = k_{n_{j+1}}`, the largest neighbourhood size used in block `[n_j, n_{j+1}]`. -/
noncomputable def blkK (C δ α : ℝ) (j : ℕ) : ℕ := kSeq C δ (blk α (j + 1))

/-- The mass level `p_j = (1 + ε) K_j / n_j` of the block-`j` threshold set. -/
noncomputable def blkMass (C δ α ε : ℝ) (j : ℕ) : ℝ := (1 + ε) * (blkK C δ α j : ℝ) / (blk α j : ℝ)

/-- The `p`-quantile radius of `‖X - x‖` under `ν`: the least `r ≥ 0` with `ν(B̄(x,r)) ≥ p`. -/
noncomputable def qRad {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d))
    (p : ℝ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ENNReal.ofReal p ≤ ν (Metric.closedBall x r)}

/-- The tie index at mass level `p` and sample size `n`: `⌈n (p - ν(B(x,r))) / ν(S(x,r))⌉` with
`r = qRad ν x p`, so that `n ν(B(x,r)) + t ν(S(x,r))` lies in `[n p, n p + ν(S(x,r))]`. -/
noncomputable def tIdx {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d))
    (p : ℝ) (n : ℕ) : ℕ :=
  ⌈(n : ℝ) * (p - (ν (Metric.ball x (qRad ν x p))).toReal) /
      (ν (Metric.sphere x (qRad ν x p))).toReal⌉₊

/-- Lexicographic threshold: a sample with distance `d` and index `i` lies below `(r, t)` if
`d < r`, or `d = r` and `i < t`. -/
def InLex (r : ℝ) (t : ℕ) (d : ℝ) (i : ℕ) : Prop := d < r ∨ (d = r ∧ i < t)

/-- Block-`j` threshold radius at the query `x`. -/
noncomputable def blkRad {dx dy : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))) (C δ α ε : ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) (j : ℕ) : ℝ :=
  qRad (μ.map Prod.fst) x (blkMass C δ α ε j)

/-- Block-`j` tie index at the query `x`. -/
noncomputable def blkT {dx dy : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))) (C δ α ε : ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) (j : ℕ) : ℕ :=
  tIdx (μ.map Prod.fst) x (blkMass C δ α ε j) (blk α j)

/-- Sample `i` with covariate `x'` lies in the block-`j` threshold set of the query `x`. -/
def InBlk {dx dy : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))) (C δ α ε : ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) (j : ℕ) (x' : EuclideanSpace ℝ (Fin dx)) (i : ℕ) : Prop :=
  InLex (blkRad μ C δ α ε x j) (blkT μ C δ α ε x j) (dist x x') i

/-- Expected block sum `E W_j = ∑_{i < n_{j+1}} E[g(Y_i); sample i in the block-j set]`. -/
noncomputable def blkMean {dx dy : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)))
    (g : EuclideanSpace ℝ (Fin dy) → ℝ) (C δ α ε : ℝ) (x : EuclideanSpace ℝ (Fin dx)) (j : ℕ) : ℝ :=
  open Classical in
  ∑ i ∈ Finset.range (blk α (j + 1)),
    ∫ p, (if InBlk μ C δ α ε x j p.1 i then g p.2 else 0) ∂μ

/-- Chebyshev/union bound for the bad events of block `j`:
`∑_{i < n_{j+1}} E[(𝕀[g(Y) > K_j] + g(Y)^2 𝕀[g(Y) ≤ K_j] / (ε K_j)^2); sample i in the set]`. -/
noncomputable def blkBad {dx dy : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)))
    (g : EuclideanSpace ℝ (Fin dy) → ℝ) (C δ α ε : ℝ) (x : EuclideanSpace ℝ (Fin dx)) (j : ℕ) : ℝ :=
  open Classical in
  ∑ i ∈ Finset.range (blk α (j + 1)),
    ∫ p, (if InBlk μ C δ α ε x j p.1 i then
        ((if (blkK C δ α j : ℝ) < g p.2 then 1 else 0) +
          (if g p.2 ≤ (blkK C δ α j : ℝ) then g p.2 ^ 2 else 0) / (ε * blkK C δ α j) ^ 2)
      else 0) ∂μ

/-- The good event of block `j` on the data path `ω`: (1) at least `K_j` of the first `n_j`
samples lie in the threshold set; (2) every sample `i < n_{j+1}` in the set has
`g(y^i) ≤ K_j`; (3) the block sum `W_j` exceeds its mean by less than `ε K_j`. -/
def BlkGood {Ω : Type*} {dx dy : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)))
    (S : ℕ → Ω → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))
    (g : EuclideanSpace ℝ (Fin dy) → ℝ) (C δ α ε : ℝ) (x : EuclideanSpace ℝ (Fin dx)) (j : ℕ)
    (ω : Ω) : Prop :=
  open Classical in
  (blkK C δ α j ≤ ((Finset.range (blk α j)).filter fun i => InBlk μ C δ α ε x j (S i ω).1 i).card) ∧
  (∀ i < blk α (j + 1), InBlk μ C δ α ε x j (S i ω).1 i → g (S i ω).2 ≤ blkK C δ α j) ∧
  (∑ i ∈ Finset.range (blk α (j + 1)), (if InBlk μ C δ α ε x j (S i ω).1 i then g (S i ω).2 else 0)
    < blkMean μ g C δ α ε x j + ε * blkK C δ α j)

end PrescAnalytics.KNN


