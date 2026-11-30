-- Prove2me | Definitions.hex_b4.hex_bf.Def_KingmanSubadditive_Ulam_GreedyField
-- name    : KingmanSubadditive_Ulam_GreedyField
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T16:01:33.166284+00:00
-- url     : https://prove2.me/theorems/b4bfe319-009f-50ec-bc36-e2ad7f0bb153
-- title:
--   Bernoulli grid field, greedy step kernel and mean LIS for the lower bound of Theorem 8
-- statement:
--   Discrete (lattice) model for the greedy-path lower bound of Kingman's Theorem 8, replacing the planar Poisson process of the source by a Bernoulli field on a grid.
--
--   1. $\overline{l}(n)=\texttt{avgLis}\,n=\frac1{n!}\sum_{\sigma\in\mathcal S_n} l(\sigma)$ is the mean length $E\,l(\pi_n)$ of the longest ascending sequence of a uniform permutation.
--   2. A configuration $\omega$ of the $W\times W$ grid is a set of occupied cells. Under the **Bernoulli($p$) field** each cell is occupied independently with probability $p$, so $\omega$ has weight $\prod_{c}\big(p\,\mathbf 1_{c\in\omega}+(1-p)\,\mathbf 1_{c\notin\omega}\big)$, and $E_{W,p}[F]=\texttt{fieldExp}\,W\,p\,F$ is the corresponding expectation.
--   3. A set of cells is a **chain** if any two distinct cells are strictly increasing in both coordinates; $L(\omega)=\texttt{fieldLIS}\,\omega$ is the largest number of occupied cells forming a chain. $|\omega|=\texttt{numOcc}\,\omega$ is the number of occupied cells, and $\omega$ is **good** if no two occupied cells share a row or a column.
--   4. **Greedy step.** Relative positions $d=(i,j)$ with $i,j\ge1$ are scanned by anti-diagonals $i+j=2,3,\dots$ and, within an anti-diagonal, by increasing $i$; the scan index of $d$ is
--   $$\operatorname{idx}(i,j)=\tfrac{(i+j-1)(i+j-2)}2+(i-1).$$
--   One greedy step from an occupied cell moves to the first occupied cell, in scan order, among the positions $d$ with $i+j\le B$ (the finite set $D_B=\texttt{stepSet}\,B$). It lands at $d$ with probability $\rho_p(d)=p(1-p)^{\operatorname{idx}(d)}$ (\texttt{stepKernel}).
--   5. For a finitely supported kernel $\rho$ on $D$, $(K h)(z)=\sum_{d\in D}\rho(d)\,h(z+d)$ (\texttt{kernelOp}); $\mathbf 1_{[0,L]^2}$ is \texttt{boxIndicator} $L$. Thus $(K^k\mathbf 1_{[0,L]^2})(0)$ is the probability that a walk with step law $\rho$ makes $k$ steps inside the box.
--
--   This is the discrete analogue of Kingman's greedy path through a Poisson process (each step to the point of the quadrant minimising $x+y$), used to prove $c\ge(8/\pi)^{1/2}$.
-- source:
--   Kingman, Subadditive ergodic theory, Ann. Probab. 1(6) (1973) 883-899, https://doi.org/10.1214/aop/1176996798, §2.4, proof of Theorem 8 (greedy path, p. 895); discretised lattice version

import Mathlib
import Definitions.hex_33.hex_e8.Def_KingmanSubadditive_Ulam_Permutations

namespace KingmanSubadditive.Ulam

/-- `E l(π_n)`: the average of `l(σ)` over the `n!` permutations `σ ∈ 𝒮_n`. -/
noncomputable def avgLis (n : ℕ) : ℝ :=
  (∑ σ : Equiv.Perm (Fin n), (lis σ : ℝ)) / (Nat.factorial n : ℝ)

/-- A configuration of the `W × W` grid: the set of occupied cells, as a Boolean field. -/
abbrev GridConfig (W : ℕ) := Fin W × Fin W → Bool

/-- Probability weight of a configuration under the Bernoulli(`p`) field: every cell is occupied
independently with probability `p`. -/
noncomputable def fieldWeight {W : ℕ} (p : ℝ) (ω : GridConfig W) : ℝ :=
  ∏ c : Fin W × Fin W, if ω c then p else 1 - p

/-- Expectation of `F` under the Bernoulli(`p`) field on the `W × W` grid. -/
noncomputable def fieldExp (W : ℕ) (p : ℝ) (F : GridConfig W → ℝ) : ℝ :=
  ∑ ω : GridConfig W, fieldWeight p ω * F ω

/-- A finite set of cells is a **chain** if any two distinct cells are strictly increasing in both
coordinates (in one order or the other). -/
def IsCellChain {W : ℕ} (T : Finset (Fin W × Fin W)) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a.1 < b.1 ∧ a.2 < b.2) ∨ (b.1 < a.1 ∧ b.2 < a.2)

instance {W : ℕ} (T : Finset (Fin W × Fin W)) : Decidable (IsCellChain T) := by
  unfold IsCellChain; infer_instance

/-- Longest increasing chain of occupied cells of a grid configuration. -/
def fieldLIS {W : ℕ} (ω : GridConfig W) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin W × Fin W))).filter
    (fun T => (∀ c ∈ T, ω c = true) ∧ IsCellChain T)).sup Finset.card

/-- Number of occupied cells. -/
def numOcc {W : ℕ} (ω : GridConfig W) : ℕ :=
  (Finset.univ.filter (fun c => ω c = true)).card

/-- A configuration is **good** if no two distinct occupied cells share a row or a column. -/
def IsGoodConfig {W : ℕ} (ω : GridConfig W) : Prop :=
  ∀ a b : Fin W × Fin W, ω a = true → ω b = true → a ≠ b → a.1 ≠ b.1 ∧ a.2 ≠ b.2

instance {W : ℕ} (ω : GridConfig W) : Decidable (IsGoodConfig ω) := by
  unfold IsGoodConfig; infer_instance

/-- Scan index of the relative position `d = (i, j)` (`i, j ≥ 1`): cells are scanned by
anti-diagonals `i + j = 2, 3, …`, and within an anti-diagonal by increasing `i`. -/
def scanIndex (d : ℕ × ℕ) : ℕ := (d.1 + d.2 - 1) * (d.1 + d.2 - 2) / 2 + (d.1 - 1)

/-- Relative positions `(i, j)` with `i, j ≥ 1` and `i + j ≤ B` searched by one greedy step. -/
def stepSet (B : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 B) ×ˢ (Finset.Icc 1 B)).filter (fun d => d.1 + d.2 ≤ B)

/-- Probability that one greedy step lands at relative position `d`: the `scanIndex d` cells
scanned before `d` are empty and `d` is occupied. -/
noncomputable def stepKernel (p : ℝ) (d : ℕ × ℕ) : ℝ := p * (1 - p) ^ scanIndex d

/-- The positive operator `(K h)(z) = ∑_{d ∈ D} ρ(d) h(z + d)` of a finitely supported kernel. -/
noncomputable def kernelOp (D : Finset (ℕ × ℕ)) (ρ : ℕ × ℕ → ℝ) (h : ℕ × ℕ → ℝ)
    (z : ℕ × ℕ) : ℝ :=
  ∑ d ∈ D, ρ d * h (z + d)

/-- Indicator of the box `[0, L] × [0, L]` in `ℕ × ℕ`. -/
noncomputable def boxIndicator (L : ℕ) (z : ℕ × ℕ) : ℝ :=
  if z.1 ≤ L ∧ z.2 ≤ L then 1 else 0

end KingmanSubadditive.Ulam


