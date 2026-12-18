-- Prove2me | Definitions.hex_a5.hex_9d.Def_NSWUGHard_EfronStein
-- name    : NSWUGHard_EfronStein
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:53.931524+00:00
-- url     : https://prove2.me/theorems/a59d2326-c796-5b2a-aa0c-e33d38c5467d
-- title:
--   Efron-Stein decomposition and the low-degree part
-- statement:
--   For $f:[q]_0^R\to\mathbb R$ ($[q]_0=\{0,\dots,q\}$, uniform measure), the Efron-Stein component of $f$ on $S\subseteq[R]$ is
--   $$f_S(y)=\sum_{T\subseteq S}(-1)^{|S\setminus T|}\,\mathbb E_x[f(x)\mid x_T=y_T],$$
--   the explicit form of the unique decomposition $f=\sum_S f_S$ of Definition 2.2 ($f_S$ depends only on the coordinates in $S$, and $\mathbb E_x[f_S(x)\mid x_{S'}=y_{S'}]=0$ whenever $S\not\subseteq S'$). The low-degree part is $f^{\le d}=\sum_{|S|\le d}f_S$. $\mathbb E_x$ is the uniform average over $[q]_0^R$.
-- source:
--   Vignesh Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture, arXiv:2605.27098v2, Definition 2.2, p. 8 (PDF 8)

import Mathlib

noncomputable section
open Classical

namespace NSWUGHard

/-- The domain `[q]_0^R = {0, 1, …, q}^R` of the functions of Section 2.5 (arXiv:2605.27098v2,
p. 8); coordinates are indexed by `Fin R` (the paper's `[R] = {1, …, R}`, shifted by one). -/
abbrev Cube (q R : ℕ) : Type := Fin R → Fin (q + 1)

/-- `E_x[f(x)]` with `x` uniform on `[q]_0^R` (Section 2.1, p. 7). -/
def cubeExp {q R : ℕ} (f : Cube q R → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card (Cube q R) : ℝ)

/-- The conditional expectation `E_x[f(x) | x_T = y_T]` under the uniform measure: the average of
`f` over the inputs agreeing with `y` on the coordinates in `T`. -/
def condExp {q R : ℕ} (f : Cube q R → ℝ) (T : Finset (Fin R)) (y : Cube q R) : ℝ :=
  (∑ x ∈ Finset.univ.filter (fun x : Cube q R => ∀ i ∈ T, x i = y i), f x) /
    ((Finset.univ.filter (fun x : Cube q R => ∀ i ∈ T, x i = y i)).card : ℝ)

/-- **Efron–Stein component** `f_S` (Definition 2.2, p. 8), written explicitly by
inclusion–exclusion over conditional expectations:
`f_S(y) = Σ_{T ⊆ S} (−1)^{|S∖T|} E_x[f(x) | x_T = y_T]`. These components satisfy (a) `f_S` depends
only on the coordinates in `S`, (b) `E_x[f_S(x) | x_{S'} = y_{S'}] = 0` whenever `S ⊄ S'`, and
`f = Σ_S f_S`; by the uniqueness quoted in Definition 2.2 they are the Efron–Stein
decomposition. -/
def esComp {q R : ℕ} (f : Cube q R → ℝ) (S : Finset (Fin R)) (y : Cube q R) : ℝ :=
  ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * condExp f T y

/-- `f^{≤d} = Σ_{|S| ≤ d} f_S` (Definition 2.2, p. 8). -/
def lowDegPart {q R : ℕ} (f : Cube q R → ℝ) (d : ℕ) : Cube q R → ℝ :=
  fun y => ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin R) => S.card ≤ d), esComp f S y

end NSWUGHard


