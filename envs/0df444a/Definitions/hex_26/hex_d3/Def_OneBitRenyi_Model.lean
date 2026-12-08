-- Prove2me | Definitions.hex_26.hex_d3.Def_OneBitRenyi_Model
-- name    : OneBitRenyi_Model
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:18:35.973694+00:00
-- url     : https://prove2.me/theorems/26d3a919-b627-59c8-a276-d61579e74900
-- title:
--   $G_{r,d}=\prod_{j=1}^rF_d^{(j)}$, the branch set $S=\bigsqcup_jS_j$, and the constants $M_{r,K}$, $a$, $b$, $\beta_r$, $\alpha_r$, $D_{r,K,C}$, $\delta_{r,K,C}$, $\gamma_{320}$
-- statement:
--   For integers $r,d$, $G_{r,d}=\prod_{j=1}^rF_d^{(j)}$ is the direct product of $r$ free groups of rank $d$, with generators $g_{j,i}$ ($g_{j,i}$ in factor $j$); generators of different factors commute. $S_j=\{g_{j,i}^{\pm1}:1\le i\le d\}$, $S=\bigsqcup_jS_j$, $K=|S|=2rd$ (Eq. (1)). Further
--
--   $$
--   M_{r,K}=\tfrac{r+1}{2r}K^2-K+1,\quad a=1+\tfrac{C^2}{K},\quad b=1+C,\quad \beta_r=\tfrac{2(r-1)}{r},\quad \alpha_r=\log4-\tfrac34\log3+\tfrac14\log\beta_r,
--   $$
--
--   $$
--   D_{r,K,C}=\log\frac{K^2}{M_{r,K}(1+C^2/K)^2},\qquad \delta_{r,K,C}=\min\Big\{D_{r,K,C},\ \alpha_r-2\log a,\ \tfrac34\log K+\tfrac14\log2-2\log b\Big\},
--   $$
--
--   $$
--   \gamma_{320}=\log\frac{320^4}{76481\,(370+1/100)^2}.
--   $$
--
--   **Formalization Note** $G_{r,d}$ is `Fin r → FreeGroup (Fin d)` with the pointwise group law. Branches are labelled by `Fin r × Fin d × Bool`, and $S_j$, $S$ are finsets of $G_{r,d}$. Indices are 0-based. The constants are real functions of real arguments, and the statements apply them at $K=2rd$.
-- source:
--   G. Zhen, C. Zhu, R. Chen, X. Wang, Almost One Bit Violation of Minimum-Output Rényi Entropy Additivity Simultaneously at All Orders, arXiv:2609.18747v1, Section 2.1, p. 4, Eqs. (1), (9); p. 11, Eq. (22); pp. 15–16, Eqs. (47)–(49); p. 5, Eq. (11)

import Mathlib

/-!
# The direct product `G_{r,d}` of free groups, its branch set `S = ⊔_j S_j`, and the constants
# `M_{r,K}`, `a`, `b`, `β_r`, `α_r`, `D_{r,K,C}`, `δ_{r,K,C}`, `γ_320`

arXiv:2609.18747v1, Section 2.1, p. 4, Eqs. (1), (9); Corollary 4.2, p. 11, Eq. (22);
Section 4.4, pp. 15–16, Eqs. (47)–(49); Corollary 2.2, p. 5, Eq. (11).

`G_{r,d} = ∏_{j=1}^r F_d^{(j)}` is `Fin r → FreeGroup (Fin d)` with the pointwise group law, so
generators of different factors commute. The generator `g_{j,i}` is `Pi.mulSingle j (of i)`.
The branches are indexed by `Fin r × Fin d × Bool` (`true` for `g_{j,i}`, `false` for `g_{j,i}⁻¹`);
`S_j = {g_{j,i}^{±1}}` and `S = ⊔_j S_j` are their images in `G_{r,d}` (the indexing map is injective,
so `|S| = K = 2rd`). Indices are 0-based. Every constant is a real function of real arguments;
`log` is the natural logarithm.
-/

namespace OneBitRenyi

noncomputable section

/-- `G_{r,d} = ∏_{j=1}^r F_d^{(j)}` (Eq. (1)). -/
abbrev G (r d : ℕ) := Fin r → FreeGroup (Fin d)

/-- Branch labels `(j, i, ε)`: `ε = true` is `g_{j,i}`, `ε = false` is `g_{j,i}⁻¹`. -/
abbrev Branch (r d : ℕ) := Fin r × Fin d × Bool

/-- The generator `g_{j,i}` of the `j`-th free factor (Eq. (1)). -/
def gen {r d : ℕ} (j : Fin r) (i : Fin d) : G r d := Pi.mulSingle j (FreeGroup.of i)

/-- The branch with label `(j, i, ε)`: `g_{j,i}` or `g_{j,i}⁻¹`. -/
def branch {r d : ℕ} (b : Branch r d) : G r d :=
  if b.2.2 then gen b.1 b.2.1 else (gen b.1 b.2.1)⁻¹

/-- `S_j = {g_{j,i}^{±1} : 1 ≤ i ≤ d}` (Eq. (1)). -/
def Sfac (r d : ℕ) (j : Fin r) : Finset (G r d) :=
  (Finset.univ.filter fun b : Branch r d => b.1 = j).image branch

/-- The branch set `S = ⊔_{j=1}^r S_j` (Eq. (1)). -/
def S (r d : ℕ) : Finset (G r d) := Finset.univ.image (branch (r := r) (d := d))

/-- `K = 2rd` (Eq. (1)). -/
def Kdim (r d : ℕ) : ℕ := 2 * r * d

/-- `M_{r,K} = ((r + 1)/(2r)) K² − K + 1` (Eq. (9)). -/
def Mrk (r K : ℝ) : ℝ := (r + 1) / (2 * r) * K ^ 2 - K + 1

/-- `a = 1 + C²/K` (Eq. (22)). -/
def aC (K C : ℝ) : ℝ := 1 + C ^ 2 / K

/-- `b = 1 + C` (Eq. (22)). -/
def bC (C : ℝ) : ℝ := 1 + C

/-- `β_r = 2(r − 1)/r` (Eq. (48)). -/
def betaR (r : ℝ) : ℝ := 2 * (r - 1) / r

/-- `α_r = log 4 − (3/4) log 3 + (1/4) log β_r` (Eq. (48)). -/
def alphaR (r : ℝ) : ℝ := Real.log 4 - 3 / 4 * Real.log 3 + 1 / 4 * Real.log (betaR r)

/-- The low-order certificate `D_{r,K,C} = log (K² / (M_{r,K} (1 + C²/K)²))` (Eq. (47)). -/
def Dcert (r K C : ℝ) : ℝ := Real.log (K ^ 2 / (Mrk r K * (1 + C ^ 2 / K) ^ 2))

/-- `δ_{r,K,C} = min {D_{r,K,C}, α_r − 2 log a, (3/4) log K + (1/4) log 2 − 2 log b}` (Eq. (49)). -/
def deltaCert (r K C : ℝ) : ℝ :=
  min (Dcert r K C)
    (min (alphaR r - 2 * Real.log (aC K C))
      (3 / 4 * Real.log K + 1 / 4 * Real.log 2 - 2 * Real.log (bC C)))

/-- `γ_320 = log (320⁴ / (76481 (370 + 1/100)²))` (Eq. (11)). -/
def gamma320 : ℝ := Real.log (320 ^ 4 / (76481 * (370 + 1 / 100) ^ 2))

end

end OneBitRenyi


