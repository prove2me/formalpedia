-- Prove2me | Definitions.hex_15.hex_52.Def_YuHalf_C2005
-- name    : YuHalf_C2005
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-13T03:11:23.570959+00:00
-- url     : https://prove2.me/theorems/15525ec6-8207-5e50-99f8-45fe3ff87346

import Mathlib.Data.Real.Basic

import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.SkewMonoidAlgebra.Single

import Mathlib.Tactic.Ring

import Mathlib.Tactic.Linarith

import Mathlib.Tactic.NormNum

import Mathlib.Tactic.Positivity

import Mathlib.Tactic.FieldSimp

import Mathlib.Tactic.GCongr

import Mathlib.Tactic.FunProp

import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Algebra.Group.Action.Equidecomp

import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.CategoryTheory.Abelian.NonPreadditive

import Mathlib.CategoryTheory.Localization.CalculusOfFractions.Preadditive

import Mathlib.Data.Finset.Empty

import Mathlib.Data.Finset.Range

import Mathlib.Data.Multiset.Basic

import Mathlib.Data.Nat.Cast.Basic

import Mathlib.Data.Nat.Cast.Defs

import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Data.PFunctor.Multivariate.M

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.MeasureTheory.Measure.MeasureSpace

import Mathlib.Order.Defs.PartialOrder

import Mathlib.Order.Interval.Finset.Basic

import Mathlib.Order.Interval.Set.Basic

import Mathlib.Order.Interval.Set.Defs

import Mathlib.SetTheory.Cardinal.Order

import Mathlib.Tactic.NormNum.BigOperators

import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Definitions.hex_0e.hex_ed.Def_YuHalf_C2002

import Definitions.hex_cf.hex_2e.Def_YuHalf_C2001

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Section 9 of (M): definitions (stage B, `13/25 ≤ |ρ| ≤ R_old`)

Definitions for the dimension induction of (M) Section 9 (`refs/M/qstability_below_one_v6.txt`, l. 2135-3263)
with the cells of (C) Proposition `induction` (`refs/check/corrections_and_improvements.tex`, l. 440-488: cell 0
starts at `r = 1.1139`). The cell data are those of `refs/check/programs/induction.py` (`ROWS`, `COEFS`), which are
authoritative; `COEFS` agree with (M) Table 3 (l. 3231-3263) and `ROWS` with (M) Table 2 (l. 2351-2376) except
`r₀` of cell 0.

Notation local to Section 9 lives in the namespace `QStab.Sec9`.

* `psi = D - 1` ((M) l. 2162), the splitting `G` ((M) (9.3)-(9.4), l. 2224-2229), the functions `N, M, R` of
  (M) Lemma 9.2(d) ((9.5)-(9.7), l. 2236-2244);
* correlations: `r = D(ρ)`, `s = √(1-ρ²) = r² - 1`, `δ = (1-ρ)/2`, `ρ = rhoOf r = √(1 - (r²-1)²)` ((M) (9.2));
* the cells (`Cell`, `cell : Fin 10 → Cell`), profiles `Phat`, `Bhat` ((M) (9.9)), the polynomial divided
  differences `A`, `C` ((M) (9.10)-(9.11)), the cap `bcap = b` ((M) (9.8)) and the domain `Ω` ((M) l. 2347);
* the pair quantities `D, S, w` of (M) (9.12) (`pairD`, `pairS`, `pairW`);
* the closure data `V₀, V₁, J₁` of (M) Lemma 9.9 (l. 2950-2956);
* active coordinates, sections, and the seven base functions of (M) Lemma 9.11 (l. 3058-3059).
-/

namespace QStab.Sec9

open Finset

/-! ## The splitting `G` ((M) Sec. 9.2) -/

/-- `L_G = 0.654` ((M) (9.3), l. 2224). -/
def LG : ℚ := 327 / 500

/-- `U_G = -0.24` ((M) (9.3)). -/
def UG : ℚ := -6 / 25

/-- `V_G = 0.113` ((M) (9.3)). -/
def VG : ℚ := 113 / 1000

/-- `g₀ = 2 L_G = 1.308` ((M) (9.3)). -/
def g0 : ℚ := 327 / 250

/-- `ψ(x) = D(x) - 1` ((M) l. 2162). -/
noncomputable def psi (x : ℝ) : ℝ := Spec.D x - 1

/-- `λ(h) = L_G + U_G h + V_G h²` ((M) (9.3)). -/
noncomputable def lam (h : ℝ) : ℝ := (LG : ℝ) + (UG : ℝ) * h + (VG : ℝ) * h ^ 2

/-- `h(p) = 2√(p(1-p)) = H(2p - 1)` ((M) l. 2226). -/
noncomputable def hfun (p : ℝ) : ℝ := 2 * Real.sqrt (p * (1 - p))

/-- The asymmetric splitting `G(p) = ψ(2p-1) (2p + hλ(h))/(1 + hλ(h))`, `h = h(p)` ((M) (9.4), l. 2227-2229).
Used for `p ∈ [0, 1]`. -/
noncomputable def G (p : ℝ) : ℝ :=
  psi (2 * p - 1) * ((2 * p + hfun p * lam (hfun p)) / (1 + hfun p * lam (hfun p)))

/-- `c(y) = √(1 - y²)` ((M) Lemma 9.2(d), l. 2236). -/
noncomputable def cy (y : ℝ) : ℝ := Real.sqrt (1 - y ^ 2)

/-- `h = 2yc` ((M) Lemma 9.2(d)). -/
noncomputable def hy (y : ℝ) : ℝ := 2 * y * cy y

/-- `η = (1 + hλ(h))⁻¹` ((M) Lemma 9.2(d)). -/
noncomputable def etay (y : ℝ) : ℝ := 1 / (1 + hy y * lam (hy y))

/-- `a = 1 - y/(1 + c)` ((M) Lemma 9.2(d)). -/
noncomputable def ay (y : ℝ) : ℝ := 1 - y / (1 + cy y)

/-- `N(y) = 2a(y + cλ(h))η` ((M) (9.5), l. 2237). -/
noncomputable def Nfun (y : ℝ) : ℝ := 2 * ay y * (y + cy y * lam (hy y)) * etay y

/-- `M(y) = η[-2 + 2L_G y/(1+c) - 4c²(U_G + 2V_G yc) + 2(y + cλ(h))/(1+c) + 4L_G cλ(h)]`
((M) (9.6), l. 2238-2243). -/
noncomputable def Mfun (y : ℝ) : ℝ :=
  etay y * (-2 + 2 * (LG : ℝ) * y / (1 + cy y) - 4 * cy y ^ 2 * ((UG : ℝ) + 2 * (VG : ℝ) * y * cy y) +
    2 * (y + cy y * lam (hy y)) / (1 + cy y) + 4 * (LG : ℝ) * cy y * lam (hy y))

/-- `R(y) = 2ca(c + yλ(h))η` ((M) (9.7), l. 2244). -/
noncomputable def Rfun (y : ℝ) : ℝ := 2 * cy y * ay y * (cy y + y * lam (hy y)) * etay y

/-! ## Correlation parameters ((M) (9.2), l. 2184-2196) -/

/-- `ρ(r) = √(1 - (r² - 1)²)`, the inverse of `ρ ↦ r = D(ρ)` on `[0, 1]`. -/
noncomputable def rhoOf (r : ℝ) : ℝ := Real.sqrt (1 - (r ^ 2 - 1) ^ 2)

/-! ## The cells ((M) Table 2 with (C) Proposition `induction`) -/

/-- A correlation cell ((M) Sec. 9.4, l. 2313-2321): the `r`-range `[r₀, r₁]`, the parameters `(α, Λ, μ)`, the
dyadic `δ`-range `[d₀, d₁]`, and the profile coefficients `10⁹ c_j` (`j = 1, …, 12`; `coef ⟨j-1, _⟩ = 10⁹ c_j`). -/
structure Cell where
  /-- left end of the `r`-range -/
  r0 : ℚ
  /-- right end of the `r`-range -/
  r1 : ℚ
  /-- `α` -/
  alpha : ℚ
  /-- `Λ` -/
  Lam : ℚ
  /-- `μ` -/
  mu : ℚ
  /-- left end of the `δ`-range -/
  d0 : ℚ
  /-- right end of the `δ`-range -/
  d1 : ℚ
  /-- `coef ⟨j - 1, _⟩ = 10⁹ c_j` for `j = 1, …, 12` -/
  coef : Fin 12 → ℤ

/-- Cell 0: `induction.py` `ROWS[0]` = ('1.1139', '1.1270', '.681', '1.091', '.20414', '15/1024', '77/4096'),
`COEFS[0]` ((C) l. 444: `r₀ = 1.1139`). -/
def cell0 : Cell where
  r0 := 11139 / 10000
  r1 := 11270 / 10000
  alpha := 681 / 1000
  Lam := 1091 / 1000
  mu := 20414 / 100000
  d0 := 15 / 1024
  d1 := 77 / 4096
  coef := ![264670981, 228606882, -5719068, 89920525, 1152315223, -812498686, -3429772965, 4540961293,
    4303981751, -6904162262, -1667199233, 3615317480]

/-- Cell 1: `ROWS[1]` = ('1.1270', '1.1550', '.667', '1.127', '.20498', '19/1024', '59/2048'), `COEFS[1]`. -/
def cell1 : Cell where
  r0 := 11270 / 10000
  r1 := 11550 / 10000
  alpha := 667 / 1000
  Lam := 1127 / 1000
  mu := 20498 / 100000
  d0 := 19 / 1024
  d1 := 59 / 2048
  coef := ![285332075, 224439952, 48108221, 230688361, 757734549, -1066550367, -2141352413, 4407304257,
    2720213240, -6302691559, -964876438, 3291007765]

/-- Cell 2: `ROWS[2]` = ('1.1550', '1.2000', '.634', '1.248', '.20755', '117/4096', '209/4096'), `COEFS[2]`. -/
def cell2 : Cell where
  r0 := 11550 / 10000
  r1 := 12000 / 10000
  alpha := 634 / 1000
  Lam := 1248 / 1000
  mu := 20755 / 100000
  d0 := 117 / 4096
  d1 := 209 / 4096
  coef := ![328079478, 204663299, 145262260, 710739422, 57069301, -2495675384, 366988746, 6137658204,
    -675712181, -6926286156, 670919798, 3251353580]

/-- Cell 3: `ROWS[3]` = ('1.2000', '1.2600', '.609', '1.227', '.20877', '13/256', '391/4096'), `COEFS[3]`. -/
def cell3 : Cell where
  r0 := 12000 / 10000
  r1 := 12600 / 10000
  alpha := 609 / 1000
  Lam := 1227 / 1000
  mu := 20877 / 100000
  d0 := 13 / 256
  d1 := 391 / 4096
  coef := ![408490111, 258943480, 145052956, 552585619, 188894730, -1676807553, 484719146, 4652531082,
    -1143338639, -5626654164, 1096119584, 2912417237]

/-- Cell 4: `ROWS[4]` = ('1.2600', '1.3050', '.577', '1.226', '.20991', '195/2048', '37/256'), `COEFS[4]`. -/
def cell4 : Cell where
  r0 := 12600 / 10000
  r1 := 13050 / 10000
  alpha := 577 / 1000
  Lam := 1226 / 1000
  mu := 20991 / 100000
  d0 := 195 / 2048
  d1 := 37 / 256
  coef := ![480803907, 341086560, 248731597, 429456150, -138236335, -1066535258, 1865641547, 3921619034,
    -3254130389, -5472990391, 2398894516, 3273669600]

/-- Cell 5: `ROWS[5]` = ('1.3050', '1.3330', '.559', '1.207', '.21050', '591/4096', '759/4096'), `COEFS[5]`. -/
def cell5 : Cell where
  r0 := 13050 / 10000
  r1 := 13330 / 10000
  alpha := 559 / 1000
  Lam := 1207 / 1000
  mu := 21050 / 100000
  d0 := 591 / 4096
  d1 := 759 / 4096
  coef := ![527048118, 399019768, 352504423, 420696519, -438787892, -909118217, 2926976775, 3903778879,
    -4732003696, -5733790294, 3317057392, 3658212902]

/-- Cell 6: `ROWS[6]` = ('1.3330', '1.3500', '.538', '1.218', '.21128', '379/2048', '221/1024'), `COEFS[6]`. -/
def cell6 : Cell where
  r0 := 13330 / 10000
  r1 := 13500 / 10000
  alpha := 538 / 1000
  Lam := 1218 / 1000
  mu := 21128 / 100000
  d0 := 379 / 2048
  d1 := 221 / 1024
  coef := ![552295655, 432433998, 383845433, 370082405, -406372575, -479870138, 2968547181, 2978238071,
    -4895357858, -4816778242, 3552162501, 3436627211]

/-- Cell 7: `ROWS[7]` = ('1.3500', '1.3560', '.524', '1.227', '.21161', '883/4096', '933/4096'), `COEFS[7]`. -/
def cell7 : Cell where
  r0 := 13500 / 10000
  r1 := 13560 / 10000
  alpha := 524 / 1000
  Lam := 1227 / 1000
  mu := 21161 / 100000
  d0 := 883 / 4096
  d1 := 933 / 4096
  coef := ![564695852, 449919573, 392577756, 346962528, -300565912, -213264491, 2694153254, 2290986335,
    -4537947575, -3981628016, 3438529936, 3113854368]

/-- Cell 8: `ROWS[8]` = ('1.3560', '1.3610', '.519', '1.229', '.21160', '233/1024', '977/4096'), `COEFS[8]`. -/
def cell8 : Cell where
  r0 := 13560 / 10000
  r1 := 13610 / 10000
  alpha := 519 / 1000
  Lam := 1229 / 1000
  mu := 21160 / 100000
  d0 := 233 / 1024
  d1 := 977 / 4096
  coef := ![570057005, 456345581, 393192664, 336942586, -247489835, -106651842, 2548375382, 2007949555,
    -4352099493, -3635024282, 3376964421, 2981241909]

/-- Cell 9: `ROWS[9]` = ('1.3610', '1.3635', '.515', '1.231', '.21156', '61/256', '125/512'), `COEFS[9]`. -/
def cell9 : Cell where
  r0 := 13610 / 10000
  r1 := 13635 / 10000
  alpha := 515 / 1000
  Lam := 1231 / 1000
  mu := 21156 / 100000
  d0 := 61 / 256
  d1 := 125 / 512
  coef := ![573657000, 461015649, 394068223, 334003193, -201710554, -47723910, 2418076060, 1842081436,
    -4184364350, -3417715265, 3319712332, 2897080115]

/-- The ten cells. -/
def cell : Fin 10 → Cell :=
  ![cell0, cell1, cell2, cell3, cell4, cell5, cell6, cell7, cell8, cell9]

/-- `ρ` belongs to the cell `c`: `0 < ρ < 1` and `r = D(ρ) ∈ [r₀, r₁]` ((M) Prop. 9.6, l. 2425). -/
def InCell (c : Cell) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ρ < 1 ∧ (c.r0 : ℝ) ≤ Spec.D ρ ∧ Spec.D ρ ≤ (c.r1 : ℝ)

/-! ## Profiles and their divided differences ((M) (9.9)-(9.11)) -/

/-- `P̂(m) = 1 + Σ_{j=1}^{12} c_j m^j` ((M) (9.9), l. 2318). -/
noncomputable def Phat (c : Cell) (m : ℝ) : ℝ :=
  1 + ∑ j : Fin 12, ((c.coef j : ℝ) / 10 ^ 9) * m ^ (j.val + 1)

/-- `B̂(m) = (1 - m²) P̂(m)` ((M) (9.9)). -/
noncomputable def Bhat (c : Cell) (m : ℝ) : ℝ := (1 - m ^ 2) * Phat c m

/-- The coefficients of `P̂`: `c₀ = 1`, `c_j = coef(j-1)/10⁹` for `1 ≤ j ≤ 12`, `0` otherwise. -/
def pcoef (c : Cell) (j : ℕ) : ℚ :=
  if j = 0 then 1 else if h : j ≤ 12 then (c.coef ⟨j - 1, by omega⟩ : ℚ) / 10 ^ 9 else 0

/-- The power coefficients `b_k = c_k - c_{k-2}` of `B̂(m) = Σ_{k=0}^{14} b_k m^k`. -/
def bcoef (c : Cell) (k : ℕ) : ℚ :=
  pcoef c k - if 2 ≤ k then pcoef c (k - 2) else 0

/-- `Σ_{k=0}^{n} b_k m^k`. -/
noncomputable def polyEval (b : ℕ → ℝ) (n : ℕ) (m : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), b k * m ^ k

/-- The polynomial `C` of (M) (9.11), l. 2340-2342, for `B̂ = Σ_{k ≤ n} b_k m^k`:
`C = Σ_k b_k Σ_{1 ≤ j ≤ k, j odd} binom(k, j) m^{k-j} x^{j-1}`
(`= (B̂(m+x) - B̂(m-x))/(2x)` for `x ≠ 0`; used also at `x = 0`). -/
noncomputable def ddC (b : ℕ → ℝ) (n : ℕ) (m x : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), b k * ∑ j ∈ range (k + 1),
    if j % 2 = 1 then (k.choose j : ℝ) * m ^ (k - j) * x ^ (j - 1) else 0

/-- The polynomial `A` of (M) (9.11): `A = -Σ_k b_k Σ_{2 ≤ j ≤ k, j even} binom(k, j) m^{k-j} x^{j-2}`
(`= (2B̂(m) - B̂(m+x) - B̂(m-x))/(2x²)` for `x ≠ 0`; used also at `x = 0`). -/
noncomputable def ddA (b : ℕ → ℝ) (n : ℕ) (m x : ℝ) : ℝ :=
  -∑ k ∈ range (n + 1), b k * ∑ j ∈ range (k + 1),
    if 2 ≤ j ∧ j % 2 = 0 then (k.choose j : ℝ) * m ^ (k - j) * x ^ (j - 2) else 0

/-- `C` for the profile of the cell `c`. -/
noncomputable def Cc (c : Cell) (m x : ℝ) : ℝ := ddC (fun k => (bcoef c k : ℝ)) 14 m x

/-- `A` for the profile of the cell `c`. -/
noncomputable def Ac (c : Cell) (m x : ℝ) : ℝ := ddA (fun k => (bcoef c k : ℝ)) 14 m x

/-- The cap `b(m) = min{3/8, 9/16 - |m|/2, 1 - |m|}` ((M) (9.8), l. 2290-2292). -/
noncomputable def bcap (m : ℝ) : ℝ := min (min (3 / 8) (9 / 16 - |m| / 2)) (1 - |m|)

/-- The domain `Ω = {(m, x) : -1 ≤ m ≤ 1, 0 ≤ x ≤ b(m)}` ((M) l. 2347-2348). -/
def InOmega (m x : ℝ) : Prop := -1 ≤ m ∧ m ≤ 1 ∧ 0 ≤ x ∧ x ≤ bcap m

/-! ## Closure data ((M) (9.14) and Lemma 9.9) -/

/-- The left side of (M) (9.14): `A [B̂(m) + (2α - 1) x C + (Λ - 1) x² A]`. -/
noncomputable def closureLHS (c : Cell) (m x : ℝ) : ℝ :=
  Ac c m x * (Bhat c m + (2 * (c.alpha : ℝ) - 1) * x * Cc c m x + ((c.Lam : ℝ) - 1) * x ^ 2 * Ac c m x)

/-- The right side of (M) (9.14): `μ (1 + r)² (1 - ((r - 1)/L_G) C)²`. -/
noncomputable def closureRHS (c : Cell) (r m x : ℝ) : ℝ :=
  (c.mu : ℝ) * (1 + r) ^ 2 * (1 - (r - 1) / (LG : ℝ) * Cc c m x) ^ 2

/-- `V_i = μ(1 + r_i)²(1 - k_i C)² - A[B̂ + (2α - 1)xC + (Λ - 1)x²A]` at `r = r_i` ((M) Lemma 9.9,
l. 2953): `Vend c r m x = closureRHS c r m x - closureLHS c m x`. -/
noncomputable def Vend (c : Cell) (r m x : ℝ) : ℝ := closureRHS c r m x - closureLHS c m x

/-- `J₁ = 1 - k₁ C`, `k₁ = (r₁ - 1)/L_G` ((M) Lemma 9.9, l. 2955). -/
noncomputable def J1 (c : Cell) (m x : ℝ) : ℝ := 1 - ((c.r1 : ℝ) - 1) / (LG : ℝ) * Cc c m x

/-! ## The pair quantities ((M) (9.12), l. 2379-2383) -/

/-- `D = (G(p_δ) + G(p_{1-δ}) - G(p₀) - G(p₁))/2`, `p_t = p₀ + t(p₁ - p₀)`. -/
noncomputable def pairD (δ p0 p1 : ℝ) : ℝ :=
  (G (p0 + δ * (p1 - p0)) + G (p0 + (1 - δ) * (p1 - p0)) - G p0 - G p1) / 2

/-- `S = αG(p₁) + (1 - α)G(p₀)`. -/
noncomputable def pairS (α p0 p1 : ℝ) : ℝ := α * G p1 + (1 - α) * G p0

/-- `w = z - (G(p₁) - G(p₀))/g₀`, `z = p₁ - p₀`. -/
noncomputable def pairW (p0 p1 : ℝ) : ℝ := (p1 - p0) - (G p1 - G p0) / (g0 : ℝ)

/-! ## Active coordinates and sections ((M) Sec. 9.3) -/

section Cube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coordinate `i` is active for `f` (`f` depends on `x_i`) ((M) l. 2286). -/
def IsActive (f : (ι → Bool) → ℝ) (i : ι) : Prop :=
  ∃ x, f (Function.update x i true) ≠ f (Function.update x i false)

open Classical in
/-- The set of active coordinates of `f`. -/
noncomputable def activeSet (f : (ι → Bool) → ℝ) : Finset ι :=
  Finset.univ.filter (IsActive f)

/-- `f` is constant. -/
def IsConst (f : (ι → Bool) → ℝ) : Prop := ∀ x y, f x = f y

/-- The section `f₊ = f|_{x_i = 1}` (as a function on the whole cube, independent of `x_i`). -/
def secPlus (i : ι) (f : (ι → Bool) → ℝ) : (ι → Bool) → ℝ := fun x => f (Function.update x i true)

/-- The section `f₋ = f|_{x_i = -1}` (as a function on the whole cube, independent of `x_i`). -/
def secMinus (i : ι) (f : (ι → Bool) → ℝ) : (ι → Bool) → ℝ := fun x => f (Function.update x i false)

end Cube

/-! ## The base functions of (M) Lemma 9.11 (l. 3058-3059) -/

/-- Binary code of a point of `{-1,1}³` (`-1 ↦ 0`, `1 ↦ 1`, coordinate `k` is bit `k`), as in `induction.py`. -/
def code3 (x : Fin 3 → Bool) : ℕ :=
  (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0)

/-- The positive sets of the seven base functions (`induction.py`, l. 354-356): `{7}`, `{7,6}`, `{7,6,5}`, their
duals `{1,…,7}`, `{2,…,7}`, `{3,…,7}`, and majority `{3,5,6,7}`. -/
def baseSets : Fin 7 → Finset ℕ :=
  ![{7}, {7, 6}, {7, 6, 5}, {1, 2, 3, 4, 5, 6, 7}, {2, 3, 4, 5, 6, 7}, {3, 4, 5, 6, 7}, {3, 5, 6, 7}]

/-- The Boolean function on `{-1,1}³` with positive set `S` (in binary coding). -/
def baseFun (S : Finset ℕ) : (Fin 3 → Bool) → ℝ := fun x => if code3 x ∈ S then 1 else -1

end QStab.Sec9

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuHalf.Profile.IsoHelpers`: Analytical & Ball-Arithmetic Helpers for `IsoProfile`
-/

namespace YuHalf.Profile.IsoHelpers

open Classical
open YuHalf.Cert
open YuHalf.Cert.ProfileEval

noncomputable section

/-! ## 1. Elementary `Ball96` Helpers -/

theorem Bin_mid (a : B) : Bin a a.mid := by
  unfold Bin B.rad
  rw [sub_self, abs_zero]
  positivity

theorem Bmem_mid_of_rad_zero {a : B} : Bmem a a.mid :=
  Bmem_of_Bin (Bin_mid a)

theorem lbOf_mk_zero (m : Nat) (ok1 ok2 : Bool) :
    (⟨m, 0, ok1⟩ : B).lbOf = (⟨m, 0, ok2⟩ : B).mid := by
  unfold B.lbOf B.mid B.rad
  simp

theorem ubOf_mk_zero (m : Nat) (ok1 ok2 : Bool) :
    (⟨m, 0, ok1⟩ : B).ubOf = (⟨m, 0, ok2⟩ : B).mid := by
  unfold B.ubOf B.mid B.rad
  simp

theorem lbOf_mk_zero_of_R_zero (e : B) (hR : e.R = 0) (ok1 : Bool) :
    (⟨e.M, 0, ok1⟩ : B).lbOf = e.mid := by
  rcases e with ⟨m, r, ok2⟩
  dsimp only [] at hR
  subst hR
  exact lbOf_mk_zero m ok1 ok2

theorem ubOf_mk_zero_of_R_zero (e : B) (hR : e.R = 0) (ok1 : Bool) :
    (⟨e.M, 0, ok1⟩ : B).ubOf = e.mid := by
  rcases e with ⟨m, r, ok2⟩
  dsimp only [] at hR
  subst hR
  exact ubOf_mk_zero m ok1 ok2

theorem eq_mid_of_Bin_rad_zero {a : B} {x : ℝ} (hR : a.R = 0) (hx : Bin a x) : x = a.mid := by
  unfold Bin B.rad at hx
  rw [hR, Nat.cast_zero, zero_div, abs_nonpos_iff, sub_eq_zero] at hx
  exact hx

theorem Bmem_hull_left' {a b : B} {x : ℝ} (ha : Bmem a x) : Bmem (B.hull a b) x :=
  Bmem_hull_left ha (fun _ => ⟨b.mid, Bin_mid b⟩)

theorem Bmem_hull_right' {a b : B} {x : ℝ} (hb : Bmem b x) : Bmem (B.hull a b) x :=
  Bmem_hull (Bmem_of_Bin (Bin_mid a)) hb ⟨min_le_right _ _, le_max_right _ _⟩

theorem Bmem_mergeB_right {cur nxt : B} {x : ℝ} (hnxt : Bmem nxt x) :
    Bmem (mergeB cur nxt) x := by
  unfold mergeB
  cases cur.ok
  · exact hnxt
  · exact Bmem_hull_right' hnxt

theorem Bmem_mergeB_left {cur nxt : B} {x : ℝ} (hcur_ok : cur.ok = true) (hcur : Bmem cur x) :
    Bmem (mergeB cur nxt) x := by
  unfold mergeB
  rw [hcur_ok]
  exact Bmem_hull_left' hcur

theorem le_false_of_rad_zero {a b : B} {x y : ℝ}
    (ha_ok : a.ok = true) (hb_ok : b.ok = true)
    (ha_R : a.R = 0) (hb_R : b.R = 0)
    (hx : Bmem a x) (hy : Bmem b y)
    (hle : B.le a b = false) : y < x := by
  have hxa := eq_mid_of_Bin_rad_zero ha_R (hx ha_ok)
  have hyb := eq_mid_of_Bin_rad_zero hb_R (hy hb_ok)
  unfold B.le at hle
  rw [ha_ok, hb_ok, ha_R, hb_R] at hle
  simp only [band, Nat.add_eq, Nat.add_zero] at hle
  have hltM : b.M < a.M := by
    cases hblt : Nat.blt b.M a.M
    · rw [hblt, bsel_false] at hle; cases hle
    · exact Eq.mp Nat.blt_eq hblt
  rw [hxa, hyb]
  unfold B.mid
  have hltR : (b.M : ℝ) < (a.M : ℝ) := by exact_mod_cast hltM
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  exact div_lt_div_of_pos_right (by linarith) hS

theorem lt_false_of_rad_zero {a b : B} {x y : ℝ}
    (ha_ok : a.ok = true) (hb_ok : b.ok = true)
    (ha_R : a.R = 0) (hb_R : b.R = 0)
    (hx : Bmem a x) (hy : Bmem b y)
    (hlt : B.lt a b = false) : y ≤ x := by
  have hxa := eq_mid_of_Bin_rad_zero ha_R (hx ha_ok)
  have hyb := eq_mid_of_Bin_rad_zero hb_R (hy hb_ok)
  unfold B.lt at hlt
  rw [ha_ok, hb_ok, ha_R, hb_R] at hlt
  simp only [band, Nat.add_eq, Nat.add_zero] at hlt
  have hleM : b.M ≤ a.M := by
    refine Nat.le_of_not_lt (fun h => ?_)
    have hbtrue : Nat.blt a.M b.M = true := Nat.blt_eq.mpr h
    rw [hbtrue] at hlt
    cases hlt
  rw [hxa, hyb]
  unfold B.mid
  have hleR : (b.M : ℝ) ≤ (a.M : ℝ) := by exact_mod_cast hleM
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  exact div_le_div_of_nonneg_right (by linarith) hS.le

theorem le_true_of_ubOf_le_lbOf {a b : B}
    (ha_ok : a.ok = true) (hb_ok : b.ok = true)
    (hle : a.ubOf ≤ b.lbOf) : B.le a b = true := by
  unfold B.ubOf B.lbOf B.mid B.rad at hle
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hscaled : (a.M : ℝ) + a.R + b.R ≤ (b.M : ℝ) := by
    have h1 : (((a.M : ℝ) - 2 ^ 192) + a.R) / 2 ^ 96 ≤ (((b.M : ℝ) - 2 ^ 192) - b.R) / 2 ^ 96 := by
      linarith
    have h2 := (div_le_div_iff_of_pos_right hS).mp h1
    linarith
  have hnat : a.M + (a.R + b.R) ≤ b.M := by
    have : (a.M : ℝ) + ((a.R : ℝ) + b.R) ≤ b.M := by linarith
    exact_mod_cast this
  unfold B.le
  rw [ha_ok, hb_ok]
  simp only [band, Nat.add_eq]
  cases hblt : Nat.blt b.M (a.M + (a.R + b.R))
  · rfl
  · exfalso
    exact Nat.not_lt_of_ge hnat (Eq.mp Nat.blt_eq hblt)

theorem sub_one_rad_zero {p0 : B} {x : ℝ}
    (hok : p0.ok = true) (hR : p0.R = 0) (hx : Bmem p0 x) (hx1 : x ≤ 1) :
    (B.sub B.one p0).ok = true ∧ (B.sub B.one p0).R = 0 := by
  have hxm := eq_mid_of_Bin_rad_zero hR (hx hok)
  rw [hxm] at hx1
  unfold B.mid at hx1
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hMle : (p0.M : ℝ) ≤ 2 ^ 192 + 2 ^ 96 := by
    have := (div_le_iff₀ hS).mp hx1
    linarith
  have hMnat : p0.M ≤ 2 ^ 192 + 2 ^ 96 := by exact_mod_cast hMle
  have hcO : B.cO = 2 ^ 192 := by unfold B.cO; norm_num
  have hcO2 : B.cO2 = 2 * 2 ^ 192 := by unfold B.cO2; norm_num
  have hcS : B.cS = 2 ^ 96 := by unfold B.cS; norm_num
  constructor
  · unfold B.sub B.subR B.addR B.one
    rw [hok]
    rfl
  · unfold B.sub B.subR B.addR B.negR B.one
    rw [hR, hcO, hcO2, hcS]
    simp only [Nat.add_eq, Nat.sub_eq]
    omega

theorem Bmem_padRadius {poly : B} {okDom : Bool} {pad : Nat} {x y : ℝ}
    (hpoly : Bmem poly y)
    (herr : okDom = true → poly.ok = true → |x - y| ≤ (pad : ℝ) / 2 ^ 96) :
    Bmem ⟨poly.M, Nat.add poly.R pad, band okDom poly.ok⟩ x := by
  intro hok
  obtain ⟨hdom, hp_ok⟩ := band_eq_true_iff.mp hok
  have hy : |y - poly.mid| ≤ poly.rad := hpoly hp_ok
  have hxy := herr hdom hp_ok
  unfold Bin B.mid B.rad at hy ⊢
  simp only [Nat.add_eq, Nat.cast_add]
  calc |x - ((poly.M : ℝ) - 2 ^ 192) / 2 ^ 96|
      = |(x - y) + (y - ((poly.M : ℝ) - 2 ^ 192) / 2 ^ 96)| := by congr 1; ring
    _ ≤ |x - y| + |y - ((poly.M : ℝ) - 2 ^ 192) / 2 ^ 96| := abs_add_le _ _
    _ ≤ (pad : ℝ) / 2 ^ 96 + (poly.R : ℝ) / 2 ^ 96 := add_le_add hxy hy
    _ = ((poly.R : ℝ) + (pad : ℝ)) / 2 ^ 96 := by ring

/-! ## 2. Monotonicity on `[a, b]` with Non-Negative Derivative Outside a Finite Set -/

theorem le_of_hasDerivAt_nonneg_off_finset (K : Finset ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, x ∉ K → ∃ d : ℝ, HasDerivAt f d x ∧ 0 ≤ d) :
    f a ≤ f b := by
  induction K using Finset.induction generalizing a b with
  | empty =>
    rcases hab.eq_or_lt with rfl | hlt
    · exact le_rfl
    · choose f' hf' hd using fun x (hx : x ∈ Set.Ioo a b) =>
        hderiv x hx (Finset.notMem_empty x)
      let g : ℝ → ℝ := fun x => if hx : x ∈ Set.Ioo a b then f' x hx else 0
      have hg : ∀ x ∈ Set.Ioo a b, HasDerivAt f (g x) x := by
        intro x hx
        simp only [g, dif_pos hx]
        exact hf' x hx
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f g hlt hcont hg
      have hgc : 0 ≤ g c := by simp only [g, dif_pos hc]; exact hd c hc
      rw [hslope, le_div_iff₀ (sub_pos.mpr hlt), zero_mul] at hgc
      linarith
  | @insert p K hp ih =>
    by_cases hpab : p ∈ Set.Ioo a b
    · have h1 : f a ≤ f p := ih hpab.1.le
        (hcont.mono (Set.Icc_subset_Icc_right hpab.2.le))
        (fun x hx hxK => hderiv x ⟨hx.1, hx.2.trans hpab.2⟩
          (fun hm => by rcases Finset.mem_insert.mp hm with rfl | h; exact hx.2.ne rfl; exact hxK h))
      have h2 : f p ≤ f b := ih hpab.2.le
        (hcont.mono (Set.Icc_subset_Icc_left hpab.1.le))
        (fun x hx hxK => hderiv x ⟨hpab.1.trans hx.1, hx.2⟩
          (fun hm => by rcases Finset.mem_insert.mp hm with rfl | h; exact hx.1.ne' rfl; exact hxK h))
      exact h1.trans h2
    · exact ih hab hcont (fun x hx hxK =>
        hderiv x hx (fun hm => by
          rcases Finset.mem_insert.mp hm with rfl | h
          · exact hpab hx
          · exact hxK h))

theorem monotoneOn_Icc_of_hasDerivAt_nonneg_off_finset (K : Finset ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, x ∉ K → ∃ d : ℝ, HasDerivAt f d x ∧ 0 ≤ d) :
    MonotoneOn f (Set.Icc a b) := by
  intro x hx y hy hxy
  exact le_of_hasDerivAt_nonneg_off_finset K hxy
    (hcont.mono (Set.Icc_subset_Icc hx.1 hy.2))
    (fun z hz hzK => hderiv z ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩ hzK)

/-! ## 3. Alternating Taylor Series & Soundness of `expNeg32` and `erfInt32` -/

noncomputable def expPartSum (n : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (-u) ^ j / (j.factorial : ℝ)

theorem hasDerivAt_expPartSum (n : ℕ) (u : ℝ) :
    HasDerivAt (expPartSum (n + 1)) (-expPartSum n u) u := by
  induction n with
  | zero =>
    have hfn : expPartSum 1 = fun _ : ℝ => (1 : ℝ) := by
      ext x; simp [expPartSum]
    have hrhs : -expPartSum 0 u = 0 := by simp [expPartSum]
    rw [hfn, hrhs]
    exact hasDerivAt_const u (1 : ℝ)
  | succ k ih =>
    have hfn : expPartSum (k + 2) =
        fun x : ℝ => expPartSum (k + 1) x + (-x) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      ext x; unfold expPartSum; exact Finset.sum_range_succ _ (k + 1)
    have hrhs : -expPartSum (k + 1) u =
        -expPartSum k u + -((-u) ^ k / (k.factorial : ℝ)) := by
      unfold expPartSum; rw [Finset.sum_range_succ]; ring
    rw [hfn, hrhs]
    refine ih.add ?_
    have h1 : HasDerivAt (fun x : ℝ => -x) (-1) u := (hasDerivAt_id u).neg
    have h2 : HasDerivAt (fun x : ℝ => (-x) ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * (-u) ^ k * (-1)) u :=
      h1.pow (k + 1)
    refine (h2.div_const (((k + 1).factorial : ℝ))).congr_deriv ?_
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp [hne]

theorem abs_exp_neg_sub_expPartSum_le (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    |Real.exp (-u) - expPartSum n u| ≤ u ^ n / (n.factorial : ℝ) := by
  induction n generalizing u with
  | zero =>
    simp only [expPartSum, Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith)
  | succ k ih =>
    let R : ℝ → ℝ := fun x => Real.exp (-x) - expPartSum (k + 1) x
    have hR0 : R 0 = 0 := by
      simp [R, expPartSum, Finset.sum_range_succ']
    have hR_deriv : ∀ x : ℝ, HasDerivAt R (-(Real.exp (-x) - expPartSum k x)) x := by
      intro x
      have he : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-x)) x :=
        ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg).congr_deriv (by ring)
      exact (he.sub (hasDerivAt_expPartSum k x)).congr_deriv (by ring)
    let Bnd : ℝ → ℝ := fun x => x ^ (k + 1) / ((k + 1).factorial : ℝ)
    have hB0 : Bnd 0 = 0 := by simp [Bnd]
    have hB_deriv : ∀ x : ℝ, HasDerivAt Bnd (x ^ k / (k.factorial : ℝ)) x := by
      intro x
      have hp : HasDerivAt (fun z : ℝ => z ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * x ^ k) x := by
        simpa using hasDerivAt_pow (k + 1) x
      refine (hp.div_const (((k + 1).factorial : ℝ))).congr_deriv ?_
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      field_simp [hne]
    have hpos : 0 ≤ Bnd u - R u := by
      let fp : ℝ → ℝ := fun x => Bnd x - R x
      have hfp_deriv : ∀ x : ℝ, HasDerivAt fp
          (x ^ k / (k.factorial : ℝ) + (Real.exp (-x) - expPartSum k x)) x :=
        fun x => ((hB_deriv x).sub (hR_deriv x)).congr_deriv (by ring)
      have h0 : fp 0 = 0 := by simp [fp, hB0, hR0]
      have hle := le_of_hasDerivAt_nonneg_off_finset ∅ hu
        (fun x _ => (hfp_deriv x).continuousAt.continuousWithinAt)
        (fun x hx _ => ⟨_, hfp_deriv x, by have hih := (abs_le.mp (ih hx.1.le)).1; linarith⟩)
      dsimp only [fp] at h0 hle
      linarith
    have hneg : 0 ≤ Bnd u + R u := by
      let fm : ℝ → ℝ := fun x => Bnd x + R x
      have hfm_deriv : ∀ x : ℝ, HasDerivAt fm
          (x ^ k / (k.factorial : ℝ) - (Real.exp (-x) - expPartSum k x)) x :=
        fun x => ((hB_deriv x).add (hR_deriv x)).congr_deriv (by ring)
      have h0 : fm 0 = 0 := by simp [fm, hB0, hR0]
      have hle := le_of_hasDerivAt_nonneg_off_finset ∅ hu
        (fun x _ => (hfm_deriv x).continuousAt.continuousWithinAt)
        (fun x hx _ => ⟨_, hfm_deriv x, by have hih := (abs_le.mp (ih hx.1.le)).2; linarith⟩)
      dsimp only [fm] at h0 hle
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩

noncomputable def expTail (u : ℝ) (k m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), (-u) ^ j * (k.factorial : ℝ) / ((k + j).factorial : ℝ)

theorem expTail_zero_right (u : ℝ) (k : ℕ) : expTail u k 0 = 1 := by
  unfold expTail
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, add_zero]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne')

theorem expTail_zero_left (u : ℝ) (m : ℕ) : expTail u 0 m = expPartSum (m + 1) u := by
  unfold expTail expPartSum
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp

theorem expTail_step (u : ℝ) (k m : ℕ) :
    1 - (u * ((k + 1 : ℝ)⁻¹)) * expTail u (k + 1) m = expTail u k (m + 1) := by
  unfold expTail
  have h0term : (-u) ^ 0 * (k.factorial : ℝ) / ((k + 0).factorial : ℝ) = 1 := by
    simp only [pow_zero, one_mul, add_zero]
    exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne')
  rw [Finset.sum_range_succ' _ (m + 1), h0term, Finset.mul_sum]
  have hsum : ∑ x ∈ Finset.range (m + 1),
      u * (k + 1 : ℝ)⁻¹ * ((-u) ^ x * ((k + 1).factorial : ℝ) / ((k + 1 + x).factorial : ℝ)) =
      -∑ x ∈ Finset.range (m + 1),
        (-u) ^ (x + 1) * (k.factorial : ℝ) / ((k + (x + 1)).factorial : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    have hadd : k + 1 + j = k + (j + 1) := by omega
    rw [hadd, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    push_cast
    field_simp [hk1]
  rw [hsum]
  ring

def brecLoop {α : Type} (step : Nat → α → α) : Nat → α → α
  | 0, acc => acc
  | k + 1, acc => brecLoop step k (step k acc)

theorem brecLoop_zero {α : Type} (step : Nat → α → α) (acc : α) :
    brecLoop step 0 acc = acc := rfl

theorem brecLoop_succ {α : Type} (step : Nat → α → α) (k : Nat) (acc : α) :
    brecLoop step (k + 1) acc = brecLoop step k (step k acc) := rfl

private theorem expNegHorner_eq_brecLoop (u : B) (t : Nat) (acc : B) :
    expNegHorner u t acc =
      brecLoop (fun k a => B.sub B.one (B.mul (B.mul u (invIntB k)) a)) t acc := by
  have hf : expNegHorner._f u =
      brecLoop._f (fun k a => B.sub B.one (B.mul (B.mul u (invIntB k)) a)) := by
    funext x f a; cases x <;> rfl
  delta expNegHorner brecLoop
  rw [hf]

theorem expNegHorner_zero (u acc : B) : expNegHorner u 0 acc = acc := rfl

theorem expNegHorner_succ (u : B) (k : Nat) (acc : B) :
    expNegHorner u (k + 1) acc =
      expNegHorner u k (B.sub B.one (B.mul (B.mul u (invIntB k)) acc)) := by
  rw [expNegHorner_eq_brecLoop, brecLoop_succ, ← expNegHorner_eq_brecLoop]

theorem Bmem_expNegHorner {uB : B} {u : ℝ} (hu : Bmem uB u) (k : ℕ) :
    ∀ (m : ℕ) {accB : B}, Bmem accB (expTail u k m) →
      Bmem (expNegHorner uB k accB) (expTail u 0 (k + m)) := by
  induction k with
  | zero =>
    intro m accB hacc
    rw [expNegHorner_zero, zero_add]
    exact hacc
  | succ k ih =>
    intro m accB hacc
    rw [expNegHorner_succ]
    have hinv : Bmem (invIntB k) ((k + 1 : ℝ)⁻¹) := by
      rw [invIntB_eq]
      have hcast : ((Int.ofNat (k + 1) : Int) : ℝ) = (k + 1 : ℝ) := by
        change ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1
        push_cast; ring
      rw [← hcast]
      exact Bmem_inv (Bmem_ofInt (Int.ofNat (k + 1)))
    have hstep : Bmem (B.sub B.one (B.mul (B.mul uB (invIntB k)) accB)) (expTail u k (m + 1)) := by
      rw [← expTail_step]
      exact Bmem_sub Bmem_one (Bmem_mul (Bmem_mul hu hinv) hacc)
    have hres := ih (m + 1) hstep
    rwa [show k + (m + 1) = k + 1 + m by omega] at hres

theorem Bmem_expNeg32_aux {uB : B} {u : ℝ} (hu : Bmem uB u) :
    Bmem (expNeg32 uB) (Real.exp (-u)) := by
  unfold expNeg32
  have hpoly : Bmem (expNegHorner uB 31 B.one) (expPartSum 32 u) := by
    rw [← expTail_zero_left u 31]
    have h1 : Bmem B.one (expTail u 31 0) := by rw [expTail_zero_right]; exact Bmem_one
    exact Bmem_expNegHorner hu 31 0 h1
  refine Bmem_padRadius hpoly (fun hdom _ => ?_)
  obtain ⟨h0, h4⟩ := band_eq_true_iff.mp hdom
  have hu0 : 0 ≤ u := B.nonneg_sound h0 hu
  have hu4 : u ≤ 4 := B.le_sound h4 hu Bmem_four
  have hrem := abs_exp_neg_sub_expPartSum_le 32 hu0
  have hpow : u ^ 32 ≤ (4 : ℝ) ^ 32 := pow_le_pow_left₀ hu0 hu4 32
  have hnum : (4 : ℝ) ^ 32 / (Nat.factorial 32 : ℝ) ≤
      ((Nat.shiftLeft 1 46 : ℕ) : ℝ) / 2 ^ 96 := by
    have hsh : Nat.shiftLeft 1 46 = 2 ^ 46 := rfl
    rw [hsh]
    norm_num [Nat.factorial]
  have hfac : (0 : ℝ) < (Nat.factorial 32 : ℝ) := by positivity
  exact hrem.trans ((div_le_div_of_nonneg_right hpow hfac.le).trans hnum)

/-! ### Error-Integral `erfInt_real_aux` & `erfInt32` -/

noncomputable def erfInt_real_aux (e : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..e, Real.exp (-(t ^ 2))

theorem erfInt_zero : erfInt_real_aux 0 = 0 := by
  simp [erfInt_real_aux]

theorem erfInt_hasDerivAt (e : ℝ) :
    HasDerivAt erfInt_real_aux (Real.exp (-(e ^ 2))) e := by
  have hcont : Continuous (fun t : ℝ => Real.exp (-(t ^ 2))) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt

theorem erfInt_differentiable : Differentiable ℝ erfInt_real_aux :=
  fun e => (erfInt_hasDerivAt e).differentiableAt

theorem erfInt_continuous : Continuous erfInt_real_aux :=
  erfInt_differentiable.continuous

theorem erfInt_strictMono : StrictMono erfInt_real_aux :=
  strictMono_of_hasDerivAt_pos erfInt_hasDerivAt (fun _ => Real.exp_pos _)

theorem erfInt_neg (e : ℝ) : erfInt_real_aux (-e) = -erfInt_real_aux e := by
  let g : ℝ → ℝ := fun x => erfInt_real_aux (-x) + erfInt_real_aux x
  let ng : ℝ → ℝ := fun x => -g x
  have hg0 : g 0 = 0 := by simp [g, erfInt_zero]
  have hg' : ∀ x : ℝ, HasDerivAt g 0 x := by
    intro x
    have h1 : HasDerivAt (fun z => erfInt_real_aux (-z)) (Real.exp (-((-x) ^ 2)) * (-1)) x :=
      (erfInt_hasDerivAt (-x)).comp x (hasDerivAt_id x).neg
    exact (h1.add (erfInt_hasDerivAt x)).congr_deriv (by ring)
  have hng' : ∀ x : ℝ, HasDerivAt ng 0 x :=
    fun x => (hg' x).neg.congr_deriv (by ring)
  have hconst : g e = g 0 := by
    rcases le_total 0 e with he | he
    · have h1 := le_of_hasDerivAt_nonneg_off_finset ∅ he
        (fun x _ => (hg' x).continuousAt.continuousWithinAt)
        (fun x _ _ => ⟨0, hg' x, le_rfl⟩)
      have h2 := le_of_hasDerivAt_nonneg_off_finset ∅ he
        (fun x _ => (hng' x).continuousAt.continuousWithinAt)
        (fun x _ _ => ⟨0, hng' x, le_rfl⟩)
      dsimp only [ng] at h2
      linarith
    · have h1 := le_of_hasDerivAt_nonneg_off_finset ∅ he
        (fun x _ => (hg' x).continuousAt.continuousWithinAt)
        (fun x _ _ => ⟨0, hg' x, le_rfl⟩)
      have h2 := le_of_hasDerivAt_nonneg_off_finset ∅ he
        (fun x _ => (hng' x).continuousAt.continuousWithinAt)
        (fun x _ _ => ⟨0, hng' x, le_rfl⟩)
      dsimp only [ng] at h2
      linarith
  have : erfInt_real_aux (-e) + erfInt_real_aux e = 0 := hconst.trans hg0
  linarith

noncomputable def erfPartSum (n : ℕ) (e : ℝ) : ℝ :=
  e * ∑ j ∈ Finset.range n, (-(e ^ 2)) ^ j / ((2 * j + 1 : ℝ) * (j.factorial : ℝ))

theorem erfPartSum_eq_sum (n : ℕ) (e : ℝ) :
    erfPartSum n e = ∑ j ∈ Finset.range n,
      (-1 : ℝ) ^ j * e ^ (2 * j + 1) / ((2 * j + 1 : ℝ) * (j.factorial : ℝ)) := by
  unfold erfPartSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hpow : e * (-(e ^ 2)) ^ j = (-1 : ℝ) ^ j * e ^ (2 * j + 1) := by
    rw [show -(e ^ 2) = (-1 : ℝ) * e ^ 2 by ring, mul_pow, ← pow_mul, mul_comm (2 : ℕ) j]
    ring
  rw [← mul_div_assoc, hpow]

theorem hasDerivAt_erfPartSum (n : ℕ) (e : ℝ) :
    HasDerivAt (erfPartSum n) (expPartSum n (e ^ 2)) e := by
  have hfn : erfPartSum n = fun x => ∑ j ∈ Finset.range n,
      (-1 : ℝ) ^ j * x ^ (2 * j + 1) / ((2 * j + 1 : ℝ) * (j.factorial : ℝ)) := by
    ext x; exact erfPartSum_eq_sum n x
  rw [hfn]
  unfold expPartSum
  refine HasDerivAt.fun_sum (fun j _ => ?_)
  have hp : HasDerivAt (fun x : ℝ => x ^ (2 * j + 1)) (((2 * j + 1 : ℕ) : ℝ) * e ^ (2 * j)) e := by
    simpa using hasDerivAt_pow (2 * j + 1) e
  refine ((hp.const_mul ((-1 : ℝ) ^ j)).div_const
      ((2 * j + 1 : ℝ) * (j.factorial : ℝ))).congr_deriv ?_
  have h2j1 : (2 * j + 1 : ℝ) ≠ 0 := by positivity
  have hcast : ((2 * j + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 1 := by push_cast; ring
  rw [hcast, show -(e ^ 2) = (-1 : ℝ) * e ^ 2 by ring, mul_pow, ← pow_mul]
  field_simp [h2j1]

theorem abs_erfInt_sub_erfPartSum_le (n : ℕ) {e : ℝ} (he0 : 0 ≤ e) (he2 : e ≤ 2) :
    |erfInt_real_aux e - erfPartSum n e| ≤ e * (4 : ℝ) ^ n / (n.factorial : ℝ) := by
  let E : ℝ → ℝ := fun t => erfInt_real_aux t - erfPartSum n t
  have hE0 : E 0 = 0 := by simp [E, erfInt_zero, erfPartSum]
  have hE_deriv : ∀ t : ℝ, HasDerivAt E (Real.exp (-(t ^ 2)) - expPartSum n (t ^ 2)) t :=
    fun t => (erfInt_hasDerivAt t).sub (hasDerivAt_erfPartSum n t)
  let C : ℝ := (4 : ℝ) ^ n / (n.factorial : ℝ)
  have hbound : ∀ t ∈ Set.Ioo 0 e, |Real.exp (-(t ^ 2)) - expPartSum n (t ^ 2)| ≤ C := by
    intro t ht
    have ht2_0 : 0 ≤ t ^ 2 := sq_nonneg t
    have ht2_4 : t ^ 2 ≤ 4 := by nlinarith [ht.1, ht.2, he2]
    exact (abs_exp_neg_sub_expPartSum_le n ht2_0).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ ht2_0 ht2_4 n) (by positivity))
  have hpos : 0 ≤ C * e - E e := by
    let fp : ℝ → ℝ := fun t => C * t - E t
    have hfp_deriv : ∀ t : ℝ, HasDerivAt fp
        (C - (Real.exp (-(t ^ 2)) - expPartSum n (t ^ 2))) t :=
      fun t => (((hasDerivAt_id t).const_mul C).sub (hE_deriv t)).congr_deriv (by ring)
    have h0 : fp 0 = 0 := by simp [fp, hE0]
    have hle := le_of_hasDerivAt_nonneg_off_finset ∅ he0
      (fun t _ => (hfp_deriv t).continuousAt.continuousWithinAt)
      (fun t ht _ => ⟨_, hfp_deriv t, by have := (abs_le.mp (hbound t ht)).2; linarith⟩)
    dsimp only [fp] at h0 hle
    linarith
  have hneg : 0 ≤ C * e + E e := by
    let fm : ℝ → ℝ := fun t => C * t + E t
    have hfm_deriv : ∀ t : ℝ, HasDerivAt fm
        (C + (Real.exp (-(t ^ 2)) - expPartSum n (t ^ 2))) t :=
      fun t => (((hasDerivAt_id t).const_mul C).add (hE_deriv t)).congr_deriv (by ring)
    have h0 : fm 0 = 0 := by simp [fm, hE0]
    have hle := le_of_hasDerivAt_nonneg_off_finset ∅ he0
      (fun t _ => (hfm_deriv t).continuousAt.continuousWithinAt)
      (fun t ht _ => ⟨_, hfm_deriv t, by have := (abs_le.mp (hbound t ht)).1; linarith⟩)
    dsimp only [fm] at h0 hle
    linarith
  have hCe : C * e = e * (4 : ℝ) ^ n / (n.factorial : ℝ) := by unfold C; ring
  rw [← hCe]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

noncomputable def erfTail (w : ℝ) (k m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1),
    (-w) ^ j * ((2 * k + 1 : ℝ) * (k.factorial : ℝ)) /
      ((2 * (k + j) + 1 : ℝ) * ((k + j).factorial : ℝ))

theorem erfTail_zero_right (w : ℝ) (k : ℕ) : erfTail w k 0 = 1 := by
  unfold erfTail
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, add_zero, Nat.cast_zero]
  have hne : (2 * (k : ℝ) + 1) * (k.factorial : ℝ) ≠ 0 := by positivity
  exact div_self hne

theorem erfTail_zero_left (e : ℝ) (m : ℕ) :
    e * erfTail (e ^ 2) 0 m = erfPartSum (m + 1) e := by
  unfold erfTail erfPartSum
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp

theorem erfTail_step (w : ℝ) (k m : ℕ) :
    let m1 := k + 1
    let ratio := ((2 * m1 - 1 : ℕ) : ℝ) / (((2 * m1 + 1) * m1 : ℕ) : ℝ)
    1 - (w * ratio) * erfTail w (k + 1) m = erfTail w k (m + 1) := by
  intro m1 ratio
  unfold erfTail
  have h0term : (-w) ^ 0 * ((2 * (k : ℝ) + 1) * (k.factorial : ℝ)) /
      ((2 * ((k : ℝ) + (0 : ℕ)) + 1) * ((k + 0).factorial : ℝ)) = 1 := by
    simp only [pow_zero, one_mul, add_zero, Nat.cast_zero]
    have hne : (2 * (k : ℝ) + 1) * (k.factorial : ℝ) ≠ 0 := by positivity
    exact div_self hne
  rw [Finset.sum_range_succ' _ (m + 1), h0term, Finset.mul_sum]
  have hsum : ∑ x ∈ Finset.range (m + 1),
      w * ratio *
        ((-w) ^ x * ((2 * ((k + 1 : ℕ) : ℝ) + 1) * ((k + 1).factorial : ℝ)) /
          ((2 * (((k + 1 : ℕ) : ℝ) + (x : ℝ)) + 1) * ((k + 1 + x).factorial : ℝ))) =
      -∑ x ∈ Finset.range (m + 1),
        (-w) ^ (x + 1) * ((2 * (k : ℝ) + 1) * (k.factorial : ℝ)) /
          ((2 * ((k : ℝ) + ((x + 1 : ℕ) : ℝ)) + 1) * ((k + (x + 1)).factorial : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hnum : ((2 * m1 - 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by
      have : 2 * m1 - 1 = 2 * k + 1 := by omega
      rw [this]; push_cast; ring
    have hden : (((2 * m1 + 1) * m1 : ℕ) : ℝ) = (2 * ((k + 1 : ℕ) : ℝ) + 1) * (k + 1 : ℝ) := by
      unfold m1; push_cast; ring
    have hrat : ratio = (2 * (k : ℝ) + 1) / ((2 * ((k + 1 : ℕ) : ℝ) + 1) * (k + 1 : ℝ)) := by
      unfold ratio; rw [hnum, hden]
    have hadd : k + 1 + j = k + (j + 1) := by omega
    have hden_ne : (2 * ((k + 1 : ℕ) : ℝ) + 1) * (k + 1 : ℝ) ≠ 0 := by positivity
    have hden2_ne : (2 * ((k : ℝ) + ((j + 1 : ℕ) : ℝ)) + 1) * ((k + (j + 1)).factorial : ℝ) ≠ 0 := by
      positivity
    rw [hrat, hadd, Nat.factorial_succ k, Nat.cast_mul, pow_succ]
    have hkj : (2 * (((k + 1 : ℕ) : ℝ) + (j : ℝ)) + 1) = (2 * ((k : ℝ) + ((j + 1 : ℕ) : ℝ)) + 1) := by
      push_cast; ring
    rw [hkj]
    have hden_ne' : (2 * ((k : ℝ) + 1) + 1) * ((k : ℝ) + 1) ≠ 0 := by positivity
    have hden2_ne' : (2 * ((k : ℝ) + ((j : ℝ) + 1)) + 1) * ((k + (j + 1)).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hden_ne', hden2_ne']
  rw [hsum]
  ring

private theorem erfIntHorner_eq_brecLoop (w : B) (t : Nat) (acc : B) :
    erfIntHorner w t acc =
      brecLoop (fun k a => B.sub B.one (B.mul (B.mul w (erfRatioB k)) a)) t acc := by
  have hf : erfIntHorner._f w =
      brecLoop._f (fun k a => B.sub B.one (B.mul (B.mul w (erfRatioB k)) a)) := by
    funext x f a; cases x <;> rfl
  delta erfIntHorner brecLoop
  rw [hf]

theorem erfIntHorner_zero (w acc : B) : erfIntHorner w 0 acc = acc := rfl

theorem erfIntHorner_succ (w : B) (k : Nat) (acc : B) :
    erfIntHorner w (k + 1) acc =
      erfIntHorner w k (B.sub B.one (B.mul (B.mul w (erfRatioB k)) acc)) := by
  rw [erfIntHorner_eq_brecLoop, brecLoop_succ, ← erfIntHorner_eq_brecLoop]

theorem Bmem_erfIntHorner {wB : B} {w : ℝ} (hw : Bmem wB w) (k : ℕ) :
    ∀ (m : ℕ) {accB : B}, Bmem accB (erfTail w k m) →
      Bmem (erfIntHorner wB k accB) (erfTail w 0 (k + m)) := by
  induction k with
  | zero =>
    intro m accB hacc
    rw [erfIntHorner_zero, zero_add]
    exact hacc
  | succ k ih =>
    intro m accB hacc
    rw [erfIntHorner_succ]
    let m1 := k + 1
    have hrat : Bmem (erfRatioB k) (((2 * m1 - 1 : ℕ) : ℝ) / (((2 * m1 + 1) * m1 : ℕ) : ℝ)) := by
      rw [erfRatioB_eq]
      simpa [m1, Nat.add_eq, Nat.sub_eq, Nat.mul_eq] using
        Bmem_ofRat (Int.ofNat (2 * m1 - 1)) ((2 * m1 + 1) * m1)
    have hstep : Bmem (B.sub B.one (B.mul (B.mul wB (erfRatioB k)) accB)) (erfTail w k (m + 1)) := by
      rw [← erfTail_step]
      exact Bmem_sub Bmem_one (Bmem_mul (Bmem_mul hw hrat) hacc)
    have hres := ih (m + 1) hstep
    rwa [show k + (m + 1) = k + 1 + m by omega] at hres

theorem Bmem_erfInt32_aux {eB : B} {e : ℝ} (he : Bmem eB e) :
    Bmem (erfInt32 eB) (erfInt_real_aux e) := by
  unfold erfInt32
  cases heq : B.exactEq eB B.zero
  · simp only [bsel_false]
    have hq : Bmem (erfIntHorner (B.sq eB) 31 B.one) (erfTail (e ^ 2) 0 31) := by
      have h1 : Bmem B.one (erfTail (e ^ 2) 31 0) := by rw [erfTail_zero_right]; exact Bmem_one
      exact Bmem_erfIntHorner (Bmem_sq he) 31 0 h1
    have hpoly : Bmem (B.mul eB (erfIntHorner (B.sq eB) 31 B.one)) (erfPartSum 32 e) := by
      rw [← erfTail_zero_left]
      exact Bmem_mul he hq
    refine Bmem_padRadius hpoly (fun hdom _ => ?_)
    obtain ⟨h0, h2⟩ := band_eq_true_iff.mp hdom
    have he0 : 0 ≤ e := B.nonneg_sound h0 he
    have he2 : e ≤ 2 := B.le_sound h2 he Bmem_two
    have hrem := abs_erfInt_sub_erfPartSum_le 32 he0 he2
    have hle2 : e * (4 : ℝ) ^ 32 / (Nat.factorial 32 : ℝ) ≤
        2 * (4 : ℝ) ^ 32 / (Nat.factorial 32 : ℝ) := by
      gcongr
    have hnum : 2 * (4 : ℝ) ^ 32 / (Nat.factorial 32 : ℝ) ≤
        ((Nat.shiftLeft 1 46 : ℕ) : ℝ) / 2 ^ 96 := by
      have hsh : Nat.shiftLeft 1 46 = 2 ^ 46 := rfl
      rw [hsh]
      norm_num [Nat.factorial]
    exact hrem.trans (hle2.trans hnum)
  · simp only [bsel_true]
    have he0 : e = 0 := B.exactEq_sound heq he Bmem_zero
    rw [he0, erfInt_zero]
    exact Bmem_zero

/-! ## 4. Extended Inverse Error Function `e_ext` on `[3/1024, 1021/1024]` -/

theorem target_at_3_1024_lt_erfInt_two :
    (Real.sqrt Real.pi / 2) * (1 - 2 * (3 / 1024 : ℝ)) < erfInt_real_aux 2 := by
  have hlt : B.lt
      (B.mul (B.div B.fastSqrtPi B.two) (B.sub B.one (B.mul B.two (B.ofRat 3 1024))))
      (erfInt32 B.two) = true := by decide +kernel
  have h1 : Bmem (B.mul (B.div B.fastSqrtPi B.two) (B.sub B.one (B.mul B.two (B.ofRat 3 1024))))
      ((Real.sqrt Real.pi / 2) * (1 - 2 * (3 / 1024 : ℝ))) := by
    rw [B.fastSqrtPi_eq]
    refine Bmem_mul (Bmem_div Bmem_sqrtPi Bmem_two)
      (Bmem_sub Bmem_one (Bmem_mul Bmem_two ?_))
    simpa using Bmem_ofRat 3 1024
  exact B.lt_sound hlt h1 (Bmem_erfInt32_aux Bmem_two)

noncomputable def e_ext (c : ℝ) : ℝ :=
  if h : ∃ e ∈ Set.Icc (-2 : ℝ) 2,
      erfInt_real_aux e = (Real.sqrt Real.pi / 2) * (1 - 2 * c)
  then Classical.choose h
  else 0

theorem e_ext_spec {c : ℝ} (hc0 : 3 / 1024 ≤ c) (hc1 : c ≤ 1021 / 1024) :
    e_ext c ∈ Set.Icc (-2 : ℝ) 2 ∧
    erfInt_real_aux (e_ext c) = (Real.sqrt Real.pi / 2) * (1 - 2 * c) := by
  have hsp : 0 < Real.sqrt Real.pi / 2 := by positivity
  have hhi := target_at_3_1024_lt_erfInt_two
  have hlo : erfInt_real_aux (-2) < -(Real.sqrt Real.pi / 2) * (1 - 2 * (3 / 1024 : ℝ)) := by
    rw [erfInt_neg]
    linarith
  have ht_hi : (Real.sqrt Real.pi / 2) * (1 - 2 * c) ≤ erfInt_real_aux 2 := by
    have : 1 - 2 * c ≤ 1 - 2 * (3 / 1024 : ℝ) := by linarith
    nlinarith
  have ht_lo : erfInt_real_aux (-2) ≤ (Real.sqrt Real.pi / 2) * (1 - 2 * c) := by
    have : -(1 - 2 * (3 / 1024 : ℝ)) ≤ 1 - 2 * c := by linarith
    nlinarith
  have hex : ∃ e ∈ Set.Icc (-2 : ℝ) 2,
      erfInt_real_aux e = (Real.sqrt Real.pi / 2) * (1 - 2 * c) := by
    have hmem := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ 2)
      erfInt_continuous.continuousOn ⟨ht_lo, ht_hi⟩
    rcases hmem with ⟨e, heIcc, heEq⟩
    exact ⟨e, heIcc, heEq⟩
  unfold e_ext
  rw [dif_pos hex]
  exact Classical.choose_spec hex

theorem e_ext_nonneg {c : ℝ} (hc0 : 3 / 1024 ≤ c) (hc1 : c ≤ 1 / 2) :
    0 ≤ e_ext c := by
  have hspec := (e_ext_spec hc0 (by linarith)).2
  have hsp : 0 ≤ Real.sqrt Real.pi / 2 := by positivity
  have hrhs : 0 ≤ (Real.sqrt Real.pi / 2) * (1 - 2 * c) := mul_nonneg hsp (by linarith)
  rw [← hspec, ← erfInt_zero] at hrhs
  exact erfInt_strictMono.le_iff_le.mp hrhs

theorem e_ext_symm {c : ℝ} (hc0 : 3 / 1024 ≤ c) (hc1 : c ≤ 1021 / 1024) :
    e_ext (1 - c) = -e_ext c := by
  have hs1 := (e_ext_spec hc0 hc1).2
  have hs2 := (e_ext_spec (by linarith : 3 / 1024 ≤ 1 - c) (by linarith : 1 - c ≤ 1021 / 1024)).2
  apply erfInt_strictMono.injective
  rw [hs2, erfInt_neg, hs1]
  ring

theorem e_ext_half : e_ext (1 / 2) = 0 := by
  have hs := (e_ext_spec (c := 1 / 2) (by norm_num) (by norm_num)).2
  apply erfInt_strictMono.injective
  rw [hs, erfInt_zero]
  ring

theorem e_ext_strictAntiOn : StrictAntiOn e_ext (Set.Icc (3 / 1024) (1021 / 1024)) := by
  intro c1 hc1 c2 hc2 hlt
  have hs1 := (e_ext_spec hc1.1 hc1.2).2
  have hs2 := (e_ext_spec hc2.1 hc2.2).2
  rw [← erfInt_strictMono.lt_iff_lt, hs2, hs1]
  have hsp : 0 < Real.sqrt Real.pi / 2 := by positivity
  nlinarith

theorem erfInt_lipschitz_inv {e1 e2 : ℝ}
    (he1 : e1 ∈ Set.Icc (-2 : ℝ) 2) (he2 : e2 ∈ Set.Icc (-2 : ℝ) 2) :
    |e2 - e1| ≤ Real.exp 4 * |erfInt_real_aux e2 - erfInt_real_aux e1| := by
  have hstep : ∀ a b : ℝ, a ∈ Set.Icc (-2 : ℝ) 2 → b ∈ Set.Icc (-2 : ℝ) 2 → a ≤ b →
      Real.exp (-4) * (b - a) ≤ erfInt_real_aux b - erfInt_real_aux a := by
    intro a b ha hb hab
    let g : ℝ → ℝ := fun x => erfInt_real_aux x - Real.exp (-4) * x
    have hg_deriv : ∀ x : ℝ, HasDerivAt g (Real.exp (-(x ^ 2)) - Real.exp (-4)) x :=
      fun x => ((erfInt_hasDerivAt x).sub ((hasDerivAt_id x).const_mul (Real.exp (-4)))).congr_deriv (by ring)
    have hle := le_of_hasDerivAt_nonneg_off_finset ∅ hab
      (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt)
      (fun x hx _ => ⟨_, hg_deriv x, by
        have hx2 : x ^ 2 ≤ 4 := by nlinarith [ha.1, hb.2, hx.1, hx.2]
        have hexp : Real.exp (-4) ≤ Real.exp (-(x ^ 2)) := Real.exp_le_exp.mpr (by linarith)
        linarith⟩)
    dsimp only [g] at hle
    linarith
  rcases le_total e1 e2 with hle | hle
  · have h := hstep e1 e2 he1 he2 hle
    have hdiff : 0 ≤ erfInt_real_aux e2 - erfInt_real_aux e1 :=
      sub_nonneg.mpr (erfInt_strictMono.monotone hle)
    rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg hdiff]
    calc e2 - e1 = Real.exp 4 * (Real.exp (-4) * (e2 - e1)) := by
          rw [← mul_assoc, ← Real.exp_add]; norm_num
      _ ≤ Real.exp 4 * (erfInt_real_aux e2 - erfInt_real_aux e1) :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos 4).le
  · have h := hstep e2 e1 he2 he1 hle
    have hdiff : 0 ≤ erfInt_real_aux e1 - erfInt_real_aux e2 :=
      sub_nonneg.mpr (erfInt_strictMono.monotone hle)
    rw [abs_sub_comm e2 e1, abs_of_nonneg (sub_nonneg.mpr hle),
      abs_sub_comm (erfInt_real_aux e2), abs_of_nonneg hdiff]
    calc e1 - e2 = Real.exp 4 * (Real.exp (-4) * (e1 - e2)) := by
          rw [← mul_assoc, ← Real.exp_add]; norm_num
      _ ≤ Real.exp 4 * (erfInt_real_aux e1 - erfInt_real_aux e2) :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos 4).le

theorem e_ext_continuousAt {c : ℝ} (hc0 : 3 / 1024 < c) (hc1 : c < 1021 / 1024) :
    ContinuousAt e_ext c := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  let L := Real.exp 4 * Real.sqrt Real.pi + 1
  have hL : 0 < L := by positivity
  refine ⟨min (min (c - 3 / 1024) (1021 / 1024 - c)) (ε / L), ?_, ?_⟩
  · refine lt_min (lt_min (by linarith) (by linarith)) (div_pos hε hL)
  · intro x hx
    rw [Real.dist_eq] at hx ⊢
    have hx1 : |x - c| < c - 3 / 1024 := lt_of_lt_of_le hx (le_trans (min_le_left _ _) (min_le_left _ _))
    have hx2 : |x - c| < 1021 / 1024 - c := lt_of_lt_of_le hx (le_trans (min_le_left _ _) (min_le_right _ _))
    have hx3 : |x - c| < ε / L := lt_of_lt_of_le hx (min_le_right _ _)
    have hxc0 : 3 / 1024 ≤ x := by linarith [(abs_lt.mp hx1).1]
    have hxc1 : x ≤ 1021 / 1024 := by linarith [(abs_lt.mp hx2).2]
    have hsx := e_ext_spec hxc0 hxc1
    have hsc := e_ext_spec hc0.le hc1.le
    have hlip := erfInt_lipschitz_inv hsc.1 hsx.1
    rw [hsx.2, hsc.2] at hlip
    have heq : (Real.sqrt Real.pi / 2) * (1 - 2 * x) - (Real.sqrt Real.pi / 2) * (1 - 2 * c) =
        -(Real.sqrt Real.pi * (x - c)) := by ring
    rw [heq, abs_neg, abs_mul, abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos)] at hlip
    calc |e_ext x - e_ext c|
        ≤ Real.exp 4 * (Real.sqrt Real.pi * |x - c|) := hlip
      _ ≤ L * |x - c| := by unfold L; nlinarith [abs_nonneg (x - c)]
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hx3 hL
      _ = ε := mul_div_cancel₀ ε hL.ne'

theorem e_ext_hasDerivAt {c : ℝ} (hc0 : 3 / 1024 < c) (hc1 : c < 1021 / 1024) :
    HasDerivAt e_ext (-Real.sqrt Real.pi / Real.exp (-(e_ext c) ^ 2)) c := by
  let f : ℝ → ℝ := fun e => 1 / 2 - erfInt_real_aux e / Real.sqrt Real.pi
  have hf_deriv : HasDerivAt f (-Real.exp (-(e_ext c) ^ 2) / Real.sqrt Real.pi) (e_ext c) := by
    have h1 := (erfInt_hasDerivAt (e_ext c)).div_const (Real.sqrt Real.pi)
    exact ((hasDerivAt_const (e_ext c) (1 / 2 : ℝ)).sub h1).congr_deriv (by ring)
  have hf_ne : -Real.exp (-(e_ext c) ^ 2) / Real.sqrt Real.pi ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (Real.exp_pos _).ne') (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hfg : ∀ᶠ y in nhds c, f (e_ext y) = y := by
    filter_upwards [Ioo_mem_nhds hc0 hc1] with y hy
    have hsy := (e_ext_spec hy.1.le hy.2.le).2
    unfold f
    rw [hsy]
    have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hsp]
    ring
  have hinv := HasDerivAt.of_local_left_inverse (e_ext_continuousAt hc0 hc1) hf_deriv hf_ne hfg
  refine hinv.congr_deriv ?_
  have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hexp : Real.exp (-(e_ext c) ^ 2) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hsp, hexp]

noncomputable def Y_ext (c : ℝ) : ℝ :=
  Real.exp (-(e_ext c) ^ 2)

noncomputable def Y_ext_deriv (c : ℝ) : ℝ :=
  2 * Real.sqrt Real.pi * e_ext c

theorem Y_ext_hasDerivAt {c : ℝ} (hc0 : 3 / 1024 < c) (hc1 : c < 1021 / 1024) :
    HasDerivAt Y_ext (Y_ext_deriv c) c := by
  unfold Y_ext Y_ext_deriv
  have he := e_ext_hasDerivAt hc0 hc1
  have hp : HasDerivAt (fun x => (e_ext x) ^ 2)
      (2 * e_ext c * (-Real.sqrt Real.pi / Real.exp (-(e_ext c) ^ 2))) c := by
    exact (he.pow 2).congr_deriv (by ring)
  have hsq : HasDerivAt (fun x => -((e_ext x) ^ 2))
      (-(2 * e_ext c * (-Real.sqrt Real.pi / Real.exp (-(e_ext c) ^ 2)))) c := hp.neg
  have hexp := (Real.hasDerivAt_exp (-(e_ext c) ^ 2)).comp c hsq
  refine hexp.congr_deriv ?_
  have hne : Real.exp (-(e_ext c) ^ 2) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hne]

theorem Y_ext_deriv_hasDerivAt {c : ℝ} (hc0 : 3 / 1024 < c) (hc1 : c < 1021 / 1024) :
    HasDerivAt Y_ext_deriv (-(2 * Real.pi) / Y_ext c) c := by
  unfold Y_ext_deriv Y_ext
  have he := (e_ext_hasDerivAt hc0 hc1).const_mul (2 * Real.sqrt Real.pi)
  refine he.congr_deriv ?_
  have hne : Real.exp (-(e_ext c) ^ 2) ≠ 0 := (Real.exp_pos _).ne'
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  field_simp [hne]
  nlinarith [hsq]

theorem Y_ext_strictMonoOn_left : StrictMonoOn Y_ext (Set.Icc (3 / 1024) (1 / 2)) := by
  intro c1 hc1 c2 hc2 hlt
  unfold Y_ext
  refine Real.exp_lt_exp.mpr (neg_lt_neg ?_)
  have he2_nn : 0 ≤ e_ext c2 := e_ext_nonneg (hc1.1.trans hlt.le) hc2.2
  have hanti : e_ext c2 < e_ext c1 :=
    e_ext_strictAntiOn ⟨hc1.1, by linarith [hc1.2]⟩ ⟨hc2.1, by linarith [hc2.2]⟩ hlt
  exact sq_lt_sq.mpr (by rwa [abs_of_nonneg he2_nn, abs_of_nonneg (he2_nn.trans hanti.le)])

def erfcinv2cOk (T eLo eHi : B) : Bool :=
  band (band (B.nonneg eLo) (B.le eLo eHi))
    (band (B.le eHi B.two)
      (band (B.le (erfInt32 eLo) T.lowerBall) (B.le T.upperBall (erfInt32 eHi))))

def erfcinv2cStep (T : B) (g1 g2 : Nat) : B :=
  let pad : Nat := Nat.shiftLeft 1 54
  let narrow := bsel (Nat.blt (Nat.shiftLeft 1 50) T.R) false true
  let gLo := Nat.add B.cO g1
  let gHi := bsel narrow gLo (Nat.add B.cO g2)
  let eLo : B := ⟨B.natMax B.cO (Nat.sub gLo pad), 0, T.ok⟩
  let eHi : B := ⟨B.natMin (Nat.add B.cO (Nat.shiftLeft B.cS 1)) (Nat.add gHi pad), 0, T.ok⟩
  B.hull ⟨eLo.M, 0, erfcinv2cOk T eLo eHi⟩ ⟨eHi.M, 0, erfcinv2cOk T eLo eHi⟩

theorem erfcinv2c_eq_step (c : B) :
    erfcinv2c c =
      bsel (B.exactEq c B.half) B.zero
        (let T := B.mul (B.div B.fastSqrtPi B.two) (B.sub B.one (B.mul B.two c))
         erfcinv2cStep T (newtonErfGuess96 T.lowerBall) (newtonErfGuess96 T.upperBall)) := rfl

private theorem hull_ok (a b : B) : (B.hull a b).ok = band a.ok b.ok := rfl

private theorem nonneg_ok {a : B} (h : B.nonneg a = true) : a.ok = true :=
  (band_eq_true_iff.mp h).1

theorem Bmem_erfcinv2cBracket {T eLo eHi : B} {c : ℝ}
    (hT : Bmem T ((Real.sqrt Real.pi / 2) * (1 - 2 * c)))
    (heLoOk : eLo.ok = T.ok) (heLoR : eLo.R = 0) (heHiR : eHi.R = 0)
    (hc0 : 3 / 1024 ≤ c) (hc1 : c ≤ 1 / 2) :
    Bmem (B.hull ⟨eLo.M, 0, erfcinv2cOk T eLo eHi⟩ ⟨eHi.M, 0, erfcinv2cOk T eLo eHi⟩)
      (e_ext c) := by
  intro hok
  rw [hull_ok] at hok
  have hokB : erfcinv2cOk T eLo eHi = true := (band_eq_true_iff.mp hok).1
  unfold erfcinv2cOk at hokB
  obtain ⟨h12, h345⟩ := band_eq_true_iff.mp hokB
  obtain ⟨hnonneg, _⟩ := band_eq_true_iff.mp h12
  obtain ⟨_, h45⟩ := band_eq_true_iff.mp h345
  obtain ⟨hleLo, hleHi⟩ := band_eq_true_iff.mp h45
  have hTok : T.ok = true := heLoOk ▸ nonneg_ok hnonneg
  have hT_in := (Bin_iff_Icc T ((Real.sqrt Real.pi / 2) * (1 - 2 * c))).mp (hT hTok)
  have hespec := (e_ext_spec hc0 (by linarith)).2
  have h_erf_lo : erfInt_real_aux eLo.mid ≤ erfInt_real_aux (e_ext c) := by
    have h1 := B.le_sound hleLo (Bmem_erfInt32_aux Bmem_mid_of_rad_zero) (Bmem_lowerBall_lbOf T)
    linarith [hT_in.1, hespec]
  have h_erf_hi : erfInt_real_aux (e_ext c) ≤ erfInt_real_aux eHi.mid := by
    have h1 := B.le_sound hleHi (Bmem_upperBall_ubOf T) (Bmem_erfInt32_aux Bmem_mid_of_rad_zero)
    linarith [hT_in.2, hespec]
  have hlo_le : eLo.mid ≤ e_ext c := erfInt_strictMono.le_iff_le.mp h_erf_lo
  have hhi_le : e_ext c ≤ eHi.mid := erfInt_strictMono.le_iff_le.mp h_erf_hi
  have haLo := lbOf_mk_zero_of_R_zero eLo heLoR (erfcinv2cOk T eLo eHi)
  have haHi := ubOf_mk_zero_of_R_zero eHi heHiR (erfcinv2cOk T eLo eHi)
  exact Bmem_hull_Icc (haLo.trans_le hlo_le) (hhi_le.trans haHi.symm.le)
    (by rw [hull_ok]; exact hok)

theorem Bmem_erfcinv2cStep {T : B} {c : ℝ} (g1 g2 : Nat)
    (hT : Bmem T ((Real.sqrt Real.pi / 2) * (1 - 2 * c)))
    (hc0 : 3 / 1024 ≤ c) (hc1 : c ≤ 1 / 2) :
    Bmem (erfcinv2cStep T g1 g2) (e_ext c) :=
  Bmem_erfcinv2cBracket hT rfl rfl rfl hc0 hc1

theorem Bmem_erfcinv2c_ext {cB : B} {c : ℝ}
    (hc : Bmem cB c) (hc0 : 3 / 1024 ≤ c) (hc1 : c ≤ 1 / 2) :
    Bmem (erfcinv2c cB) (e_ext c) := by
  rw [erfcinv2c_eq_step]
  cases heq : B.exactEq cB B.half
  · rw [bsel_false]
    have hT : Bmem (B.mul (B.div B.fastSqrtPi B.two) (B.sub B.one (B.mul B.two cB)))
        ((Real.sqrt Real.pi / 2) * (1 - 2 * c)) := by
      rw [B.fastSqrtPi_eq]
      exact Bmem_mul (Bmem_div Bmem_sqrtPi Bmem_two)
        (Bmem_sub Bmem_one (Bmem_mul Bmem_two hc))
    exact Bmem_erfcinv2cStep _ _ hT hc0 hc1
  · rw [bsel_true]
    have hc_half : c = 1 / 2 := B.exactEq_sound heq hc Bmem_half
    rw [hc_half, e_ext_half]
    exact Bmem_zero

theorem YValLeft_ext_sound {cB : B} {c : ℝ}
    (hc : Bmem cB c) (hc0 : 3 / 1024 ≤ c) (hc1 : c ≤ 1 / 2) :
    Bmem (YValLeft cB) (Y_ext c) := by
  unfold YValLeft Y_ext
  cases heq : B.exactEq cB B.half
  · simp only [bsel_false]
    exact Bmem_expNeg32_aux (Bmem_sq (Bmem_erfcinv2c_ext hc hc0 hc1))
  · simp only [bsel_true]
    have hc_half : c = 1 / 2 := B.exactEq_sound heq hc Bmem_half
    rw [hc_half, e_ext_half]
    simpa using Bmem_one

end

end YuHalf.Profile.IsoHelpers


