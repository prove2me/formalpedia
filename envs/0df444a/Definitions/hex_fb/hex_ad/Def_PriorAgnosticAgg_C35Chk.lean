-- Prove2me | Definitions.hex_fb.hex_ad.Def_PriorAgnosticAgg_C35Chk
-- name    : PriorAgnosticAgg_C35Chk
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T16:18:08.710262+00:00
-- url     : https://prove2.me/theorems/fbad9a41-fa49-5049-8b99-b5d7b2715157
-- title:
--   Exact rational box checker for the Proposition 3.5 certificate
-- statement:
--   Computer-checkable data structures and Boolean tests used to certify the two-dimensional inequality behind Proposition 3.5.
--
--   Fix $\alpha = 0.5168$, $c = 0.022599$ and write $F(q,\lambda) = f_\alpha(q,\lambda)$ for the log-odds aggregator. A *slab* stores rationals $b, s, \ell$ defining the affine slope $\beta(\lambda) = b + s(\lambda - \ell)$. For a box $[\lambda_0,\lambda_1]\times[q_0,q_1]$ the tests aim to certify
--
--   $$
--   (F(q,\lambda) - q)^2 \le c + \beta(\lambda)(q - \lambda)\qquad\text{for all }(\lambda,q)\text{ in the box.}
--   $$
--
--   Values of $F$ are bracketed using the identity $F = 1/(1 + \rho^{\alpha})$, $\rho = \frac{(1-q)(1-\lambda)}{q\lambda}$: an integer hint $y$ is accepted when $y^{625} D^{323} \le 2^{40\cdot 625} N^{323} < (y+1)^{625} D^{323}$ for $\rho = N/D$, i.e. $y/2^{40} \le \rho^{\alpha} < (y+1)/2^{40}$.
--
--   1. `crude` bounds $F$ on the box by its values at two corners (monotonicity of $F$) and bounds the remaining terms by interval arithmetic.
--   2. `mvt` evaluates the defect at the box centre and adds mean-value bounds on both partial derivatives, using $\partial_q F = \alpha F(1-F)/(q(1-q))$ and $\partial_\lambda F = \alpha F(1-F)/(\lambda(1-\lambda))$.
--   3. `chk` walks a binary tree `BT` that bisects the box in $q$ (`sq`) or in $\lambda$ (`sl`) and applies one of the two tests at each leaf.
--
--   Everything is exact rational arithmetic, so a tree can be checked by `decide +kernel`.
-- source:
--   Auxiliary computer certificate for arXiv:2604.24517v2, Proposition 3.5, p. 15 (the paper's numerical evaluation of the regret bound 0.0226 for f_0.5168 with known states)

import Mathlib

namespace PriorAgnosticAgg.C35

/-! Exact rational box test for the two-dimensional certificate behind Proposition 3.5
(arXiv:2604.24517v2, p. 15): on a box `[l0,l1] × [q0,q1]` of (prior, posterior) pairs it checks
`(f_α(q,λ) − q)² ≤ c + β(λ)(q − λ)` with `α = 0.5168`, `c = 0.022599`, `β` affine on a slab.
Values of `f_α` are bracketed by integer `625`-th roots supplied as hints and verified by integer
powers; `crude` uses monotonicity of `f_α`, `mvt` a mean-value bound at the box centre. -/

def KK : ℕ := 40
def ea : ℕ := 323
def eb : ℕ := 625

def rho (q l : ℚ) : ℚ := (1 - q) * (1 - l) / (q * l)

/-- `y / 2^K ≤ ρ^(323/625) < (y+1) / 2^K`, checked by integer powers. -/
def TW : ℕ := 2 ^ (KK * eb)

def rok (ρ : ℚ) (y : ℕ) : Bool :=
  decide (y ^ eb * ρ.den ^ ea ≤ TW * ρ.num.toNat ^ ea) &&
  decide (TW * ρ.num.toNat ^ ea < (y + 1) ^ eb * ρ.den ^ ea)

def flo (y : ℕ) : ℚ := 1 / (1 + ((y + 1 : ℕ) : ℚ) / 2 ^ KK)
def fhi (y : ℕ) : ℚ := 1 / (1 + (y : ℚ) / 2 ^ KK)

def cc : ℚ := 22599 / 1000000
def al : ℚ := 323 / 625

/-- range of `x (1 - x)` on `[a, b]` -/
def hlo (a b : ℚ) : ℚ := min (a * (1 - a)) (b * (1 - b))
def hhi (a b : ℚ) : ℚ := if a ≤ 1 / 2 ∧ 1 / 2 ≤ b then 1 / 4 else max (a * (1 - a)) (b * (1 - b))

def qmin (a b c d : ℚ) : ℚ := min (min a b) (min c d)
def qmax (a b c d : ℚ) : ℚ := max (max a b) (max c d)

/-- slab data: `β(λ) = bk + sk (λ - lk)` -/
structure Slab where
  bk : ℚ
  sk : ℚ
  lk : ℚ

def Slab.beta (S : Slab) (l : ℚ) : ℚ := S.bk + S.sk * (l - S.lk)

/-- the crude bound (given the bracket values) -/
def crb (S : Slab) (l0 l1 q0 q1 FL FH : ℚ) : ℚ :=
  max ((FH - q0) ^ 2) ((q1 - FL) ^ 2)
    + qmax (S.beta l0 * (l0 - q1)) (S.beta l0 * (l1 - q0)) (S.beta l1 * (l0 - q1)) (S.beta l1 * (l1 - q0))
    - cc

/-- crude test, valid for `0 ≤ q0 ≤ q1 ≤ 1`, `0 < l0 ≤ l1 < 1`. -/
def crude (S : Slab) (l0 l1 q0 q1 : ℚ) (y0 y1 : ℕ) : Bool :=
  (decide (q0 ≤ 0) || rok (rho q0 l0) y0) && (decide (1 ≤ q1) || rok (rho q1 l1) y1) &&
  decide (crb S l0 l1 q0 q1 (if q0 ≤ 0 then 0 else flo y0) (if 1 ≤ q1 then 1 else fhi y1) ≤ 0)

/-- the mean-value bound (given the bracket values) -/
def mvb (S : Slab) (l0 l1 q0 q1 FL FH FcL FcH : ℚ) : ℚ :=
  let lc := (l0 + l1) / 2
  let qc := (q0 + q1) / 2
  let psic := max ((FcL - qc) ^ 2) ((FcH - qc) ^ 2) - S.beta lc * (qc - lc) - cc
  let g0 := hlo FL FH
  let g1 := hhi FL FH
  let a0 := al * g0 / hhi q0 q1
  let a1 := al * g1 / hlo q0 q1
  let c0 := al * g0 / hhi l0 l1
  let c1 := al * g1 / hlo l0 l1
  let d0 := FL - q1
  let d1 := FH - q0
  let bL := min (S.beta l0) (S.beta l1)
  let bH := max (S.beta l0) (S.beta l1)
  let gqL := 2 * qmin (d0 * (a0 - 1)) (d0 * (a1 - 1)) (d1 * (a0 - 1)) (d1 * (a1 - 1)) - bH
  let gqH := 2 * qmax (d0 * (a0 - 1)) (d0 * (a1 - 1)) (d1 * (a0 - 1)) (d1 * (a1 - 1)) - bL
  let sL := min (S.sk * (q0 - l1)) (S.sk * (q1 - l0))
  let sH := max (S.sk * (q0 - l1)) (S.sk * (q1 - l0))
  let glL := 2 * qmin (d0 * c0) (d0 * c1) (d1 * c0) (d1 * c1) - sH + bL
  let glH := 2 * qmax (d0 * c0) (d0 * c1) (d1 * c0) (d1 * c1) - sL + bH
  psic + (l1 - l0) / 2 * max (-glL) glH + (q1 - q0) / 2 * max (-gqL) gqH

/-- mean-value test, valid for `0 < q0 ≤ q1 < 1`, `0 < l0 ≤ l1 < 1`. -/
def mvt (S : Slab) (l0 l1 q0 q1 : ℚ) (y0 y1 yc : ℕ) : Bool :=
  decide (0 < q0) && decide (q1 < 1) &&
  rok (rho ((q0 + q1) / 2) ((l0 + l1) / 2)) yc && rok (rho q0 l0) y0 && rok (rho q1 l1) y1 &&
    decide (mvb S l0 l1 q0 q1 (flo y0) (fhi y1) (flo yc) (fhi yc) ≤ 0)

/-- certificate tree: leaves carry root hints; nodes split `q` (`sq`) or `λ` (`sl`) at the midpoint. -/
inductive BT where
  | lc (y0 y1 : ℕ) : BT
  | lm (y0 y1 yc : ℕ) : BT
  | sq (a b : BT) : BT
  | sl (a b : BT) : BT

def chk (S : Slab) : BT → ℚ → ℚ → ℚ → ℚ → Bool
  | .lc y0 y1, l0, l1, q0, q1 => crude S l0 l1 q0 q1 y0 y1
  | .lm y0 y1 yc, l0, l1, q0, q1 => mvt S l0 l1 q0 q1 y0 y1 yc
  | .sq a b, l0, l1, q0, q1 => chk S a l0 l1 q0 ((q0 + q1) / 2) && chk S b l0 l1 ((q0 + q1) / 2) q1
  | .sl a b, l0, l1, q0, q1 => chk S a l0 ((l0 + l1) / 2) q0 q1 && chk S b ((l0 + l1) / 2) l1 q0 q1

end PriorAgnosticAgg.C35


