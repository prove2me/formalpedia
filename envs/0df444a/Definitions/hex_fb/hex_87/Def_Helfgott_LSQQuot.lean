-- Prove2me | Definitions.hex_fb.hex_87.Def_Helfgott_LSQQuot
-- name    : Helfgott_LSQQuot
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-08T10:53:46.646419+00:00
-- url     : https://prove2.me/theorems/fb87f92d-c2b1-5c90-86c9-e52a96d0fce9
-- title:
--   Definitions for the LSQuot chain (Prop 12.2.4)
-- statement:
--   Definitions for the LSQuot chain: Gq book-level, lamQ, Phi2, phiTD and auxiliary functions from calr3 MinorArcs.
-- source:
--   calr3/ternary-goldbach MinorArcs/LSQuot*.lean and Prelim/SmallMuPhi.lean, def declarations.

import Mathlib
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_21.hex_eb.Def_Helfgott_BookConstants
set_option maxHeartbeats 1000000
set_option autoImplicit false

section PortCompat
theorem ite_eq_left {c : Prop} [Decidable c] (h : c) {α : Sort*} {a b : α} : (if c then a else b) = a := if_pos h
theorem ite_eq_right {c : Prop} [Decidable c] (h : ¬c) {α : Sort*} {a b : α} : (if c then a else b) = b := if_neg h
end PortCompat

namespace Helfgott
open Finset Real Filter MeasureTheory
open scoped BigOperators ArithmeticFunction.Moebius
noncomputable section


/-! === phiTD from Prelim/SmallMuPhi === -/
def phiTD : ℕ → ℕ → ℕ → Option (Option ℕ)
  | 0, _, _ => none
  | f + 1, m, d =>
    if m < 2 then some (some 1)
    else if m < d * d then some (some (m - 1))
    else if m % d = 0 then
      (if (m / d) % d = 0 then some none
        else (phiTD f (m / d) (d + 2)).map (Option.map (· * (d - 1))))
    else phiTD f m (d + 2)

/-! === LSQuot1 === -/
noncomputable def Sq (q : ℕ) : ℝ := ∑ p ∈ q.primeFactors, Real.log p / p

/-- The local factor of `f₁` [H, (12.13)]: `(1 + p^{−2/3}) (1 + (p^{1/3} + p^{2/3})/(p(p−1)))⁻¹`. -/

noncomputable def f1p (p : ℕ) : ℝ :=
  (1 + (p : ℝ) ^ (-(2 / 3 : ℝ))) /
    (1 + ((p : ℝ) ^ (1 / 3 : ℝ) + (p : ℝ) ^ (2 / 3 : ℝ)) / ((p : ℝ) * ((p : ℝ) - 1)))

/-- `f₁(q) = ∏_{p ∣ q} f₁(p)` [H, (12.13)]. -/

noncomputable def f1q (q : ℕ) : ℝ := ∏ p ∈ q.primeFactors, f1p p

/-- Ramaré's estimate [H, (12.12)] (`Prelim.ramare_Gq`), for our `Gq`, `Sq`, `f1q`. -/

noncomputable def gf (r : ℕ) : ℝ := ((μ r : ℝ)) ^ 2 / Nat.totient r


noncomputable def gfA : ArithmeticFunction ℝ := ⟨gf, by simp [gf]⟩


/-! === LSQuot2 === -/
noncomputable def kapQ (q : ℕ) : ℝ := 0.3726 * (Real.log q - Sq q) + 0.0274177

/-- `λ(q) = ((q/φ(q)) · 7.4527 f₁(q)/κ(q))³` ([H, (12.33)]). -/

noncomputable def lamQ (q : ℕ) : ℝ := ((q : ℝ) / Nat.totient q * 7.4527 * f1q q / kapQ q) ^ 3

/-- The finite check at `R ∈ [n, n+1)` ([H, (12.31)], strengthened by `log sq ≥ log(10⁵/(n+1))`). -/

def checkC (q n : ℕ) : Prop :=
  (q : ℝ) / Nat.totient q * Gq q n - Real.log n - 1.3325822 - Sq q +
      0.1687 * ((q : ℝ) / Nat.totient q) * f1q q / (n : ℝ) ^ (1 / 3 : ℝ) ≤
    0.3726 * (max (Real.log q) (Real.log (1e5 / ((n : ℝ) + 1))) - Sq q) + 0.0274177

/-! ### Elementary facts -/


/-! === LSQuot3 === -/
noncomputable def primeSetRq (R : ℝ) (q : ℕ) : Finset ℕ := (Icc 1 ⌊R⌋₊).filter Nat.Prime ∪ q.primeFactors


/-! === LSQuot4 === -/
noncomputable def gp (p : ℕ) : ℝ := (p : ℝ) / (p - 1) * f1p p

/-- An antitone majorant of `g` on the primes. -/

noncomputable def gHatQ (p : ℕ) : ℝ :=
  if p ≤ 3 then 1.39953 else if p ≤ 5 then 1.36194 else if p ≤ 7 then 1.3115 else
  if p ≤ 11 then 1.24148 else if p ≤ 13 then 1.21777 else if p ≤ 17 then 1.18326 else
  if p ≤ 19 then 1.17031 else if p ≤ 23 then 1.14988 else if p ≤ 29 then 1.12806 else
  if p ≤ 31 then 1.12235 else (p : ℝ) / (p - 1) * (1 + (p : ℝ) ^ (-(2 / 3 : ℝ)))

/-- An antitone majorant of `log p/p` on the primes. -/

noncomputable def shat (p : ℕ) : ℝ := if p ≤ 2 then Real.log 3 / 3 else Real.log p / p

/-! ### `f₁(p)` via cube roots -/


noncomputable def Gk (k : ℕ) : ℝ := ∏ i ∈ range k, gHatQ (Nat.nth Nat.Prime i)

noncomputable def Sk (k : ℕ) : ℝ := ∑ i ∈ range k, shat (Nat.nth Nat.Prime i)

noncomputable def primk (k : ℕ) : ℕ := ∏ i ∈ range k, Nat.nth Nat.Prime i

noncomputable def kapk (k : ℕ) (x : ℝ) : ℝ := 0.3726 * (Real.log x - Sk k) + 0.0274177


/-! === LSQuot5 === -/
def IHk (k : ℕ) : Prop :=
  0 < kapk k (primk k) ∧
    (7.4527 * Gk k) ^ 21 ≤ (103 / 120 : ℝ) ^ 9 * ((primk k : ℕ) : ℝ) ^ 2 * kapk k (primk k) ^ 21


/-! === LSQuot6 === -/

/-! === LSQuot7 === -/
noncomputable def Phi2 (q n : ℕ) (L : ℝ) : ℝ :=
  (q : ℝ) / Nat.totient q * Gq q n - Real.log n - 1.3325822 - Sq q +
    0.1768 * ((q : ℝ) / Nat.totient q) * f1q q / (n : ℝ) ^ (1 / 3 : ℝ) -
    (0.3414 * (L - Sq q) + 0.6674177)


/-! === LSQuot8 === -/
def lpQ (p : ℕ) : ℚ :=
  if p = 2 then 0.693146 else if p = 3 then 1.098612 else if p = 5 then 1.609437 else
  if p = 7 then 1.945909 else if p = 11 then 2.397895 else if p = 13 then 2.564949 else 0

/-- Rational upper bounds for `f₁(p)`, `p ≤ 13`. -/

def fupQ (p : ℕ) : ℚ :=
  if p = 2 then 0.67254 else if p = 3 then 0.93306 else if p = 5 then 1.0896 else
  if p = 7 then 1.12415 else if p = 11 then 1.12864 else if p = 13 then 1.1241 else 0

/-- `0.6586 log p/p + 0.3414 log p ≥ wlQ p`. -/

def wlQ (p : ℕ) : ℚ := (0.6586 / p + 0.3414) * lpQ p

/-- `0.3414 (log p − log p/p) ≥ rlQ p`. -/

def rlQ (p : ℕ) : ℚ := 0.3414 * (1 - 1 / p) * lpQ p


def KQ (A : ℕ) : ℚ := ∏ p ∈ A.primeFactors, (p : ℚ) / (p - 1)

def FupA (A : ℕ) : ℚ := ∏ p ∈ A.primeFactors, fupQ p

def WQ (A : ℕ) : ℚ := ∑ p ∈ A.primeFactors, wlQ p

def RQ (A : ℕ) : ℚ := ∑ p ∈ A.primeFactors, rlQ p


def tailOK (A : ℕ) : Bool := decide (7.4608 * KQ A * FupA A ≤ 13.75 * (RQ A + 0.6674176))


def phiAll (r : ℕ) : Option (Option ℕ) :=
  if r % 2 = 0 then (if r % 4 = 0 then some none else phiTD r (r / 2) 3) else phiTD (r + 2) r 3


noncomputable def UA (A n : ℕ) : ℕ :=
  ∑ r ∈ Icc 1 n, if Nat.Coprime r A ∧ Squarefree r then
    (1000000000000 + r.totient - 1) / r.totient else 0


def stepAdd (A r : ℕ) : Option ℕ :=
  if Nat.gcd r A = 1 then
    match phiAll r with
    | none => none
    | some none => some 0
    | some (some t) => some ((1000000000000 + t - 1) / t)
  else some 0


def advance (A : ℕ) : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, r, b, acc => if r = b then some acc else none
  | f + 1, r, b, acc =>
    if r = b then some acc else
    match stepAdd A (r + 1) with
    | none => none
    | some d => advance A f (r + 1) b (acc + d)


def blockOK (K c W : ℚ) (U a b j : ℕ) (v : ℚ) : Bool :=
  decide (1 ≤ a) && decide (a ≤ b) && decide (2 ^ j ≤ a ^ 6) && decide (0 < v) &&
    decide (v ^ 3 ≤ a) &&
    decide (K * U / 1000000000000 + c / v ≤ j * 0.693146 / 6 + 1.9999999 + W)

/-- The walk over the blocks. -/

def walkB (A : ℕ) (K c W : ℚ) : ℕ → ℕ → List (ℕ × ℕ × ℕ × ℚ) → Bool
  | _, _, [] => true
  | r, acc, (a, b, j, v) :: rest =>
    match advance A (b - r) r b acc with
    | none => false
    | some acc' => blockOK K c W acc' a b j v && walkB A K c W b acc' rest


/-! === LSQuot8g === -/
def blocksP : List (ℕ × ℕ × ℕ × ℚ) :=
  [(4, 4, 12, (1587 : ℚ) / 1000),
    (5, 5, 13, (1709 : ℚ) / 1000),
    (6, 6, 15, (1817 : ℚ) / 1000),
    (7, 7, 16, (239 : ℚ) / 125),
    (8, 8, 18, (2 : ℚ) / 1),
    (9, 9, 19, (52 : ℚ) / 25),
    (10, 10, 19, (1077 : ℚ) / 500),
    (11, 11, 20, (2223 : ℚ) / 1000),
    (12, 12, 21, (2289 : ℚ) / 1000),
    (13, 13, 22, (2351 : ℚ) / 1000),
    (14, 14, 22, (241 : ℚ) / 100),
    (15, 16, 23, (1233 : ℚ) / 500),
    (17, 18, 24, (2571 : ℚ) / 1000),
    (19, 20, 25, (667 : ℚ) / 250),
    (21, 22, 26, (1379 : ℚ) / 500),
    (23, 24, 27, (2843 : ℚ) / 1000),
    (25, 26, 27, (731 : ℚ) / 250),
    (27, 28, 28, (3 : ℚ) / 1),
    (29, 31, 29, (384 : ℚ) / 125),
    (32, 34, 30, (1587 : ℚ) / 500),
    (35, 37, 30, (3271 : ℚ) / 1000),
    (38, 40, 31, (3361 : ℚ) / 1000),
    (41, 43, 32, (431 : ℚ) / 125),
    (44, 47, 32, (353 : ℚ) / 100),
    (48, 51, 33, (1817 : ℚ) / 500),
    (52, 55, 34, (933 : ℚ) / 250),
    (56, 59, 34, (153 : ℚ) / 40),
    (60, 64, 35, (1957 : ℚ) / 500),
    (65, 69, 36, (201 : ℚ) / 50),
    (70, 74, 36, (4121 : ℚ) / 1000),
    (75, 80, 37, (4217 : ℚ) / 1000),
    (81, 86, 38, (2163 : ℚ) / 500),
    (87, 93, 38, (4431 : ℚ) / 1000),
    (94, 100, 39, (2273 : ℚ) / 500),
    (101, 108, 39, (4657 : ℚ) / 1000),
    (109, 116, 40, (597 : ℚ) / 125),
    (117, 125, 41, (489 : ℚ) / 100),
    (126, 134, 41, (5013 : ℚ) / 1000),
    (135, 144, 42, (5129 : ℚ) / 1000),
    (145, 155, 43, (5253 : ℚ) / 1000),
    (156, 166, 43, (5383 : ℚ) / 1000),
    (167, 178, 44, (2753 : ℚ) / 500),
    (179, 191, 44, (1127 : ℚ) / 200),
    (192, 205, 45, (721 : ℚ) / 125),
    (206, 220, 46, (1181 : ℚ) / 200),
    (221, 236, 46, (1209 : ℚ) / 200),
    (237, 253, 47, (1547 : ℚ) / 250),
    (254, 271, 47, (6333 : ℚ) / 1000),
    (272, 291, 48, (6479 : ℚ) / 1000),
    (292, 312, 49, (3317 : ℚ) / 500),
    (313, 334, 49, (6789 : ℚ) / 1000),
    (335, 358, 50, (1389 : ℚ) / 200),
    (359, 384, 50, (7107 : ℚ) / 1000),
    (385, 411, 51, (3637 : ℚ) / 500),
    (412, 440, 52, (7441 : ℚ) / 1000),
    (441, 471, 52, (7611 : ℚ) / 1000),
    (472, 505, 53, (1557 : ℚ) / 200),
    (506, 541, 53, (996 : ℚ) / 125),
    (542, 579, 54, (8153 : ℚ) / 1000),
    (580, 620, 55, (8339 : ℚ) / 1000),
    (621, 664, 55, (8531 : ℚ) / 1000),
    (665, 711, 56, (1091 : ℚ) / 125),
    (712, 761, 56, (8929 : ℚ) / 1000),
    (762, 815, 57, (9133 : ℚ) / 1000),
    (816, 873, 58, (1168 : ℚ) / 125),
    (874, 935, 58, (9561 : ℚ) / 1000),
    (936, 1001, 59, (9781 : ℚ) / 1000),
    (1002, 1072, 59, (5003 : ℚ) / 500),
    (1073, 1148, 60, (10237 : ℚ) / 1000),
    (1149, 1229, 60, (10473 : ℚ) / 1000),
    (1230, 1316, 61, (5357 : ℚ) / 500),
    (1317, 1409, 62, (10961 : ℚ) / 1000),
    (1410, 1508, 62, (11213 : ℚ) / 1000),
    (1509, 1614, 63, (11469 : ℚ) / 1000),
    (1615, 1728, 63, (2933 : ℚ) / 250),
    (1729, 1850, 64, (6001 : ℚ) / 500),
    (1851, 1980, 65, (6139 : ℚ) / 500),
    (1981, 2119, 65, (12559 : ℚ) / 1000),
    (2120, 2268, 66, (6423 : ℚ) / 500),
    (2269, 2427, 66, (657 : ℚ) / 50),
    (2428, 2597, 67, (336 : ℚ) / 25),
    (2598, 2599, 68, (13747 : ℚ) / 1000)]


/-! === LSQuot9 === -/
def Gsm (n : ℕ) (d2 d3 : Bool) : ℚ :=
  1 + (if 2 ≤ n ∧ d2 = false then 1 else 0) + (if 3 ≤ n ∧ d3 = false then 1 / 2 else 0)


def highP (q : ℕ) : Finset ℕ := q.primeFactors.filter (fun p => ¬ p < 5)


def primes5 : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29]


def ghQ (p : ℕ) : ℚ :=
  if p ≤ 5 then 1.36194 else if p ≤ 7 then 1.3115 else if p ≤ 11 then 1.24148 else
  if p ≤ 13 then 1.21777 else if p ≤ 17 then 1.18326 else if p ≤ 19 then 1.17031 else
  if p ≤ 23 then 1.14988 else 1.12806

/-- Lower bounds for `log p`, `p ∈ {5, …, 29}`. -/

def lp5Q (p : ℕ) : ℚ :=
  if p = 5 then 1.609437 else if p = 7 then 1.945909 else if p = 11 then 2.397895 else
  if p = 13 then 2.564949 else if p = 17 then 2.833212 else if p = 19 then 2.944438 else
  if p = 23 then 3.135494 else if p = 29 then 3.367295 else 0


def Mq (k : ℕ) : ℚ := ((primes5.take k).map (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1))).prod

def Nq (k : ℕ) : ℚ := ((primes5.take k).map ghQ).prod

def Lq5 (k : ℕ) : ℚ := ((primes5.take k).map lp5Q).sum

/-- `n^{1/3}` from below, `log n` from below, `log(10⁵/(n + 1))` from below. -/

def n3Q (n : ℕ) : ℚ := if n = 1 then 1 else if n = 2 then 1.2599 else 1.4422

def lnQ (n : ℕ) : ℚ := if n = 1 then 0 else if n = 2 then 0.693146 else 1.098612

def ellQ (n : ℕ) : ℚ := if n = 1 then 10.819777 else if n = 2 then 10.414313 else 10.126631


def smallQ (n : ℕ) (d2 d3 : Bool) (k : ℕ) : ℚ :=
  let K23 : ℚ := (if d2 then 2 else 1) * (if d3 then 3 / 2 else 1)
  let Z23 : ℚ := (if d2 then 2 * fupQ 2 else 1) * (if d3 then 3 / 2 * fupQ 3 else 1)
  let S23 : ℚ := (if d2 then 0.693146 / 2 else 0) + (if d3 then 1.098612 / 3 else 0)
  let L23 : ℚ := (if d2 then 0.693146 else 0) + (if d3 then 1.098612 else 0)
  K23 * Mq k * Gsm n d2 d3 + 0.1768 * Z23 * Nq k / n3Q n - lnQ n - 1.3325822 - 0.6586 * S23 -
    0.3414 * max (ellQ n) (L23 + Lq5 k) - 0.6674177


/-! === LSQuotRed === -/
def gQ (r : ℕ) : ℚ := if Squarefree r then 1 / (Nat.totient r : ℚ) else 0


def GHwalk : ℕ → ℕ → ℚ → ℚ → Bool
  | 0, _, _, _ => true
  | f + 1, r, G, H =>
    let G' := G + gQ r; let H' := H + 1 / (r : ℚ); decide (H' ≤ G') && GHwalk f (r + 1) G' H'


def radQ (q : ℕ) : ℕ := ∏ p ∈ q.primeFactors, p



end
end Helfgott


