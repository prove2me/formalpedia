-- Prove2me | Definitions.hex_28.hex_9e.Def_YuHalf_M400
-- name    : YuHalf_M400
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-13T06:43:24.534135+00:00
-- url     : https://prove2.me/theorems/289e8c5a-bc91-54a9-8b15-01a1c8be2e5a

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.SplitIfs
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Algebra.SkewMonoidAlgebra.Single
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Multiset.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.NormNum.BigOperators
import Definitions.hex_cf.hex_2e.Def_YuHalf_C2001
import Definitions.hex_e6.hex_7e.Def_YuHalf_C2008
import Definitions.hex_ab.hex_68.Def_YuHalf_C2011
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# C-B3: the reduced base condition as a generic formula (core-only)

`(M)` Lemma 9.11 (9.29) / `QStab.Sec9.BaseReduced` (`QStab/Stage2/Conditions.lean`): for `r ∈ [r₀, r₁]`,
`ρ = √(1 - (r² - 1)²)` and the seven representatives `f = baseFun (baseSets idx)` on `{-1, 1}³`,
`E G((1 + T_ρ f)/2) - (r - 1) B̂(E f) > 0`.

The left side is written once over an arbitrary `QStab.Sec9.Arith α` (`QStab/Stage2/PairExpr.lean`), mirroring
the definitions operation by operation (`refs/check/programs/induction.py`, `base`, l. 352-379; first version by W3):

* the points of `{-1, 1}³` are the codes `0, …, 7` (bit `i` = coordinate `i`, as `QStab.Sec9.code3`);
* the noise kernel factor is `kfac ρ a b = (1 + ρ)/2` if `a = b` and `(1 - ρ)/2` otherwise; the weight of `(x, y)`
  is the product of the three factors (in the order of `Fin.prod_univ_three`);
* `p_x = Σ_{y ∈ S} w(x, y)` and `q_x = Σ_{y ∉ S} w(x, y)` are sums of positive terms (as in `induction.py`; this
  avoids the cancellation in `1 - p_x`, which is tiny for the dual sets), and
  `G(p) = (√(1 + √(4 p q)) - 1) (2p + hλ(h))/(1 + hλ(h))`, `h = 2√(pq)`;
* `E f = (1/8) Σ_y f(y)` and `B̂(m) = (1 - m²)(1 + Σ_j c_j m^j)`.

At `QStab.Sec9.realArith` these are the real quantities (`QStab/Cert/BaseBridge.lean`); the checker
(`QStab/Cert/BaseIv.lean`) evaluates them in the outward-rounded interval arithmetic of
`QStab/Stage2/Cont/Cert/Iv.lean`.
-/

set_option autoImplicit false

namespace QStab.Sec9.CB3

open QStab.Sec9

section Generic

variable {α : Type} (A : Arith α)

/-- The kernel factor for bits `bx, by'`: `(1 + ρ)/2` if equal, `(1 - ρ)/2` otherwise (`kfac`). -/
def kf (ρ : α) (bx by' : Bool) : α :=
  if bx = by' then A.mul (A.add (A.ofInt 1) ρ) (A.ofRat 1 2) else A.mul (A.sub (A.ofInt 1) ρ) (A.ofRat 1 2)

/-- The noise weight `Π_i kfac ρ (x i) (y i)` for codes `x, y` (`Fin.prod_univ_three` order). -/
def wt (ρ : α) (x y : Nat) : α :=
  A.mul (A.mul (kf A ρ (x.testBit 0) (y.testBit 0)) (kf A ρ (x.testBit 1) (y.testBit 1)))
    (kf A ρ (x.testBit 2) (y.testBit 2))

/-- `Σ_{y < 8, (y ∈ S) = b} w(x, y)` (`S` given by its membership test `mem`), summed in the order `y = 0, …, 7`. -/
def wsum (ρ : α) (mem : Nat → Bool) (b : Bool) (x : Nat) : α :=
  (List.range 8).foldl (fun acc y => if mem y = b then A.add acc (wt A ρ x y) else acc) (A.ofInt 0)

/-- `G` in terms of `p` and `q = 1 - p`: `(√(1 + √(4pq)) - 1)(2p + hλ)/(1 + hλ)`, `h = 2√(pq)`,
`λ = L_G + U_G h + V_G h²`. -/
def G2 (p q : α) : α :=
  A.mul (A.sub (A.sqrt (A.add (A.ofInt 1) (A.sqrt (A.mul (A.ofInt 4) (A.mul p q))))) (A.ofInt 1))
    (A.div
      (A.add (A.mul (A.ofInt 2) p)
        (A.mul (A.mul (A.ofInt 2) (A.sqrt (A.mul p q)))
          (A.add (A.add A.LG (A.mul A.UG (A.mul (A.ofInt 2) (A.sqrt (A.mul p q)))))
            (A.mul A.VG (A.sq (A.mul (A.ofInt 2) (A.sqrt (A.mul p q))))))))
      (A.add (A.ofInt 1)
        (A.mul (A.mul (A.ofInt 2) (A.sqrt (A.mul p q)))
          (A.add (A.add A.LG (A.mul A.UG (A.mul (A.ofInt 2) (A.sqrt (A.mul p q)))))
            (A.mul A.VG (A.sq (A.mul (A.ofInt 2) (A.sqrt (A.mul p q)))))))))

/-- `ρ(r) = √(1 - (r² - 1)²)` (`rhoOf`). -/
def rhoA (r : α) : α := A.sqrt (A.sub (A.ofInt 1) (A.sq (A.sub (A.sq r) (A.ofInt 1))))

/-- `E G((1 + T_ρ f)/2) = (1/8) Σ_x G(p_x, q_x)`, summed in the order `x = 0, …, 7`. -/
def EG (ρ : α) (mem : Nat → Bool) : α :=
  A.mul ((List.range 8).foldl (fun acc x => A.add acc (G2 A (wsum A ρ mem true x) (wsum A ρ mem false x)))
    (A.ofInt 0)) (A.ofRat 1 8)

/-- `E f = (1/8) Σ_y f(y)`. -/
def Ef (mem : Nat → Bool) : α :=
  A.mul ((List.range 8).foldl (fun acc y => A.add acc (if mem y then A.ofInt 1 else A.ofInt (-1)))
    (A.ofInt 0)) (A.ofRat 1 8)

/-- `m^(n+1)` by repeated multiplication (`m^(j+1) = m^j · m`). -/
def powS (m : α) : Nat → α
  | 0 => m
  | n + 1 => A.mul (powS m n) m

/-- `P̂(m) = 1 + Σ_{j=0}^{11} (coef_j / 10⁹) m^{j+1}` (`Phat`; `coef` = the list `10⁹ c₁, …, 10⁹ c₁₂`). -/
def PhatA (coef : List Int) (m : α) : α :=
  (List.range 12).foldl (fun acc j => A.add acc (A.mul (A.ofRat (coef.getD j 0) 1000000000) (powS A m j)))
    (A.ofInt 1)

/-- `B̂(m) = (1 - m²) P̂(m)`. -/
def BhatA (coef : List Int) (m : α) : α := A.mul (A.sub (A.ofInt 1) (A.sq m)) (PhatA A coef m)

/-- The base gap `E G((1 + T_ρ f)/2) - (r - 1) B̂(E f)`, `ρ = ρ(r)`, for the function with positive set `mem`. -/
def baseGap (coef : List Int) (mem : Nat → Bool) (r : α) : α :=
  A.sub (EG A (rhoA A r) mem) (A.mul (A.sub r (A.ofInt 1)) (BhatA A coef (Ef A mem)))

end Generic

/-- Membership tests of the seven base sets (`baseSets`): `{7}`, `{7,6}`, `{7,6,5}`, `{1,…,7}`, `{2,…,7}`,
`{3,…,7}`, `{3,5,6,7}`. -/
def memOf : Nat → Nat → Bool
  | 0, y => y == 7
  | 1, y => y == 7 || y == 6
  | 2, y => y == 7 || y == 6 || y == 5
  | 3, y => Nat.ble 1 y && Nat.ble y 7
  | 4, y => Nat.ble 2 y && Nat.ble y 7
  | 5, y => Nat.ble 3 y && Nat.ble y 7
  | _, y => y == 3 || y == 5 || y == 6 || y == 7

end QStab.Sec9.CB3
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Scalar conditions (S1)-(S6) and reductions for (S3) and (S4) ((M) Section 9.4, Lemmas 9.5, 9.9, 9.11)

This file defines the cell-level scalar hypotheses (S1)-(S6) of (M) Lemma 9.5 (l. 2384-2421), polynomial
divided-difference identities for the profile `B̂` ((M) (9.9)-(9.11), l. 2317-2348), the endpoint reduction
of closure (M) Lemma 9.9 (l. 2950-2968), and the seven-function reduction of the three-coordinate base case
(M) Lemma 9.11 (l. 3051-3078).

Paper references:
* `refs/M/qstability_below_one_v6.txt` lines 2312-2421, 2949-2978, 3050-3079.
* `refs/check/corrections_and_improvements.tex` lines 440-488 (Proposition `induction`).
* `refs/check/programs/induction.py` lines 320-396.
-/

namespace QStab.Sec9

universe u

/-! ## Cell parameter sanity (`induction.py` l. 384-388) -/

/-- Basic parameter inequalities of a cell (`induction.py`, `linkage`, l. 384, 388):
`1 < r₀ < r₁ < 7/5`, `0 < α < 1`, `Λ > 0`, `μ > 0`, and `0 < d₀ < d₁ < 1/2`. -/
def CellSane (c : Cell) : Prop :=
  1 < c.r0 ∧ c.r0 < c.r1 ∧ c.r1 < 7 / 5 ∧
    0 < c.alpha ∧ c.alpha < 1 ∧ 0 < c.Lam ∧ 0 < c.mu ∧
    0 < c.d0 ∧ c.d0 < c.d1 ∧ c.d1 < 1 / 2

/-! ## Profile identities ((M) (9.9)-(9.11), l. 2317-2346, 2511-2518) -/

/-- `P̂(0) = 1` ((M) (9.9), l. 2318). -/
theorem Phat_zero (c : Cell) : Phat c 0 = 1 := by
  unfold Phat
  simp

/-- `B̂(0) = 1` ((M) l. 2321). -/
theorem Bhat_zero (c : Cell) : Bhat c 0 = 1 := by
  unfold Bhat
  rw [Phat_zero]
  ring

/-- `B̂(1) = 0` ((M) l. 2321). -/
theorem Bhat_one (c : Cell) : Bhat c 1 = 0 := by
  unfold Bhat
  ring

/-- `B̂(-1) = 0` ((M) l. 2321). -/
theorem Bhat_neg_one (c : Cell) : Bhat c (-1) = 0 := by
  unfold Bhat
  ring

/-- `B̂(m) = Σ_{k=0}^{14} b_k m^k` ((M) l. 2338). -/
theorem Bhat_eq_polyEval (c : Cell) (m : ℝ) :
    Bhat c m = polyEval (fun k => (bcoef c k : ℝ)) 14 m := by
  have hp : ∀ j : Fin 12, ((c.coef j : ℝ) / 10 ^ 9) * m ^ (j.val + 1) =
      (pcoef c (j.val + 1) : ℝ) * m ^ (j.val + 1) := by
    intro j
    congr 1
    unfold pcoef
    have hj1 : j.val + 1 ≠ 0 := by omega
    have hj2 : j.val + 1 ≤ 12 := by omega
    rw [if_neg hj1, dif_pos hj2]
    have hfin : (⟨j.val + 1 - 1, by omega⟩ : Fin 12) = j := by ext; simp
    rw [hfin]
    push_cast
    rfl
  unfold Bhat Phat polyEval
  simp_rw [hp]
  rw [Fin.sum_univ_eq_sum_range (fun k => (pcoef c (k + 1) : ℝ) * m ^ (k + 1)) 12]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  unfold bcoef
  have hp0 : pcoef c 0 = 1 := rfl
  have hp13 : pcoef c 13 = 0 := rfl
  have hp14 : pcoef c 14 = 0 := rfl
  norm_num [hp0, hp13, hp14]
  ring

private lemma pow_add_and_sub_term (k j : ℕ) (m x : ℝ) :
    x ^ j * m ^ (k - j) * (k.choose j : ℝ) =
      (if j = 0 then (k.choose j : ℝ) * m ^ (k - j) * x ^ j else 0) +
      x * (if j % 2 = 1 then (k.choose j : ℝ) * m ^ (k - j) * x ^ (j - 1) else 0) +
      x ^ 2 * (if 2 ≤ j ∧ j % 2 = 0 then (k.choose j : ℝ) * m ^ (k - j) * x ^ (j - 2) else 0) ∧
    (-x) ^ j * m ^ (k - j) * (k.choose j : ℝ) =
      (if j = 0 then (k.choose j : ℝ) * m ^ (k - j) * x ^ j else 0) -
      x * (if j % 2 = 1 then (k.choose j : ℝ) * m ^ (k - j) * x ^ (j - 1) else 0) +
      x ^ 2 * (if 2 ≤ j ∧ j % 2 = 0 then (k.choose j : ℝ) * m ^ (k - j) * x ^ (j - 2) else 0) := by
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simp
  · have hj0 : j ≠ 0 := by omega
    rcases Nat.mod_two_eq_zero_or_one j with hmod | hmod
    · have hj2 : 2 ≤ j := by omega
      have heven : Even j := Nat.even_iff.mpr hmod
      have hxpow : x ^ j = x ^ 2 * x ^ (j - 2) := by
        conv_lhs => rw [show j = 2 + (j - 2) by omega, pow_add]
      have hnxpow : (-x) ^ j = x ^ 2 * x ^ (j - 2) := by
        rw [heven.neg_pow, hxpow]
      simp only [hj0, hmod, hj2, true_and, if_true, if_false, zero_ne_one, mul_zero, zero_add, sub_zero]
      exact ⟨by rw [hxpow]; ring, by rw [hnxpow]; ring⟩
    · have hodd : Odd j := Nat.odd_iff.mpr hmod
      have hxpow : x ^ j = x * x ^ (j - 1) := by
        conv_lhs => rw [show j = 1 + (j - 1) by omega, pow_add, pow_one]
      have hnxpow : (-x) ^ j = -(x * x ^ (j - 1)) := by
        rw [hodd.neg_pow, hxpow]
      simp only [hj0, hmod, one_ne_zero, and_false, if_true, if_false, mul_zero, add_zero, zero_add, zero_sub]
      exact ⟨by rw [hxpow]; ring, by rw [hnxpow]; ring⟩

private lemma pow_add_and_sub (k : ℕ) (m x : ℝ) :
    (m + x) ^ k = m ^ k +
      x * (∑ j ∈ Finset.range (k + 1),
        if j % 2 = 1 then (k.choose j : ℝ) * m ^ (k - j) * x ^ (j - 1) else 0) +
      x ^ 2 * (∑ j ∈ Finset.range (k + 1),
        if 2 ≤ j ∧ j % 2 = 0 then (k.choose j : ℝ) * m ^ (k - j) * x ^ (j - 2) else 0) ∧
    (m - x) ^ k = m ^ k -
      x * (∑ j ∈ Finset.range (k + 1),
        if j % 2 = 1 then (k.choose j : ℝ) * m ^ (k - j) * x ^ (j - 1) else 0) +
      x ^ 2 * (∑ j ∈ Finset.range (k + 1),
        if 2 ≤ j ∧ j % 2 = 0 then (k.choose j : ℝ) * m ^ (k - j) * x ^ (j - 2) else 0) := by
  have hm0 : m ^ k = ∑ j ∈ Finset.range (k + 1),
      if j = 0 then (k.choose j : ℝ) * m ^ (k - j) * x ^ j else 0 := by
    rw [Finset.sum_ite_eq' (Finset.range (k + 1)) 0]
    simp
  have h1 : m + x = x + m := add_comm m x
  have h2 : m - x = -x + m := by ring
  refine ⟨?_, ?_⟩
  · rw [h1, add_pow x m k, hm0, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (pow_add_and_sub_term k j m x).1
  · rw [h2, add_pow (-x) m k, hm0, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (pow_add_and_sub_term k j m x).2

/-- Divided-difference expansion of a polynomial `P(m) = Σ_{k=0}^n b_k m^k` at `m ± x`
((M) (9.10)-(9.11), l. 2328-2346). -/
theorem polyEval_add_and_sub (b : ℕ → ℝ) (n : ℕ) (m x : ℝ) :
    polyEval b n (m + x) = polyEval b n m + x * ddC b n m x - x ^ 2 * ddA b n m x ∧
      polyEval b n (m - x) = polyEval b n m - x * ddC b n m x - x ^ 2 * ddA b n m x := by
  refine ⟨?_, ?_⟩
  · unfold polyEval ddC ddA
    rw [mul_neg, sub_neg_eq_add, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(pow_add_and_sub k m x).1]; ring
  · unfold polyEval ddC ddA
    rw [mul_neg, sub_neg_eq_add, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(pow_add_and_sub k m x).2]; ring

/-- `B̂(m + x) = B̂(m) + x C(m, x) - x² A(m, x)` ((M) (9.10)-(9.11), l. 2328-2346). -/
theorem Bhat_add (c : Cell) (m x : ℝ) :
    Bhat c (m + x) = Bhat c m + x * Cc c m x - x ^ 2 * Ac c m x := by
  rw [Bhat_eq_polyEval c (m + x), Bhat_eq_polyEval c m]
  exact (polyEval_add_and_sub (fun k => (bcoef c k : ℝ)) 14 m x).1

/-- `B̂(m - x) = B̂(m) - x C(m, x) - x² A(m, x)` ((M) (9.10)-(9.11), l. 2328-2346). -/
theorem Bhat_sub (c : Cell) (m x : ℝ) :
    Bhat c (m - x) = Bhat c m - x * Cc c m x - x ^ 2 * Ac c m x := by
  rw [Bhat_eq_polyEval c (m - x), Bhat_eq_polyEval c m]
  exact (polyEval_add_and_sub (fun k => (bcoef c k : ℝ)) 14 m x).2

/-- `(B̂(m + x) + B̂(m - x)) / 2 = B̂(m) - x² A(m, x)` ((M) l. 2511-2514). -/
theorem Bhat_avg (c : Cell) (m x : ℝ) :
    (Bhat c (m + x) + Bhat c (m - x)) / 2 = Bhat c m - x ^ 2 * Ac c m x := by
  rw [Bhat_add, Bhat_sub]
  ring

/-- `B̂(m + x) - B̂(m - x) = 2 x C(m, x)` ((M) (9.10), l. 2328-2335). -/
theorem Bhat_diff (c : Cell) (m x : ℝ) :
    Bhat c (m + x) - Bhat c (m - x) = 2 * x * Cc c m x := by
  rw [Bhat_add, Bhat_sub]
  ring

/-- `α B̂(m + x) + (1 - α) B̂(m - x) = B̂(m) - x² A(m, x) + (2α - 1) x C(m, x)` ((M) l. 2516-2518). -/
theorem Bhat_weighted (c : Cell) (m x : ℝ) :
    (c.alpha : ℝ) * Bhat c (m + x) + (1 - (c.alpha : ℝ)) * Bhat c (m - x) =
      Bhat c m - x ^ 2 * Ac c m x + (2 * (c.alpha : ℝ) - 1) * x * Cc c m x := by
  rw [Bhat_add, Bhat_sub]
  ring

/-! ## Scalar conditions (S1)-(S6) of (M) Lemma 9.5 (l. 2384-2421) -/

/-- **(S1) Pair inequality** ((M) Lemma 9.5 (S1), (9.13), l. 2385-2389):
for all `δ ∈ [d₀, d₁]` and `0 ≤ p₀ < p₁ ≤ 1`, with `s² = 4δ(1 - δ)`,
`D > 0` and `D(S + Λ D) > μ s² w²`. -/
def PairInequality (c : Cell) : Prop :=
  ∀ (δ p0 p1 : ℝ), (c.d0 : ℝ) ≤ δ → δ ≤ (c.d1 : ℝ) → 0 ≤ p0 → p0 < p1 → p1 ≤ 1 →
    0 < pairD δ p0 p1 ∧
      4 * δ * (1 - δ) * (c.mu : ℝ) * pairW p0 p1 ^ 2 <
        pairD δ p0 p1 * (pairS (c.alpha : ℝ) p0 p1 + (c.Lam : ℝ) * pairD δ p0 p1)

/-- **(S2) Profile positivity** ((M) Lemma 9.5 (S2), l. 2391-2392):
`P̂(m) > 0` on `[-1, 1]`. -/
def ProfilePos (c : Cell) : Prop :=
  ∀ m : ℝ, -1 ≤ m → m ≤ 1 → 0 < Phat c m

/-- From (S2), `B̂(m) = (1 - m²) P̂(m) ≥ 0` on `[-1, 1]` ((M) Lemma 9.5 (S2), l. 2391-2392). -/
theorem Bhat_nonneg {c : Cell} (hP : ProfilePos c) {m : ℝ} (hm0 : -1 ≤ m) (hm1 : m ≤ 1) :
    0 ≤ Bhat c m := by
  unfold Bhat
  have hm2 : 0 ≤ 1 - m ^ 2 := by nlinarith
  exact mul_nonneg hm2 (hP m hm0 hm1).le

/-- **(S3) Closure** ((M) Lemma 9.5 (S3), (9.14), l. 2393-2399):
for all `r ∈ [r₀, r₁]` and `(m, x) ∈ Ω`,
`A [B̂(m) + (2α - 1) x C + (Λ - 1) x² A] ≤ μ (1 + r)² (1 - ((r - 1)/L_G) C)²`. -/
def Closure (c : Cell) : Prop :=
  ∀ (r m x : ℝ), (c.r0 : ℝ) ≤ r → r ≤ (c.r1 : ℝ) → InOmega m x →
    closureLHS c m x ≤ closureRHS c r m x

/-- **(S4) Base case** ((M) Lemma 9.5 (S4), (9.15), l. 2401-2408):
for every `ρ` in the cell `c` and every increasing Boolean `f` with at most three active coordinates,
`E G((1 + T_ρ f)/2) ≥ ψ(ρ) B̂(E f)`, with strict inequality unless `f` is constant or a dictator. -/
def BaseCase (c : Cell) : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) (ρ : ℝ),
    InCell c ρ → IsBoolean f → Monotone f → (activeSet f).card ≤ 3 →
      psi ρ * Bhat c (E f) ≤ E (fun x => G ((1 + T ρ f x) / 2)) ∧
        (¬ IsConst f → ¬ IsDictator f →
          psi ρ * Bhat c (E f) < E (fun x => G ((1 + T ρ f x) / 2)))

/-- **(S5) Root monotonicity** ((M) Lemma 9.5 (S5), (9.16), l. 2409-2413):
for every `s ∈ [0, r₁² - 1]`, `1 - max(α, 1 - α)/Λ - (s / L_G) √(μ / Λ) > 0`. -/
def RootMono (c : Cell) : Prop :=
  ∀ s : ℝ, 0 ≤ s → s ≤ (c.r1 : ℝ) ^ 2 - 1 →
    0 < 1 - max (c.alpha : ℝ) (1 - (c.alpha : ℝ)) / (c.Lam : ℝ) -
      (s / (LG : ℝ)) * Real.sqrt ((c.mu : ℝ) / (c.Lam : ℝ))

/-- **(S6) Cell linkage** ((M) Lemma 9.5 (S6), l. 2415-2419):
if `ρ` lies in the cell `c`, then `δ = (1 - ρ)/2 ∈ [d₀, d₁]`. -/
def LinkageCell (c : Cell) : Prop :=
  ∀ ρ : ℝ, InCell c ρ → (c.d0 : ℝ) ≤ (1 - ρ) / 2 ∧ (1 - ρ) / 2 ≤ (c.d1 : ℝ)

/-- All scalar hypotheses of (M) Lemma 9.5 for the cell `c` (l. 2384-2421). -/
structure CellConds (c : Cell) : Prop where
  /-- parameter sanity -/
  sane : CellSane c
  /-- (S1) pair inequality -/
  s1 : PairInequality c
  /-- (S2) profile positivity -/
  s2 : ProfilePos c
  /-- (S3) closure -/
  s3 : Closure c
  /-- (S4) three-coordinate base case -/
  s4 : BaseCase.{u} c
  /-- (S5) root monotonicity -/
  s5 : RootMono c
  /-- (S6) δ-range linkage -/
  s6 : LinkageCell c

/-! ## Endpoint reduction of (S3) ((M) Lemma 9.9, l. 2950-2968) -/

/-- The polynomial endpoint conditions of (M) Lemma 9.9 (l. 2950-2956) on `Ω`:
`J₁(m, x) > 0`, `V₀(m, x) > 0`, and `V₁(m, x) > 0`. -/
def ClosureEndpoints (c : Cell) : Prop :=
  ∀ (m x : ℝ), InOmega m x →
    0 < J1 c m x ∧ 0 < Vend c (c.r0 : ℝ) m x ∧ 0 < Vend c (c.r1 : ℝ) m x

/-- (M) Lemma 9.9 (l. 2950-2968): if `J₁ > 0`, `V₀ > 0`, `V₁ > 0` on `Ω`, then the closure inequality (9.14)
holds for every `r ∈ [r₀, r₁]` and `(m, x) ∈ Ω`. -/
theorem closure_of_endpoints {c : Cell} (hs : CellSane c) (he : ClosureEndpoints c) :
    Closure c := by
  obtain ⟨hr0, hr01, _, _, _, _, hmu, _, _, _⟩ := hs
  have hr0R : (1 : ℝ) < (c.r0 : ℝ) := by exact_mod_cast hr0
  have hr01R : (c.r0 : ℝ) < (c.r1 : ℝ) := by exact_mod_cast hr01
  have hmuR : (0 : ℝ) < (c.mu : ℝ) := by exact_mod_cast hmu
  intro r m x hrr0 hrr1 hΩ
  obtain ⟨hJ1, hV0, hV1⟩ := he m x hΩ
  unfold Vend at hV0 hV1
  unfold J1 at hJ1
  set r0 := (c.r0 : ℝ)
  set r1 := (c.r1 : ℝ)
  set C := Cc c m x
  set γ : ℝ → ℝ := fun u => (1 + u) * (1 - (u - 1) / (LG : ℝ) * C)
  have hdiff_sq : 0 < r1 ^ 2 - r0 ^ 2 := by nlinarith
  set t := (r ^ 2 - r0 ^ 2) / (r1 ^ 2 - r0 ^ 2)
  have ht0 : 0 ≤ t := div_nonneg (by nlinarith) hdiff_sq.le
  have ht1 : 0 ≤ 1 - t := by
    have e : 1 - t = (r1 ^ 2 - r ^ 2) / (r1 ^ 2 - r0 ^ 2) := by
      dsimp [t]; field_simp [hdiff_sq.ne']; ring
    rw [e]
    exact div_nonneg (by nlinarith) hdiff_sq.le
  have hconv_sq : (1 - t) * r0 ^ 2 + t * r1 ^ 2 = r ^ 2 := by
    dsimp [t]; field_simp [hdiff_sq.ne']; ring
  have hconv_r : (1 - t) * r0 + t * r1 ≤ r := by
    have hsq : ((1 - t) * r0 + t * r1) ^ 2 ≤ r ^ 2 := by
      have e : r ^ 2 - ((1 - t) * r0 + t * r1) ^ 2 = (1 - t) * t * (r1 - r0) ^ 2 := by
        linear_combination -hconv_sq
      have hnn : 0 ≤ (1 - t) * t * (r1 - r0) ^ 2 := by positivity
      linarith
    nlinarith
  have hγ_conc : (1 - t) * γ r0 + t * γ r1 ≤ γ r := by
    have e : γ r - ((1 - t) * γ r0 + t * γ r1) =
        (r - ((1 - t) * r0 + t * r1)) - (r ^ 2 - ((1 - t) * r0 ^ 2 + t * r1 ^ 2)) * (C / (LG : ℝ)) := by
      dsimp [γ]; ring
    rw [hconv_sq] at e
    linarith
  have hJ0 : 0 < 1 - (r0 - 1) / (LG : ℝ) * C := by
    have hr1_sub : 0 < r1 - 1 := by linarith
    have e : 1 - (r0 - 1) / (LG : ℝ) * C =
        ((r1 - r0) / (r1 - 1)) * 1 + ((r0 - 1) / (r1 - 1)) * (1 - (r1 - 1) / (LG : ℝ) * C) := by
      field_simp [hr1_sub.ne']; ring
    rw [e]
    have h1 : 0 < (r1 - r0) / (r1 - 1) := div_pos (by linarith) hr1_sub
    have h2 : 0 < (r0 - 1) / (r1 - 1) := div_pos (by linarith) hr1_sub
    nlinarith
  have hγ0_pos : 0 < γ r0 := mul_pos (by linarith) hJ0
  have hγ1_pos : 0 < γ r1 := mul_pos (by linarith) hJ1
  have hRHS_eq : ∀ u, closureRHS c u m x = (c.mu : ℝ) * γ u ^ 2 := by
    intro u; unfold closureRHS; dsimp [γ, C]; ring
  rcases le_total (γ r0) (γ r1) with hle | hle
  · have hγ_ge : γ r0 ≤ γ r := by
      have : γ r0 ≤ (1 - t) * γ r0 + t * γ r1 := by nlinarith
      exact this.trans hγ_conc
    have hsq_ge : γ r0 ^ 2 ≤ γ r ^ 2 := by nlinarith
    have hRHS_ge : closureRHS c r0 m x ≤ closureRHS c r m x := by
      rw [hRHS_eq r0, hRHS_eq r]
      exact mul_le_mul_of_nonneg_left hsq_ge hmuR.le
    linarith
  · have hγ_ge : γ r1 ≤ γ r := by
      have : γ r1 ≤ (1 - t) * γ r0 + t * γ r1 := by nlinarith
      exact this.trans hγ_conc
    have hsq_ge : γ r1 ^ 2 ≤ γ r ^ 2 := by nlinarith
    have hRHS_ge : closureRHS c r1 m x ≤ closureRHS c r m x := by
      rw [hRHS_eq r1, hRHS_eq r]
      exact mul_le_mul_of_nonneg_left hsq_ge hmuR.le
    linarith

/-! ## Seven-function reduction of (S4) ((M) Lemma 9.11, l. 3051-3078; `induction.py` l. 352-379) -/

/-- The reduced three-coordinate base condition ((M) Lemma 9.11 (9.29), l. 3051-3059; `induction.py`, `base`,
l. 352-379): for every `r ∈ [r₀, r₁]` (with `ρ = rhoOf r = √(1 - (r² - 1)²)`) and each of the seven
representatives `f = baseFun (baseSets idx)` (`idx : Fin 7`, the six biased up-sets and `Maj₃`),
`E G((1 + T_ρ f)/2) > (r - 1) B̂(E f)`. -/
def BaseReduced (c : Cell) : Prop :=
  ∀ (r : ℝ), (c.r0 : ℝ) ≤ r → r ≤ (c.r1 : ℝ) → ∀ idx : Fin 7,
    let ρ := rhoOf r
    let f := baseFun (baseSets idx)
    (r - 1) * Bhat c (E f) < E (fun x => G ((1 + T ρ f x) / 2))

private lemma baseFun_isBounded (S : Finset ℕ) : IsBounded (baseFun S) := by
  intro x
  unfold baseFun
  split_ifs <;> norm_num

/-- For majority on three coordinates (`baseSets 6 = {3, 5, 6, 7}`), `E Maj₃ = 0`, `B̂(E Maj₃) = 1`, and by oddness
and Lemma 9.2(c), `E G((1 + T_ρ Maj₃)/2) = E ψ(T_ρ Maj₃)` for `ρ ∈ [-1, 1]` ((M) Proof of Lemma 9.11,
l. 3074-3076). -/
theorem E_G_maj3_eq_E_psi (c : Cell) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    E (baseFun (baseSets 6)) = 0 ∧
      Bhat c (E (baseFun (baseSets 6))) = 1 ∧
      E (fun x => G ((1 + T ρ (baseFun (baseSets 6)) x) / 2)) =
        E (fun x => psi (T ρ (baseFun (baseSets 6)) x)) := by
  set f := baseFun (baseSets 6)
  have hodd : ∀ x : Fin 3 → Bool, f (fun i => !x i) = -f x := by
    intro x
    change baseFun (baseSets 6) (fun i => !x i) = -baseFun (baseSets 6) x
    unfold baseFun baseSets code3
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> simp [h0, h1, h2]
  have hEf : E f = 0 := by
    have h1 := E_comp_not f
    have h2 : (fun x : Fin 3 → Bool => f (fun i => !x i)) = fun x => (-1 : ℝ) * f x := by
      funext x; rw [hodd x]; ring
    rw [h2, E_smul] at h1
    linarith
  refine ⟨hEf, by rw [hEf, Bhat_zero], ?_⟩
  have hT_odd : ∀ x : Fin 3 → Bool, T ρ f (fun i => !x i) = -T ρ f x := by
    intro x
    have h1 := T_comp_reflectMask ρ (fun _ : Fin 3 => true) f x
    have hm : ∀ y : Fin 3 → Bool, reflectMask (fun _ : Fin 3 => true) y = fun i => !y i := by
      intro y; funext i; simp [reflectMask]
    rw [hm x] at h1
    have h2 : (fun y => f (reflectMask (fun _ : Fin 3 => true) y)) = fun y => (-1 : ℝ) * f y := by
      funext y; rw [hm y, hodd y]; ring
    rw [← h1, h2, T_smul]
    ring
  have hcomp := E_comp_not (fun x : Fin 3 → Bool => G ((1 + T ρ f x) / 2))
  have hsymm : ∀ x : Fin 3 → Bool,
      G ((1 + T ρ f x) / 2) + G ((1 + T ρ f (fun i => !x i)) / 2) = 2 * psi (T ρ f x) := by
    intro x
    have hTx : |T ρ f x| ≤ 1 := abs_T_le_one hρ (baseFun_isBounded (baseSets 6)) x
    obtain ⟨hTl, hTu⟩ := abs_le.mp hTx
    have hp0 : 0 ≤ (1 + T ρ f x) / 2 := by linarith
    have hp1 : (1 + T ρ f x) / 2 ≤ 1 := by linarith
    have hG := G_add_symm hp0 hp1
    rw [hT_odd x, show (1 + -T ρ f x) / 2 = 1 - (1 + T ρ f x) / 2 by ring, hG,
      show 2 * ((1 + T ρ f x) / 2) - 1 = T ρ f x by ring]
  have hsum := E_add (fun x => G ((1 + T ρ f x) / 2)) (fun x => G ((1 + T ρ f (fun i => !x i)) / 2))
  have hfun_eq : (fun x => G ((1 + T ρ f x) / 2) + G ((1 + T ρ f (fun i => !x i)) / 2)) =
      fun x => 2 * psi (T ρ f x) := funext hsymm
  rw [hfun_eq, E_smul, hcomp] at hsum
  linarith

private lemma fc_eq_zero_of_not_mem_activeSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} {S : Finset ι} {i : ι} (hiS : i ∈ S) (hi : i ∉ activeSet f) :
    fc f S = 0 := by
  have hna : ∀ x, f (Function.update x i true) = f (Function.update x i false) := by
    intro x
    by_contra hne
    apply hi
    simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨x, hne⟩
  unfold fc
  rw [← Compression.E_secS i (fun x => f x * chi S x)]
  have hzero : secS i (fun x => f x * chi S x) = fun _ => 0 := by
    funext x
    unfold secS
    dsimp only
    have hchi : ∀ b : Bool, chi S (Function.update x i b) =
        sgn b * ∏ j ∈ S.erase i, sgn (x j) := by
      intro b
      unfold chi
      rw [← Finset.mul_prod_erase S _ hiS, Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hna x, hchi true, hchi false]
    simp [sgn]
  rw [hzero, E_const]

private lemma eq_of_eq_on_activeSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} {x y : ι → Bool} (hxy : ∀ i ∈ activeSet f, x i = y i) :
    f x = f y := by
  rw [fourier_expansion f x, fourier_expansion f y]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : S ⊆ activeSet f
  · congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [hxy i (hS hi)]
  · obtain ⟨i, hiS, hiA⟩ := Finset.not_subset.mp hS
    rw [fc_eq_zero_of_not_mem_activeSet hiS hiA, zero_mul, zero_mul]

private lemma chi_comp_proj {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (emb : α ↪ β) (U : Finset α) (x : β → Bool) :
    chi U (fun a => x (emb a)) = chi (U.map emb) x := by
  unfold chi
  rw [Finset.prod_map]

private lemma E_chi_eq {β : Type*} [Fintype β] [DecidableEq β] (S : Finset β) :
    E (chi S) = if S = ∅ then 1 else 0 := by
  have h := E_chi_mul_chi S ∅
  simpa only [chi_empty, mul_one] using h

private lemma E_comp_proj {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (emb : α ↪ β) (g : (α → Bool) → ℝ) :
    E (fun x : β → Bool => g (fun a => x (emb a))) = E g := by
  have hg : (fun x : β → Bool => g (fun a => x (emb a))) =
      fun x => ∑ U : Finset α, fc g U * chi (U.map emb) x := by
    funext x
    rw [fourier_expansion g (fun a => x (emb a))]
    exact Finset.sum_congr rfl fun U _ => by rw [chi_comp_proj]
  rw [hg, E_sum]
  simp_rw [E_smul, E_chi_eq, Finset.map_eq_empty]
  simp [fc_empty]

private lemma T_sum {ι γ : Type*} [Fintype ι] [DecidableEq ι] (ρ : ℝ) (s : Finset γ)
    (F : γ → (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ (fun y => ∑ c ∈ s, F c y) x = ∑ c ∈ s, T ρ (F c) x := by
  unfold T
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma T_comp_proj {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (emb : α ↪ β) (ρ : ℝ) (g : (α → Bool) → ℝ) (x : β → Bool) :
    T ρ (fun y : β → Bool => g (fun a => y (emb a))) x = T ρ g (fun a => x (emb a)) := by
  have hg : (fun y : β → Bool => g (fun a => y (emb a))) =
      fun y => ∑ U : Finset α, fc g U * chi (U.map emb) y := by
    funext y
    rw [fourier_expansion g (fun a => y (emb a))]
    exact Finset.sum_congr rfl fun U _ => by rw [chi_comp_proj]
  rw [hg, T_sum, T_eq_sum_fc]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [T_smul, T_chi, Finset.card_map, ← chi_comp_proj]
  ring

private def eval8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (x : Fin 3 → Bool) : Bool :=
  match x 0, x 1, x 2 with
  | false, false, false => b0
  | true,  false, false => b1
  | false, true,  false => b2
  | true,  true,  false => b3
  | false, false, true  => b4
  | true,  false, true  => b5
  | false, true,  true  => b6
  | true,  true,  true  => b7

private def mono8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Bool :=
  (!b0 || b1) && (!b0 || b2) && (!b0 || b4) &&
  (!b1 || b3) && (!b1 || b5) &&
  (!b2 || b3) && (!b2 || b6) &&
  (!b4 || b5) && (!b4 || b6) &&
  (!b3 || b7) && (!b5 || b7) && (!b6 || b7)

private lemma classify_mono8 :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      mono8 b0 b1 b2 b3 b4 b5 b6 b7 = true →
      (∀ x : Fin 3 → Bool, eval8 b0 b1 b2 b3 b4 b5 b6 b7 x = false) ∨
      (∀ x : Fin 3 → Bool, eval8 b0 b1 b2 b3 b4 b5 b6 b7 x = true) ∨
      (∃ i : Fin 3, ∀ x : Fin 3 → Bool, eval8 b0 b1 b2 b3 b4 b5 b6 b7 x = x i) ∨
      (∃ idx : Fin 7, ∃ σ : Equiv.Perm (Fin 3),
        ∀ x : Fin 3 → Bool, eval8 b0 b1 b2 b3 b4 b5 b6 b7 x =
          decide (code3 (fun k => x (σ k)) ∈ baseSets idx)) := by
  decide

private def pt3 (b0 b1 b2 : Bool) : Fin 3 → Bool := ![b0, b1, b2]

private lemma pt3_le {b0 b1 b2 c0 c1 c2 : Bool} (h0 : b0 ≤ c0) (h1 : b1 ≤ c1) (h2 : b2 ≤ c2) :
    pt3 b0 b1 b2 ≤ pt3 c0 c1 c2 := by
  intro i
  fin_cases i <;> assumption

private lemma eq_pt3 (x : Fin 3 → Bool) : pt3 (x 0) (x 1) (x 2) = x := by
  funext i
  fin_cases i <;> rfl

open Classical in
private lemma sgn_decide_eq {v : ℝ} (hv : v = 1 ∨ v = -1) :
    sgn (decide (v = 1)) = v := by
  rcases hv with rfl | rfl <;> norm_num [sgn]

private lemma imp_of_sgn_le {a b : Bool} (h : sgn a ≤ sgn b) : (!a || b) = true := by
  cases a <;> cases b <;> first | rfl | norm_num [sgn] at h

private lemma classify_fin3_mono {g : (Fin 3 → Bool) → ℝ} (hB : IsBoolean g) (hmono : Monotone g) :
    (∀ x, g x = -1) ∨ (∀ x, g x = 1) ∨ (∃ i : Fin 3, ∀ x, g x = sgn (x i)) ∨
      (∃ idx : Fin 7, ∃ σ : Equiv.Perm (Fin 3),
        ∀ x, g x = baseFun (baseSets idx) (fun k => x (σ k))) := by
  classical
  let b (b0 b1 b2 : Bool) : Bool := decide (g (pt3 b0 b1 b2) = 1)
  have hb_sgn : ∀ b0 b1 b2, sgn (b b0 b1 b2) = g (pt3 b0 b1 b2) :=
    fun b0 b1 b2 => sgn_decide_eq (hB (pt3 b0 b1 b2))
  have h_edge : ∀ {b0 b1 b2 c0 c1 c2 : Bool}, b0 ≤ c0 → b1 ≤ c1 → b2 ≤ c2 →
      (!b b0 b1 b2 || b c0 c1 c2) = true := by
    intro b0 b1 b2 c0 c1 c2 h0 h1 h2
    apply imp_of_sgn_le
    rw [hb_sgn, hb_sgn]
    exact hmono (pt3_le h0 h1 h2)
  have hmono8 : mono8 (b false false false) (b true false false) (b false true false)
      (b true true false) (b false false true) (b true false true)
      (b false true true) (b true true true) = true := by
    unfold mono8
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
      exact h_edge (by decide) (by decide) (by decide)
  have hgx : ∀ x : Fin 3 → Bool,
      g x = sgn (eval8 (b false false false) (b true false false) (b false true false)
        (b true true false) (b false false true) (b true false true)
        (b false true true) (b true true true) x) := by
    intro x
    conv_lhs => rw [← eq_pt3 x, ← hb_sgn (x 0) (x 1) (x 2)]
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> simp [eval8, h0, h1, h2]
  rcases classify_mono8 _ _ _ _ _ _ _ _ hmono8 with h1 | h2 | ⟨i, hi⟩ | ⟨idx, σ, hidx⟩
  · left; intro x; rw [hgx x, h1 x]; rfl
  · right; left; intro x; rw [hgx x, h2 x]; rfl
  · right; right; left; exact ⟨i, fun x => by rw [hgx x, hi x]⟩
  · right; right; right
    refine ⟨idx, σ, fun x => ?_⟩
    rw [hgx x, hidx x]
    unfold baseFun sgn
    split_ifs <;> simp_all

private lemma E_G_dictator_fin3 {ρ : ℝ} (hρ : |ρ| ≤ 1) (i : Fin 3) :
    E (fun x : Fin 3 → Bool => G ((1 + T ρ (fun y => sgn (y i)) x) / 2)) = psi ρ := by
  have hcomp := E_comp_not (fun x : Fin 3 → Bool => G ((1 + T ρ (fun y => sgn (y i)) x) / 2))
  have hsum := E_add (fun x : Fin 3 → Bool => G ((1 + T ρ (fun y => sgn (y i)) x) / 2))
    (fun x : Fin 3 → Bool => G ((1 + T ρ (fun y => sgn (y i)) (fun j => !x j)) / 2))
  obtain ⟨hρl, hρu⟩ := abs_le.mp hρ
  have hpt : ∀ x : Fin 3 → Bool,
      G ((1 + T ρ (fun y => sgn (y i)) x) / 2) +
        G ((1 + T ρ (fun y => sgn (y i)) (fun j => !x j)) / 2) = 2 * psi ρ := by
    intro x
    rw [T_sgn, T_sgn]
    have hp0 : 0 ≤ (1 + ρ) / 2 := by linarith
    have hp1 : (1 + ρ) / 2 ≤ 1 := by linarith
    have hG := G_add_symm hp0 hp1
    have h1 : 1 - (1 + ρ) / 2 = (1 - ρ) / 2 := by ring
    have h2 : 2 * ((1 + ρ) / 2) - 1 = ρ := by ring
    rw [h1, h2] at hG
    cases hx : x i <;> simp only [Bool.not_true, Bool.not_false, sgn, if_true, Bool.false_eq_true,
      if_false, mul_one, mul_neg]
    · rw [show (1 + -ρ) / 2 = (1 - ρ) / 2 by ring, add_comm, hG]
    · rw [show (1 + -ρ) / 2 = (1 - ρ) / 2 by ring, hG]
  have hfun_eq : (fun x : Fin 3 → Bool =>
      G ((1 + T ρ (fun y => sgn (y i)) x) / 2) +
        G ((1 + T ρ (fun y => sgn (y i)) (fun j => !x j)) / 2)) = fun _ => 2 * psi ρ :=
    funext hpt
  rw [hfun_eq, E_const, hcomp] at hsum
  linarith

/-- (M) Lemma 9.11 (l. 3051-3078): the seven-function inequality `BaseReduced c` implies the full
three-coordinate base case (S4) (`BaseCase c`). -/
theorem baseCase_of_reduced {c : Cell} (hs : CellSane c) (hb : BaseReduced c) :
    BaseCase.{u} c := by
  have _ := hs
  intro ι _ _ f ρ hρ hB hmono hcard
  obtain ⟨hρ0, hρ1, hDr0, hDr1⟩ := hρ
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, hρ1.le⟩
  classical
  let α := {i : ι // i ∈ activeSet f}
  have hcard_α : Fintype.card α ≤ Fintype.card (Fin 3) := by
    simpa [α, Fintype.card_coe] using hcard
  obtain ⟨emb3⟩ := Function.Embedding.nonempty_of_card_le hcard_α
  let emb_ι : α ↪ ι := Function.Embedding.subtype _
  let lift_ι (y : α → Bool) : ι → Bool :=
    fun i => if h : i ∈ activeSet f then y ⟨i, h⟩ else false
  let f_α (y : α → Bool) : ℝ := f (lift_ι y)
  have hf_eq : f = fun x : ι → Bool => f_α (fun a => x (emb_ι a)) := by
    funext x
    apply eq_of_eq_on_activeSet
    intro i hi
    simp [lift_ι, hi, emb_ι]
    rfl
  let f3 (z : Fin 3 → Bool) : ℝ := f_α (fun a => z (emb3 a))
  have hB3 : IsBoolean f3 := fun z => hB (lift_ι (fun a => z (emb3 a)))
  have hmono3 : Monotone f3 := by
    intro z1 z2 hz
    apply hmono
    intro i
    dsimp [lift_ι]
    split_ifs with hi
    · exact hz (emb3 ⟨i, hi⟩)
    · exact le_rfl
  have hEf : E f = E f3 := by
    rw [hf_eq, E_comp_proj emb_ι f_α, ← E_comp_proj emb3 f_α]
  have hEG : E (fun x : ι → Bool => G ((1 + T ρ f x) / 2)) =
      E (fun z : Fin 3 → Bool => G ((1 + T ρ f3 z) / 2)) := by
    have hTf : ∀ x : ι → Bool, T ρ f x = T ρ f_α (fun a => x (emb_ι a)) := by
      intro x
      conv_lhs => rw [hf_eq]
      exact T_comp_proj emb_ι ρ f_α x
    have hTf3 : ∀ z : Fin 3 → Bool, T ρ f3 z = T ρ f_α (fun a => z (emb3 a)) :=
      fun z => T_comp_proj emb3 ρ f_α z
    simp_rw [hTf, hTf3]
    rw [E_comp_proj emb_ι (fun y => G ((1 + T ρ f_α y) / 2)),
      E_comp_proj emb3 (fun y => G ((1 + T ρ f_α y) / 2))]
  let lift3 (y : α → Bool) : Fin 3 → Bool :=
    fun k => if h : ∃ a : α, emb3 a = k then y (Classical.choose h) else false
  have hproj_lift3 : ∀ y : α → Bool, (fun a => lift3 y (emb3 a)) = y := by
    intro y
    funext a
    have hex : ∃ a' : α, emb3 a' = emb3 a := ⟨a, rfl⟩
    dsimp [lift3]
    rw [dif_pos hex, emb3.injective (Classical.choose_spec hex)]
  have hf_via_f3 : ∀ x : ι → Bool, f x = f3 (lift3 (fun a => x (emb_ι a))) := by
    intro x
    conv_lhs => rw [hf_eq]
    exact congr_arg f_α (hproj_lift3 (fun a => x (emb_ι a))).symm
  rcases classify_fin3_mono hB3 hmono3 with hneg1 | hpos1 | ⟨k, hk⟩ | ⟨idx, σ, hidx⟩
  · have hf3_eq : f3 = fun _ => -1 := funext hneg1
    have hconst : IsConst f := by
      intro x y
      rw [hf_via_f3 x, hf_via_f3 y, hf3_eq]
    have hle : psi ρ * Bhat c (E f) ≤ E (fun x => G ((1 + T ρ f x) / 2)) := by
      rw [hEf, hEG, hf3_eq, E_const, Bhat_neg_one, mul_zero]
      simp_rw [T_const, show (1 + (-1 : ℝ)) / 2 = 0 by ring, G_zero, E_const]
      exact le_rfl
    exact ⟨hle, fun h _ => absurd hconst h⟩
  · have hf3_eq : f3 = fun _ => 1 := funext hpos1
    have hconst : IsConst f := by
      intro x y
      rw [hf_via_f3 x, hf_via_f3 y, hf3_eq]
    have hle : psi ρ * Bhat c (E f) ≤ E (fun x => G ((1 + T ρ f x) / 2)) := by
      rw [hEf, hEG, hf3_eq, E_const, Bhat_one, mul_zero]
      simp_rw [T_const, show (1 + (1 : ℝ)) / 2 = 1 by ring, G_one, E_const]
      exact le_rfl
    exact ⟨hle, fun h _ => absurd hconst h⟩
  · have hf3_eq : f3 = fun z => sgn (z k) := funext hk
    have hk_range : ∃ a : α, emb3 a = k := by
      by_contra hno
      have hz : (fun a => (Function.update (fun _ : Fin 3 => false) k true) (emb3 a)) =
          (fun a => (fun _ : Fin 3 => false) (emb3 a)) := by
        funext a
        exact Function.update_of_ne (fun h => hno ⟨a, h⟩) true (fun _ : Fin 3 => false)
      have heq : f3 (Function.update (fun _ : Fin 3 => false) k true) = f3 (fun _ => false) := by
        dsimp [f3]; rw [hz]
      rw [hf3_eq] at heq
      norm_num [sgn] at heq
    obtain ⟨a, rfl⟩ := hk_range
    have hdict : IsDictator f := by
      refine ⟨a.val, Or.inl fun x => ?_⟩
      rw [hf_via_f3 x, hf3_eq]
      dsimp only
      have h1 := congr_fun (hproj_lift3 (fun a' => x (emb_ι a'))) a
      rw [h1]
      rfl
    have hle : psi ρ * Bhat c (E f) ≤ E (fun x => G ((1 + T ρ f x) / 2)) := by
      rw [hEf, hEG, hf3_eq, E_sgn, Bhat_zero, mul_one, E_G_dictator_fin3 hρ_abs]
    exact ⟨hle, fun _ h => absurd hdict h⟩
  · have hf3_eq : f3 = fun z => baseFun (baseSets idx) (fun k => z (σ.toEmbedding k)) :=
      funext hidx
    have hEf_idx : E f3 = E (baseFun (baseSets idx)) := by
      rw [hf3_eq, E_comp_proj σ.toEmbedding]
    have hEG_idx : E (fun z => G ((1 + T ρ f3 z) / 2)) =
        E (fun z => G ((1 + T ρ (baseFun (baseSets idx)) z) / 2)) := by
      have hT : ∀ z, T ρ f3 z = T ρ (baseFun (baseSets idx)) (fun k => z (σ.toEmbedding k)) := by
        intro z; rw [hf3_eq]; exact T_comp_proj σ.toEmbedding ρ (baseFun (baseSets idx)) z
      simp_rw [hT]
      exact E_comp_proj σ.toEmbedding
        (fun y => G ((1 + T ρ (baseFun (baseSets idx)) y) / 2))
    have hred := hb (Spec.D ρ) hDr0 hDr1 idx
    dsimp only at hred
    rw [rhoOf_D hρ0.le hρ1.le] at hred
    have hpsi : Spec.D ρ - 1 = psi ρ := rfl
    rw [hpsi, ← hEf_idx, ← hEf, ← hEG_idx, ← hEG] at hred
    exact ⟨hred.le, fun _ _ => hred⟩

end QStab.Sec9
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Reduction of the pair inequality (S1) to box positivity ((M) Section 9.7.1, Lemma 9.7)

This file instantiates the generic tuple formulas of `QStab/Stage2/PairExpr.lean` at `ℝ` (`realArith`), defines
the three closed boxes of (M) Section 9.7.1 (l. 2628-2698) and the box-positivity statement `PairBoxCert c`
((M) Lemma 9.7 and Remark 9.8, l. 2700-2740), and states:

* `pairInequality_of_pairBoxCert` ((M) Lemma 9.7, l. 2700-2708): if `(Z₁, E₁) > 0` on the Case 1 box,
  `(Z₂, E₂) > 0` on the Case 2 box, and `(Y₃, E₃) > 0` on the Case 3 box, then (S1) (`PairInequality c`) holds;
* (the certificate `pairBoxCert_cell`, (M) Remark 9.8, is proved in `QStab/Cert/Pair/Assembly.lean`):
  `PairBoxCert (cell k)` holds for every `k : Fin 10` (target of certificate task C-B1).

Paper references:
* `refs/M/qstability_below_one_v6.txt` lines 2566-2769.
* `refs/check/corrections_and_improvements.tex` lines 452-462.
* `refs/check/programs/induction.py` lines 74-238.
-/

namespace QStab.Sec9

/-! ## Real instantiation of `Arith` (`PairExpr.lean`) -/

/-- The real arithmetic `Arith ℝ` instantiating `QStab.Sec9.Arith` with standard real operations and
`Real.sqrt`. -/
noncomputable def realArith : Arith ℝ where
  ofRat n d := (n : ℝ) / (d : ℝ)
  add a b := a + b
  neg a := -a
  mul a b := a * b
  inv a := a⁻¹
  sqrt a := Real.sqrt a
  sq a := a * a

/-- At scalar `ℝ`, `NMR realArith y` coincides with `Nfun y`, `Mfun y`, `Rfun y` of (M) (9.5)-(9.7)
(l. 2236-2244; `induction.py` l. 128-139). -/
theorem NMR_realArith_eq (y : ℝ) :
    NMR realArith y .N = Nfun y ∧
      NMR realArith y .M = Mfun y ∧
      NMR realArith y .R = Rfun y := by
  have hc : Real.sqrt (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(y * y)) = cy y := by
    unfold cy; congr 1; push_cast; ring
  dsimp [NMR, realArith, Arith.sub, Arith.div, Arith.ofInt, Arith.LG, Arith.UG, Arith.VG,
    Arith.g0, Arith.twoVG, Arith.fourLG, Nfun, Mfun, Rfun, etay, ay, hy, lam, LG, UG, VG, g0]
  rw [hc]
  push_cast
  exact ⟨by ring, by ring, by ring⟩

/-- Case 1 real tuple expressions `(Z₁, E₁)` at `(u, v, δ)` ((M) (9.26), l. 2628-2652; `induction.py` l. 159-165). -/
noncomputable def pair1R (c : Cell) (u v d : ℝ) : ℝ × ℝ :=
  pair1 realArith (c.alpha : ℝ) (c.Lam : ℝ) (c.mu : ℝ) u v d

/-- Case 2 real tuple expressions `(Z₂, E₂)` at `(u, v, δ)` ((M) (9.27), l. 2654-2670; `induction.py` l. 166-171). -/
noncomputable def pair2R (c : Cell) (u v d : ℝ) : ℝ × ℝ :=
  pair2 realArith (c.alpha : ℝ) (c.Lam : ℝ) (c.mu : ℝ) u v d

/-- Case 3 real tuple expressions `(Y₃, E₃)` at `(l, u, δ)` ((M) (9.28), l. 2672-2698; `induction.py` l. 173-185). -/
noncomputable def pair3R (c : Cell) (l u d : ℝ) : ℝ × ℝ :=
  pair3 realArith (c.alpha : ℝ) (c.Lam : ℝ) (c.mu : ℝ) l u d

/-! ## The three closed boxes and `PairBoxCert` ((M) Sec. 9.7.1, l. 2628-2715) -/

/-- The closed box `[0, 1] × [0, 13/16] × [d₀, d₁]` of Cases 1 and 2 ((M) l. 2628, 2654, 2713-2714;
`induction.py` l. 188). -/
def InBox12 (c : Cell) (u v d : ℝ) : Prop :=
  0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 13 / 16 ∧ (c.d0 : ℝ) ≤ d ∧ d ≤ (c.d1 : ℝ)

/-- The closed box `[0, 19/32]² × [d₀, d₁]` of Case 3 ((M) l. 2672, 2714-2715; `induction.py` l. 189-190). -/
def InBox3 (c : Cell) (l u d : ℝ) : Prop :=
  0 ≤ l ∧ l ≤ 19 / 32 ∧ 0 ≤ u ∧ u ≤ 19 / 32 ∧ (c.d0 : ℝ) ≤ d ∧ d ≤ (c.d1 : ℝ)

/-- Positivity of `(Z₁, E₁)`, `(Z₂, E₂)`, `(Y₃, E₃)` on the three closed boxes of a cell `c`
((M) Lemma 9.7, l. 2700-2703; Remark 9.8(a), l. 2711-2715). -/
def PairBoxCert (c : Cell) : Prop :=
  (∀ u v d : ℝ, InBox12 c u v d → 0 < (pair1R c u v d).1 ∧ 0 < (pair1R c u v d).2) ∧
    (∀ u v d : ℝ, InBox12 c u v d → 0 < (pair2R c u v d).1 ∧ 0 < (pair2R c u v d).2) ∧
    (∀ l u d : ℝ, InBox3 c l u d → 0 < (pair3R c l u d).1 ∧ 0 < (pair3R c l u d).2)

/-! ## Divided-difference tuple invariants ((M) Sec. 9.7.1, l. 2599-2626) -/

/-- Multiplicative divided-difference relation on three nodes `(a0, a1, a2)`.
Written multiplicatively so that it applies uniformly even when `a1 = a2` (as in `idTup2`). -/
private def IsDD (a0 a1 a2 F0 F1 F2 : ℝ) (t : Tup ℝ) : Prop :=
  t.t0 = F0 ∧ t.t1 = F1 ∧ t.t2 = F2 ∧
    t.t01 * (a1 - a0) = F1 - F0 ∧
    t.t02 * (a2 - a0) = F2 - F0 ∧
    t.t12 * (a2 - a1) = F2 - F1 ∧
    t.t012 * (a2 - a0) = t.t12 - t.t01

private lemma IsDD_const (a0 a1 a2 c : ℝ) :
    IsDD a0 a1 a2 c c c (Tup.const realArith c) := by
  dsimp [IsDD, Tup.const, realArith, Arith.ofInt]
  refine ⟨rfl, rfl, rfl, by ring, by ring, by ring, by ring⟩

private lemma IsDD_ofRat_eq (a0 a1 a2 : ℝ) (n : Int) (d : Nat) (c : ℝ)
    (hc : ((n : ℤ) : ℝ) / ((d : ℕ) : ℝ) = c) :
    IsDD a0 a1 a2 c c c ((tupArith realArith).ofRat n d) := by
  rw [← hc]; exact IsDD_const a0 a1 a2 _

private lemma IsDD_ofInt (a0 a1 a2 : ℝ) (n : Int) :
    IsDD a0 a1 a2 (n : ℝ) (n : ℝ) (n : ℝ) ((tupArith realArith).ofInt n) := by
  dsimp [IsDD, tupArith, Tup.const, realArith, Arith.ofInt]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

private lemma IsDD_add {a0 a1 a2 F0 F1 F2 G0 G1 G2 : ℝ} {t s : Tup ℝ}
    (ht : IsDD a0 a1 a2 F0 F1 F2 t) (hs : IsDD a0 a1 a2 G0 G1 G2 s) :
    IsDD a0 a1 a2 (F0 + G0) (F1 + G1) (F2 + G2) ((tupArith realArith).add t s) := by
  rcases ht with ⟨rfl, rfl, rfl, ht01, ht02, ht12, ht012⟩
  rcases hs with ⟨rfl, rfl, rfl, hs01, hs02, hs12, hs012⟩
  dsimp [IsDD, tupArith, Tup.add, realArith]
  refine ⟨rfl, rfl, rfl,
    by linear_combination ht01 + hs01,
    by linear_combination ht02 + hs02,
    by linear_combination ht12 + hs12,
    by linear_combination ht012 + hs012⟩

private lemma IsDD_neg {a0 a1 a2 F0 F1 F2 : ℝ} {t : Tup ℝ}
    (ht : IsDD a0 a1 a2 F0 F1 F2 t) :
    IsDD a0 a1 a2 (-F0) (-F1) (-F2) ((tupArith realArith).neg t) := by
  rcases ht with ⟨rfl, rfl, rfl, ht01, ht02, ht12, ht012⟩
  dsimp [IsDD, tupArith, Tup.neg, realArith]
  refine ⟨rfl, rfl, rfl,
    by linear_combination -ht01,
    by linear_combination -ht02,
    by linear_combination -ht12,
    by linear_combination -ht012⟩

private lemma IsDD_sub {a0 a1 a2 F0 F1 F2 G0 G1 G2 : ℝ} {t s : Tup ℝ}
    (ht : IsDD a0 a1 a2 F0 F1 F2 t) (hs : IsDD a0 a1 a2 G0 G1 G2 s) :
    IsDD a0 a1 a2 (F0 - G0) (F1 - G1) (F2 - G2) ((tupArith realArith).sub t s) := by
  simpa only [sub_eq_add_neg, Arith.sub] using IsDD_add ht (IsDD_neg hs)

private lemma IsDD_mul {a0 a1 a2 F0 F1 F2 G0 G1 G2 : ℝ} {t s : Tup ℝ}
    (ht : IsDD a0 a1 a2 F0 F1 F2 t) (hs : IsDD a0 a1 a2 G0 G1 G2 s) :
    IsDD a0 a1 a2 (F0 * G0) (F1 * G1) (F2 * G2) ((tupArith realArith).mul t s) := by
  rcases ht with ⟨rfl, rfl, rfl, ht01, ht02, ht12, ht012⟩
  rcases hs with ⟨rfl, rfl, rfl, hs01, hs02, hs12, hs012⟩
  dsimp [IsDD, tupArith, Tup.mul, realArith]
  refine ⟨rfl, rfl, rfl,
    by linear_combination t.t0 * hs01 + s.t1 * ht01,
    by linear_combination t.t0 * hs02 + s.t2 * ht02,
    by linear_combination t.t1 * hs12 + s.t2 * ht12,
    by linear_combination t.t0 * hs012 + s.t2 * ht012 + t.t01 * hs12 + s.t12 * ht01⟩

private lemma IsDD_inv {a0 a1 a2 F0 F1 F2 : ℝ} {t : Tup ℝ}
    (ht : IsDD a0 a1 a2 F0 F1 F2 t) (h0 : F0 ≠ 0) (h1 : F1 ≠ 0) (h2 : F2 ≠ 0) :
    IsDD a0 a1 a2 F0⁻¹ F1⁻¹ F2⁻¹ ((tupArith realArith).inv t) := by
  rcases ht with ⟨rfl, rfl, rfl, ht01, ht02, ht12, ht012⟩
  dsimp [IsDD, tupArith, Tup.inv, realArith]
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · field_simp; linear_combination -ht01
  · field_simp; linear_combination -ht02
  · field_simp; linear_combination -ht12
  · field_simp; linear_combination -t.t1 * ht012 + t.t01 * ht12 + t.t12 * ht01

private lemma IsDD_div {a0 a1 a2 F0 F1 F2 G0 G1 G2 : ℝ} {t s : Tup ℝ}
    (ht : IsDD a0 a1 a2 F0 F1 F2 t) (hs : IsDD a0 a1 a2 G0 G1 G2 s)
    (h0 : G0 ≠ 0) (h1 : G1 ≠ 0) (h2 : G2 ≠ 0) :
    IsDD a0 a1 a2 (F0 / G0) (F1 / G1) (F2 / G2) ((tupArith realArith).div t s) := by
  simpa only [div_eq_mul_inv, Arith.div] using IsDD_mul ht (IsDD_inv hs h0 h1 h2)

private lemma IsDD_sqrt {a0 a1 a2 F0 F1 F2 : ℝ} {t : Tup ℝ}
    (ht : IsDD a0 a1 a2 F0 F1 F2 t)
    (h0 : 0 ≤ F0) (h1 : 0 ≤ F1) (h2 : 0 ≤ F2)
    (h01 : 0 < Real.sqrt F0 + Real.sqrt F1)
    (h02 : 0 < Real.sqrt F0 + Real.sqrt F2)
    (h12 : 0 < Real.sqrt F1 + Real.sqrt F2) :
    IsDD a0 a1 a2 (Real.sqrt F0) (Real.sqrt F1) (Real.sqrt F2) ((tupArith realArith).sqrt t) := by
  rcases ht with ⟨rfl, rfl, rfl, ht01, ht02, ht12, ht012⟩
  have hs0 := Real.sq_sqrt h0
  have hs1 := Real.sq_sqrt h1
  have hs2 := Real.sq_sqrt h2
  have ne01 : Real.sqrt t.t0 + Real.sqrt t.t1 ≠ 0 := h01.ne'
  have ne02 : Real.sqrt t.t0 + Real.sqrt t.t2 ≠ 0 := h02.ne'
  have ne12 : Real.sqrt t.t1 + Real.sqrt t.t2 ≠ 0 := h12.ne'
  have hv01 : t.t01 * (Real.sqrt t.t0 + Real.sqrt t.t1)⁻¹ * (a1 - a0) =
      Real.sqrt t.t1 - Real.sqrt t.t0 := by
    rw [mul_right_comm, mul_inv_eq_iff_eq_mul₀ ne01]
    linear_combination ht01 - hs1 + hs0
  have hv02 : t.t02 * (Real.sqrt t.t0 + Real.sqrt t.t2)⁻¹ * (a2 - a0) =
      Real.sqrt t.t2 - Real.sqrt t.t0 := by
    rw [mul_right_comm, mul_inv_eq_iff_eq_mul₀ ne02]
    linear_combination ht02 - hs2 + hs0
  have hv12 : t.t12 * (Real.sqrt t.t1 + Real.sqrt t.t2)⁻¹ * (a2 - a1) =
      Real.sqrt t.t2 - Real.sqrt t.t1 := by
    rw [mul_right_comm, mul_inv_eq_iff_eq_mul₀ ne12]
    linear_combination ht12 - hs2 + hs1
  have hm01 : t.t01 * (Real.sqrt t.t0 + Real.sqrt t.t1)⁻¹ *
      (Real.sqrt t.t0 + Real.sqrt t.t1) = t.t01 := inv_mul_cancel_right₀ ne01 t.t01
  have hm12 : t.t12 * (Real.sqrt t.t1 + Real.sqrt t.t2)⁻¹ *
      (Real.sqrt t.t1 + Real.sqrt t.t2) = t.t12 := inv_mul_cancel_right₀ ne12 t.t12
  dsimp [IsDD, tupArith, Tup.sqrt, realArith, Arith.div, Arith.sub]
  refine ⟨rfl, rfl, rfl, hv01, hv02, hv12, ?_⟩
  rw [mul_right_comm, mul_inv_eq_iff_eq_mul₀ ne02]
  linear_combination ht012 + hm01 - hm12 -
    (t.t01 * (Real.sqrt t.t0 + Real.sqrt t.t1)⁻¹) * hv12 -
    (t.t12 * (Real.sqrt t.t1 + Real.sqrt t.t2)⁻¹) * hv01

private lemma IsDD_NMR {a0 a1 a2 y0 y1 y2 : ℝ} {y : Tup ℝ} (hty : IsDD a0 a1 a2 y0 y1 y2 y)
    (hy00 : 0 ≤ y0) (hy01 : y0 < 1)
    (hy10 : 0 ≤ y1) (hy11 : y1 < 1)
    (hy20 : 0 ≤ y2) (hy21 : y2 ≤ 1) :
    IsDD a0 a1 a2 (Nfun y0) (Nfun y1) (Nfun y2) (NMR (tupArith realArith) y .N) ∧
      IsDD a0 a1 a2 (Mfun y0) (Mfun y1) (Mfun y2) (NMR (tupArith realArith) y .M) ∧
      IsDD a0 a1 a2 (Rfun y0) (Rfun y1) (Rfun y2) (NMR (tupArith realArith) y .R) := by
  have hone : IsDD a0 a1 a2 1 1 1 ((tupArith realArith).ofInt 1) := by
    simpa using IsDD_ofInt a0 a1 a2 1
  have htwo : IsDD a0 a1 a2 2 2 2 ((tupArith realArith).ofInt 2) := by
    simpa using IsDD_ofInt a0 a1 a2 2
  have hfour : IsDD a0 a1 a2 4 4 4 ((tupArith realArith).ofInt 4) := by
    simpa using IsDD_ofInt a0 a1 a2 4
  have hmtwo : IsDD a0 a1 a2 (-2 : ℤ) (-2 : ℤ) (-2 : ℤ) ((tupArith realArith).ofInt (-2)) :=
    IsDD_ofInt a0 a1 a2 (-2)
  have hLG : IsDD a0 a1 a2 (LG : ℝ) (LG : ℝ) (LG : ℝ) (tupArith realArith).LG :=
    IsDD_ofRat_eq a0 a1 a2 327 500 (LG : ℝ) (by unfold LG; push_cast; ring)
  have hUG : IsDD a0 a1 a2 (UG : ℝ) (UG : ℝ) (UG : ℝ) (tupArith realArith).UG :=
    IsDD_ofRat_eq a0 a1 a2 (-6) 25 (UG : ℝ) (by unfold UG; push_cast; ring)
  have hVG : IsDD a0 a1 a2 (VG : ℝ) (VG : ℝ) (VG : ℝ) (tupArith realArith).VG :=
    IsDD_ofRat_eq a0 a1 a2 113 1000 (VG : ℝ) (by unfold VG; push_cast; ring)
  have hg0 : IsDD a0 a1 a2 (g0 : ℝ) (g0 : ℝ) (g0 : ℝ) (tupArith realArith).g0 :=
    IsDD_ofRat_eq a0 a1 a2 327 250 (g0 : ℝ) (by unfold g0; push_cast; ring)
  have htwoVG : IsDD a0 a1 a2 (2 * (VG : ℝ)) (2 * (VG : ℝ)) (2 * (VG : ℝ))
      (tupArith realArith).twoVG :=
    IsDD_ofRat_eq a0 a1 a2 113 500 (2 * (VG : ℝ)) (by unfold VG; push_cast; ring)
  have hfourLG : IsDD a0 a1 a2 (4 * (LG : ℝ)) (4 * (LG : ℝ)) (4 * (LG : ℝ))
      (tupArith realArith).fourLG :=
    IsDD_ofRat_eq a0 a1 a2 327 125 (4 * (LG : ℝ)) (by unfold LG; push_cast; ring)
  have hc0_pos : 0 < Real.sqrt (1 - y0 * y0) := Real.sqrt_pos.mpr (by nlinarith)
  have hc1_pos : 0 < Real.sqrt (1 - y1 * y1) := Real.sqrt_pos.mpr (by nlinarith)
  have hc2_nn : 0 ≤ Real.sqrt (1 - y2 * y2) := Real.sqrt_nonneg _
  have hc : IsDD a0 a1 a2 (cy y0) (cy y1) (cy y2)
      ((tupArith realArith).sqrt ((tupArith realArith).sub ((tupArith realArith).ofInt 1)
        ((tupArith realArith).mul y y))) := by
    have hsub := IsDD_sub hone (IsDD_mul hty hty)
    have hsqrt := IsDD_sqrt hsub (by nlinarith) (by nlinarith) (by nlinarith)
      (by linarith) (by linarith) (by linarith)
    have e0 : Real.sqrt (1 - y0 * y0) = cy y0 := by unfold cy; congr 1; ring
    have e1 : Real.sqrt (1 - y1 * y1) = cy y1 := by unfold cy; congr 1; ring
    have e2 : Real.sqrt (1 - y2 * y2) = cy y2 := by unfold cy; congr 1; ring
    rwa [e0, e1, e2] at hsqrt
  have hh : IsDD a0 a1 a2 (hy y0) (hy y1) (hy y2)
      ((tupArith realArith).mul ((tupArith realArith).mul ((tupArith realArith).ofInt 2) y)
        ((tupArith realArith).sqrt ((tupArith realArith).sub ((tupArith realArith).ofInt 1)
          ((tupArith realArith).mul y y)))) :=
    IsDD_mul (IsDD_mul htwo hty) hc
  have hla := IsDD_add (IsDD_add hLG (IsDD_mul hUG hh)) (IsDD_mul (IsDD_mul hVG hh) hh)
  have hla_eq : ∀ z : ℝ, (LG : ℝ) + (UG : ℝ) * hy z + (VG : ℝ) * hy z * hy z = lam (hy z) := by
    intro z; unfold lam; ring
  rw [hla_eq y0, hla_eq y1, hla_eq y2] at hla
  have hd0 := denom_ge_one hy00 hy01.le
  have hd1 := denom_ge_one hy10 hy11.le
  have hd2 := denom_ge_one hy20 hy21
  have heta := IsDD_inv (IsDD_add hone (IsDD_mul hh hla))
    (by linarith [hd0.2]) (by linarith [hd1.2]) (by linarith [hd2.2])
  have h1c0 : 1 + cy y0 ≠ 0 := by linarith [hd0.1]
  have h1c1 : 1 + cy y1 ≠ 0 := by linarith [hd1.1]
  have h1c2 : 1 + cy y2 ≠ 0 := by linarith [hd2.1]
  have ha := IsDD_sub hone (IsDD_div hty (IsDD_add hone hc) h1c0 h1c1 h1c2)
  have hN := IsDD_mul (IsDD_mul (IsDD_mul htwo ha) (IsDD_add hty (IsDD_mul hc hla))) heta
  have hR := IsDD_mul (IsDD_mul (IsDD_mul (IsDD_mul htwo hc) ha)
    (IsDD_add hc (IsDD_mul hty hla))) heta
  have hM := IsDD_mul heta
    (IsDD_add
      (IsDD_add
        (IsDD_sub
          (IsDD_add hmtwo (IsDD_div (IsDD_mul hg0 hty) (IsDD_add hone hc) h1c0 h1c1 h1c2))
          (IsDD_mul (IsDD_mul (IsDD_mul hfour hc) hc)
            (IsDD_add hUG (IsDD_mul (IsDD_mul htwoVG hty) hc))))
        (IsDD_div (IsDD_mul htwo (IsDD_add hty (IsDD_mul hc hla))) (IsDD_add hone hc) h1c0 h1c1 h1c2))
      (IsDD_mul (IsDD_mul hfourLG hc) hla))
  have eN : ∀ z : ℝ, 2 * (1 - z / (1 + cy z)) * (z + cy z * lam (hy z)) *
      (1 + hy z * lam (hy z))⁻¹ = Nfun z := by
    intro z; unfold Nfun ay etay; ring
  have eR : ∀ z : ℝ, 2 * cy z * (1 - z / (1 + cy z)) * (cy z + z * lam (hy z)) *
      (1 + hy z * lam (hy z))⁻¹ = Rfun z := by
    intro z; unfold Rfun ay etay; ring
  have eM : ∀ z : ℝ, (1 + hy z * lam (hy z))⁻¹ *
      ((((-2 : ℤ) : ℝ) + (g0 : ℝ) * z / (1 + cy z) -
        4 * cy z * cy z * ((UG : ℝ) + 2 * (VG : ℝ) * z * cy z) +
        2 * (z + cy z * lam (hy z)) / (1 + cy z)) +
        4 * (LG : ℝ) * cy z * lam (hy z)) = Mfun z := by
    intro z; unfold Mfun etay g0 LG; push_cast; ring
  rw [eN y0, eN y1, eN y2] at hN
  rw [eR y0, eR y1, eR y2] at hR
  rw [eM y0, eM y1, eM y2] at hM
  exact ⟨hN, hM, hR⟩

private lemma IsDD_idTup (u w : ℝ) :
    IsDD (u * u) (w * w) 1 (u * u) (w * w) (1 * 1) (idTup realArith u w) := by
  dsimp [IsDD, idTup, realArith, Arith.ofInt]
  refine ⟨rfl, rfl, by ring, by ring, by ring, by ring, by ring⟩

private lemma IsDD_sqrtTup {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) (huw : 0 < u + w) :
    IsDD (u * u) (w * w) 1 u w 1 (sqrtTup realArith u w) := by
  have h1u : ((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + u ≠ 0 := by push_cast; linarith
  have h1w : ((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + w ≠ 0 := by push_cast; linarith
  have huw' : u + w ≠ 0 := huw.ne'
  dsimp [IsDD, sqrtTup, realArith, Arith.ofInt, Arith.div]
  refine ⟨rfl, rfl, by ring, ?_, ?_, ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring

private lemma IsDD_idTup2 (y0 y1 : ℝ) :
    IsDD y0 y1 y1 y0 y1 y1 (idTup2 realArith y0 y1) := by
  dsimp [IsDD, idTup2, realArith, Arith.ofInt]
  refine ⟨rfl, rfl, rfl, by ring, by ring, by ring, by ring⟩

private lemma IsDD_second_conv {u w τ F0 Fw F1 : ℝ} {t : Tup ℝ}
    (ht : IsDD (u * u) (w * w) 1 F0 Fw F1 t)
    (hw : w * w = u * u + τ * (1 - u * u)) :
    t.t012 * τ * (1 - τ) * (1 - u * u) ^ 2 = (1 - τ) * F0 + τ * F1 - Fw := by
  rcases ht with ⟨_, _, _, ht01, _, ht12, ht012⟩
  linear_combination
    τ * (1 - τ) * (1 - u * u) * ht012 - (1 - τ) * ht01 + τ * ht12 +
    (τ * t.t12 + (1 - τ) * t.t01) * hw

private noncomputable def phiTupR (u v w : ℝ) : Tup ℝ :=
  let TA := tupArith realArith
  TA.mul (TA.mul (idTup realArith u w) (sqrtTup realArith u w))
    (NMR TA (TA.mul (sqrtTup realArith u w) (Tup.const realArith v)) .M)

private noncomputable def chiTupR (u v w : ℝ) : Tup ℝ :=
  let TA := tupArith realArith
  TA.mul (sqrtTup realArith u w)
    (NMR TA (TA.mul (sqrtTup realArith u w) (Tup.const realArith v)) .R)

private noncomputable def nmrNTup2R (l lp : ℝ) : Tup ℝ :=
  NMR (tupArith realArith) (idTup2 realArith l lp) .N

private noncomputable def nmrRTup2R (u up : ℝ) : Tup ℝ :=
  NMR (tupArith realArith) (idTup2 realArith u up) .R

private lemma IsDD_phiTupR {u v w : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hv0 : 0 ≤ v) (hv1 : v < 1) (hw0 : 0 < w) (hw1 : w < 1) :
    IsDD (u * u) (w * w) 1
      (u * u * u * Mfun (u * v)) (w * w * w * Mfun (w * v)) (1 * 1 * 1 * Mfun (1 * v))
      (phiTupR u v w) := by
  have hsq := IsDD_sqrtTup hu0 hw0.le (by linarith only [hu0, hw0])
  have hnmr := (IsDD_NMR (IsDD_mul hsq (IsDD_const _ _ _ v))
    (by positivity) (by nlinarith only [hu0, hu1, hv0, hv1])
    (by positivity) (by nlinarith only [hw0, hw1, hv0, hv1])
    (by positivity) (by linarith only [hv1])).2.1
  exact IsDD_mul (IsDD_mul (IsDD_idTup u w) hsq) hnmr

private lemma IsDD_chiTupR {u v w : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hv0 : 0 ≤ v) (hv1 : v < 1) (hw0 : 0 < w) (hw1 : w < 1) :
    IsDD (u * u) (w * w) 1
      (u * Rfun (u * v)) (w * Rfun (w * v)) (1 * Rfun (1 * v))
      (chiTupR u v w) := by
  have hsq := IsDD_sqrtTup hu0 hw0.le (by linarith only [hu0, hw0])
  have hnmr := (IsDD_NMR (IsDD_mul hsq (IsDD_const _ _ _ v))
    (by positivity) (by nlinarith only [hu0, hu1, hv0, hv1])
    (by positivity) (by nlinarith only [hw0, hw1, hv0, hv1])
    (by positivity) (by linarith only [hv1])).2.2
  exact IsDD_mul hsq hnmr

private lemma pair1R_eq (c : Cell) (u v d : ℝ) :
    let va := phiTupR u v (wstar realArith u d)
    let vb := phiTupR u v (tstar realArith u d)
    let Z := (va.t012 + vb.t012) / 8
    let Fv := va.t02
    let sig := (c.alpha : ℝ) * ((g0 : ℝ) - v * Mfun v) +
      (1 - (c.alpha : ℝ)) * u * u * ((g0 : ℝ) - v * u * Mfun (v * u))
    (pair1R c u v d).1 = Z ∧
      (pair1R c u v d).2 =
        Z * sig + (c.Lam : ℝ) * (4 * d * (1 - d)) * v * (1 - u * u) ^ 2 * Z ^ 2 -
          (c.mu : ℝ) * v * Fv ^ 2 / (g0 : ℝ) ^ 2 := by
  have hMv := (NMR_realArith_eq v).2.1
  have hMvu := (NMR_realArith_eq (v * u)).2.1
  change ((phiTupR u v (wstar realArith u d)).t012 + (phiTupR u v (tstar realArith u d)).t012) *
      (((8 : ℤ) : ℝ) / ((1 : ℕ) : ℝ))⁻¹ = _ ∧
    (let Z := ((phiTupR u v (wstar realArith u d)).t012 + (phiTupR u v (tstar realArith u d)).t012) *
        (((8 : ℤ) : ℝ) / ((1 : ℕ) : ℝ))⁻¹
     let Fv := (phiTupR u v (wstar realArith u d)).t02
     let sig := (c.alpha : ℝ) * (((327 : ℤ) : ℝ) / ((250 : ℕ) : ℝ) + -(v * NMR realArith v .M)) +
       (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(c.alpha : ℝ)) * u * u *
         (((327 : ℤ) : ℝ) / ((250 : ℕ) : ℝ) + -(v * u * NMR realArith (v * u) .M))
     Z * sig + (c.Lam : ℝ) * ((((4 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) * d) *
         (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -d)) * v *
         (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(u * u)) *
         (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(u * u)) * Z * Z +
       -((c.mu : ℝ) * v * Fv * Fv * (((106929 : ℤ) : ℝ) / ((62500 : ℕ) : ℝ))⁻¹)) = _
  rw [hMv, hMvu]
  unfold g0
  push_cast
  exact ⟨by ring, by ring⟩

private lemma pair2R_eq (c : Cell) (u v d : ℝ) :
    let va := chiTupR u v (wstar realArith u d)
    let vb := chiTupR u v (tstar realArith u d)
    let Z := -(va.t012 + vb.t012) / 8
    let Fv := va.t02
    let sig := (c.alpha : ℝ) * u * Rfun (v * u) + (1 - (c.alpha : ℝ)) * Rfun v
    (pair2R c u v d).1 = Z ∧
      (pair2R c u v d).2 =
        Z * (sig + (c.Lam : ℝ) * (4 * d * (1 - d)) * (1 - u * u) ^ 2 * Z) -
          (c.mu : ℝ) * (v + Fv / (g0 : ℝ)) ^ 2 := by
  have hRv := (NMR_realArith_eq v).2.2
  have hRvu := (NMR_realArith_eq (v * u)).2.2
  change -((chiTupR u v (wstar realArith u d)).t012 + (chiTupR u v (tstar realArith u d)).t012) *
      (((8 : ℤ) : ℝ) / ((1 : ℕ) : ℝ))⁻¹ = _ ∧
    (let Z := -((chiTupR u v (wstar realArith u d)).t012 + (chiTupR u v (tstar realArith u d)).t012) *
        (((8 : ℤ) : ℝ) / ((1 : ℕ) : ℝ))⁻¹
     let Fv := (chiTupR u v (wstar realArith u d)).t02
     let sig := (c.alpha : ℝ) * u * NMR realArith (v * u) .R +
       (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(c.alpha : ℝ)) * NMR realArith v .R
     Z * (sig + (c.Lam : ℝ) * ((((4 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) * d) *
         (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -d)) *
         (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(u * u)) *
         (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(u * u)) * Z) +
       -((c.mu : ℝ) * ((v + Fv * (((327 : ℤ) : ℝ) / ((250 : ℕ) : ℝ))⁻¹) *
         (v + Fv * (((327 : ℤ) : ℝ) / ((250 : ℕ) : ℝ))⁻¹)))) = _
  rw [hRv, hRvu]
  unfold g0
  push_cast
  exact ⟨by ring, by ring⟩

private lemma pair3R_eq (c : Cell) (l u d : ℝ) :
    let z := 1 - l * l - u * u
    let lp := Real.sqrt (l * l + d * z)
    let up := Real.sqrt (u * u + d * z)
    let nt := nmrNTup2R l lp
    let rt := nmrRTup2R u up
    let P := nt.t1 + l * l * nt.t01 / (l + lp)
    let QQ := rt.t1 + u * rt.t01
    let Y := P + QQ / (u + up)
    let K := (pair3R c l u d).1 / (8 * (1 - d) * z)
    let theta := 1 - (u * rt.t0 - l * l * nt.t0) / ((g0 : ℝ) * z)
    let S := (c.alpha : ℝ) * u * rt.t0 + (1 - (c.alpha : ℝ)) * l * l * nt.t0
    (pair3R c l u d).1 = Y ∧
      (pair3R c l u d).2 =
        K * (S + (c.Lam : ℝ) * (4 * d * (1 - d)) * z ^ 2 * K) - (c.mu : ℝ) * theta ^ 2 := by
  have hz : ((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(l * l) + -(u * u) = 1 - l * l - u * u := by
    push_cast; ring
  change (let z := ((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(l * l) + -(u * u)
    let lp := Real.sqrt (l * l + d * z)
    let up := Real.sqrt (u * u + d * z)
    let nt := nmrNTup2R l lp
    let rt := nmrRTup2R u up
    let P := nt.t1 + l * l * nt.t01 * (l + lp)⁻¹
    let QQ := rt.t1 + u * rt.t01
    let Y := P + QQ * (u + up)⁻¹
    let K := Y * ((((8 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) * (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -d)) * z)⁻¹
    let theta := ((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) +
      -((u * rt.t0 + -(l * l * nt.t0)) * ((((327 : ℤ) : ℝ) / ((250 : ℕ) : ℝ)) * z)⁻¹)
    let S := (c.alpha : ℝ) * u * rt.t0 +
      (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(c.alpha : ℝ)) * l * l * nt.t0
    Y = _ ∧
      K * (S + (c.Lam : ℝ) * ((((4 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) * d) *
          (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -d)) * z * z * K) +
        -((c.mu : ℝ) * theta * theta) =
      (Y / (8 * (1 - d) * (1 - l * l - u * u))) *
        (((c.alpha : ℝ) * u * (nmrRTup2R u (Real.sqrt (u * u + d * (1 - l * l - u * u)))).t0 +
            (1 - (c.alpha : ℝ)) * l * l * (nmrNTup2R l (Real.sqrt (l * l + d * (1 - l * l - u * u)))).t0) +
          (c.Lam : ℝ) * (4 * d * (1 - d)) * (1 - l * l - u * u) ^ 2 *
            (Y / (8 * (1 - d) * (1 - l * l - u * u)))) -
        (c.mu : ℝ) * (1 - (u * (nmrRTup2R u (Real.sqrt (u * u + d * (1 - l * l - u * u)))).t0 -
          l * l * (nmrNTup2R l (Real.sqrt (l * l + d * (1 - l * l - u * u)))).t0) /
          ((g0 : ℝ) * (1 - l * l - u * u))) ^ 2)
  dsimp only []
  rw [hz]
  unfold g0
  push_cast
  exact ⟨by ring, by ring⟩

/-! ## (M) Lemma 9.7 and the pair certificate interface -/

/-- (M) Lemma 9.7 (l. 2700-2708): if `(Z₁, E₁) > 0` on the Case 1 box, `(Z₂, E₂) > 0` on the Case 2 box, and
`(Y₃, E₃) > 0` on the Case 3 box, then the pair inequality (S1) (`PairInequality c`) holds for the cell `c`. -/
theorem pairInequality_of_pairBoxCert {c : Cell} (hs : CellSane c) (hcert : PairBoxCert c) :
    PairInequality c := by
  intro δ p0 p1 hd0 hd1 hp0 hp01 hp1
  rcases hs with ⟨_, _, _, _, _, _, _, hd0_pos, _, hd1_half⟩
  have hd_pos : 0 < δ := lt_of_lt_of_le (by exact_mod_cast hd0_pos) hd0
  have hd_half : δ < 1 / 2 := by
    have : (c.d1 : ℝ) < ((1 / 2 : ℚ) : ℝ) := Rat.cast_lt.mpr hd1_half
    norm_num at this
    linarith
  have h1d_pos : 0 < 1 - δ := by linarith only [hd_half]
  have hs2_pos : 0 < 4 * δ * (1 - δ) := by positivity
  have hg0_pos : (0 : ℝ) < (g0 : ℝ) := by unfold g0; norm_num
  have hg0_ne : (g0 : ℝ) ≠ 0 := hg0_pos.ne'
  by_cases hp1_case1 : p1 ≤ (13 / 16) ^ 2
  · -- Case 1: p1 ≤ (13/16)^2
    have hp1_pos : 0 < p1 := lt_of_le_of_lt hp0 hp01
    set v := Real.sqrt p1
    set u := Real.sqrt (p0 / p1)
    have hv_pos : 0 < v := Real.sqrt_pos.mpr hp1_pos
    have hv_le : v ≤ 13 / 16 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13 / 16)]
      exact Real.sqrt_le_sqrt hp1_case1
    have hv_lt1 : v < 1 := by linarith only [hv_le]
    have hv2 : v ^ 2 = p1 := Real.sq_sqrt hp1_pos.le
    have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
    have hu2 : u ^ 2 = p0 / p1 := Real.sq_sqrt (div_nonneg hp0 hp1_pos.le)
    have hu2_lt1 : u ^ 2 < 1 := by rw [hu2, div_lt_one hp1_pos]; exact hp01
    have hu_lt1 : u < 1 := by nlinarith only [hu_nn, hu2_lt1]
    have hom_pos : 0 < 1 - u * u := by nlinarith only [hu_nn, hu2_lt1]
    have hvu2 : (v * u) ^ 2 = p0 := by
      calc (v * u) ^ 2 = v ^ 2 * u ^ 2 := by ring
        _ = p1 * (p0 / p1) := by rw [hv2, hu2]
        _ = p0 := mul_div_cancel₀ p0 hp1_pos.ne'
    have hbox : InBox12 c u v δ := ⟨hu_nn, hu_lt1.le, hv_pos.le, hv_le, hd0, hd1⟩
    obtain ⟨hZ_pos, hE_pos⟩ := hcert.1 u v δ hbox
    set wa := wstar realArith u δ
    set wb := tstar realArith u δ
    have hwa_arg : u * u + δ * (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(u * u)) =
        u * u + δ * (1 - u * u) := by push_cast; ring
    have hwb_arg : ((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) +
        -(δ * (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(u * u))) =
        u * u + (1 - δ) * (1 - u * u) := by push_cast; ring
    have hwa_eq : wa = Real.sqrt (u * u + δ * (1 - u * u)) := by
      change Real.sqrt (u * u + δ * (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(u * u))) = _
      rw [hwa_arg]
    have hwb_eq : wb = Real.sqrt (u * u + (1 - δ) * (1 - u * u)) := by
      change Real.sqrt (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) +
        -(δ * (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(u * u)))) = _
      rw [hwb_arg]
    have hwa_pos : 0 < wa := by rw [hwa_eq]; positivity
    have hwb_pos : 0 < wb := by rw [hwb_eq]; positivity
    have hwa2 : wa * wa = u * u + δ * (1 - u * u) := by
      rw [hwa_eq, ← sq, Real.sq_sqrt (by positivity)]
    have hwb2 : wb * wb = u * u + (1 - δ) * (1 - u * u) := by
      rw [hwb_eq, ← sq, Real.sq_sqrt (by positivity)]
    have hwa_lt1 : wa < 1 := by nlinarith only [hwa_pos, hwa2, hd_half, hom_pos]
    have hwb_lt1 : wb < 1 := by nlinarith only [hwb_pos, hwb2, hd_pos, hom_pos]
    have hphi_a := IsDD_phiTupR hu_nn hu_lt1 hv_pos.le hv_lt1 hwa_pos hwa_lt1
    have hphi_b := IsDD_phiTupR hu_nn hu_lt1 hv_pos.le hv_lt1 hwb_pos hwb_lt1
    have hca := IsDD_second_conv hphi_a hwa2
    have hcb := IsDD_second_conv hphi_b hwb2
    have hF := hphi_a.2.2.2.2.1
    have hGp0 : G p0 = (g0 : ℝ) * (v * u) ^ 2 - (v * u) ^ 3 * Mfun (v * u) := by
      rw [← hvu2]; exact G_sq_eq_M (by positivity) (by nlinarith only [hv_pos, hv_lt1, hu_nn, hu_lt1])
    have hGp1 : G p1 = (g0 : ℝ) * v ^ 2 - v ^ 3 * Mfun v := by
      rw [← hv2]; exact G_sq_eq_M hv_pos.le hv_lt1.le
    have hpd_eq : p0 + δ * (p1 - p0) = (v * wa) ^ 2 := by
      linear_combination -hvu2 - δ * hv2 + δ * hvu2 - v ^ 2 * hwa2
    have hpt_eq : p0 + (1 - δ) * (p1 - p0) = (v * wb) ^ 2 := by
      linear_combination -hvu2 - (1 - δ) * hv2 + (1 - δ) * hvu2 - v ^ 2 * hwb2
    have hGpd : G (p0 + δ * (p1 - p0)) =
        (g0 : ℝ) * (v * wa) ^ 2 - (v * wa) ^ 3 * Mfun (v * wa) := by
      rw [hpd_eq]; exact G_sq_eq_M (by positivity) (by nlinarith only [hv_pos, hv_lt1, hwa_pos, hwa_lt1])
    have hGpt : G (p0 + (1 - δ) * (p1 - p0)) =
        (g0 : ℝ) * (v * wb) ^ 2 - (v * wb) ^ 3 * Mfun (v * wb) := by
      rw [hpt_eq]; exact G_sq_eq_M (by positivity) (by nlinarith only [hv_pos, hv_lt1, hwb_pos, hwb_lt1])
    have hcomm_u : u * v = v * u := mul_comm u v
    have hcomm_a : wa * v = v * wa := mul_comm wa v
    have hcomm_b : wb * v = v * wb := mul_comm wb v
    have h1v : 1 * v = v := one_mul v
    rw [hcomm_u, hcomm_a, h1v] at hca
    rw [hcomm_u, hcomm_b, h1v] at hcb
    rw [hcomm_u, h1v] at hF
    obtain ⟨hp1_1, hp1_2⟩ := pair1R_eq c u v δ
    have hD_eq : pairD δ p0 p1 =
        4 * δ * (1 - δ) * v ^ 3 * (1 - u * u) ^ 2 * (pair1R c u v δ).1 := by
      unfold pairD
      rw [hp1_1, hGp0, hGp1, hGpd, hGpt]
      linear_combination -(v ^ 3 / 2) * (hca + hcb) + ((g0 : ℝ) * v ^ 2 / 2) * (hwa2 + hwb2)
    have hS_eq : pairS (c.alpha : ℝ) p0 p1 =
        v ^ 2 * ((c.alpha : ℝ) * ((g0 : ℝ) - v * Mfun v) +
          (1 - (c.alpha : ℝ)) * u * u * ((g0 : ℝ) - v * u * Mfun (v * u))) := by
      unfold pairS; rw [hGp0, hGp1]; ring
    have hW_eq : pairW p0 p1 =
        v ^ 3 * (1 - u * u) * (phiTupR u v wa).t02 / (g0 : ℝ) := by
      unfold pairW
      rw [hGp0, hGp1, ← hv2, ← hvu2]
      field_simp [hg0_ne]
      linear_combination -v * hF
    have hE_eq : pairD δ p0 p1 * (pairS (c.alpha : ℝ) p0 p1 + (c.Lam : ℝ) * pairD δ p0 p1) -
        4 * δ * (1 - δ) * (c.mu : ℝ) * pairW p0 p1 ^ 2 =
        4 * δ * (1 - δ) * v ^ 5 * (1 - u * u) ^ 2 * (pair1R c u v δ).2 := by
      rw [hD_eq, hS_eq, hW_eq, hp1_1, hp1_2]
      ring
    refine ⟨by rw [hD_eq]; positivity, ?_⟩
    linarith only [hE_eq, show 0 < 4 * δ * (1 - δ) * v ^ 5 * (1 - u * u) ^ 2 * (pair1R c u v δ).2 by positivity]
  · rw [not_le] at hp1_case1
    by_cases hp0_case2 : 1 - (13 / 16) ^ 2 ≤ p0
    · -- Case 2: 1 - (13/16)^2 ≤ p0 and (13/16)^2 < p1
      have h1p0_pos : 0 < 1 - p0 := by linarith only [hp01, hp1]
      set v := Real.sqrt (1 - p0)
      set u := Real.sqrt ((1 - p1) / (1 - p0))
      have hv_pos : 0 < v := Real.sqrt_pos.mpr h1p0_pos
      have hv_le : v ≤ 13 / 16 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13 / 16)]
        exact Real.sqrt_le_sqrt (by linarith only [hp0_case2])
      have hv_lt1 : v < 1 := by linarith only [hv_le]
      have hv2 : v ^ 2 = 1 - p0 := Real.sq_sqrt h1p0_pos.le
      have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
      have hu2 : u ^ 2 = (1 - p1) / (1 - p0) :=
        Real.sq_sqrt (div_nonneg (by linarith only [hp1]) h1p0_pos.le)
      have hu2_lt1 : u ^ 2 < 1 := by rw [hu2, div_lt_one h1p0_pos]; linarith only [hp01]
      have hu_lt1 : u < 1 := by nlinarith only [hu_nn, hu2_lt1]
      have hom_pos : 0 < 1 - u * u := by nlinarith only [hu_nn, hu2_lt1]
      have hvu2 : (v * u) ^ 2 = 1 - p1 := by
        calc (v * u) ^ 2 = v ^ 2 * u ^ 2 := by ring
          _ = (1 - p0) * ((1 - p1) / (1 - p0)) := by rw [hv2, hu2]
          _ = 1 - p1 := mul_div_cancel₀ (1 - p1) h1p0_pos.ne'
      have hbox : InBox12 c u v δ := ⟨hu_nn, hu_lt1.le, hv_pos.le, hv_le, hd0, hd1⟩
      obtain ⟨hZ_pos, hE_pos⟩ := hcert.2.1 u v δ hbox
      set wa := wstar realArith u δ
      set wb := tstar realArith u δ
      have hwa_arg : u * u + δ * (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(u * u)) =
          u * u + δ * (1 - u * u) := by push_cast; ring
      have hwb_arg : ((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) +
          -(δ * (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(u * u))) =
          u * u + (1 - δ) * (1 - u * u) := by push_cast; ring
      have hwa_eq : wa = Real.sqrt (u * u + δ * (1 - u * u)) := by
        change Real.sqrt (u * u + δ * (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(u * u))) = _
        rw [hwa_arg]
      have hwb_eq : wb = Real.sqrt (u * u + (1 - δ) * (1 - u * u)) := by
        change Real.sqrt (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) +
          -(δ * (((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + -(u * u)))) = _
        rw [hwb_arg]
      have hwa_pos : 0 < wa := by rw [hwa_eq]; positivity
      have hwb_pos : 0 < wb := by rw [hwb_eq]; positivity
      have hwa2 : wa * wa = u * u + δ * (1 - u * u) := by
        rw [hwa_eq, ← sq, Real.sq_sqrt (by positivity)]
      have hwb2 : wb * wb = u * u + (1 - δ) * (1 - u * u) := by
        rw [hwb_eq, ← sq, Real.sq_sqrt (by positivity)]
      have hwa_lt1 : wa < 1 := by nlinarith only [hwa_pos, hwa2, hd_half, hom_pos]
      have hwb_lt1 : wb < 1 := by nlinarith only [hwb_pos, hwb2, hd_pos, hom_pos]
      have hchi_a := IsDD_chiTupR hu_nn hu_lt1 hv_pos.le hv_lt1 hwa_pos hwa_lt1
      have hchi_b := IsDD_chiTupR hu_nn hu_lt1 hv_pos.le hv_lt1 hwb_pos hwb_lt1
      have hca := IsDD_second_conv hchi_a hwa2
      have hcb := IsDD_second_conv hchi_b hwb2
      have hF := hchi_a.2.2.2.2.1
      have hp0_eq : p0 = 1 - v ^ 2 := by linarith only [hv2]
      have hp1_eq : p1 = 1 - (v * u) ^ 2 := by linarith only [hvu2]
      have hpd_eq : p0 + δ * (p1 - p0) = 1 - (v * wb) ^ 2 := by
        linear_combination (1 - δ) * hv2 + δ * hvu2 + v ^ 2 * hwb2
      have hpt_eq : p0 + (1 - δ) * (p1 - p0) = 1 - (v * wa) ^ 2 := by
        linear_combination δ * hv2 + (1 - δ) * hvu2 + v ^ 2 * hwa2
      have hGp0 : G p0 = v * Rfun v := by
        rw [hp0_eq]; exact G_one_sub_sq_eq_R hv_pos.le hv_lt1.le
      have hGp1 : G p1 = v * u * Rfun (v * u) := by
        rw [hp1_eq]; exact G_one_sub_sq_eq_R (by positivity) (by nlinarith only [hv_pos, hv_lt1, hu_nn, hu_lt1])
      have hGpd : G (p0 + δ * (p1 - p0)) = v * wb * Rfun (v * wb) := by
        rw [hpd_eq]; exact G_one_sub_sq_eq_R (by positivity) (by nlinarith only [hv_pos, hv_lt1, hwb_pos, hwb_lt1])
      have hGpt : G (p0 + (1 - δ) * (p1 - p0)) = v * wa * Rfun (v * wa) := by
        rw [hpt_eq]; exact G_one_sub_sq_eq_R (by positivity) (by nlinarith only [hv_pos, hv_lt1, hwa_pos, hwa_lt1])
      have hcomm_u : u * v = v * u := mul_comm u v
      have hcomm_a : wa * v = v * wa := mul_comm wa v
      have hcomm_b : wb * v = v * wb := mul_comm wb v
      have h1v : 1 * v = v := one_mul v
      rw [hcomm_u, hcomm_a, h1v] at hca
      rw [hcomm_u, hcomm_b, h1v] at hcb
      rw [hcomm_u, h1v] at hF
      obtain ⟨hp2_1, hp2_2⟩ := pair2R_eq c u v δ
      have hD_eq : pairD δ p0 p1 =
          4 * δ * (1 - δ) * v * (1 - u * u) ^ 2 * (pair2R c u v δ).1 := by
        unfold pairD
        rw [hp2_1, hGp0, hGp1, hGpd, hGpt]
        linear_combination (v / 2) * (hca + hcb)
      have hS_eq : pairS (c.alpha : ℝ) p0 p1 =
          v * ((c.alpha : ℝ) * u * Rfun (v * u) + (1 - (c.alpha : ℝ)) * Rfun v) := by
        unfold pairS; rw [hGp0, hGp1]; ring
      have hW_eq : pairW p0 p1 =
          v * (1 - u * u) * (v + (chiTupR u v wa).t02 / (g0 : ℝ)) := by
        unfold pairW
        rw [hGp0, hGp1, hp0_eq, hp1_eq]
        field_simp [hg0_ne]
        linear_combination -v * hF
      have hE_eq : pairD δ p0 p1 * (pairS (c.alpha : ℝ) p0 p1 + (c.Lam : ℝ) * pairD δ p0 p1) -
          4 * δ * (1 - δ) * (c.mu : ℝ) * pairW p0 p1 ^ 2 =
          4 * δ * (1 - δ) * v ^ 2 * (1 - u * u) ^ 2 * (pair2R c u v δ).2 := by
        rw [hD_eq, hS_eq, hW_eq, hp2_1, hp2_2]
        ring
      refine ⟨by rw [hD_eq]; positivity, ?_⟩
      linarith only [hE_eq, show 0 < 4 * δ * (1 - δ) * v ^ 2 * (1 - u * u) ^ 2 * (pair2R c u v δ).2 by positivity]
    · -- Case 3: p0 < 1 - (13/16)^2 and (13/16)^2 < p1
      rw [not_le] at hp0_case2
      set l := Real.sqrt p0
      set u := Real.sqrt (1 - p1)
      have hl_nn : 0 ≤ l := Real.sqrt_nonneg _
      have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
      have hl2 : l ^ 2 = p0 := Real.sq_sqrt hp0
      have hu2 : u ^ 2 = 1 - p1 := Real.sq_sqrt (by linarith only [hp1])
      have hl_le : l ≤ 19 / 32 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 19 / 32)]
        exact Real.sqrt_le_sqrt (by linarith only [hp0_case2])
      have hu_le : u ≤ 19 / 32 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 19 / 32)]
        exact Real.sqrt_le_sqrt (by linarith only [hp1_case1])
      have hbox : InBox3 c l u δ := ⟨hl_nn, hl_le, hu_nn, hu_le, hd0, hd1⟩
      obtain ⟨hY_pos, hE_pos⟩ := hcert.2.2 l u δ hbox
      set z := 1 - l * l - u * u
      have hz_eq : z = p1 - p0 := by
        change 1 - l * l - u * u = p1 - p0
        linear_combination -hl2 - hu2
      have hz_pos : 0 < z := by linarith only [hz_eq, hp01]
      set lp := Real.sqrt (l * l + δ * z)
      set up := Real.sqrt (u * u + δ * z)
      have hlp_pos : 0 < lp := Real.sqrt_pos.mpr (by positivity)
      have hup_pos : 0 < up := Real.sqrt_pos.mpr (by positivity)
      have hlp2 : lp ^ 2 = l * l + δ * z := Real.sq_sqrt (by positivity)
      have hup2 : up ^ 2 = u * u + δ * z := Real.sq_sqrt (by positivity)
      have hlp2_lt1 : lp ^ 2 < 1 := by
        rw [hlp2, hz_eq]; nlinarith only [hl2, hp0, hp01, hp1, hd_half]
      have hup2_lt1 : up ^ 2 < 1 := by
        rw [hup2, hz_eq]; nlinarith only [hu2, hp0, hp01, hp1, hd_half]
      have hlp_lt1 : lp < 1 := by nlinarith only [hlp_pos, hlp2_lt1]
      have hup_lt1 : up < 1 := by nlinarith only [hup_pos, hup2_lt1]
      have hllp_pos : 0 < l + lp := by linarith only [hl_nn, hlp_pos]
      have huup_pos : 0 < u + up := by linarith only [hu_nn, hup_pos]
      have hnt : IsDD l lp lp (Nfun l) (Nfun lp) (Nfun lp) (nmrNTup2R l lp) :=
        (IsDD_NMR (IsDD_idTup2 l lp) hl_nn (by linarith only [hl_le])
          hlp_pos.le hlp_lt1 hlp_pos.le hlp_lt1.le).1
      have hrt : IsDD u up up (Rfun u) (Rfun up) (Rfun up) (nmrRTup2R u up) :=
        (IsDD_NMR (IsDD_idTup2 u up) hu_nn (by linarith only [hu_le])
          hup_pos.le hup_lt1 hup_pos.le hup_lt1.le).2.2
      rcases hnt with ⟨hnt0, hnt1, _, hnt01, _, _, _⟩
      rcases hrt with ⟨hrt0, hrt1, _, hrt01, _, _, _⟩
      have hGp0 : G p0 = l ^ 2 * Nfun l := by
        rw [← hl2]; exact G_sq_eq_N hl_nn (by linarith only [hl_le])
      have hGp1 : G p1 = u * Rfun u := by
        have hp1_eq : p1 = 1 - u ^ 2 := by linarith only [hu2]
        rw [hp1_eq]; exact G_one_sub_sq_eq_R hu_nn (by linarith only [hu_le])
      have hpd_eq : p0 + δ * (p1 - p0) = lp ^ 2 := by
        linear_combination -hl2 - δ * hz_eq - hlp2
      have hpt_eq : p0 + (1 - δ) * (p1 - p0) = 1 - up ^ 2 := by
        linear_combination hu2 + δ * hz_eq + hup2
      have hGpd : G (p0 + δ * (p1 - p0)) = lp ^ 2 * Nfun lp := by
        rw [hpd_eq]; exact G_sq_eq_N hlp_pos.le hlp_lt1.le
      have hGpt : G (p0 + (1 - δ) * (p1 - p0)) = up * Rfun up := by
        rw [hpt_eq]; exact G_one_sub_sq_eq_R hup_pos.le hup_lt1.le
      obtain ⟨hp3_1, hp3_2⟩ := pair3R_eq c l u δ
      change (pair3R c l u δ).1 =
        (nmrNTup2R l lp).t1 + l * l * (nmrNTup2R l lp).t01 / (l + lp) +
          ((nmrRTup2R u up).t1 + u * (nmrRTup2R u up).t01) / (u + up) at hp3_1
      change (pair3R c l u δ).2 =
        ((pair3R c l u δ).1 / (8 * (1 - δ) * z)) *
          (((c.alpha : ℝ) * u * (nmrRTup2R u up).t0 +
              (1 - (c.alpha : ℝ)) * l * l * (nmrNTup2R l lp).t0) +
            (c.Lam : ℝ) * (4 * δ * (1 - δ)) * z ^ 2 *
              ((pair3R c l u δ).1 / (8 * (1 - δ) * z))) -
          (c.mu : ℝ) *
            (1 - (u * (nmrRTup2R u up).t0 - l * l * (nmrNTup2R l lp).t0) / ((g0 : ℝ) * z)) ^ 2 at hp3_2
      have h_lp_sub : δ * z / (l + lp) = lp - l := by
        rw [div_eq_iff hllp_pos.ne']
        linear_combination -hlp2
      have h_up_sub : δ * z / (u + up) = up - u := by
        rw [div_eq_iff huup_pos.ne']
        linear_combination -hup2
      have hY_eq : pairD δ p0 p1 = δ * z / 2 * (pair3R c l u δ).1 := by
        have hY_step : δ * z / 2 * (pair3R c l u δ).1 =
            (δ * z * (nmrNTup2R l lp).t1 +
              l * l * (nmrNTup2R l lp).t01 * (δ * z / (l + lp)) +
              ((nmrRTup2R u up).t1 + u * (nmrRTup2R u up).t01) * (δ * z / (u + up))) / 2 := by
          rw [hp3_1]; ring
        rw [hY_step, h_lp_sub, h_up_sub]
        unfold pairD
        rw [hGp0, hGp1, hGpd, hGpt, hnt1, hrt1]
        linear_combination
          (Nfun lp / 2) * hlp2 -
          (l ^ 2 / 2) * hnt01 -
          (u / 2) * hrt01
      have hS_eq : pairS (c.alpha : ℝ) p0 p1 =
          (c.alpha : ℝ) * u * (nmrRTup2R u up).t0 +
            (1 - (c.alpha : ℝ)) * l * l * (nmrNTup2R l lp).t0 := by
        unfold pairS
        rw [hGp0, hGp1, ← hnt0, ← hrt0]
        ring
      have hth_eq : pairW p0 p1 =
          z * (1 - (u * (nmrRTup2R u up).t0 - l * l * (nmrNTup2R l lp).t0) / ((g0 : ℝ) * z)) := by
        have hdiv : z * ((u * (nmrRTup2R u up).t0 - l * l * (nmrNTup2R l lp).t0) / ((g0 : ℝ) * z)) =
            (u * (nmrRTup2R u up).t0 - l * l * (nmrNTup2R l lp).t0) / (g0 : ℝ) := by
          rw [← mul_div_assoc, mul_comm (g0 : ℝ) z, ← div_div, mul_div_cancel_left₀ _ hz_pos.ne']
        rw [mul_sub, mul_one, hdiv]
        unfold pairW
        rw [hGp0, hGp1, ← hz_eq, ← hnt0, ← hrt0]
        ring
      have hK_eq : 4 * δ * (1 - δ) * z ^ 2 * ((pair3R c l u δ).1 / (8 * (1 - δ) * z)) =
          pairD δ p0 p1 := by
        rw [hY_eq]
        have h8 : 8 * (1 - δ) * z ≠ 0 := by positivity
        rw [← mul_div_assoc, div_eq_iff h8]
        ring
      have hE_eq : pairD δ p0 p1 * (pairS (c.alpha : ℝ) p0 p1 + (c.Lam : ℝ) * pairD δ p0 p1) -
          4 * δ * (1 - δ) * (c.mu : ℝ) * pairW p0 p1 ^ 2 =
          4 * δ * (1 - δ) * z ^ 2 * (pair3R c l u δ).2 := by
        rw [hp3_2, ← hS_eq, hth_eq, ← hK_eq]
        ring
      refine ⟨by rw [hY_eq]; positivity, ?_⟩
      linarith only [hE_eq, show 0 < 4 * δ * (1 - δ) * z ^ 2 * (pair3R c l u δ).2 by positivity]

end QStab.Sec9


