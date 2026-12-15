-- Prove2me | Definitions.hex_59.hex_a9.Def_NCTBatch113
-- name    : NCTBatch113
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:26:09.80008+00:00
-- url     : https://prove2.me/theorems/59a96d8e-cb97-531c-9410-72cefabb0b6e
-- title:
--   Extracting linear combinations of codewords
-- statement:
--   The padded game supports a measurement of codewords whose answers combine linearly. Exact linearity of the extracted measurement lets the soundness argument evaluate several related queries through one common outcome.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/LIDT/Padding.lean
--   Companion modules in the same revision include MIPRE.Background.LIDT.Extraction.

import Definitions.hex_fc.hex_fb.Def_NCTBatch037
import Definitions.hex_10.hex_c1.Def_NCTBatch071
import Definitions.hex_00.hex_7f.Def_NCTBatch099
import Definitions.hex_60.hex_50.Def_NCTBatch067
import Definitions.hex_a6.hex_09.Def_NCTBatch045
import Definitions.hex_5a.hex_f1.Def_NCTBatch079

/- MIPRE.Background.LIDT.Extraction -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# Extracting exactly linear combined codewords

Blueprint `lem:lidt-ldc-extraction`, the paper's Step 4 of the proof of `lem:ld-soundness` for
general `ldc` (`ldt.tex`, Claims 4 and 5 and the measurements `H`, `G`). The simultaneous test with
`r` codewords is reduced to the single-codeword test in `K + m` variables by *combining*: a point
`(x, y) ∈ F^K × F^m` is answered by `∑_{j < r} x_j b_j`, where `b ∈ F^r` is the original point
answer at `y`. The single-codeword theorem then returns a measurement `R` of polynomials `g` in the
`K + m` variables, consistent with the combined point answers. This file turns `R` back into a
measurement of `r`-tuples of polynomials in the `m` original variables.

## The extraction

A polynomial `g(x, y)` is **exactly `x`-linear** (`IsXLin`) if it is `∑_i x_i g_i(y)`: every
monomial has exactly one `x`-variable, to the first power. `extract` reads off `(g_1, …, g_r)` from
such a `g` and returns `0` otherwise; it is a deterministic relabelling of outcomes, so applied to a
projective measurement it gives a projective measurement.

## The estimate

`inconsistency_extract_right_le` (and `_left_le`, the extracted measurement on the other
party): the extracted tuple, evaluated at a uniform `y`, disagrees with
the original point answer at most `(K + m) d / q` more often than `g(x, y)` disagrees with the
combined answer at a uniform `(x, y)`. Fix `y`, the original answer `b` and the outcome `g`, and
average over `x` alone --- the Born probabilities do not see `x`, since the original point
measurement is asked `y` only and `R` is asked nothing:

* if `g` is exactly `x`-linear and its extracted tuple is `b` at `y`, there is nothing to prove;
* if `g` is exactly `x`-linear and the tuple differs from `b`, then `x ↦ g(x, y)` and the combined
  answer are two different linear forms, so they agree at a uniform `x` with probability at most
  `K d / q` (`pevY_eq_linPoly`, then Schwartz--Zippel in `K` variables, `card_agree_le`);
* if `g` is not exactly `x`-linear, a monomial with a forbidden `x`-part has a nonzero coefficient
  `Q_g`, a polynomial in `y` alone. Where `Q_g(y) ≠ 0` the same Schwartz--Zippel step applies; and
  `Q_g(y) = 0` has probability at most `m d / q` over `y`, which is paid once per outcome `g`,
  weighted by `g`'s total Born weight, because summing the Born probabilities over `b` removes `y`
  (`sum_agreeX_le`, `sum_uniform_badInd_le`).

The paper splits the last case the same way (its Claims 4 and 5). The linear-forms case costs
`K d / q` here rather than the paper's `1 / q`: the same Schwartz--Zippel lemma serves all three
cases, and the difference is absorbed by the final constants.

## The partial evaluation

`pevY g y` is the coefficient vector, in the `K` combining variables, of `x ↦ g(x, y)`
(`eval_pevY`). It is what lets Schwartz--Zippel in `K` variables be applied with `y` fixed.
-/

noncomputable section

namespace MIPRE.LIDT.Simul

open Finset MIPRE MIPRE.LIDT
open scoped Kronecker

/-! ## Polynomials in the combining and original variables -/

section Poly

variable {F : Type*} [Field F] {K m d r : ℕ}

/-- **The partial evaluation at `y`**: the coefficient vector, in the `K` combining variables, of
`x ↦ g(x, y)`. -/
def pevY (g : LowIndDegPoly (F := F) (m := K + m) (d := d)) (y : Point F m) :
    LowIndDegPoly (F := F) (m := K) (d := d) :=
  fun ex => ∑ ey : Fin m → Fin (d + 1), g (Fin.append ex ey) * ∏ j, y j ^ (ey j : ℕ)

theorem eval_pevY (g : LowIndDegPoly (F := F) (m := K + m) (d := d)) (x : Point F K)
    (y : Point F m) : (pevY g y).eval x = g.eval (Fin.append x y) := by
  classical
  simp only [LowIndDegPoly.eval, pevY]
  rw [← Fintype.sum_equiv (Fin.appendEquiv K m)
    (fun p => g (Fin.appendEquiv K m p)
      * ∏ k, Fin.append x y k ^ ((Fin.appendEquiv K m p k : Fin (d + 1)) : ℕ))
    _ fun p => rfl, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ex _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ey _ => ?_
  simp only [Fin.appendEquiv_apply, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  rw [show Fin.appendEquiv K m (ex, ey) = Fin.append ex ey from rfl]
  ring

/-- Evaluation of coefficient vectors is additive in the vector. -/
theorem eval_sub (p q : LowIndDegPoly (F := F) (m := K) (d := d)) (x : Point F K) :
    (p - q).eval x = p.eval x - q.eval x := by
  simp only [LowIndDegPoly.eval, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- The exponent vector of the variable `x_i`. -/
def unitExp (hd : 1 ≤ d) (i : Fin K) : Fin K → Fin (d + 1) :=
  Pi.single i ⟨1, Nat.lt_succ_of_le hd⟩

theorem unitExp_injective (hd : 1 ≤ d) : Function.Injective (unitExp (K := K) hd) := by
  intro i j h
  by_contra hij
  have := congrFun h i
  simp only [unitExp, Pi.single_eq_same, Pi.single_eq_of_ne hij] at this
  exact absurd (congrArg Fin.val this) (by simp)

theorem prod_pow_unitExp (hd : 1 ≤ d) (i : Fin K) (x : Point F K) :
    ∏ k, x k ^ ((unitExp hd i k : Fin (d + 1)) : ℕ) = x i := by
  classical
  rw [Finset.prod_eq_single i (fun k _ hki => by simp [unitExp, Pi.single_eq_of_ne hki])
    (fun h => absurd (mem_univ i) h)]
  simp [unitExp]

/-- **The linear form `x ↦ ∑_i c_i x_i`**, as a coefficient vector. -/
def linPoly (hd : 1 ≤ d) (c : Point F K) : LowIndDegPoly (F := F) (m := K) (d := d) :=
  fun ex => ∑ i, if ex = unitExp hd i then c i else 0

theorem eval_linPoly (hd : 1 ≤ d) (c x : Point F K) :
    (linPoly hd c).eval x = ∑ i, c i * x i := by
  classical
  simp only [LowIndDegPoly.eval, linPoly, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (unitExp hd i) (fun ex _ hex => by rw [if_neg hex, zero_mul])
    (fun h => absurd (mem_univ _) h), if_pos rfl, prod_pow_unitExp]

theorem linPoly_unitExp (hd : 1 ≤ d) (c : Point F K) (i : Fin K) :
    linPoly hd c (unitExp hd i) = c i := by
  classical
  rw [linPoly, Finset.sum_eq_single i (fun j _ hji => if_neg fun h =>
    hji (unitExp_injective hd h).symm) (fun h => absurd (mem_univ i) h), if_pos rfl]

theorem linPoly_of_forall_ne (hd : 1 ≤ d) (c : Point F K) {ex : Fin K → Fin (d + 1)}
    (hex : ∀ i, ex ≠ unitExp hd i) : linPoly hd c ex = 0 :=
  Finset.sum_eq_zero fun i _ => if_neg (hex i)

theorem linPoly_injective (hd : 1 ≤ d) : Function.Injective (linPoly (F := F) (K := K) hd) :=
  fun c c' h => funext fun i => by
    rw [← linPoly_unitExp hd c i, ← linPoly_unitExp hd c' i, h]

/-- **Exactly `x`-linear**: every monomial with a nonzero coefficient has an `x`-part equal to a
single variable to the first power. -/
def IsXLin (hd : 1 ≤ d) (g : LowIndDegPoly (F := F) (m := K + m) (d := d)) : Prop :=
  ∀ (ex : Fin K → Fin (d + 1)) (ey : Fin m → Fin (d + 1)),
    (∀ i, ex ≠ unitExp hd i) → g (Fin.append ex ey) = 0

/-- The coefficient of `x_i`, a polynomial in `y`. -/
def xCoef (hd : 1 ≤ d) (g : LowIndDegPoly (F := F) (m := K + m) (d := d)) (i : Fin K) :
    LowIndDegPoly (F := F) (m := m) (d := d) :=
  fun ey => g (Fin.append (unitExp hd i) ey)

/-- **An exactly `x`-linear polynomial is, at each `y`, the linear form of its coefficients.** -/
theorem pevY_eq_linPoly {hd : 1 ≤ d} {g : LowIndDegPoly (F := F) (m := K + m) (d := d)}
    (hg : IsXLin hd g) (y : Point F m) :
    pevY g y = linPoly hd (fun i => (xCoef hd g i).eval y) := by
  classical
  funext ex
  by_cases hex : ∃ i, ex = unitExp hd i
  · obtain ⟨i, rfl⟩ := hex
    rw [linPoly_unitExp]
    rfl
  · push Not at hex
    rw [linPoly_of_forall_ne hd _ hex, pevY]
    exact Finset.sum_eq_zero fun ey _ => by rw [hg ex ey hex, zero_mul]

/-- **A forbidden coefficient.** A polynomial that is not exactly `x`-linear has a monomial with a
forbidden `x`-part and a nonzero coefficient; that coefficient, as a polynomial in `y`, is
nonzero, and where it does not vanish the partial evaluation is no linear form. -/
theorem exists_badCoef {hd : 1 ≤ d} {g : LowIndDegPoly (F := F) (m := K + m) (d := d)}
    (hg : ¬ IsXLin hd g) :
    ∃ ex : Fin K → Fin (d + 1), (∀ i, ex ≠ unitExp hd i) ∧
      (fun ey => g (Fin.append ex ey) : LowIndDegPoly (F := F) (m := m) (d := d)) ≠ 0 := by
  unfold IsXLin at hg
  push Not at hg
  obtain ⟨ex, ey, hex, hne⟩ := hg
  exact ⟨ex, hex, fun h => hne (congrFun h ey)⟩

theorem pevY_apply (g : LowIndDegPoly (F := F) (m := K + m) (d := d)) (y : Point F m)
    (ex : Fin K → Fin (d + 1)) :
    pevY g y ex
      = LowIndDegPoly.eval (F := F) (m := m) (d := d) (fun ey => g (Fin.append ex ey)) y :=
  rfl

/-- The answer `b ∈ F^r`, padded with zeros to the `K` combining coordinates. -/
def padB (b : Fin r → F) : Point F K :=
  fun i => if h : (i : ℕ) < r then b ⟨i, h⟩ else 0

theorem padB_castLE (hr : r ≤ K) (b : Fin r → F) (j : Fin r) :
    padB (K := K) b (Fin.castLE hr j) = b j := by
  simp [padB, j.isLt]

/-- **The extraction**: the first `r` coefficients of an exactly `x`-linear polynomial, and the
zero tuple otherwise. -/
def extract (hd : 1 ≤ d) (hr : r ≤ K) (g : LowIndDegPoly (F := F) (m := K + m) (d := d)) :
    Fin r → LowIndDegPoly (F := F) (m := m) (d := d) := by
  classical
  exact if IsXLin hd g then fun j => xCoef hd g (Fin.castLE hr j) else 0

/-- The extracted tuple, evaluated at `y`. -/
def extEval (hd : 1 ≤ d) (hr : r ≤ K) (g : LowIndDegPoly (F := F) (m := K + m) (d := d))
    (y : Point F m) : Fin r → F :=
  fun j => (extract hd hr g j).eval y

/-- The forbidden coefficient of a polynomial that is not exactly `x`-linear (`0` for one that
is). -/
def badQ (hd : 1 ≤ d) (g : LowIndDegPoly (F := F) (m := K + m) (d := d)) :
    LowIndDegPoly (F := F) (m := m) (d := d) := by
  classical
  exact if h : IsXLin hd g then 0 else fun ey => g (Fin.append (exists_badCoef h).choose ey)

theorem badQ_ne_zero {hd : 1 ≤ d} {g : LowIndDegPoly (F := F) (m := K + m) (d := d)}
    (hg : ¬ IsXLin hd g) : badQ hd g ≠ 0 := by
  classical
  rw [badQ, dif_neg hg]
  exact (exists_badCoef hg).choose_spec.2

theorem pevY_badQ {hd : 1 ≤ d} {g : LowIndDegPoly (F := F) (m := K + m) (d := d)}
    (hg : ¬ IsXLin hd g) (y : Point F m) :
    ∃ ex : Fin K → Fin (d + 1), (∀ i, ex ≠ unitExp hd i) ∧ pevY g y ex = (badQ hd g).eval y := by
  classical
  refine ⟨(exists_badCoef hg).choose, (exists_badCoef hg).choose_spec.1, ?_⟩
  rw [pevY_apply, badQ, dif_neg hg]

end Poly

/-! ## Schwartz--Zippel at a fixed `y` -/

section Agree

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {K m d r : ℕ}

/-- Two different coefficient vectors in `K` variables agree at a uniform point with probability at
most `K d / q`. -/
theorem card_agree_le {p p' : LowIndDegPoly (F := F) (m := K) (d := d)} (h : p ≠ p') :
    ((univ.filter fun x : Point F K => p.eval x = p'.eval x).card : ℝ)
        / (Fintype.card F : ℝ) ^ K ≤ K * d / Fintype.card F := by
  have hne : p - p' ≠ 0 := sub_ne_zero.mpr h
  have hc := card_eval_eq_zero_le hne
  have hset : (univ.filter fun x : Point F K => p.eval x = p'.eval x)
      = univ.filter fun x : Point F K => (p - p').eval x = 0 := by
    ext x
    simp [eval_sub, sub_eq_zero]
  rw [hset]
  exact hc

/-- The agreement, at a uniform `x`, of the combined answer with the outcome `g` evaluated at
`(x, y)`, as a fraction. -/
def agreeX (hd : 1 ≤ d) (g : LowIndDegPoly (F := F) (m := K + m) (d := d))
    (y : Point F m) (b : Fin r → F) : ℝ :=
  ((univ.filter fun x : Point F K =>
      (linPoly hd (padB b)).eval x = g.eval (Fin.append x y)).card : ℝ)
    / (Fintype.card F : ℝ) ^ K

theorem agreeX_le_one (hd : 1 ≤ d) (g : LowIndDegPoly (F := F) (m := K + m) (d := d))
    (y : Point F m) (b : Fin r → F) : agreeX hd g y b ≤ 1 := by
  have hpos : (0 : ℝ) < (Fintype.card F : ℝ) ^ K := by
    have : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    positivity
  rw [agreeX, div_le_one hpos]
  have := Finset.card_filter_le (univ : Finset (Point F K))
    (fun x => (linPoly hd (padB b)).eval x = g.eval (Fin.append x y))
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at this
  exact_mod_cast this

/-- The indicator that `g` is not exactly `x`-linear and its forbidden coefficient vanishes at
`y`. -/
def badInd (hd : 1 ≤ d) (g : LowIndDegPoly (F := F) (m := K + m) (d := d)) (y : Point F m) : ℝ := by
  classical
  exact if IsXLin hd g then 0 else if (badQ hd g).eval y = 0 then 1 else 0

/-- **The pointwise bound.** At a fixed `y`, answer `b` and outcome `g`, the combined answer and
`g(·, y)` agree at a uniform `x` with probability at most: one if the extracted tuple is `b`; one
if `g` is not exactly `x`-linear and its forbidden coefficient vanishes at `y`; and `K d / q`
otherwise. -/
theorem agreeX_le (hd : 1 ≤ d) (hr : r ≤ K) (g : LowIndDegPoly (F := F) (m := K + m) (d := d))
    (y : Point F m) (b : Fin r → F) :
    agreeX hd g y b
      ≤ (if extEval hd hr g y = b then 1 else 0) + K * d / Fintype.card F + badInd hd g y := by
  classical
  have hK : (0 : ℝ) ≤ K * d / Fintype.card F := by positivity
  have h1 := agreeX_le_one hd g y b
  have hbad0 : 0 ≤ badInd hd g y := by
    unfold badInd; split_ifs <;> norm_num
  by_cases hb : extEval hd hr g y = b
  · rw [if_pos hb]; linarith
  rw [if_neg hb, zero_add]
  -- the set of good `x` is the agreement set of two coefficient vectors in `K` variables
  have hset : (univ.filter fun x : Point F K =>
      (linPoly hd (padB b)).eval x = g.eval (Fin.append x y))
      = univ.filter fun x : Point F K => (pevY g y).eval x = (linPoly hd (padB b)).eval x := by
    ext x
    simp [eval_pevY, eq_comm]
  by_cases hg : IsXLin hd g
  · -- two different linear forms
    have hne : pevY g y ≠ linPoly hd (padB b) := by
      rw [pevY_eq_linPoly hg]
      intro h
      apply hb
      funext j
      have := congrFun (linPoly_injective hd h) (Fin.castLE hr j)
      show (extract hd hr g j).eval y = b j
      rw [extract, if_pos hg]
      exact this.trans (padB_castLE hr b j)
    have hsz := card_agree_le hne
    rw [agreeX, hset]
    linarith
  · by_cases hq : (badQ hd g).eval y = 0
    · have : badInd hd g y = 1 := by rw [badInd, if_neg hg, if_pos hq]
      linarith
    · obtain ⟨ex, hex, hval⟩ := pevY_badQ hg y
      have hne : pevY g y ≠ linPoly hd (padB b) := by
        intro h
        apply hq
        rw [← hval, h, linPoly_of_forall_ne hd _ hex]
      have hsz := card_agree_le hne
      rw [agreeX, hset]
      linarith

/-- The forbidden coefficient vanishes at a uniform `y` with probability at most `m d / q`. -/
theorem sum_uniform_badInd_le (hd : 1 ≤ d) (g : LowIndDegPoly (F := F) (m := K + m) (d := d)) :
    ∑ y : Point F m, uniform (Point F m) y * badInd hd g y ≤ m * d / Fintype.card F := by
  classical
  by_cases hg : IsXLin hd g
  · simp only [badInd, if_pos hg, mul_zero, Finset.sum_const_zero]
    positivity
  · have hc := card_eval_eq_zero_le (badQ_ne_zero hg)
    simp only [badInd, if_neg hg, uniform]
    rw [← Finset.mul_sum, Finset.sum_boole, Fintype.card_fun, Fintype.card_fin]
    push_cast at hc ⊢
    rw [inv_mul_eq_div]
    exact hc

theorem sum_uniform_one (X : Type*) [Fintype X] [Nonempty X] : ∑ x, uniform X x = 1 := by
  simp [uniform, Finset.card_univ]

/-- **The weighted bound.** For nonnegative weights `β y b g` whose sum over the answer `b` does
not depend on `y` and totals one over the outcomes, the average agreement of the combined answer
exceeds the average agreement of the extracted tuple by at most `(K + m) d / q`. -/
theorem sum_agreeX_le (hd : 1 ≤ d) (hr : r ≤ K)
    (β : Point F m → (Fin r → F) → LowIndDegPoly (F := F) (m := K + m) (d := d) → ℝ)
    (hβ0 : ∀ y b g, 0 ≤ β y b g) (w : LowIndDegPoly (F := F) (m := K + m) (d := d) → ℝ)
    (hw : ∀ y g, ∑ b, β y b g = w g) (hw1 : ∑ g, w g = 1) :
    ∑ y : Point F m, uniform (Point F m) y * ∑ b, ∑ g, β y b g * agreeX hd g y b
      ≤ ∑ y : Point F m, uniform (Point F m) y *
          ∑ b, ∑ g, β y b g * (if extEval hd hr g y = b then 1 else 0)
        + (K + m) * d / Fintype.card F := by
  classical
  have hu0 : ∀ y, 0 ≤ uniform (Point F m) y := fun y => by simp only [uniform]; positivity
  have hw0 : ∀ g, 0 ≤ w g := fun g => by
    rw [← hw 0 g]; exact Finset.sum_nonneg fun b _ => hβ0 0 b g
  -- the pointwise bound, weighted
  have hpt : ∀ y, ∑ b, ∑ g, β y b g * agreeX hd g y b
      ≤ ∑ b, ∑ g, β y b g * (if extEval hd hr g y = b then 1 else 0)
        + K * d / Fintype.card F + ∑ g, w g * badInd hd g y := by
    intro y
    have hsplit : ∀ b g, β y b g * agreeX hd g y b
        ≤ β y b g * (if extEval hd hr g y = b then 1 else 0)
          + β y b g * (K * d / Fintype.card F) + β y b g * badInd hd g y := by
      intro b g
      have := mul_le_mul_of_nonneg_left (agreeX_le hd hr g y b) (hβ0 y b g)
      linarith [this]
    have hK : ∑ b, ∑ g, β y b g * (K * d / Fintype.card F) = K * d / Fintype.card F := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hw, hw1, one_mul]
    have hB : ∑ b, ∑ g, β y b g * badInd hd g y = ∑ g, w g * badInd hd g y := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hw]
    calc ∑ b, ∑ g, β y b g * agreeX hd g y b
        ≤ ∑ b, ∑ g, (β y b g * (if extEval hd hr g y = b then 1 else 0)
            + β y b g * (K * d / Fintype.card F) + β y b g * badInd hd g y) :=
          Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun g _ => hsplit b g
      _ = _ := by
          simp only [Finset.sum_add_distrib]
          rw [hK, hB]
  have hbad : ∑ y : Point F m, uniform (Point F m) y * ∑ g, w g * badInd hd g y
      ≤ m * d / Fintype.card F := by
    calc ∑ y : Point F m, uniform (Point F m) y * ∑ g, w g * badInd hd g y
        = ∑ g, w g * ∑ y : Point F m, uniform (Point F m) y * badInd hd g y := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun y _ => by ring
      _ ≤ ∑ g, w g * (m * d / Fintype.card F) :=
          Finset.sum_le_sum fun g _ =>
            mul_le_mul_of_nonneg_left (sum_uniform_badInd_le hd g) (hw0 g)
      _ = m * d / Fintype.card F := by rw [← Finset.sum_mul, hw1, one_mul]
  have hu1 := sum_uniform_one (Point F m)
  calc ∑ y : Point F m, uniform (Point F m) y * ∑ b, ∑ g, β y b g * agreeX hd g y b
      ≤ ∑ y : Point F m, uniform (Point F m) y *
          (∑ b, ∑ g, β y b g * (if extEval hd hr g y = b then 1 else 0)
            + K * d / Fintype.card F + ∑ g, w g * badInd hd g y) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hpt y) (hu0 y)
    _ = ∑ y : Point F m, uniform (Point F m) y *
          ∑ b, ∑ g, β y b g * (if extEval hd hr g y = b then 1 else 0)
        + K * d / Fintype.card F
        + ∑ y : Point F m, uniform (Point F m) y * ∑ g, w g * badInd hd g y := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hu1, one_mul]
    _ ≤ _ := by
        have : (K + m : ℝ) * d / Fintype.card F
            = K * d / Fintype.card F + m * d / Fintype.card F := by ring
        rw [this]
        linarith

end Agree

/-! ## The operator form -/

section Operators

open Matrix

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {K m d r : ℕ}
  {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

/-- **`inconsistency` is one minus the average agreement**, for POVMs on a unit vector and a
probability distribution on the questions. -/
theorem inconsistency_eq_one_sub {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]
    {μ : X → ℝ} (hμ1 : ∑ x, μ x = 1) {ψ : dA × dB → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (M : X → POVM A dA) (N : X → POVM A dB) :
    inconsistency μ ψ M N
      = 1 - ∑ x, μ x * ∑ a, bornProb ψ (((M x).mats a).val) (((N x).mats a).val) := by
  have hx : ∀ x, (∑ a, ∑ b, if a = b then (0 : ℝ) else
      (star ψ ⬝ᵥ ((((M x).mats a).val ⊗ₖ ((N x).mats b).val) *ᵥ ψ)).re)
      = 1 - ∑ a, bornProb ψ (((M x).mats a).val) (((N x).mats a).val) := by
    intro x
    have h1 := sum_bornProb hψ (M x) (N x)
    have hsplit : ∀ a, (∑ b, if a = b then (0 : ℝ) else
        (star ψ ⬝ᵥ ((((M x).mats a).val ⊗ₖ ((N x).mats b).val) *ᵥ ψ)).re)
        = ∑ b, bornProb ψ (((M x).mats a).val) (((N x).mats b).val)
          - bornProb ψ (((M x).mats a).val) (((N x).mats a).val) := by
      intro a
      have : ∀ b, (if a = b then (0 : ℝ) else
          (star ψ ⬝ᵥ ((((M x).mats a).val ⊗ₖ ((N x).mats b).val) *ᵥ ψ)).re)
          = bornProb ψ (((M x).mats a).val) (((N x).mats b).val)
            - if a = b then bornProb ψ (((M x).mats a).val) (((N x).mats b).val) else 0 := by
        intro b
        split_ifs <;> simp [bornProb]
      rw [Finset.sum_congr rfl fun b _ => this b, Finset.sum_sub_distrib, Finset.sum_ite_eq,
        if_pos (Finset.mem_univ a)]
    rw [Finset.sum_congr rfl fun a _ => hsplit a, Finset.sum_sub_distrib, h1]
  unfold inconsistency
  rw [Finset.sum_congr rfl fun x _ => by rw [hx x],
    Finset.sum_congr rfl fun x _ => mul_sub (μ x) 1 _, Finset.sum_sub_distrib]
  simp [hμ1]

/-- Relabelling the second family: `∑_c ⟨P_c ⊗ (N.map f)_c⟩ = ∑_a ⟨P_{f a} ⊗ N_a⟩`. -/
theorem sum_bornProb_map_right {A C : Type*} [Fintype A] [Fintype C] [DecidableEq C]
    (ψ : dA × dB → ℂ) (P : C → Matrix dA dA ℂ) (N : POVM A dB) (f : A → C) :
    ∑ c, bornProb ψ (P c) (((N.map f).mats c).val)
      = ∑ a, bornProb ψ (P (f a)) ((N.mats a).val) := by
  classical
  simp only [POVM.map_mats, bornProb_sum_right]
  rw [← Finset.sum_fiberwise (univ : Finset A) f fun a => bornProb ψ (P (f a)) ((N.mats a).val)]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a ha => ?_
  rw [(Finset.mem_filter.mp ha).2]

/-- Relabelling the first family. -/
theorem sum_bornProb_map_left {A C : Type*} [Fintype A] [Fintype C] [DecidableEq C]
    (ψ : dA × dB → ℂ) (M : POVM A dA) (Q : C → Matrix dB dB ℂ) (f : A → C) :
    ∑ c, bornProb ψ (((M.map f).mats c).val) (Q c)
      = ∑ a, bornProb ψ ((M.mats a).val) (Q (f a)) := by
  classical
  simp only [POVM.map_mats, bornProb_sum_left]
  rw [← Finset.sum_fiberwise (univ : Finset A) f fun a => bornProb ψ ((M.mats a).val) (Q (f a))]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a ha => ?_
  rw [(Finset.mem_filter.mp ha).2]

/-- The combining coordinates of a padded point. -/
def xOf (u : Point F (K + m)) : Point F K := fun i => u (Fin.castAdd m i)

/-- The original coordinates of a padded point. -/
def yOf (u : Point F (K + m)) : Point F m := fun j => u (Fin.natAdd K j)

omit [Field F] [DecidableEq F] in
/-- **The uniform padded point is a uniform pair.** -/
theorem sum_uniform_pad (f : Point F K → Point F m → ℝ) :
    ∑ u : Point F (K + m), uniform (Point F (K + m)) u * f (xOf u) (yOf u)
      = ∑ y : Point F m, uniform (Point F m) y *
          ∑ x : Point F K, uniform (Point F K) x * f x y := by
  classical
  rw [← Fintype.sum_equiv (Fin.appendEquiv K m)
    (fun p => uniform (Point F (K + m)) (Fin.appendEquiv K m p)
      * f (xOf (Fin.appendEquiv K m p)) (yOf (Fin.appendEquiv K m p))) _ fun p => rfl,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : xOf (Fin.appendEquiv K m (x, y)) = x := funext fun i => Fin.append_left x y i
  have hy : yOf (Fin.appendEquiv K m (x, y)) = y := funext fun j => Fin.append_right x y j
  rw [hx, hy]
  simp only [uniform, Fintype.card_fun, Fintype.card_fin]
  rw [pow_add]
  push_cast
  ring

/-- The average of an indicator over a uniform `x`, as `agreeX`. -/
theorem sum_uniform_agree (hd : 1 ≤ d)
    (g : LowIndDegPoly (F := F) (m := K + m) (d := d)) (y : Point F m) (b : Fin r → F) :
    ∑ x : Point F K, uniform (Point F K) x *
        (if (linPoly hd (padB b)).eval x = g.eval (Fin.append x y) then 1 else 0)
      = agreeX hd g y b := by
  classical
  simp only [uniform, agreeX, Fintype.card_fun, Fintype.card_fin]
  rw [← Finset.mul_sum, Finset.sum_boole]
  push_cast
  rw [inv_mul_eq_div]

/-- **The extraction bound, the extracted measurement on the second party.** -/
theorem inconsistency_extract_right_le (hd : 1 ≤ d) (hr : r ≤ K) {ψ : dA × dB → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) (A : Point F m → POVM (Fin r → F) dA)
    (R : POVM (LowIndDegPoly (F := F) (m := K + m) (d := d)) dB) :
    inconsistency (uniform (Point F m)) ψ A (fun y => R.map fun g => extEval hd hr g y)
      ≤ inconsistency (uniform (Point F (K + m))) ψ
          (fun u => (A (yOf u)).map fun b => (linPoly hd (padB b)).eval (xOf u))
          (fun u => R.map fun g => g.eval u)
        + (K + m) * d / Fintype.card F := by
  classical
  set β : Point F m → (Fin r → F) → LowIndDegPoly (F := F) (m := K + m) (d := d) → ℝ :=
    fun y b g => bornProb ψ (((A y).mats b).val) ((R.mats g).val) with hβ
  have hβ0 : ∀ y b g, 0 ≤ β y b g := fun y b g =>
    bornProb_nonneg ψ ((A y).posSemidef b) (R.posSemidef g)
  have hw : ∀ y g, ∑ b, β y b g = bornProb ψ 1 ((R.mats g).val) := fun y g => by
    simp only [hβ]
    rw [← bornProb_sum_left, POVM.sum_val]
  have hw1 : ∑ g, bornProb ψ (1 : Matrix dA dA ℂ) ((R.mats g).val) = 1 := by
    rw [← bornProb_sum_right, POVM.sum_val, bornProb, Matrix.one_kronecker_one,
      Matrix.one_mulVec, hψ, Complex.one_re]
  have hmain := sum_agreeX_le hd hr β hβ0 _ hw hw1
  rw [inconsistency_eq_one_sub (sum_uniform_one _) hψ,
    inconsistency_eq_one_sub (sum_uniform_one _) hψ]
  -- the extracted agreement
  have hL : ∀ y, ∑ c, bornProb ψ (((A y).mats c).val)
        (((R.map fun g => extEval hd hr g y).mats c).val)
      = ∑ b, ∑ g, β y b g * (if extEval hd hr g y = b then 1 else 0) := by
    intro y
    rw [sum_bornProb_map_right, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_eq_single (extEval hd hr g y) (fun b _ hb => by
      rw [if_neg (Ne.symm hb), mul_zero]) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl,
      mul_one]
  -- the combined agreement
  have hR : ∀ u : Point F (K + m), ∑ c,
      bornProb ψ ((((A (yOf u)).map fun b => (linPoly hd (padB b)).eval (xOf u)).mats c).val)
        (((R.map fun g => g.eval u).mats c).val)
      = ∑ b, ∑ g, β (yOf u) b g *
          (if (linPoly hd (padB b)).eval (xOf u) = g.eval (Fin.append (xOf u) (yOf u))
            then 1 else 0) := by
    intro u
    have hu : Fin.append (xOf u) (yOf u) = u := by
      funext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · rw [Fin.append_left]; rfl
      · rw [Fin.append_right]; rfl
    rw [hu, sum_bornProb_map (MA := fun _ : Unit => A (yOf u)) (MB := fun _ : Unit => R)
      (x := ()) (y := ())]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun g _ => by ring
  simp only [hL, hR]
  rw [sum_uniform_pad (fun x y => ∑ b, ∑ g, β y b g *
      (if (linPoly hd (padB b)).eval x = g.eval (Fin.append x y) then 1 else 0))]
  have hswap : ∀ y, ∑ x : Point F K, uniform (Point F K) x * ∑ b, ∑ g, β y b g *
        (if (linPoly hd (padB b)).eval x = g.eval (Fin.append x y) then 1 else 0)
      = ∑ b, ∑ g, β y b g * agreeX hd g y b := by
    intro y
    simp only [Finset.mul_sum, ← sum_uniform_agree hd]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun x _ => by ring
  simp only [hswap]
  linarith

/-- **The extraction bound, the extracted measurement on the first party.** -/
theorem inconsistency_extract_left_le (hd : 1 ≤ d) (hr : r ≤ K) {ψ : dA × dB → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) (R : POVM (LowIndDegPoly (F := F) (m := K + m) (d := d)) dA)
    (B : Point F m → POVM (Fin r → F) dB) :
    inconsistency (uniform (Point F m)) ψ (fun y => R.map fun g => extEval hd hr g y) B
      ≤ inconsistency (uniform (Point F (K + m))) ψ
          (fun u => R.map fun g => g.eval u)
          (fun u => (B (yOf u)).map fun b => (linPoly hd (padB b)).eval (xOf u))
        + (K + m) * d / Fintype.card F := by
  classical
  set β : Point F m → (Fin r → F) → LowIndDegPoly (F := F) (m := K + m) (d := d) → ℝ :=
    fun y b g => bornProb ψ ((R.mats g).val) (((B y).mats b).val) with hβ
  have hβ0 : ∀ y b g, 0 ≤ β y b g := fun y b g =>
    bornProb_nonneg ψ (R.posSemidef g) ((B y).posSemidef b)
  have hw : ∀ y g, ∑ b, β y b g = bornProb ψ ((R.mats g).val) 1 := fun y g => by
    simp only [hβ]
    rw [← bornProb_sum_right, POVM.sum_val]
  have hw1 : ∑ g, bornProb ψ ((R.mats g).val) (1 : Matrix dB dB ℂ) = 1 := by
    rw [← bornProb_sum_left, POVM.sum_val, bornProb, Matrix.one_kronecker_one,
      Matrix.one_mulVec, hψ, Complex.one_re]
  have hmain := sum_agreeX_le hd hr β hβ0 _ hw hw1
  rw [inconsistency_eq_one_sub (sum_uniform_one _) hψ,
    inconsistency_eq_one_sub (sum_uniform_one _) hψ]
  have hL : ∀ y, ∑ c, bornProb ψ (((R.map fun g => extEval hd hr g y).mats c).val)
        (((B y).mats c).val)
      = ∑ b, ∑ g, β y b g * (if extEval hd hr g y = b then 1 else 0) := by
    intro y
    rw [sum_bornProb_map_left, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_eq_single (extEval hd hr g y) (fun b _ hb => by
      rw [if_neg (Ne.symm hb), mul_zero]) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl,
      mul_one]
  have hR : ∀ u : Point F (K + m), ∑ c,
      bornProb ψ (((R.map fun g => g.eval u).mats c).val)
        ((((B (yOf u)).map fun b => (linPoly hd (padB b)).eval (xOf u)).mats c).val)
      = ∑ b, ∑ g, β (yOf u) b g *
          (if (linPoly hd (padB b)).eval (xOf u) = g.eval (Fin.append (xOf u) (yOf u))
            then 1 else 0) := by
    intro u
    have hu : Fin.append (xOf u) (yOf u) = u := by
      funext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · rw [Fin.append_left]; rfl
      · rw [Fin.append_right]; rfl
    rw [hu, sum_bornProb_map (MA := fun _ : Unit => R) (MB := fun _ : Unit => B (yOf u))
      (x := ()) (y := ()), Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun g _ => by
      simp only [hβ, eq_comm]; ring
  simp only [hL, hR]
  rw [sum_uniform_pad (fun x y => ∑ b, ∑ g, β y b g *
      (if (linPoly hd (padB b)).eval x = g.eval (Fin.append x y) then 1 else 0))]
  have hswap : ∀ y, ∑ x : Point F K, uniform (Point F K) x * ∑ b, ∑ g, β y b g *
        (if (linPoly hd (padB b)).eval x = g.eval (Fin.append x y) then 1 else 0)
      = ∑ b, ∑ g, β y b g * agreeX hd g y b := by
    intro y
    simp only [Finset.mul_sum, ← sum_uniform_agree hd]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun x _ => by ring
  simp only [hswap]
  linarith

end Operators

/-! ## The extracted measurements, and the three conclusions -/

section Assembly

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {K m d r : ℕ}
  {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

/-- **Data processing for `inconsistency`**: relabelling both families' outcomes the same way can
only decrease the disagreement. -/
theorem inconsistency_map_le {X A C : Type*} [Fintype X] [Fintype A] [DecidableEq A] [Fintype C]
    [DecidableEq C] {μ : X → ℝ} (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1) {ψ : dA × dB → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) (M : X → POVM A dA) (N : X → POVM A dB) (f : A → C) :
    inconsistency μ ψ (fun x => (M x).map f) (fun x => (N x).map f) ≤ inconsistency μ ψ M N := by
  classical
  rw [inconsistency_eq_one_sub hμ1 hψ, inconsistency_eq_one_sub hμ1 hψ]
  have hx : ∀ x, ∑ a, bornProb ψ (((M x).mats a).val) (((N x).mats a).val)
      ≤ ∑ c, bornProb ψ ((((M x).map f).mats c).val) ((((N x).map f).mats c).val) := by
    intro x
    rw [sum_bornProb_map (MA := M) (MB := N) (x := x) (y := x)]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), if_pos rfl, one_mul]
    have : 0 ≤ ∑ b ∈ Finset.univ.erase a, (if f a = f b then (1 : ℝ) else 0)
        * bornProb ψ (((M x).mats a).val) (((N x).mats b).val) :=
      Finset.sum_nonneg fun b _ => mul_nonneg (by split_ifs <;> norm_num)
        (bornProb_nonneg ψ ((M x).posSemidef a) ((N x).posSemidef b))
    linarith
  have := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hx x) (hμ0 x)
  linarith

/-- A projective measurement's matrices form a projective family. -/
theorem isPVM_pm {X A : Type*} [Fintype A] {n : Type*} [Fintype n] [DecidableEq n]
    (P : ProjectiveMeasurement X A (Matrix n n ℂ)) (x : X) : IsPVM (P.M x) where
  isSelfAdjoint a := by rw [← Matrix.star_eq_conjTranspose]; exact P.selfAdjoint x a
  idem a := P.projective x a
  sum_eq_one := P.normalized x

/-- **The extracted measurement**: `R` coarse-grained by `extract`, still projective. -/
def extractPM (hd : 1 ≤ d) (hr : r ≤ K) {n : Type*} [Fintype n] [DecidableEq n]
    (R : ProjectiveMeasurement Unit (LowIndDegPoly (F := F) (m := K + m) (d := d))
      (Matrix n n ℂ)) :
    ProjectiveMeasurement Unit (Fin r → LowIndDegPoly (F := F) (m := m) (d := d))
      (Matrix n n ℂ) := by
  classical
  exact ProjectiveMeasurement.ofIsPVM (fun _ => (R.toPOVM ()).map (extract hd hr)) fun _ => by
    have h := (isPVM_pm R ()).coarse (extract hd hr)
    convert h using 1
    funext c
    rw [POVM.map_mats]
    rfl

theorem extractPM_toPOVM (hd : 1 ≤ d) (hr : r ≤ K) {n : Type*} [Fintype n] [DecidableEq n]
    (R : ProjectiveMeasurement Unit (LowIndDegPoly (F := F) (m := K + m) (d := d))
      (Matrix n n ℂ)) :
    (extractPM hd hr R).toPOVM () = (R.toPOVM ()).map (extract hd hr) := by
  classical
  unfold extractPM
  convert ProjectiveMeasurement.toPOVM_ofIsPVM _ _ ()

/-- A measurement of `r`-tuples of polynomials, evaluated at `y`. -/
def evalTuplePOVM {n : Type*} [Fintype n] [DecidableEq n]
    (G : ProjectiveMeasurement Unit (Fin r → LowIndDegPoly (F := F) (m := m) (d := d))
      (Matrix n n ℂ)) (y : Point F m) : POVM (Fin r → F) n :=
  (G.toPOVM ()).map fun g j => (g j).eval y

theorem evalTuplePOVM_extractPM (hd : 1 ≤ d) (hr : r ≤ K) {n : Type*} [Fintype n]
    [DecidableEq n]
    (R : ProjectiveMeasurement Unit (LowIndDegPoly (F := F) (m := K + m) (d := d))
      (Matrix n n ℂ)) (y : Point F m) :
    evalTuplePOVM (extractPM hd hr R) y = (R.toPOVM ()).map fun g => extEval hd hr g y := by
  rw [evalTuplePOVM, extractPM_toPOVM, POVM.map_map]
  rfl

/-- The combined point measurement: at the padded point `(x, y)`, measure the original point
measurement at `y` and answer `∑_{j < r} x_j b_j`. -/
def combPOVM {n : Type*} [Fintype n] [DecidableEq n] (hd : 1 ≤ d)
    (A : Point F m → POVM (Fin r → F) n) (u : Point F (K + m)) : POVM F n :=
  (A (yOf u)).map fun b => (linPoly hd (padB b)).eval (xOf u)

/-- **From the single-codeword conclusions to the simultaneous ones** (the paper's Step 4). If the
two players' measurements `RA`, `RB` of polynomials in the `K + m` variables satisfy the three
conclusions of the single-codeword theorem against the combined point measurements, with error
`δ`, then their extractions satisfy the three conclusions of the simultaneous theorem against the
original point measurements, with error `δ + (K + m) d / q` for the two point conclusions and `δ`
for the full-tuple one. -/
theorem extracted_conclusions (hd : 1 ≤ d) (hr : r ≤ K) {ψ : dA × dB → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) (A : Point F m → POVM (Fin r → F) dA)
    (B : Point F m → POVM (Fin r → F) dB)
    (RA : ProjectiveMeasurement Unit (LowIndDegPoly (F := F) (m := K + m) (d := d))
      (Matrix dA dA ℂ))
    (RB : ProjectiveMeasurement Unit (LowIndDegPoly (F := F) (m := K + m) (d := d))
      (Matrix dB dB ℂ)) {δ : ℝ}
    (h1 : inconsistency (uniform (Point F (K + m))) ψ (combPOVM hd A) (evalPOVM RB) ≤ δ)
    (h2 : inconsistency (uniform (Point F (K + m))) ψ (evalPOVM RA) (combPOVM hd B) ≤ δ)
    (h3 : inconsistency (uniform Unit) ψ (fun _ => RA.toPOVM ()) (fun _ => RB.toPOVM ()) ≤ δ) :
    inconsistency (uniform (Point F m)) ψ A (evalTuplePOVM (extractPM hd hr RB))
        ≤ δ + (K + m) * d / Fintype.card F ∧
      inconsistency (uniform (Point F m)) ψ (evalTuplePOVM (extractPM hd hr RA)) B
        ≤ δ + (K + m) * d / Fintype.card F ∧
      inconsistency (uniform Unit) ψ (fun _ => (extractPM hd hr RA).toPOVM ())
        (fun _ => (extractPM hd hr RB).toPOVM ()) ≤ δ := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · have h := inconsistency_extract_right_le hd hr hψ A (RB.toPOVM ())
    have heq : (fun y => evalTuplePOVM (extractPM hd hr RB) y)
        = fun y => (RB.toPOVM ()).map fun g => extEval hd hr g y :=
      funext fun y => evalTuplePOVM_extractPM hd hr RB y
    rw [show evalTuplePOVM (extractPM hd hr RB) = fun y => evalTuplePOVM (extractPM hd hr RB) y
      from rfl, heq]
    exact h.trans (by unfold combPOVM evalPOVM at h1; linarith)
  · have h := inconsistency_extract_left_le hd hr hψ (RA.toPOVM ()) B
    have heq : (fun y => evalTuplePOVM (extractPM hd hr RA) y)
        = fun y => (RA.toPOVM ()).map fun g => extEval hd hr g y :=
      funext fun y => evalTuplePOVM_extractPM hd hr RA y
    rw [show evalTuplePOVM (extractPM hd hr RA) = fun y => evalTuplePOVM (extractPM hd hr RA) y
      from rfl, heq]
    exact h.trans (by unfold combPOVM evalPOVM at h2; linarith)
  · rw [extractPM_toPOVM, extractPM_toPOVM]
    exact (inconsistency_map_le (fun _ => by simp only [uniform]; positivity)
      (sum_uniform_one Unit) hψ (fun _ => RA.toPOVM ()) (fun _ => RB.toPOVM ())
      (extract hd hr)).trans h3

end Assembly

end MIPRE.LIDT.Simul

end

end

/- MIPRE.Background.LIDT.Padding -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/







section

/-!
# The padded game adapter

Blueprint `lem:lidt-ldc-adapter`, the paper's Steps 1--2 and Claims 1--3 of the general-`ldc`
proof of `lem:ld-soundness` (`ldt.tex`). A strategy for the seeded test with `r` codewords in
`m` variables is played as a strategy for the seeded test with one codeword in `K + m` variables:
a combined point `(x, y)` is answered by `∑_{j<r} x_j b_j` from the original point answer `b` at
`y`, and a combined line by the matching polynomial built from the original line answer.

## The seed choice, and how it differs from the paper's

Each combined question is sent to an original question. The only freedom is the original seed,
and the paper draws it independently for each player, diagonal seeds from a law proportional to
`q^{j-1}`; the independence then has to be paid for on the two same-type line subtests, by a
chain of three consistency links and a `d / q` term.

Here both players share one seed *offset* `σ`, and the original seed's block is determined by the
combined seed's block `i` as `j = max(i - K, 0)`. Then **every simulated question pair is the
image of a single original sample**: `sampleMap` sends the combined sample `(u, s, v)` to the
original sample `(y-part of u, seedOf j σ, y-part of v)`, with types collapsed to `point` where
the combined line does not move the original coordinates (`qmap_question`). Acceptance transfers
subtest by subtest --- the same-type line subtests to the original equality subtest --- and the
push-forward bound is a count of the fibres of `sampleMap`.

## The decider on a sample

`accepts_sample_imp` and `accepts_sample_of` characterize the seeded test's decider on the two
questions of one sample: formats, then equality for equal types, nothing for the two cross
pairs, and otherwise equality of the two answers' *values at the sample's point* (`valAt`). Both
games are instances, and the transfer is checked on values.
-/

noncomputable section

namespace MIPRE.LIDT.Simul

open Finset MIPRE MIPRE.LIDT MIPRE.LIDT.CL MIPRE.LIDT.Adapter

/-! ## The decider on the two questions of a sample -/

section Interface

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m d ldc : ℕ} [NeZero m]

/-- **The value of an answer at a point**: a point answer itself, a line answer evaluated at the
parameter of the point on the question's line. This is what the decider compares in the
line-versus-point subtests. -/
def valAt (hm : m ∣ Fintype.card F) (x : CL.Question F m) (u : Point F m) :
    CL.Answer F m d ldc → Fin ldc → F
  | .values a => a
  | .apolys f => fun j => (f j).eval (lineParam x.base (x.dir hm) u)
  | .dpolys f => fun j => (f j).eval (lineParam x.base (x.dir hm) u)

/-- The two cross type pairs, on which the decider checks nothing but the formats. -/
def IsCross : CL.Ty → CL.Ty → Prop
  | .aline, .dline => True
  | .dline, .aline => True
  | _, _ => False

instance (t t' : CL.Ty) : Decidable (IsCross t t') := by
  cases t <;> cases t' <;> simp only [IsCross] <;> infer_instance

/-- The relation the decider checks on the answers to a sample's two questions, once the
formats are right. -/
def SampleRel (hm : m ∣ Fintype.card F) (sm : CL.Sample F m) (a b : CL.Answer F m d ldc) :
    Prop :=
  if sm.tyA = sm.tyB then a = b
  else if IsCross sm.tyA sm.tyB then True
  else valAt hm (sm.question hm sm.tyA) sm.u a = valAt hm (sm.question hm sm.tyB) sm.u b

omit [Fintype F] [DecidableEq F] [NeZero m] in
/-- The sample's point lies on the line of each of its line questions. -/
theorem sample_mem_line (w u : Point F m) :
    ∃ t : F, u = rep w u + t • w := by
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (MIPRE.CL.sub_canonLin_mem
    (Submodule.span F {w}) u)
  exact ⟨t, by rw [rep, ht]; abel⟩

/-- **What an accepted pair of answers satisfies**, on the two questions of a sample. -/
theorem accepts_sample_imp (hm : m ∣ Fintype.card F) (sm : CL.Sample F m)
    {a b : CL.Answer F m d ldc}
    (h : CL.accepts hm (sm.question hm sm.tyA) (sm.question hm sm.tyB) a b = true) :
    (sm.question hm sm.tyA).fmtOk a = true ∧ (sm.question hm sm.tyB).fmtOk b = true ∧
      SampleRel hm sm a b := by
  obtain ⟨tA, tB, u, s, v⟩ := sm
  unfold CL.accepts at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hfa, hfb⟩, hsub⟩ := h
  refine ⟨hfa, hfb, ?_⟩
  unfold SampleRel
  cases tA <;> cases tB <;> cases a <;> cases b <;>
    simp_all [CL.Sample.question, CL.Question.fmtOk, subtests, IsCross, lineVsPoint, valAt,
      CL.Question.base, CL.Question.dir, funext_iff]

/-- **When a pair of answers is accepted**, on the two questions of a sample. -/
theorem accepts_sample_of (hm : m ∣ Fintype.card F) (sm : CL.Sample F m)
    {a b : CL.Answer F m d ldc} (hfa : (sm.question hm sm.tyA).fmtOk a = true)
    (hfb : (sm.question hm sm.tyB).fmtOk b = true) (hrel : SampleRel hm sm a b) :
    CL.accepts hm (sm.question hm sm.tyA) (sm.question hm sm.tyB) a b = true := by
  obtain ⟨tA, tB, u, s, v⟩ := sm
  have hmemA := sample_mem_line (Pi.single (chi hm s) 1) u
  have hmemD := sample_mem_line (zeroBelow (chi hm s) v) u
  unfold CL.accepts
  simp only [Bool.and_eq_true]
  refine ⟨⟨hfa, hfb⟩, ?_⟩
  unfold SampleRel at hrel
  cases tA <;> cases tB <;> cases a <;> cases b <;>
    simp_all [CL.Sample.question, CL.Question.fmtOk, subtests, IsCross, lineVsPoint, valAt,
      CL.Question.base, CL.Question.dir, funext_iff, rep]

end Interface

/-! ## Lines through a sample's point -/

section Lines

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

omit [Fintype F] in
/-- **A point, its canonical base point and its parameter**: `u = rep w u + (lineParam …) • w`,
whether or not `w` vanishes. -/
theorem eq_rep_add_lineParam (w u : Point F n) :
    u = rep w u + lineParam (rep w u) w u • w := by
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
    (MIPRE.CL.sub_canonLin_mem (Submodule.span F {w}) u)
  have hu : u = rep w u + t • w := by rw [rep, ht]; abel
  by_cases hw : ∃ j, w j ≠ 0
  · have h := lineParam_eq_of_mem hw (rep w u) t
    rw [← hu] at h
    rw [h]
    exact hu
  · have hw0 : w = 0 := funext fun j => not_not.mp fun h => hw ⟨j, h⟩
    subst hw0
    rw [smul_zero, add_zero] at hu ⊢
    exact hu

/-- The shift from a point to the canonical base point of the line through it. -/
def shiftOf (w y : Point F n) : F := by
  classical
  exact if h : ∃ j, w j ≠ 0 then
    y (Fin.find (fun j => w j ≠ 0) h) / w (Fin.find (fun j => w j ≠ 0) h) else 0

omit [Fintype F] in
theorem eq_rep_add_shiftOf {w : Point F n} (hw : ∃ j, w j ≠ 0) (y : Point F n) :
    y = rep w y + shiftOf w y • w := by
  classical
  rw [rep, rep_eq hw, shiftOf, dif_pos hw]
  abel

omit [Fintype F] in
/-- **The parameter of a point on a rebased line.** If `y = y₀ + t w` then the parameter of `y` on
the line through `y₀` with base point `rep w y₀` is `t` plus the shift of `y₀`. -/
theorem lineParam_rep_add {w : Point F n} (hw : ∃ j, w j ≠ 0) (y₀ : Point F n) (t : F) :
    lineParam (rep w y₀) w (y₀ + t • w) = t + shiftOf w y₀ := by
  have e : y₀ + t • w = rep w y₀ + (t + shiftOf w y₀) • w := by
    have h0 := eq_rep_add_shiftOf hw y₀
    calc y₀ + t • w = (rep w y₀ + shiftOf w y₀ • w) + t • w := by rw [← h0]
      _ = _ := by rw [add_smul]; abel
  rw [e, lineParam_eq_of_mem hw]

omit [Fintype F] [DecidableEq F] in
/-- The base point of a line does not see the point it was built from. -/
theorem rep_add_smul' (w y : Point F n) (t : F) : rep w (y + t • w) = rep w y :=
  rep_add_smul w y t

end Lines

/-! ## The combining and original blocks -/

section Blocks

variable {F : Type*} [Field F] {K m : ℕ}

@[simp] theorem yOf_add (u v : Point F (K + m)) : yOf (u + v) = yOf u + yOf v := rfl
@[simp] theorem yOf_smul (c : F) (u : Point F (K + m)) : yOf (c • u) = c • yOf u := rfl
@[simp] theorem xOf_add (u v : Point F (K + m)) : xOf (u + v) = xOf u + xOf v := rfl
@[simp] theorem xOf_smul (c : F) (u : Point F (K + m)) : xOf (c • u) = c • xOf u := rfl
@[simp] theorem yOf_zero : yOf (0 : Point F (K + m)) = 0 := rfl

/-- The original block index of a combined index: `i - K`, or `0` for a combining index. -/
def jIdx [NeZero m] (i : Fin (K + m)) : Fin m :=
  if h : K ≤ (i : ℕ) then ⟨(i : ℕ) - K, by omega⟩ else ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩

theorem jIdx_of_le [NeZero m] {i : Fin (K + m)} (h : K ≤ (i : ℕ)) :
    ((jIdx i : Fin m) : ℕ) = (i : ℕ) - K := by
  rw [jIdx, dif_pos h]

theorem yOf_single_of_le [NeZero m] {i : Fin (K + m)} (h : K ≤ (i : ℕ)) :
    yOf (Pi.single i (1 : F) : Point F (K + m)) = Pi.single (jIdx i) 1 := by
  classical
  funext k
  simp only [yOf, Pi.single_apply]
  have : (Fin.natAdd K k = i) ↔ (k = jIdx i) := by
    constructor
    · intro hk; apply Fin.ext; rw [jIdx_of_le h, ← hk]; simp
    · intro hk; apply Fin.ext; rw [hk]; simp [jIdx_of_le h]; omega
  simp only [this]

theorem yOf_single_of_lt {i : Fin (K + m)} (h : (i : ℕ) < K) :
    yOf (Pi.single i (1 : F) : Point F (K + m)) = 0 := by
  classical
  funext k
  simp only [yOf, Pi.single_apply, Pi.zero_apply]
  rw [if_neg]
  intro hk
  have := congrArg Fin.val hk
  simp at this
  omega

theorem xOf_single_of_le {i : Fin (K + m)} (h : K ≤ (i : ℕ)) :
    xOf (Pi.single i (1 : F) : Point F (K + m)) = 0 := by
  classical
  funext k
  simp only [xOf, Pi.single_apply, Pi.zero_apply]
  rw [if_neg]
  intro hk
  have := congrArg Fin.val hk
  simp at this
  omega

theorem yOf_zeroBelow [NeZero m] (i : Fin (K + m)) (v : Point F (K + m)) :
    yOf (zeroBelow i v) = zeroBelow (jIdx i) (yOf v) := by
  funext k
  simp only [yOf, zeroBelow]
  by_cases h : K ≤ (i : ℕ)
  · rw [jIdx_of_le h]
    simp only [Fin.val_natAdd]
    split_ifs <;> first | rfl | omega
  · have hj : ((jIdx i : Fin m) : ℕ) = 0 := by rw [jIdx, dif_neg h]
    rw [hj]
    simp only [Fin.val_natAdd]
    split_ifs <;> first | rfl | omega

theorem yOf_rep_single_of_le [NeZero m] [DecidableEq F] {i : Fin (K + m)} (h : K ≤ (i : ℕ))
    (u : Point F (K + m)) :
    yOf (rep (Pi.single i 1) u) = yOf u + (-u i) • Pi.single (jIdx i) 1 := by
  rw [rep, rep_single, ← yOf_single_of_le h, sub_eq_add_neg, ← neg_smul]
  rfl

theorem yOf_rep_single_of_lt [DecidableEq F] {i : Fin (K + m)} (h : (i : ℕ) < K)
    (u : Point F (K + m)) : yOf (rep (Pi.single i 1) u) = yOf u := by
  rw [rep, rep_single, sub_eq_add_neg, ← neg_smul]
  show yOf u + (-u i) • yOf (Pi.single i (1 : F) : Point F (K + m)) = yOf u
  rw [yOf_single_of_lt h, smul_zero, add_zero]

theorem exists_yOf_rep [Fintype F] [DecidableEq F] (w u : Point F (K + m)) :
    ∃ t : F, yOf (rep w u) = yOf u + t • yOf w := by
  refine ⟨-lineParam (rep w u) w u, ?_⟩
  have e := congrArg yOf (eq_rep_add_lineParam w u)
  rw [yOf_add, yOf_smul] at e
  rw [neg_smul, e]
  abel

end Blocks

/-! ## The question map and the sample map -/

section Maps

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {K m : ℕ} [NeZero m] [NeZero (K + m)]
  (hm : m ∣ Fintype.card F) (hM : (K + m) ∣ Fintype.card F)

/-- The original seed block of a combined seed. -/
def jOf (s : F) : Fin m := jIdx (chi hM s)

/-- **The type map**: an axis-parallel line along a combining coordinate, and a diagonal line
whose original part is constant, become point questions. -/
def tyMap (i : Fin (K + m)) (wy : Point F m) : CL.Ty → CL.Ty
  | .point => .point
  | .aline => if K ≤ (i : ℕ) then .aline else .point
  | .dline => if wy = 0 then .point else .dline

/-- **The question map**, with the shared seed offset `σ`. -/
def qmap (σ : Fin (Fintype.card F / m)) : CL.Question F (K + m) → CL.Question F m
  | .point u => .point (yOf u)
  | .aline u₀ s =>
      if K ≤ (chi hM s : ℕ) then
        .aline (rep (Pi.single (jOf hM s) 1) (yOf u₀)) (seedOf hm (jOf hM s) σ)
      else .point (yOf u₀)
  | .dline u₀ s w =>
      if yOf w = 0 then .point (yOf u₀)
      else .dline (rep (yOf w) (yOf u₀)) (seedOf hm (jOf hM s) σ) (yOf w)

/-- The original part of a combined sample's diagonal direction. -/
def wyOf (sm : CL.Sample F (K + m)) : Point F m := yOf (zeroBelow (chi hM sm.s) sm.v)

/-- **The sample map**: one original sample for the whole combined sample. -/
def sampleMap (σ : Fin (Fintype.card F / m)) (sm : CL.Sample F (K + m)) : CL.Sample F m :=
  ⟨tyMap (chi hM sm.s) (wyOf hM sm) sm.tyA, tyMap (chi hM sm.s) (wyOf hM sm) sm.tyB,
    yOf sm.u, seedOf hm (jOf hM sm.s) σ, yOf sm.v⟩

/-- **Every simulated question is the mapped sample's question.** -/
theorem qmap_question (σ : Fin (Fintype.card F / m)) (sm : CL.Sample F (K + m)) (t : CL.Ty) :
    qmap hm hM σ (sm.question hM t)
      = (sampleMap hm hM σ sm).question hm (tyMap (chi hM sm.s) (wyOf hM sm) t) := by
  obtain ⟨tA, tB, u, s, v⟩ := sm
  have hchi : chi hm (seedOf hm (jOf hM s) σ) = jOf hM s := chi_seedOf hm _ σ
  cases t with
  | point => rfl
  | aline =>
    by_cases h : K ≤ (chi hM s : ℕ)
    · simp only [CL.Sample.question, qmap, tyMap, sampleMap, h, if_true, hchi]
      rw [yOf_rep_single_of_le h, show jIdx (chi hM s) = jOf hM s from rfl, rep_add_smul']
    · simp only [CL.Sample.question, qmap, tyMap, sampleMap, h, if_false]
      rw [yOf_rep_single_of_lt (not_le.mp h)]
  | dline =>
    obtain ⟨t, ht⟩ := exists_yOf_rep (zeroBelow (chi hM s) v) u
    have hz : zeroBelow (jOf hM s) (yOf v) = yOf (zeroBelow (chi hM s) v) :=
      (yOf_zeroBelow _ _).symm
    by_cases h : yOf (zeroBelow (chi hM s) v) = 0
    · simp only [CL.Sample.question, qmap, tyMap, sampleMap, wyOf, h, if_true]
      rw [ht, h, smul_zero, add_zero]
    · simp only [CL.Sample.question, qmap, tyMap, sampleMap, wyOf, h, if_false, hchi]
      rw [hz, ht, rep_add_smul']

end Maps

/-! ## The answer map -/

section Answers

open Polynomial

variable {F : Type*} [Field F] {K r : ℕ}

/-- The first `r` combining coordinates. -/
def xr (hr : r ≤ K) (x : Point F K) : Fin r → F := fun k => x (Fin.castLE hr k)

@[simp] theorem xr_add (hr : r ≤ K) (x x' : Point F K) : xr hr (x + x') = xr hr x + xr hr x' :=
  rfl

@[simp] theorem xr_smul (hr : r ≤ K) (c : F) (x : Point F K) : xr hr (c • x) = c • xr hr x := rfl

@[simp] theorem xr_zero (hr : r ≤ K) : xr hr (0 : Point F K) = 0 := rfl

/-- **The combined point answer** `∑_{k<r} x_k b_k`. -/
def linEval (hr : r ≤ K) (b : Fin r → F) (x : Point F K) : F := ∑ k, xr hr x k * b k

theorem eval_linPoly_padB {d : ℕ} (hd : 1 ≤ d) (hr : r ≤ K) (b : Fin r → F) (x : Point F K) :
    (linPoly (d := d) hd (padB b)).eval x = linEval hr b x := by
  classical
  rw [eval_linPoly, linEval]
  have hinj : Function.Injective (Fin.castLE hr) := Fin.castLE_injective hr
  calc ∑ i, padB (K := K) b i * x i
      = ∑ i ∈ Finset.univ.image (Fin.castLE hr), padB (K := K) b i * x i := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
        have : ¬ (i : ℕ) < r := fun h =>
          hi (Finset.mem_image.mpr ⟨⟨i, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [padB, this]
    _ = ∑ k, padB (K := K) b (Fin.castLE hr k) * x (Fin.castLE hr k) :=
        Finset.sum_image fun a _ b _ h => hinj h
    _ = _ := Finset.sum_congr rfl fun k _ => by rw [padB_castLE, mul_comm]; rfl

/-- The affine-in-`t` combination `∑_k (α_k + β_k t) P_k(t + c)`. -/
def affPoly (α β : Fin r → F) (c : F) (P : Fin r → F[X]) : F[X] :=
  ∑ k, (C (α k) + C (β k) * X) * (P k).comp (X + C c)

theorem eval_affPoly (α β : Fin r → F) (c : F) (P : Fin r → F[X]) (t : F) :
    (affPoly α β c P).eval t = ∑ k, (α k + β k * t) * (P k).eval (t + c) := by
  simp [affPoly, eval_finsetSum, eval_comp]

theorem natDegree_affPoly_le {α β : Fin r → F} {c : F} {P : Fin r → F[X]} {D : ℕ}
    (h : ∀ k, (P k).natDegree ≤ D) : (affPoly α β c P).natDegree ≤ D + 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  refine (natDegree_mul_le).trans ?_
  have h1 : (C (α k) + C (β k) * X).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  have h2 : ((P k).comp (X + C c)).natDegree ≤ D := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
    exact h k
  omega

theorem natDegree_affPoly_le_of_zero {α : Fin r → F} {c : F} {P : Fin r → F[X]} {D : ℕ}
    (h : ∀ k, (P k).natDegree ≤ D) : (affPoly α 0 c P).natDegree ≤ D := by
  refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  simp only [Pi.zero_apply, map_zero, zero_mul, add_zero]
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_comp, natDegree_X_add_C, mul_one]
  exact h k

variable {m d : ℕ} [NeZero m]

/-- The coordinates of a point answer; `0` for the wrong format. -/
def valsOf : CL.Answer F m d r → Fin r → F
  | .values b => b
  | _ => 0

/-- The `r` polynomials an answer carries: constants for a point answer. -/
def polysOf : CL.Answer F m d r → Fin r → F[X]
  | .values b => fun k => C (b k)
  | .apolys g => fun k => toPoly (g k)
  | .dpolys g => fun k => toPoly (g k)

variable [Fintype F] [DecidableEq F] [NeZero (K + m)]

/-- The combined line answer on the line through `u₀` in direction `w`: at the parameter `t`,
the combined point answer at `u₀ + t w`. -/
def lineAns (hr : r ≤ K) (u₀ w : Point F (K + m)) (a : CL.Answer F m d r) : F[X] :=
  affPoly (xr hr (xOf u₀)) (xr hr (xOf w)) (shiftOf (yOf w) (yOf u₀)) (polysOf a)

variable (hM : (K + m) ∣ Fintype.card F)

/-- **The answer map.** -/
def rmap (hr : r ≤ K) : CL.Question F (K + m) → CL.Answer F m d r → CL.Answer F (K + m) d 1
  | .point u, a => .values fun _ => linEval hr (valsOf a) (xOf u)
  | .aline u₀ s, a => .apolys fun _ => ofPoly (lineAns hr u₀ (Pi.single (chi hM s) 1) a)
  | .dline u₀ _ w, a => .dpolys fun _ => ofPoly (lineAns hr u₀ w a)

omit [NeZero m] in
theorem fmtOk_rmap (hr : r ≤ K) (x : CL.Question F (K + m)) (a : CL.Answer F m d r) :
    x.fmtOk (rmap hM hr x a) = true := by
  cases x <;> rfl

end Answers

/-! ## Values transfer -/

section Transfer

open Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {K m d r : ℕ} [NeZero m]
  [NeZero (K + m)] (hm : m ∣ Fintype.card F) (hM : (K + m) ∣ Fintype.card F) (hr : r ≤ K)

omit [Fintype F] in
/-- A point on a line is the base point moved by its parameter. -/
theorem base_add_lineParam {n : ℕ} {u₀ w u : Point F n} (h : ∃ t : F, u = u₀ + t • w) :
    u₀ + lineParam u₀ w u • w = u := by
  obtain ⟨t, rfl⟩ := h
  by_cases hw : ∃ j, w j ≠ 0
  · rw [lineParam_eq_of_mem hw]
  · have hw0 : w = 0 := funext fun j => not_not.mp fun h => hw ⟨j, h⟩
    simp [hw0]

omit [Fintype F] [NeZero m] [NeZero (K + m)] in
theorem eval_lineAns_eq {u₀ w : Point F (K + m)} {a : CL.Answer F m d r} {t : F}
    {V : Fin r → F} (h : ∀ k, (polysOf a k).eval (t + shiftOf (yOf w) (yOf u₀)) = V k) :
    (lineAns hr u₀ w a).eval t = linEval hr V (xOf (u₀ + t • w)) := by
  rw [lineAns, eval_affPoly, linEval]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h k]
  simp only [xOf_add, xOf_smul, xr_add, xr_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [Fintype F] [NeZero m] [NeZero (K + m)] in
theorem valAt_line_aux {D : ℕ} {P : F[X]} (hP : P.natDegree ≤ D) {u₀ w u : Point F (K + m)}
    (hu : ∃ t : F, u = u₀ + t • w) (V : Point F m → Fin r → F)
    (hPV : ∀ t, P.eval t = linEval hr (V (yOf (u₀ + t • w))) (xOf (u₀ + t • w))) :
    (ofPoly P : LinePoly F D).eval (lineParam u₀ w u) = linEval hr (V (yOf u)) (xOf u) := by
  rw [eval_ofPoly hP, hPV, base_add_lineParam hu]

omit [Fintype F] [DecidableEq F] [NeZero m] in
theorem natDegree_polysOf_values (b : Fin r → F) (k : Fin r) :
    (polysOf (m := m) (d := d) (.values b) k).natDegree ≤ 0 := by
  simp [polysOf]

/-- **The value transfer.** On a point `u` of a combined question's line, the combined answer's
value is the combined point answer `∑_{k<r} x_k b_k`, with `b` the original answer's value at the
original part of `u`. -/
theorem valAt_rmap (hd : 1 ≤ d) (hK : 1 ≤ K) (σ : Fin (Fintype.card F / m))
    (x : CL.Question F (K + m)) {u : Point F (K + m)}
    (hu : ∃ t : F, u = x.base + t • x.dir hM) {a : CL.Answer F m d r}
    (hf : (qmap hm hM σ x).fmtOk a = true) (k : Fin 1) :
    valAt hM x u (rmap hM hr x a) k
      = linEval hr (valAt hm (qmap hm hM σ x) (yOf u) a) (xOf u) := by
  cases x with
  | point u₀ =>
    obtain ⟨t, rfl⟩ := hu
    cases a with
    | values b => simp [valAt, rmap, CL.Question.base, CL.Question.dir, valsOf]
    | apolys g => simp [qmap, CL.Question.fmtOk] at hf
    | dpolys g => simp [qmap, CL.Question.fmtOk] at hf
  | aline u₀ s =>
    simp only [CL.Question.base, CL.Question.dir] at hu
    rw [show valAt hM (.aline u₀ s) u (rmap hM hr (.aline u₀ s) a) k
      = (ofPoly (lineAns hr u₀ (Pi.single (chi hM s) 1) a) : LinePoly F d).eval
          (lineParam u₀ (Pi.single (chi hM s) 1) u) from rfl]
    have hchi : chi hm (seedOf hm (jOf hM s) σ) = jOf hM s := chi_seedOf hm _ σ
    by_cases h : K ≤ (chi hM s : ℕ)
    · have hq : qmap hm hM σ (.aline u₀ s)
          = .aline (rep (Pi.single (jOf hM s) 1) (yOf u₀)) (seedOf hm (jOf hM s) σ) := by
        simp [qmap, h]
      rw [hq] at hf ⊢
      cases a with
      | apolys g =>
        have hx0 : xr hr (xOf (Pi.single (chi hM s) (1 : F) : Point F (K + m))) = 0 := by
          rw [xOf_single_of_le h]; rfl
        refine valAt_line_aux hr (D := d) ?_ hu (fun y => valAt hm _ y _)
          fun t => eval_lineAns_eq hr fun k' => ?_
        · rw [lineAns, hx0]
          exact natDegree_affPoly_le_of_zero fun k' => natDegree_toPoly_le _
        · simp only [polysOf, eval_toPoly, valAt, CL.Question.base, CL.Question.dir, hchi]
          rw [yOf_add, yOf_smul, yOf_single_of_le h,
            show jIdx (chi hM s) = jOf hM s from rfl,
            lineParam_rep_add ⟨jOf hM s, by simp⟩]
      | values b => simp [CL.Question.fmtOk] at hf
      | dpolys g => simp [CL.Question.fmtOk] at hf
    · have hq : qmap hm hM σ (.aline u₀ s) = .point (yOf u₀) := by simp [qmap, h]
      rw [hq] at hf ⊢
      cases a with
      | values b =>
        refine valAt_line_aux hr (D := d) ?_ hu (fun y => valAt hm _ y _)
          fun t => eval_lineAns_eq hr fun k' => ?_
        · exact (natDegree_affPoly_le (natDegree_polysOf_values b)).trans hd
        · simp [polysOf, valAt]
      | apolys g => simp [CL.Question.fmtOk] at hf
      | dpolys g => simp [CL.Question.fmtOk] at hf
  | dline u₀ s w =>
    simp only [CL.Question.base, CL.Question.dir] at hu
    rw [show valAt hM (.dline u₀ s w) u (rmap hM hr (.dline u₀ s w) a) k
      = (ofPoly (lineAns hr u₀ w a) : LinePoly F ((K + m) * d)).eval (lineParam u₀ w u) from rfl]
    have hchi : chi hm (seedOf hm (jOf hM s) σ) = jOf hM s := chi_seedOf hm _ σ
    by_cases h : yOf w = 0
    · have hq : qmap hm hM σ (.dline u₀ s w) = .point (yOf u₀) := by simp [qmap, h]
      rw [hq] at hf ⊢
      cases a with
      | values b =>
        refine valAt_line_aux hr (D := (K + m) * d) ?_ hu (fun y => valAt hm _ y _)
          fun t => eval_lineAns_eq hr fun k' => ?_
        · refine (natDegree_affPoly_le (natDegree_polysOf_values b)).trans ?_
          have : 1 ≤ K + m := Nat.pos_of_ne_zero (NeZero.ne _)
          nlinarith
        · simp [polysOf, valAt]
      | apolys g => simp [CL.Question.fmtOk] at hf
      | dpolys g => simp [CL.Question.fmtOk] at hf
    · have hq : qmap hm hM σ (.dline u₀ s w)
          = .dline (rep (yOf w) (yOf u₀)) (seedOf hm (jOf hM s) σ) (yOf w) := by
        simp [qmap, h]
      have hw : ∃ j, yOf w j ≠ 0 := by
        by_contra hc
        push Not at hc
        exact h (funext hc)
      rw [hq] at hf ⊢
      cases a with
      | dpolys g =>
        refine valAt_line_aux hr (D := (K + m) * d) ?_ hu (fun y => valAt hm _ y _)
          fun t => eval_lineAns_eq hr fun k' => ?_
        · refine (natDegree_affPoly_le fun k' => natDegree_toPoly_le _).trans ?_
          nlinarith
        · simp only [polysOf, eval_toPoly, valAt, CL.Question.base, CL.Question.dir]
          rw [yOf_add, yOf_smul, lineParam_rep_add hw]
      | values b => simp [CL.Question.fmtOk] at hf
      | apolys g => simp [CL.Question.fmtOk] at hf

end Transfer

/-! ## Acceptance transfer -/

section Accept

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {K m d r : ℕ} [NeZero m]
  [NeZero (K + m)] (hm : m ∣ Fintype.card F) (hM : (K + m) ∣ Fintype.card F) (hr : r ≤ K)

omit [DecidableEq F] in
/-- The sample's point lies on each of its questions' lines. -/
theorem sample_question_mem {n : ℕ} [NeZero n] (hn : n ∣ Fintype.card F) (sm : CL.Sample F n)
    (t : CL.Ty) : ∃ τ : F, sm.u = (sm.question hn t).base + τ • (sm.question hn t).dir hn := by
  cases t with
  | point => exact ⟨0, by simp [CL.Sample.question, CL.Question.base, CL.Question.dir]⟩
  | aline => exact sample_mem_line _ _
  | dline => exact sample_mem_line _ _

theorem valAt_eq_of_sampleRel {n : ℕ} [NeZero n] (hn : n ∣ Fintype.card F) {sm : CL.Sample F n}
    {a b : CL.Answer F n d r} (h : SampleRel hn sm a b) (hc : ¬ IsCross sm.tyA sm.tyB) :
    valAt hn (sm.question hn sm.tyA) sm.u a = valAt hn (sm.question hn sm.tyB) sm.u b := by
  unfold SampleRel at h
  split_ifs at h with h1
  · rw [h1, h]
  · exact h

theorem eq_point_of_not_cross {t t' : CL.Ty} (h1 : t ≠ t') (h2 : ¬ IsCross t t') :
    t = .point ∨ t' = .point := by
  cases t <;> cases t' <;> simp_all [IsCross]

theorem not_isCross_point_left (t : CL.Ty) : ¬ IsCross .point t := by
  cases t <;> simp [IsCross]

theorem not_isCross_point_right (t : CL.Ty) : ¬ IsCross t .point := by
  cases t <;> simp [IsCross]

/-- **Acceptance transfers** from the mapped original sample to the combined sample. -/
theorem accepts_rmap (hd : 1 ≤ d) (hK : 1 ≤ K) (σ : Fin (Fintype.card F / m))
    (sm : CL.Sample F (K + m)) {a b : CL.Answer F m d r}
    (h : CL.accepts hm (qmap hm hM σ (sm.question hM sm.tyA))
      (qmap hm hM σ (sm.question hM sm.tyB)) a b = true) :
    CL.accepts hM (sm.question hM sm.tyA) (sm.question hM sm.tyB)
      (rmap hM hr (sm.question hM sm.tyA) a) (rmap hM hr (sm.question hM sm.tyB) b) = true := by
  rw [qmap_question, qmap_question] at h
  obtain ⟨hfa, hfb, hrel⟩ := accepts_sample_imp hm (sampleMap hm hM σ sm) h
  refine accepts_sample_of hM sm (fmtOk_rmap hM hr _ _) (fmtOk_rmap hM hr _ _) ?_
  unfold SampleRel
  split_ifs with h1 h2
  · have h1' : (sampleMap hm hM σ sm).tyA = (sampleMap hm hM σ sm).tyB := by
      simp only [sampleMap, h1]
    unfold SampleRel at hrel
    rw [if_pos h1'] at hrel
    rw [h1, hrel]
  · have hc : ¬ IsCross (sampleMap hm hM σ sm).tyA (sampleMap hm hM σ sm).tyB := by
      rcases eq_point_of_not_cross h1 h2 with h3 | h3
      · simp only [sampleMap, h3, tyMap]; exact not_isCross_point_left _
      · simp only [sampleMap, h3, tyMap]; exact not_isCross_point_right _
    have hv := valAt_eq_of_sampleRel hm hrel hc
    have hA := qmap_question hm hM σ sm sm.tyA
    have hB := qmap_question hm hM σ sm sm.tyB
    funext k
    rw [valAt_rmap hm hM hr hd hK σ _ (sample_question_mem hM sm _) (by rw [hA]; exact hfa),
      valAt_rmap hm hM hr hd hK σ _ (sample_question_mem hM sm _) (by rw [hB]; exact hfb),
      hA, hB]
    exact congrArg (fun V => linEval hr V (xOf sm.u)) hv

/-- The acceptance hypothesis of `exists_one_sub_value_adapt_le`, for the padded adapter. -/
theorem clGame_D_rmap (hd : 1 ≤ d) (hK : 1 ≤ K) (σ : Fin (Fintype.card F / m))
    (x y : CL.Question F (K + m)) (a b : CL.Answer F m d r)
    (hμ : (clGame (d := d) (ldc := 1) hM).μ x y ≠ 0)
    (h : (clGame (d := d) (ldc := r) hm).D (qmap hm hM σ x) (qmap hm hM σ y) a b = true) :
    (clGame (d := d) (ldc := 1) hM).D x y (rmap hM hr x a) (rmap hM hr y b) = true := by
  obtain ⟨sm, _, hsm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
  have hq : (sm.question hM sm.tyA, sm.question hM sm.tyB) = (x, y) := by
    by_contra hc
    exact hsm (by rw [if_neg hc, mul_zero])
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
  exact accepts_rmap hm hM hr hd hK σ sm h

end Accept

/-! ## The fibre count -/

section Count

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {K m d r : ℕ} [NeZero m]
  [NeZero (K + m)] (hm : m ∣ Fintype.card F) (hM : (K + m) ∣ Fintype.card F)

/-- The samples as a product. -/
def sampleEquiv (n : ℕ) : CL.Sample F n ≃ CL.Ty × CL.Ty × Point F n × F × Point F n where
  toFun sm := (sm.tyA, sm.tyB, sm.u, sm.s, sm.v)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_ty : Fintype.card CL.Ty = 3 := rfl

omit [Field F] [DecidableEq F] in
theorem card_sample (n : ℕ) :
    Fintype.card (CL.Sample F n)
      = 9 * (Fintype.card F ^ n * (Fintype.card F * Fintype.card F ^ n)) := by
  rw [Fintype.card_congr (sampleEquiv n)]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, card_ty]
  ring

omit [Field F] [Fintype F] [DecidableEq F] [NeZero m] [NeZero (K + m)] in
theorem eq_of_xOf_yOf {u u' : Point F (K + m)} (hx : xOf u = xOf u') (hy : yOf u = yOf u') :
    u = u' := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · exact congrFun hx a
  · exact congrFun hy b

/-- A seed block of the original test collects at most `K + 1` blocks of the combined test. -/
theorem card_jOf_fiber_le (j : Fin m) :
    #{s : F | jOf hM s = j} ≤ (K + 1) * (Fintype.card F / (K + m)) := by
  classical
  set I := (Finset.univ : Finset (Fin (K + m))).filter (fun i => jIdx i = j)
  have hsub : ((Finset.univ : Finset F).filter fun s => jOf hM s = j)
      ⊆ I.biUnion fun i => (Finset.univ : Finset F).filter fun s => chi hM s = i := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact Finset.mem_biUnion.mpr ⟨chi hM s, by simpa [I, jOf] using hs, by simp⟩
  have hI : I.card ≤ K + 1 := by
    have := Finset.card_le_card_of_injOn (s := I) (t := (Finset.univ : Finset (Fin (K + 1))))
      (fun i => ⟨min (i : ℕ) K, by omega⟩) (fun _ _ => Finset.mem_univ _) ?_
    · simpa using this
    intro i hi i' hi' h
    simp only [I, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hi'
    have h' := congrArg Fin.val h
    simp only at h'
    apply Fin.ext
    by_cases h1 : K ≤ (i : ℕ) <;> by_cases h2 : K ≤ (i' : ℕ)
    · have e1 := jIdx_of_le h1
      have e2 := jIdx_of_le h2
      rw [hi] at e1
      rw [hi'] at e2
      omega
    all_goals omega
  calc #{s : F | jOf hM s = j}
      ≤ (I.biUnion fun i => (Finset.univ : Finset F).filter fun s => chi hM s = i).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ i ∈ I, ((Finset.univ : Finset F).filter fun s => chi hM s = i).card :=
        Finset.card_biUnion_le
    _ = ∑ _i ∈ I, Fintype.card F / (K + m) :=
        Finset.sum_congr rfl fun i _ => card_chi_fiber hM i
    _ = I.card * (Fintype.card F / (K + m)) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (K + 1) * (Fintype.card F / (K + m)) := Nat.mul_le_mul_right _ hI

/-- **The fibres of the sample map**, over the seed offset and the combined sample, have at most
`9 (K + 1) (q / (K + m)) q^{2K}` elements: the types have three preimages each, the combining
coordinates of the point and the direction are free, the combined seed ranges over `K + 1`
blocks, and the offset is then determined. -/
theorem card_sampleMap_fiber_le (sm : CL.Sample F m) :
    #{p : Fin (Fintype.card F / m) × CL.Sample F (K + m) | sampleMap hm hM p.1 p.2 = sm}
      ≤ 9 * ((K + 1) * (Fintype.card F / (K + m))) * Fintype.card F ^ K
          * Fintype.card F ^ K := by
  classical
  set S := (Finset.univ : Finset F).filter fun s => jOf hM s = chi hm sm.s
  let g : Fin (Fintype.card F / m) × CL.Sample F (K + m) →
      CL.Ty × CL.Ty × Point F K × F × Point F K :=
    fun p => (p.2.tyA, p.2.tyB, xOf p.2.u, p.2.s, xOf p.2.v)
  have hmaps : ∀ p ∈ (Finset.univ.filter fun p : Fin (Fintype.card F / m) × CL.Sample F (K + m) =>
      sampleMap hm hM p.1 p.2 = sm),
      g p ∈ (Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ ×ˢ S ×ˢ Finset.univ) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hs : chi hm sm.s = jOf hM p.2.s := by rw [← hp]; exact chi_seedOf hm _ _
    simp [g, S, hs]
  have hinj : Set.InjOn g (Finset.univ.filter fun p : Fin (Fintype.card F / m) ×
      CL.Sample F (K + m) => sampleMap hm hM p.1 p.2 = sm) := by
    rintro ⟨σ, ⟨tA, tB, u, s, v⟩⟩ hp ⟨σ', ⟨tA', tB', u', s', v'⟩⟩ hp' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp hp'
    simp only [g, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, hx, rfl, hxv⟩ := h
    rw [← hp'] at hp
    simp only [sampleMap, CL.Sample.mk.injEq] at hp
    obtain ⟨-, -, hy, hseed, hyv⟩ := hp
    rw [seedOf_injective hm _ hseed, eq_of_xOf_yOf hx hy, eq_of_xOf_yOf hxv hyv]
  have hS : S.card ≤ (K + 1) * (Fintype.card F / (K + m)) := card_jOf_fiber_le hM _
  calc _ ≤ (Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ ×ˢ S ×ˢ
        (Finset.univ : Finset (Point F K))).card := Finset.card_le_card_of_injOn g hmaps hinj
    _ = 3 * 3 * Fintype.card F ^ K * S.card * Fintype.card F ^ K := by
        simp only [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          card_ty]
        ring
    _ ≤ 3 * 3 * Fintype.card F ^ K * ((K + 1) * (Fintype.card F / (K + m)))
          * Fintype.card F ^ K := by gcongr
    _ = _ := by ring

/-- The mass the seeded test puts on the fibre of a pair of question maps. -/
theorem clGame_mu_fibre {n l : ℕ} [NeZero n] (hn : n ∣ Fintype.card F) {X : Type*}
    [DecidableEq X] (qA qB : CL.Question F n → X) (x y : X) :
    ∑ x' ∈ Finset.univ.filter (fun x' => qA x' = x),
        ∑ y' ∈ Finset.univ.filter (fun y' => qB y' = y), (clGame (d := d) (ldc := l) hn).μ x' y'
      = ∑ sm : CL.Sample F n, (Fintype.card (CL.Sample F n) : ℝ)⁻¹ *
          if qA (sm.question hn sm.tyA) = x ∧ qB (sm.question hn sm.tyB) = y then 1 else 0 := by
  simp only [clGame]
  rw [Finset.sum_congr rfl fun x' _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun sm _ => ?_
  simp only [← Finset.mul_sum]
  congr 1
  simp only [Prod.mk.injEq, ite_and]
  simp [Finset.sum_ite_eq, Finset.sum_ite_irrel]

/-- **The push-forward bound** of the padded adapter, averaged over the seed offset, with
`C = 9 (K + 1)`. -/
theorem sum_mu_qmap_le (x y : CL.Question F m) :
    (∑ σ : Fin (Fintype.card F / m),
        ∑ x' ∈ Finset.univ.filter (fun x' => qmap hm hM σ x' = x),
        ∑ y' ∈ Finset.univ.filter (fun y' => qmap hm hM σ y' = y),
          (clGame (d := d) (ldc := 1) hM).μ x' y')
      ≤ (Fintype.card (Fin (Fintype.card F / m)) : ℝ)
          * ((9 * (K + 1) : ℝ) * (clGame (d := d) (ldc := r) hm).μ x y) := by
  classical
  set q := Fintype.card F
  set P : CL.Sample F m → Prop := fun sm =>
    sm.question hm sm.tyA = x ∧ sm.question hm sm.tyB = y
  set f : CL.Sample F m → ℝ := fun sm => if P sm then 1 else 0
  have hf0 : ∀ sm, 0 ≤ f sm := fun sm => by simp only [f]; split_ifs <;> norm_num
  set Φ : ℕ := 9 * ((K + 1) * (q / (K + m))) * q ^ K * q ^ K
  have hcond : ∀ σ (sm : CL.Sample F (K + m)),
      (if qmap hm hM σ (sm.question hM sm.tyA) = x ∧ qmap hm hM σ (sm.question hM sm.tyB) = y
        then (1 : ℝ) else 0) = f (sampleMap hm hM σ sm) := by
    intro σ sm
    simp only [f, P]
    rw [qmap_question, qmap_question]
    rfl
  have hL : (∑ σ : Fin (q / m),
        ∑ x' ∈ Finset.univ.filter (fun x' => qmap hm hM σ x' = x),
        ∑ y' ∈ Finset.univ.filter (fun y' => qmap hm hM σ y' = y),
          (clGame (d := d) (ldc := 1) hM).μ x' y')
      = (Fintype.card (CL.Sample F (K + m)) : ℝ)⁻¹ *
          ∑ p : Fin (q / m) × CL.Sample F (K + m), f (sampleMap hm hM p.1 p.2) := by
    simp_rw [clGame_mu_fibre, hcond, ← Finset.mul_sum]
    rw [Fintype.sum_prod_type]
  have hcount : ∑ p : Fin (q / m) × CL.Sample F (K + m), f (sampleMap hm hM p.1 p.2)
      ≤ ∑ sm : CL.Sample F m, (Φ : ℝ) * f sm := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin (q / m) × CL.Sample F (K + m)))
      (fun p => sampleMap hm hM p.1 p.2)]
    refine Finset.sum_le_sum fun sm _ => ?_
    rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2],
      Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_sampleMap_fiber_le hm hM sm)
      (hf0 sm)
  have hR : (clGame (d := d) (ldc := r) hm).μ x y
      = (Fintype.card (CL.Sample F m) : ℝ)⁻¹ * ∑ sm : CL.Sample F m, f sm := by
    simp only [clGame, f, P, Prod.mk.injEq, Finset.mul_sum]
  have hq : 0 < q := Fintype.card_pos
  have hdiv : q / (K + m) ≤ q / m := Nat.div_le_div_left (by omega)
    (Nat.pos_of_ne_zero (NeZero.ne m))
  have hnat : Φ * Fintype.card (CL.Sample F m)
      ≤ q / m * (9 * (K + 1)) * Fintype.card (CL.Sample F (K + m)) := by
    rw [card_sample, card_sample]
    simp only [Φ, pow_add]
    have := Nat.mul_le_mul_right (9 * (K + 1) * q ^ K * q ^ K * (9 * (q ^ m * (q * q ^ m)))) hdiv
    nlinarith [this]
  have hN : (0 : ℝ) < Fintype.card (CL.Sample F m) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(⟨.point, .point, 0, 0, 0⟩ : CL.Sample F m)⟩
  have hN' : (0 : ℝ) < Fintype.card (CL.Sample F (K + m)) := by
    exact_mod_cast Fintype.card_pos_iff.mpr
      ⟨(⟨.point, .point, 0, 0, 0⟩ : CL.Sample F (K + m))⟩
  have hreal : (Fintype.card (CL.Sample F (K + m)) : ℝ)⁻¹ * Φ
      ≤ (q / m : ℕ) * (9 * (K + 1)) * (Fintype.card (CL.Sample F m) : ℝ)⁻¹ := by
    rw [inv_mul_eq_div, mul_comm _ ((Fintype.card (CL.Sample F m) : ℝ)⁻¹), inv_mul_eq_div,
      div_le_div_iff₀ hN' hN]
    exact_mod_cast hnat
  rw [hL, hR, Fintype.card_fin]
  have hS0 : 0 ≤ ∑ sm : CL.Sample F m, f sm := Finset.sum_nonneg fun sm _ => hf0 sm
  calc (Fintype.card (CL.Sample F (K + m)) : ℝ)⁻¹ *
        ∑ p : Fin (q / m) × CL.Sample F (K + m), f (sampleMap hm hM p.1 p.2)
      ≤ (Fintype.card (CL.Sample F (K + m)) : ℝ)⁻¹ * ∑ sm : CL.Sample F m, (Φ : ℝ) * f sm :=
        mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = ((Fintype.card (CL.Sample F (K + m)) : ℝ)⁻¹ * Φ) * ∑ sm : CL.Sample F m, f sm := by
        rw [← Finset.mul_sum]; ring
    _ ≤ ((q / m : ℕ) * (9 * (K + 1)) * (Fintype.card (CL.Sample F m) : ℝ)⁻¹)
          * ∑ sm : CL.Sample F m, f sm := mul_le_mul_of_nonneg_right hreal hS0
    _ = _ := by ring

end Count

/-! ## The padded strategy -/

section Strategy

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {K m d r : ℕ} [NeZero m]
  [NeZero (K + m)] (hm : m ∣ Fintype.card F) (hM : (K + m) ∣ Fintype.card F) (hr : r ≤ K)

/-- The point measurements of player A in a strategy for the seeded test with `r` codewords, as
POVMs with outcomes in `F^r`; answers of the wrong format are read as `0`. -/
noncomputable def tuplePOVMA (S : TensorProductStrategy (clGame (d := d) (ldc := r) hm))
    (y : Point F m) : POVM (Fin r → F) (Fin S.dA) :=
  (S.PA.toPOVM (.point y)).map valsOf

/-- The point measurements of player B, as for `tuplePOVMA`. -/
noncomputable def tuplePOVMB (S : TensorProductStrategy (clGame (d := d) (ldc := r) hm))
    (y : Point F m) : POVM (Fin r → F) (Fin S.dB) :=
  (S.PB.toPOVM (.point y)).map valsOf

theorem toPOVM_mergeAt {X X' A A' : Type*} [Fintype A] [Fintype A'] [DecidableEq A'] {n : Type*}
    [Fintype n] [DecidableEq n] (P : ProjectiveMeasurement X A (Matrix n n ℂ)) (qX : X' → X)
    (rX : X' → A → A') (x : X') :
    (P.mergeAt qX rX).toPOVM x = (P.toPOVM (qX x)).map (rX x) := by
  refine POVM.ext' fun a' => ?_
  rw [POVM.map_mats]
  rfl

/-- The padded strategy for the seeded test with one codeword in `K + m` variables. -/
noncomputable def padded (S : TensorProductStrategy (clGame (d := d) (ldc := r) hm))
    (σ : Fin (Fintype.card F / m)) : TensorProductStrategy (clGame (d := d) (ldc := 1) hM) :=
  S.adapt (clGame (d := d) (ldc := 1) hM) (qmap hm hM σ) (qmap hm hM σ) (rmap hM hr) (rmap hM hr)

/-- **The padded adapter loses a factor `9 (K + 1)`** (blueprint `lem:lidt-ldc-adapter`): some
seed offset makes the padded strategy fail at most `9 (K + 1)` times as often as `S`. -/
theorem exists_padded_value (hd : 1 ≤ d) (hK : 1 ≤ K)
    (S : TensorProductStrategy (clGame (d := d) (ldc := r) hm)) :
    ∃ σ : Fin (Fintype.card F / m),
      1 - (padded hm hM hr S σ).value ≤ 9 * (K + 1) * (1 - S.value) := by
  have : Nonempty (Fin (Fintype.card F / m)) := ⟨⟨0, card_div_pos hm⟩⟩
  obtain ⟨σ, hσ⟩ := TensorProductStrategy.exists_one_sub_value_adapt_le S
    (clGame (d := d) (ldc := 1) hM) (fun σ => qmap hm hM σ) (fun σ => qmap hm hM σ)
    (fun _ => rmap hM hr) (fun _ => rmap hM hr) (9 * (K + 1))
    (fun σ x y a b hμ h => clGame_D_rmap hm hM hr hd hK σ x y a b hμ h)
    (fun x y => sum_mu_qmap_le hm hM x y)
  exact ⟨σ, hσ⟩

/-- **The padded strategy's point measurements are the combined ones**: at the padded point
`(x, y)`, measure the original point measurement at `y` and answer `∑_{k<r} x_k b_k`. -/
theorem pointPOVMA_padded (hd : 1 ≤ d)
    (S : TensorProductStrategy (clGame (d := d) (ldc := r) hm)) (σ : Fin (Fintype.card F / m))
    (u : Point F (K + m)) :
    CL.pointPOVMA (padded hm hM hr S σ) u = combPOVM hd (tuplePOVMA hm S) u := by
  rw [CL.pointPOVMA, combPOVM, tuplePOVMA, POVM.map_map]
  show ((S.PA.mergeAt (qmap hm hM σ) (rmap hM hr)).toPOVM (.point u)).map _ = _
  rw [toPOVM_mergeAt, POVM.map_map]
  congr 1
  funext a
  rw [eval_linPoly_padB hd hr]
  rfl

/-- The same for player B. -/
theorem pointPOVMB_padded (hd : 1 ≤ d)
    (S : TensorProductStrategy (clGame (d := d) (ldc := r) hm)) (σ : Fin (Fintype.card F / m))
    (u : Point F (K + m)) :
    CL.pointPOVMB (padded hm hM hr S σ) u = combPOVM hd (tuplePOVMB hm S) u := by
  rw [CL.pointPOVMB, combPOVM, tuplePOVMB, POVM.map_map]
  show ((S.PB.mergeAt (qmap hm hM σ) (rmap hM hr)).toPOVM (.point u)).map _ = _
  rw [toPOVM_mergeAt, POVM.map_map]
  congr 1
  funext a
  rw [eval_linPoly_padB hd hr]
  rfl

end Strategy

end MIPRE.LIDT.Simul

end

end


