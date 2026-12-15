-- Prove2me | Definitions.hex_7b.hex_9b.Def_NCTBatch238
-- name    : NCTBatch238
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:58:01.452471+00:00
-- url     : https://prove2.me/theorems/7b9bad7a-8281-58d2-996c-91705e8c805f
-- title:
--   Quantitative error of the quantum low-degree test
-- statement:
--   The estimates for the Pauli basis test and the related low-degree checks are collected in a common error bound. This gives the form needed to apply the test inside question reduction.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/QLD/Soundness.lean
--   Companion modules in the same revision include MIPRE.Background.QLD.ErrorShape, MIPRE.Background.QLD.QLDError, MIPRE.Background.QLD.ModelSoundness.

import Definitions.hex_af.hex_38.Def_NCTBatch234
import Definitions.hex_8a.hex_c0.Def_NCTBatch227
import Definitions.hex_65.hex_15.Def_NCTBatch024
import Definitions.hex_df.hex_11.Def_NCTBatch085
import Definitions.hex_d7.hex_8e.Def_NCTBatch143
import Definitions.hex_37.hex_6d.Def_NCTBatch090
import Definitions.hex_62.hex_41.Def_NCTBatch031
import Definitions.hex_32.hex_ae.Def_NCTBatch153
import Definitions.hex_58.hex_6a.Def_NCTBatch170
import Definitions.hex_72.hex_80.Def_NCTBatch163

/- MIPRE.Background.QLD.ErrorShape -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The error shape of `thm:qld`

Blueprint `thm:qld` states its error in one closed form (`lem:qld-error`),

`δ_qld(ε, m, d, q) = a (md)^a (ε^b + q^{-b} + 2^{-bmd})`, for universal constants `a ≥ 1`,
`0 < b < 1`.

The proof produces something else: a chain of explicit errors, each a polynomial with square
roots in the one before it. `deltaQ` (`lem:qld-combined-points`) feeds `kappaPairs` and
`deltaPairsD`, which feed `deltaPairs` (`lem:qld-pairs-of-lines`, at the collision probability
`md/q + 1/q`), which feeds `deltaGS` (`lem:qld-global-success`); the seeded soundness theorem turns
that into `deltaLD = deltaSim q (4m) d 1 deltaGS`; `deltaS` (`lem:qld-simultaneous`) and
`deltaSelfCons` (`lem:qld-pauli-selfcons`) follow; and item 1 of `lem:qld-swap`
(`MirrorSimul.exists_aux_close`) ends in `2 - 2 √(1 - η)` with `η = 2 √X + 2 X`. This file shows
every link is of the blueprint's form. It does so with a closure calculus rather than by bounding
the composite in one go, so that item 2's bound, built from the same operations, joins the class
by the same combinators.

## The class

`ErrSmall f` says that there are `a ≥ 1` and `0 < b < 1` with
`0 ≤ f ε m d q ≤ errShape a b ε m d q` at every tuple with `0 ≤ ε ≤ 1`, `m, d ≥ 1`, `q ≥ 2`. The
constants are quantified *first*: they may not depend on the parameters, which is what "universal"
means in the blueprint. The range costs nothing. `q ≥ 2` because `q = |F|`, and `ε ≤ 1` because a
failure probability above one may be read as one, the shape being monotone in `ε`
(`ErrSmall.exists_le_min_one`).

## Why it is closed

Write `S_b = ε^b + q^{-b} + 2^{-bmd}` (`errSum`). Three facts do all the work.

* On the range `S_b` is antitone in `b`, since `ε ≤ 1 ≤ q`, and `(md)^a` is monotone in `a`, since
  `md ≥ 1`. So two errors with different constants are both below the shape at the larger `a` and
  the smaller `b`: sums, nonnegative constant multiples and polynomial prefactors `(md)^r`.
* `t ↦ t^B` is subadditive for `0 < B ≤ 1` (`Real.rpow_add_le_add_rpow`), while `a^B ≤ a` and
  `((md)^a)^B ≤ (md)^a`; so `(a (md)^a S_b)^B ≤ a (md)^a S_{bB}`. Square roots are `B = 1/2`.
  This is the only operation that shrinks the exponent, and the chain applies it a fixed finite
  number of times, which is why `b` stays universal.
* Each term of `S_b` is at most one on the range, so `S_b ≤ 3` and `S_b · S_b ≤ 3 S_b`: products.

What is *not* in the class is a positive constant (`not_errSmall_one`, which also guards the
definition against being vacuous): at fixed `m, d` the shape tends to `a (md)^a 2^{-bmd}` as
`q → ∞` and `ε → 0`, and that tends to zero with `md`. So every constant in the chain has to arrive
multiplied by something small, and it does: `2/q`, `(md + 1)/q`.

## The base cases

`ε`, since `ε ≤ ε^{1/2}` on `[0, 1]`; `q^{-B}` and `2^{-Bmd}` for each `B > 0`; and
`md/q = (md) q^{-1}`. The seeded soundness theorem enters through `ErrSmall.deltaSim_comp`:
at `(q, 4m, d, 1)` its error `δ_sim` is `A (4md)^A (x^B + q^{-B} + 2^{-4Bmd})` with `A = simA`,
`B = clB`, and `(4md)^A = 4^A (md)^A`, `2^{-4Bmd} ≤ 2^{-Bmd}`, so it is small whenever `x` is.
This is the absorption `lidtError_le_deltaCL` performs for the canonical-line error, run once
more.
`MIPRE/Foundations/Introspection/ErrorBounds.lean` does the same kind of normalization for the
introspection error, whose shape `a (x^a ε^b + x^{-b})` has no `2^{-bmd}` term.

## Item 1, and the trivial bound

`2 - 2 √(1 - η) ≤ 2 η` for every `η ≥ 0` (`two_sub_two_sqrt_one_sub`): for `η ≤ 1` because
`√t ≥ t` on `[0, 1]`, and for `η > 1` because `Real.sqrt` of a negative number is `0`. So item 1's
bound is small as soon as `η` is (`errSmall_swapItemOne`), and that holds whether or not item 1's
hypothesis `η < 1` does.

Where that hypothesis, or the regime `48 m d ≤ q`, fails, `thm:qld` takes the trivial bound.
`ErrSmall.of_cases` and `ErrSmall.of_regime` say that this is free: a bounded error that is small
wherever a small quantity `g` is below one is small, since `C ≤ C g` where it is not; and outside
`k m d ≤ q` the small quantity `k md/q` exceeds one.
-/

noncomputable section

namespace MIPRE.QLD

open MIPRE.LIDT

/-! ## The shape -/

/-- **The shape of `δ_qld`** (blueprint `thm:qld`): `a (md)^a (ε^b + q^{-b} + 2^{-bmd})`. -/
def errShape (a b ε : ℝ) (m d q : ℕ) : ℝ :=
  a * ((m : ℝ) * d) ^ a * (ε ^ b + (q : ℝ) ^ (-b) + (2 : ℝ) ^ (-(b * m * d)))

/-- **An error of the shape of `thm:qld`.** There are universal constants `a ≥ 1` and
`0 < b < 1` such that, at every parameter tuple with `0 ≤ ε ≤ 1`, `m, d ≥ 1` and `q ≥ 2`, the
error is nonnegative and at most `errShape a b ε m d q`. The constants come first: they may not
depend on `ε`, `m`, `d` or `q`. -/
def ErrSmall (f : ℝ → ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∃ a b : ℝ, 1 ≤ a ∧ 0 < b ∧ b < 1 ∧ ∀ (ε : ℝ) (m d q : ℕ), 0 ≤ ε → ε ≤ 1 → 1 ≤ m → 1 ≤ d →
    2 ≤ q → 0 ≤ f ε m d q ∧ f ε m d q ≤ errShape a b ε m d q

/-- The bracket of the shape. -/
def errSum (b ε : ℝ) (m d q : ℕ) : ℝ :=
  ε ^ b + (q : ℝ) ^ (-b) + (2 : ℝ) ^ (-(b * m * d))

theorem errShape_eq (a b ε : ℝ) (m d q : ℕ) :
    errShape a b ε m d q = a * ((m : ℝ) * d) ^ a * errSum b ε m d q := rfl

section Terms

variable {ε : ℝ} {m d q : ℕ}

theorem errSum_nonneg (b : ℝ) (hε : 0 ≤ ε) (m d q : ℕ) : 0 ≤ errSum b ε m d q := by
  unfold errSum
  positivity

theorem one_le_md_real (hm : 1 ≤ m) (hd : 1 ≤ d) : (1 : ℝ) ≤ (m : ℝ) * d := by
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith

theorem one_le_q_real (hq : 2 ≤ q) : (1 : ℝ) ≤ q := by
  have : (2 : ℝ) ≤ q := by exact_mod_cast hq
  linarith

/-- **A smaller exponent makes every term larger**, since `ε ≤ 1 ≤ q` and `2 > 1`. -/
theorem errSum_anti {b b' : ℝ} (hb' : 0 < b') (hbb : b' ≤ b) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hq : 1 ≤ (q : ℝ)) : errSum b ε m d q ≤ errSum b' ε m d q := by
  unfold errSum
  have hmd : 0 ≤ (m : ℝ) * d := by positivity
  have h1 : ε ^ b ≤ ε ^ b' := Real.rpow_le_rpow_of_exponent_ge' hε0 hε1 hb'.le hbb
  have h2 : (q : ℝ) ^ (-b) ≤ (q : ℝ) ^ (-b') :=
    Real.rpow_le_rpow_of_exponent_le hq (by linarith)
  have h3 : (2 : ℝ) ^ (-(b * m * d)) ≤ (2 : ℝ) ^ (-(b' * m * d)) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : b' * m * d ≤ b * m * d := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hbb hmd
    linarith
  linarith

/-- **Each of the three terms is at most one**, so the bracket is at most three. -/
theorem errSum_le_three {b : ℝ} (hb : 0 ≤ b) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hq : 1 ≤ (q : ℝ)) :
    errSum b ε m d q ≤ 3 := by
  unfold errSum
  have h1 : ε ^ b ≤ 1 := Real.rpow_le_one hε0 hε1 hb
  have h2 : (q : ℝ) ^ (-b) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq (by linarith)
  have hbmd : 0 ≤ b * m * d := by positivity
  have h3 : (2 : ℝ) ^ (-(b * m * d)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  linarith

/-- **A power `t ↦ t^B`, `0 ≤ B ≤ 1`, of the bracket is below the bracket at exponent `bB`**:
`t ↦ t^B` is subadditive. -/
theorem errSum_rpow_le {b B : ℝ} (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hε0 : 0 ≤ ε) :
    (errSum b ε m d q) ^ B ≤ errSum (b * B) ε m d q := by
  unfold errSum
  have hx : 0 ≤ ε ^ b := Real.rpow_nonneg hε0 _
  have hy : 0 ≤ (q : ℝ) ^ (-b) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hz : 0 ≤ (2 : ℝ) ^ (-(b * m * d)) := Real.rpow_nonneg (by norm_num) _
  calc (ε ^ b + (q : ℝ) ^ (-b) + (2 : ℝ) ^ (-(b * m * d))) ^ B
      ≤ (ε ^ b + (q : ℝ) ^ (-b)) ^ B + ((2 : ℝ) ^ (-(b * m * d))) ^ B :=
        Real.rpow_add_le_add_rpow (add_nonneg hx hy) hz hB0 hB1
    _ ≤ (ε ^ b) ^ B + ((q : ℝ) ^ (-b)) ^ B + ((2 : ℝ) ^ (-(b * m * d))) ^ B := by
        have := Real.rpow_add_le_add_rpow hx hy hB0 hB1
        linarith
    _ = ε ^ (b * B) + (q : ℝ) ^ (-(b * B)) + (2 : ℝ) ^ (-(b * B * m * d)) := by
        rw [← Real.rpow_mul hε0, ← Real.rpow_mul (Nat.cast_nonneg _),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show -b * B = -(b * B) by ring, show -(b * m * d) * B = -(b * B * m * d) by ring]

end Terms

/-! ## The shape is closed under the operations the chain uses -/

section Shape

variable {ε : ℝ} {m d q : ℕ}

theorem errShape_nonneg {a b : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) : 0 ≤ errShape a b ε m d q := by
  rw [errShape_eq]
  have := errSum_nonneg b hε m d q
  positivity

theorem md_rpow_mono (hmd : 1 ≤ (m : ℝ) * d) {r r' : ℝ} (h : r ≤ r') :
    ((m : ℝ) * d) ^ r ≤ ((m : ℝ) * d) ^ r' :=
  Real.rpow_le_rpow_of_exponent_le hmd h

theorem one_le_md_rpow (hmd : 1 ≤ (m : ℝ) * d) {r : ℝ} (hr : 0 ≤ r) :
    1 ≤ ((m : ℝ) * d) ^ r :=
  Real.one_le_rpow hmd hr

/-- **The bracket alone is of the shape**, for any `a ≥ 1`. -/
theorem errSum_le_errShape {a b : ℝ} (ha : 1 ≤ a) (hε : 0 ≤ ε) (hmd : 1 ≤ (m : ℝ) * d) :
    errSum b ε m d q ≤ errShape a b ε m d q := by
  rw [errShape_eq]
  have h1 := one_le_md_rpow hmd (by linarith : (0 : ℝ) ≤ a)
  have hS := errSum_nonneg b hε m d q
  have : 1 ≤ a * ((m : ℝ) * d) ^ a := by nlinarith
  nlinarith

/-- **Weakening the constants**: a larger `a` and a smaller `b` give a larger shape. -/
theorem errShape_mono {a a' b b' : ℝ} (ha : 1 ≤ a) (haa : a ≤ a') (hb' : 0 < b') (hbb : b' ≤ b)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hmd : 1 ≤ (m : ℝ) * d) (hq : 1 ≤ (q : ℝ)) :
    errShape a b ε m d q ≤ errShape a' b' ε m d q := by
  rw [errShape_eq, errShape_eq]
  have h1 := md_rpow_mono hmd haa
  have h2 := errSum_anti (m := m) (d := d) hb' hbb hε0 hε1 hq
  have hX := one_le_md_rpow hmd (by linarith : (0 : ℝ) ≤ a)
  have hS := errSum_nonneg b hε0 m d q
  exact mul_le_mul (mul_le_mul haa h1 (by linarith) (by linarith)) h2 hS
    (mul_nonneg (by linarith) (by linarith))

/-- **Sums.** -/
theorem errShape_add {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hmd : 1 ≤ (m : ℝ) * d) (hq : 1 ≤ (q : ℝ)) :
    errShape a₁ b₁ ε m d q + errShape a₂ b₂ ε m d q
      ≤ errShape (a₁ + a₂) (min b₁ b₂) ε m d q := by
  have hb : 0 < min b₁ b₂ := lt_min hb₁ hb₂
  have S1 := errSum_anti (m := m) (d := d) hb (min_le_left _ _) hε0 hε1 hq
  have S2 := errSum_anti (m := m) (d := d) hb (min_le_right _ _) hε0 hε1 hq
  have X1 := md_rpow_mono hmd (show a₁ ≤ a₁ + a₂ by linarith)
  have X2 := md_rpow_mono hmd (show a₂ ≤ a₁ + a₂ by linarith)
  have hS1 := errSum_nonneg b₁ hε0 m d q
  have hS2 := errSum_nonneg b₂ hε0 m d q
  have hX1 := one_le_md_rpow hmd (by linarith : (0 : ℝ) ≤ a₁)
  have hX2 := one_le_md_rpow hmd (by linarith : (0 : ℝ) ≤ a₂)
  rw [errShape_eq, errShape_eq, errShape_eq]
  calc a₁ * ((m : ℝ) * d) ^ a₁ * errSum b₁ ε m d q + a₂ * ((m : ℝ) * d) ^ a₂ * errSum b₂ ε m d q
      ≤ a₁ * ((m : ℝ) * d) ^ (a₁ + a₂) * errSum (min b₁ b₂) ε m d q
        + a₂ * ((m : ℝ) * d) ^ (a₁ + a₂) * errSum (min b₁ b₂) ε m d q := by
        gcongr
    _ = (a₁ + a₂) * ((m : ℝ) * d) ^ (a₁ + a₂) * errSum (min b₁ b₂) ε m d q := by ring

/-- **Constant multiples.** -/
theorem errShape_const_mul {a b c : ℝ} (ha : 1 ≤ a) (hc : 0 ≤ c) (hε0 : 0 ≤ ε)
    (hmd : 1 ≤ (m : ℝ) * d) :
    c * errShape a b ε m d q ≤ errShape ((c + 1) * a) b ε m d q := by
  have hS := errSum_nonneg b hε0 m d q
  have X1 := md_rpow_mono hmd (show a ≤ (c + 1) * a by nlinarith)
  have hX := one_le_md_rpow hmd (by linarith : (0 : ℝ) ≤ a)
  rw [errShape_eq, errShape_eq]
  calc c * (a * ((m : ℝ) * d) ^ a * errSum b ε m d q)
      = (c * a) * ((m : ℝ) * d) ^ a * errSum b ε m d q := by ring
    _ ≤ ((c + 1) * a) * ((m : ℝ) * d) ^ ((c + 1) * a) * errSum b ε m d q := by
        have : c * a ≤ (c + 1) * a := by nlinarith
        gcongr

/-- **Polynomial prefactors** `(md)^r`, `r ≥ 0`. -/
theorem mdpow_mul_errShape {a b r : ℝ} (ha : 1 ≤ a) (hr : 0 ≤ r) (hε0 : 0 ≤ ε)
    (hmd : 1 ≤ (m : ℝ) * d) :
    ((m : ℝ) * d) ^ r * errShape a b ε m d q ≤ errShape (a + r) b ε m d q := by
  have hS := errSum_nonneg b hε0 m d q
  have hX := one_le_md_rpow hmd (by linarith : (0 : ℝ) ≤ a + r)
  rw [errShape_eq, errShape_eq]
  calc ((m : ℝ) * d) ^ r * (a * ((m : ℝ) * d) ^ a * errSum b ε m d q)
      = a * ((m : ℝ) * d) ^ (a + r) * errSum b ε m d q := by
        rw [Real.rpow_add (by linarith)]
        ring
    _ ≤ (a + r) * ((m : ℝ) * d) ^ (a + r) * errSum b ε m d q := by
        gcongr
        linarith

/-- **Powers `t ↦ t^B`, `0 ≤ B ≤ 1`**: the prefactor only shrinks, and the bracket is
subadditive. The exponent becomes `bB`. -/
theorem errShape_rpow_le {a b B : ℝ} (ha : 1 ≤ a) (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hε0 : 0 ≤ ε)
    (hmd : 1 ≤ (m : ℝ) * d) :
    (errShape a b ε m d q) ^ B ≤ errShape a (b * B) ε m d q := by
  have hS := errSum_nonneg b hε0 m d q
  have hX := one_le_md_rpow hmd (by linarith : (0 : ℝ) ≤ a)
  have hXB : (((m : ℝ) * d) ^ a) ^ B ≤ ((m : ℝ) * d) ^ a := by
    calc (((m : ℝ) * d) ^ a) ^ B ≤ (((m : ℝ) * d) ^ a) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX hB1
      _ = ((m : ℝ) * d) ^ a := Real.rpow_one _
  have haB : a ^ B ≤ a := by
    calc a ^ B ≤ a ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha hB1
      _ = a := Real.rpow_one _
  have hSB := errSum_rpow_le (m := m) (d := d) (q := q) (b := b) hB0 hB1 hε0
  rw [errShape_eq, errShape_eq, Real.mul_rpow (by positivity) hS,
    Real.mul_rpow (by linarith) (by linarith)]
  have h1 : 0 ≤ a ^ B := Real.rpow_nonneg (by linarith) _
  have h2 : 0 ≤ (((m : ℝ) * d) ^ a) ^ B := Real.rpow_nonneg (by linarith) _
  have h3 : 0 ≤ (errSum b ε m d q) ^ B := Real.rpow_nonneg hS _
  gcongr

/-- **Products**: every term of the bracket is at most one, so the product of two brackets is
at most three times the bracket at the smaller exponent. -/
theorem errShape_mul {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hmd : 1 ≤ (m : ℝ) * d) (hq : 1 ≤ (q : ℝ)) :
    errShape a₁ b₁ ε m d q * errShape a₂ b₂ ε m d q
      ≤ errShape (3 * a₁ * a₂) (min b₁ b₂) ε m d q := by
  have hb : 0 < min b₁ b₂ := lt_min hb₁ hb₂
  have S1 := errSum_anti (m := m) (d := d) hb (min_le_left _ _) hε0 hε1 hq
  have S2 := errSum_anti (m := m) (d := d) hb (min_le_right _ _) hε0 hε1 hq
  have S3 := errSum_le_three (m := m) (d := d) hb.le hε0 hε1 hq
  have hS1 := errSum_nonneg b₁ hε0 m d q
  have hS2 := errSum_nonneg b₂ hε0 m d q
  have hS := errSum_nonneg (min b₁ b₂) hε0 m d q
  have hX := one_le_md_rpow hmd (by linarith : (0 : ℝ) ≤ a₁ + a₂)
  have hA : a₁ + a₂ ≤ 3 * a₁ * a₂ := by nlinarith
  have X2 := md_rpow_mono hmd hA
  have hSS : errSum b₁ ε m d q * errSum b₂ ε m d q ≤ 3 * errSum (min b₁ b₂) ε m d q := by
    calc errSum b₁ ε m d q * errSum b₂ ε m d q
        ≤ errSum (min b₁ b₂) ε m d q * errSum (min b₁ b₂) ε m d q := by gcongr
      _ ≤ 3 * errSum (min b₁ b₂) ε m d q := by nlinarith
  rw [errShape_eq, errShape_eq, errShape_eq]
  calc a₁ * ((m : ℝ) * d) ^ a₁ * errSum b₁ ε m d q * (a₂ * ((m : ℝ) * d) ^ a₂ * errSum b₂ ε m d q)
      = (a₁ * a₂) * ((m : ℝ) * d) ^ (a₁ + a₂) * (errSum b₁ ε m d q * errSum b₂ ε m d q) := by
        rw [Real.rpow_add (by linarith)]
        ring
    _ ≤ (a₁ * a₂) * ((m : ℝ) * d) ^ (a₁ + a₂) * (3 * errSum (min b₁ b₂) ε m d q) := by
        have : 0 ≤ a₁ * a₂ := by nlinarith
        gcongr
    _ = (3 * a₁ * a₂) * ((m : ℝ) * d) ^ (a₁ + a₂) * errSum (min b₁ b₂) ε m d q := by ring
    _ ≤ (3 * a₁ * a₂) * ((m : ℝ) * d) ^ (3 * a₁ * a₂) * errSum (min b₁ b₂) ε m d q := by
        have : 0 ≤ 3 * a₁ * a₂ := by nlinarith
        gcongr

end Shape

/-! ## The class `ErrSmall` and its closure -/

namespace ErrSmall

variable {f g : ℝ → ℕ → ℕ → ℕ → ℝ}

/-- **Monotonicity**: a nonnegative error below a small one is small. -/
theorem mono (hg : ErrSmall g)
    (h : ∀ (ε : ℝ) (m d q : ℕ), 0 ≤ ε → ε ≤ 1 → 1 ≤ m → 1 ≤ d → 2 ≤ q →
      0 ≤ f ε m d q ∧ f ε m d q ≤ g ε m d q) : ErrSmall f := by
  obtain ⟨a, b, ha, hb0, hb1, hg⟩ := hg
  refine ⟨a, b, ha, hb0, hb1, fun ε m d q hε0 hε1 hm hd hq => ?_⟩
  obtain ⟨h0, h1⟩ := h ε m d q hε0 hε1 hm hd hq
  exact ⟨h0, h1.trans (hg ε m d q hε0 hε1 hm hd hq).2⟩

/-- An error equal to a small one on the parameter range is small. -/
theorem congr (hg : ErrSmall g)
    (h : ∀ (ε : ℝ) (m d q : ℕ), 0 ≤ ε → ε ≤ 1 → 1 ≤ m → 1 ≤ d → 2 ≤ q →
      f ε m d q = g ε m d q) : ErrSmall f := by
  refine hg.mono fun ε m d q hε0 hε1 hm hd hq => ?_
  obtain ⟨a, b, _, _, _, hg⟩ := hg
  rw [h ε m d q hε0 hε1 hm hd hq]
  exact ⟨(hg ε m d q hε0 hε1 hm hd hq).1, le_rfl⟩

/-- A small error is nonnegative on the parameter range. -/
theorem nonneg (hf : ErrSmall f) {ε : ℝ} {m d q : ℕ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hm : 1 ≤ m)
    (hd : 1 ≤ d) (hq : 2 ≤ q) : 0 ≤ f ε m d q := by
  obtain ⟨a, b, _, _, _, hf⟩ := hf
  exact (hf ε m d q hε0 hε1 hm hd hq).1

/-- **Sums.** -/
theorem add (hf : ErrSmall f) (hg : ErrSmall g) :
    ErrSmall fun ε m d q => f ε m d q + g ε m d q := by
  obtain ⟨a₁, b₁, ha₁, hb₁, hb₁', hf⟩ := hf
  obtain ⟨a₂, b₂, ha₂, hb₂, hb₂', hg⟩ := hg
  refine ⟨a₁ + a₂, min b₁ b₂, by linarith, lt_min hb₁ hb₂, (min_le_left _ _).trans_lt hb₁',
    fun ε m d q hε0 hε1 hm hd hq => ?_⟩
  obtain ⟨hf0, hf1⟩ := hf ε m d q hε0 hε1 hm hd hq
  obtain ⟨hg0, hg1⟩ := hg ε m d q hε0 hε1 hm hd hq
  exact ⟨add_nonneg hf0 hg0, (add_le_add hf1 hg1).trans
    (errShape_add ha₁ ha₂ hb₁ hb₂ hε0 hε1 (one_le_md_real hm hd) (one_le_q_real hq))⟩

/-- **Constant multiples**, by a nonnegative constant. -/
theorem const_mul (hf : ErrSmall f) {c : ℝ} (hc : 0 ≤ c) :
    ErrSmall fun ε m d q => c * f ε m d q := by
  obtain ⟨a, b, ha, hb0, hb1, hf⟩ := hf
  refine ⟨(c + 1) * a, b, by nlinarith, hb0, hb1, fun ε m d q hε0 hε1 hm hd hq => ?_⟩
  obtain ⟨hf0, hf1⟩ := hf ε m d q hε0 hε1 hm hd hq
  exact ⟨mul_nonneg hc hf0, (mul_le_mul_of_nonneg_left hf1 hc).trans
    (errShape_const_mul ha hc hε0 (one_le_md_real hm hd))⟩

/-- **Division** by a nonnegative constant (at `c = 0` the quotient is `0`). -/
theorem div_const (hf : ErrSmall f) {c : ℝ} (hc : 0 ≤ c) :
    ErrSmall fun ε m d q => f ε m d q / c :=
  (hf.const_mul (inv_nonneg.mpr hc)).congr fun ε m d q _ _ _ _ _ => by rw [div_eq_inv_mul]

/-- **Polynomial prefactors** `(md)^r`, `r ≥ 0`. -/
theorem mdpow_mul (hf : ErrSmall f) {r : ℝ} (hr : 0 ≤ r) :
    ErrSmall fun ε m d q => ((m : ℝ) * d) ^ r * f ε m d q := by
  obtain ⟨a, b, ha, hb0, hb1, hf⟩ := hf
  refine ⟨a + r, b, by linarith, hb0, hb1, fun ε m d q hε0 hε1 hm hd hq => ?_⟩
  obtain ⟨hf0, hf1⟩ := hf ε m d q hε0 hε1 hm hd hq
  have hX : 0 ≤ ((m : ℝ) * d) ^ r := Real.rpow_nonneg (by positivity) _
  exact ⟨mul_nonneg hX hf0, (mul_le_mul_of_nonneg_left hf1 hX).trans
    (mdpow_mul_errShape ha hr hε0 (one_le_md_real hm hd))⟩

/-- **The polynomial prefactor `md`.** -/
theorem md_mul (hf : ErrSmall f) : ErrSmall fun ε m d q => (m : ℝ) * d * f ε m d q :=
  (hf.mdpow_mul zero_le_one).congr fun ε m d q _ _ _ _ _ => by rw [Real.rpow_one]

/-- **Powers `t ↦ t^B`, `0 < B ≤ 1`.** The exponent `b` becomes `bB`. -/
theorem rpow (hf : ErrSmall f) {B : ℝ} (hB0 : 0 < B) (hB1 : B ≤ 1) :
    ErrSmall fun ε m d q => f ε m d q ^ B := by
  obtain ⟨a, b, ha, hb0, hb1, hf⟩ := hf
  refine ⟨a, b * B, ha, mul_pos hb0 hB0, by nlinarith, fun ε m d q hε0 hε1 hm hd hq => ?_⟩
  obtain ⟨hf0, hf1⟩ := hf ε m d q hε0 hε1 hm hd hq
  exact ⟨Real.rpow_nonneg hf0 _, (Real.rpow_le_rpow hf0 hf1 hB0.le).trans
    (errShape_rpow_le ha hB0.le hB1 hε0 (one_le_md_real hm hd))⟩

/-- **Square roots.** -/
theorem sqrt (hf : ErrSmall f) : ErrSmall fun ε m d q => Real.sqrt (f ε m d q) :=
  (hf.rpow (B := 1 / 2) (by norm_num) (by norm_num)).congr
    fun ε m d q _ _ _ _ _ => Real.sqrt_eq_rpow _

/-- **Products.** -/
theorem mul (hf : ErrSmall f) (hg : ErrSmall g) :
    ErrSmall fun ε m d q => f ε m d q * g ε m d q := by
  obtain ⟨a₁, b₁, ha₁, hb₁, hb₁', hf⟩ := hf
  obtain ⟨a₂, b₂, ha₂, hb₂, hb₂', hg⟩ := hg
  refine ⟨3 * a₁ * a₂, min b₁ b₂, by nlinarith, lt_min hb₁ hb₂,
    (min_le_left _ _).trans_lt hb₁', fun ε m d q hε0 hε1 hm hd hq => ?_⟩
  obtain ⟨hf0, hf1⟩ := hf ε m d q hε0 hε1 hm hd hq
  obtain ⟨hg0, hg1⟩ := hg ε m d q hε0 hε1 hm hd hq
  exact ⟨mul_nonneg hf0 hg0, (mul_le_mul hf1 hg1 hg0 (errShape_nonneg (by linarith) hε0)).trans
    (errShape_mul ha₁ ha₂ hb₁ hb₂ hε0 hε1 (one_le_md_real hm hd) (one_le_q_real hq))⟩

/-- **The bracket's own terms.** An error below the bracket `ε^b + q^{-b} + 2^{-bmd}` at a fixed
`0 < b < 1` is small, with `a = 1`. -/
theorem of_le_errSum {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (h : ∀ (ε : ℝ) (m d q : ℕ), 0 ≤ ε → ε ≤ 1 → 1 ≤ m → 1 ≤ d → 2 ≤ q →
      0 ≤ f ε m d q ∧ f ε m d q ≤ errSum b ε m d q) : ErrSmall f := by
  refine ⟨1, b, le_rfl, hb0, hb1, fun ε m d q hε0 hε1 hm hd hq => ?_⟩
  obtain ⟨h0, h1⟩ := h ε m d q hε0 hε1 hm hd hq
  exact ⟨h0, h1.trans (errSum_le_errShape le_rfl hε0 (one_le_md_real hm hd))⟩

end ErrSmall

/-! ## The class is not trivial

A guard on the definition, since everything else rests on it: a positive constant is not small.
At `ε = 0`, `m = 1` the shape is `a d^a (q^{-b} + 2^{-bd})`, and taking first `d` and then `q`
large makes it as small as desired. -/

open Filter Topology in
/-- **The constant `1` is not small.** -/
theorem not_errSmall_one : ¬ ErrSmall fun _ _ _ _ => 1 := by
  rintro ⟨a, b, ha, hb0, -, h⟩
  have hl : 0 < b * Real.log 2 := mul_pos hb0 (Real.log_pos (by norm_num))
  -- first `d`: the polynomial prefactor against the exponential term
  obtain ⟨d, hd1, hd⟩ : ∃ d : ℕ, 1 ≤ d ∧
      a * ((d : ℝ) ^ a * Real.exp (-(b * Real.log 2) * d)) < 1 / 2 := by
    have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a _ hl).const_mul a).comp
      tendsto_natCast_atTop_atTop
    rw [mul_zero] at ht
    obtain ⟨N, hN⟩ :=
      eventually_atTop.mp (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    exact ⟨max N 1, le_max_right _ _, hN _ (le_max_left _ _)⟩
  -- then `q`
  obtain ⟨q, hq2, hq⟩ : ∃ q : ℕ, 2 ≤ q ∧ a * (d : ℝ) ^ a * (q : ℝ) ^ (-b) < 1 / 2 := by
    have ht := ((tendsto_rpow_neg_atTop hb0).const_mul (a * (d : ℝ) ^ a)).comp
      tendsto_natCast_atTop_atTop
    rw [mul_zero] at ht
    obtain ⟨N, hN⟩ :=
      eventually_atTop.mp (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    exact ⟨max N 2, le_max_right _ _, hN _ (le_max_left _ _)⟩
  have h1 := (h 0 1 d q le_rfl zero_le_one le_rfl hd1 hq2).2
  have h2 : (2 : ℝ) ^ (-(b * ((1 : ℕ) : ℝ) * d)) = Real.exp (-(b * Real.log 2) * d) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1
    push_cast
    ring
  rw [errShape, h2, Real.zero_rpow hb0.ne', Nat.cast_one, one_mul] at h1
  have : a * (d : ℝ) ^ a * (0 + (q : ℝ) ^ (-b) + Real.exp (-(b * Real.log 2) * d))
      = a * (d : ℝ) ^ a * (q : ℝ) ^ (-b)
        + a * ((d : ℝ) ^ a * Real.exp (-(b * Real.log 2) * d)) := by
    ring
  linarith

/-! ## The base cases -/

/-- **`ε` is small**: `ε ≤ ε^{1/2}` on `[0, 1]`. -/
theorem errSmall_eps : ErrSmall fun ε _ _ _ => ε := by
  refine ErrSmall.of_le_errSum (b := 1 / 2) (by norm_num) (by norm_num)
    fun ε m d q hε0 hε1 _ _ _ => ⟨hε0, ?_⟩
  have h1 : ε ≤ ε ^ (1 / 2 : ℝ) := by
    calc ε = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
      _ ≤ ε ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' hε0 hε1 (by norm_num) (by norm_num)
  have h2 : 0 ≤ (q : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h3 : 0 ≤ (2 : ℝ) ^ (-(1 / 2 * (m : ℝ) * d)) := Real.rpow_nonneg (by norm_num) _
  unfold errSum
  linarith

/-- **`√ε` is small.** -/
theorem errSmall_sqrt_eps : ErrSmall fun ε _ _ _ => Real.sqrt ε := errSmall_eps.sqrt

/-- **`q^{-B}` is small** for every `B > 0`. -/
theorem errSmall_q_rpow_neg {B : ℝ} (hB : 0 < B) : ErrSmall fun _ _ _ q => (q : ℝ) ^ (-B) := by
  have hb0 : 0 < min B (1 / 2) := lt_min hB (by norm_num)
  refine ErrSmall.of_le_errSum (b := min B (1 / 2)) hb0 ((min_le_right _ _).trans_lt (by norm_num))
    fun ε m d q hε0 _ _ _ hq => ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _, ?_⟩
  have h1 : (q : ℝ) ^ (-B) ≤ (q : ℝ) ^ (-min B (1 / 2)) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_q_real hq) (by linarith [min_le_left B (1 / 2)])
  have h2 : 0 ≤ ε ^ min B (1 / 2) := Real.rpow_nonneg hε0 _
  have h3 : 0 ≤ (2 : ℝ) ^ (-(min B (1 / 2) * (m : ℝ) * d)) := Real.rpow_nonneg (by norm_num) _
  unfold errSum
  linarith

/-- **`1/q` is small.** -/
theorem errSmall_inv_q : ErrSmall fun _ _ _ q => (q : ℝ)⁻¹ :=
  (errSmall_q_rpow_neg zero_lt_one).congr fun _ _ _ q _ _ _ _ _ => by
    rw [Real.rpow_neg_one]

/-- **`2^{-Bmd}` is small** for every `B > 0`. -/
theorem errSmall_two_rpow_neg {B : ℝ} (hB : 0 < B) :
    ErrSmall fun _ m d _ => (2 : ℝ) ^ (-(B * m * d)) := by
  have hb0 : 0 < min B (1 / 2) := lt_min hB (by norm_num)
  refine ErrSmall.of_le_errSum (b := min B (1 / 2)) hb0 ((min_le_right _ _).trans_lt (by norm_num))
    fun ε m d q hε0 _ _ _ _ => ⟨Real.rpow_nonneg (by norm_num) _, ?_⟩
  have hmd : 0 ≤ (m : ℝ) * d := by positivity
  have h1 : (2 : ℝ) ^ (-(B * m * d)) ≤ (2 : ℝ) ^ (-(min B (1 / 2) * m * d)) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : min B (1 / 2) * m * d ≤ B * m * d := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) hmd
    linarith
  have h2 : 0 ≤ ε ^ min B (1 / 2) := Real.rpow_nonneg hε0 _
  have h3 : 0 ≤ (q : ℝ) ^ (-min B (1 / 2)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  unfold errSum
  linarith

/-- **`md/q` is small**: the collision probability of an axis-parallel line. -/
theorem errSmall_md_div_q : ErrSmall fun _ m d q => (m : ℝ) * d / q :=
  errSmall_inv_q.md_mul.congr fun _ _ _ _ _ _ _ _ _ => by rw [div_eq_mul_inv]

/-- **`c/q` is small** for every `c ≥ 0`. -/
theorem errSmall_const_div_q {c : ℝ} (hc : 0 ≤ c) : ErrSmall fun _ _ _ q => c / q :=
  (errSmall_inv_q.const_mul hc).congr fun _ _ _ _ _ _ _ _ _ => by rw [div_eq_mul_inv]

namespace ErrSmall

variable {f g : ℝ → ℕ → ℕ → ℕ → ℝ}

/-- **The prefactor `m²`**, which `δ_GS` carries: `m² ≤ (md)²`. -/
theorem m_mul_m_mul (hf : ErrSmall f) : ErrSmall fun ε m d q => (m : ℝ) * m * f ε m d q := by
  refine hf.md_mul.md_mul.mono fun ε m d q hε0 hε1 hm hd hq => ?_
  have hf0 := hf.nonneg hε0 hε1 hm hd hq
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (m : ℝ) ≤ m * d := by nlinarith
  have h2 : (m : ℝ) * m ≤ m * d * (m * d) := by nlinarith
  refine ⟨by positivity, ?_⟩
  calc (m : ℝ) * m * f ε m d q ≤ m * d * (m * d) * f ε m d q :=
        mul_le_mul_of_nonneg_right h2 hf0
    _ = m * d * (m * d * f ε m d q) := by ring

end ErrSmall

/-! ## The chain -/

/-- `δ_Q`, the error of `lem:qld-combined-points`. -/
theorem errSmall_deltaQ : ErrSmall fun ε _ _ _ => deltaQ ε := by
  unfold deltaQ
  exact (((errSmall_eps.const_mul (by norm_num)).sqrt.const_mul (by norm_num)).add
    (errSmall_eps.const_mul (by norm_num)).sqrt).add (errSmall_eps.const_mul (by norm_num))

theorem errSmall_kappaPairs : ErrSmall fun ε _ _ _ => kappaPairs ε := by
  unfold kappaPairs
  exact (errSmall_deltaQ.const_mul (by norm_num)).add (errSmall_eps.const_mul (by norm_num))

theorem errSmall_deltaPairsD : ErrSmall fun ε _ _ _ => deltaPairsD ε := by
  unfold deltaPairsD
  exact ((errSmall_kappaPairs.const_mul (by norm_num)).const_mul (by norm_num)).add
    ((((errSmall_eps.const_mul (by norm_num)).const_mul (by norm_num)).add
      ((errSmall_eps.const_mul (by norm_num)).const_mul (by norm_num))).const_mul (by norm_num))

/-- `δ_P`, the error of `lem:qld-pairs-of-lines`, at any small collision probability. -/
theorem ErrSmall.deltaPairs_comp {g : ℝ → ℕ → ℕ → ℕ → ℝ} (hg : ErrSmall g) :
    ErrSmall fun ε m d q => deltaPairs ε (g ε m d q) := by
  unfold deltaPairs
  have hD := errSmall_deltaPairsD
  exact ((hD.div_const (by norm_num)).add (hD.div_const (by norm_num)).sqrt).add
    (((hD.const_mul (by norm_num)).add
      ((errSmall_eps.const_mul (by norm_num)).sqrt.const_mul (by norm_num))).add
        (hg.const_mul (by norm_num))).sqrt

/-- `δ_GS`, the padded strategy's failure in the seeded test (`lem:qld-global-success`). -/
theorem errSmall_deltaGS : ErrSmall fun ε m d q => deltaGS q m d ε := by
  unfold deltaGS
  have hP : ErrSmall fun ε m d q => deltaPairs ε ((m * d : ℝ) / q + (q : ℝ)⁻¹) :=
    (errSmall_md_div_q.add errSmall_inv_q).deltaPairs_comp
  have hL : ErrSmall fun _ m d q => ((m : ℝ) * d + 1) / q := by
    refine (errSmall_md_div_q.const_mul (c := 2) (by norm_num)).mono
      fun ε m d q hε0 hε1 hm hd hq => ⟨by positivity, ?_⟩
    have hmd := one_le_md_real hm hd
    have hq0 : (0 : ℝ) < q := by linarith [one_le_q_real hq]
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hq0]
    linarith
  exact ((hP.m_mul_m_mul.const_mul (by norm_num)).add
    (errSmall_deltaQ.const_mul (by norm_num))).add hL

/-- **`δ_sim` at `(q, 4m, d, 1)` is of the shape, with `4m` read as `m`**: `(4md)^A = 4^A (md)^A`,
and `2^{-B·4md} ≤ 2^{-Bmd}`. -/
theorem deltaSim_four_mul_le {q m d : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    Simul.deltaSim q (4 * m) d 1 x ≤ Simul.simA * 4 ^ Simul.simA * (((m : ℝ) * d) ^ Simul.simA *
      (x ^ clB + (q : ℝ) ^ (-clB) + (2 : ℝ) ^ (-(clB * m * d)))) := by
  have hA : 0 ≤ Simul.simA := by linarith [Simul.forty_le_simA]
  have hB := clB_pos
  have hmd : 0 ≤ (m : ℝ) * d := by positivity
  have hcast : ((d * (4 * m) * 1 : ℕ) : ℝ) = 4 * ((m : ℝ) * d) := by push_cast; ring
  have h2 : (2 : ℝ) ^ (-(clB * ((4 * m : ℕ) : ℝ) * d)) ≤ (2 : ℝ) ^ (-(clB * m * d)) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : clB * (m : ℝ) * d ≤ clB * ((4 * m : ℕ) : ℝ) * d := by
      push_cast
      nlinarith [mul_nonneg hB.le hmd]
    linarith
  have h0 : 0 ≤ x ^ clB + (q : ℝ) ^ (-clB) := by positivity
  unfold Simul.deltaSim
  rw [hcast, Real.mul_rpow (by norm_num) hmd]
  calc Simul.simA * (4 ^ Simul.simA * ((m : ℝ) * d) ^ Simul.simA)
        * (x ^ clB + (q : ℝ) ^ (-clB) + (2 : ℝ) ^ (-(clB * ((4 * m : ℕ) : ℝ) * d)))
      ≤ Simul.simA * (4 ^ Simul.simA * ((m : ℝ) * d) ^ Simul.simA)
        * (x ^ clB + (q : ℝ) ^ (-clB) + (2 : ℝ) ^ (-(clB * m * d))) := by gcongr
    _ = Simul.simA * 4 ^ Simul.simA * (((m : ℝ) * d) ^ Simul.simA *
      (x ^ clB + (q : ℝ) ^ (-clB) + (2 : ℝ) ^ (-(clB * m * d)))) := by ring

/-- **The seeded soundness theorem's error at `(q, 4m, d, 1)`, fed a small failure probability,
is small.** -/
theorem ErrSmall.deltaSim_comp {g : ℝ → ℕ → ℕ → ℕ → ℝ} (hg : ErrSmall g) :
    ErrSmall fun ε m d q => Simul.deltaSim q (4 * m) d 1 (g ε m d q) := by
  have hA : 0 ≤ Simul.simA := by linarith [Simul.forty_le_simA]
  have hR : ErrSmall fun ε m d q => Simul.simA * 4 ^ Simul.simA * (((m : ℝ) * d) ^ Simul.simA *
      (g ε m d q ^ clB + (q : ℝ) ^ (-clB) + (2 : ℝ) ^ (-(clB * m * d)))) :=
    ((((hg.rpow clB_pos clB_lt_one.le).add (errSmall_q_rpow_neg clB_pos)).add
      (errSmall_two_rpow_neg clB_pos)).mdpow_mul hA).const_mul (by positivity)
  refine hR.mono fun ε m d q hε0 hε1 hm hd hq => ?_
  have hx := hg.nonneg hε0 hε1 hm hd hq
  refine ⟨?_, deltaSim_four_mul_le hx⟩
  unfold Simul.deltaSim
  positivity

/-- `δ_ld`, the seeded soundness theorem's error on the padded strategy (`lem:qld-global-pvm`). -/
theorem errSmall_deltaLD : ErrSmall fun ε m d q => deltaLD q m d ε := by
  unfold deltaLD
  exact errSmall_deltaGS.deltaSim_comp

/-- `δ_S`, the error of `lem:qld-simultaneous`, at any small `GlobalPair` error. -/
theorem ErrSmall.deltaS_comp {g : ℝ → ℕ → ℕ → ℕ → ℝ} (hg : ErrSmall g) :
    ErrSmall fun ε m d q => deltaS q (g ε m d q) ε := by
  have hP : ErrSmall fun ε m d q => deltaProd (g ε m d q) ε := by
    unfold deltaProd
    exact (hg.const_mul (by norm_num)).add
      ((errSmall_eps.const_mul (by norm_num)).const_mul (by norm_num))
  unfold deltaS deltaSep
  exact ((hP.sqrt.const_mul (by norm_num)).add (errSmall_const_div_q (by norm_num))).add
    (hP.const_mul (by norm_num))

/-- **`δ_S` of the chain**: the error of the `MirrorSimul` that `exists_mirrorSimul` builds. -/
theorem errSmall_deltaS : ErrSmall fun ε m d q => deltaS q (deltaLD q m d ε) ε :=
  errSmall_deltaLD.deltaS_comp

/-- The constant of `lem:qld-pauli-selfcons`, at any small `MirrorSimul` error. -/
theorem ErrSmall.deltaSelfCons_comp {g : ℝ → ℕ → ℕ → ℕ → ℝ} (hg : ErrSmall g) :
    ErrSmall fun ε m d q => deltaSelfCons (g ε m d q) ε m d q := by
  unfold deltaSelfCons
  exact ((((hg.const_mul (by norm_num)).add (errSmall_eps.const_mul (by norm_num))).add
    ((errSmall_eps.const_mul (by norm_num)).sqrt.const_mul (by norm_num))).add
      errSmall_md_div_q).const_mul (by norm_num)

/-- **The constant of `lem:qld-pauli-selfcons` along the chain.** -/
theorem errSmall_deltaSelfCons :
    ErrSmall fun ε m d q => deltaSelfCons (deltaS q (deltaLD q m d ε) ε) ε m d q :=
  errSmall_deltaS.deltaSelfCons_comp

/-! ## Item 1 of `lem:qld-swap` -/

/-- **`2 - 2 √(1 - η) ≤ 2 η` for every `η ≥ 0`**, and it is nonnegative. For `η ≤ 1` because
`√t ≥ t` on `[0, 1]`; for `η > 1` because `Real.sqrt` of a negative number is `0`. -/
theorem two_sub_two_sqrt_one_sub {η : ℝ} (hη : 0 ≤ η) :
    0 ≤ 2 - 2 * Real.sqrt (1 - η) ∧ 2 - 2 * Real.sqrt (1 - η) ≤ 2 * η := by
  have h1 : Real.sqrt (1 - η) ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by rw [Real.sqrt_one]; linarith)
  have h2 : 1 - η ≤ Real.sqrt (1 - η) := by
    rcases le_or_gt (1 - η) 0 with h | h
    · exact h.trans (Real.sqrt_nonneg _)
    · have hs := Real.sq_sqrt h.le
      have hs0 := Real.sqrt_nonneg (1 - η)
      nlinarith
  constructor <;> linarith

/-- **Item 1's bound, at any small constant.** -/
theorem ErrSmall.itemOne_comp {g : ℝ → ℕ → ℕ → ℕ → ℝ} (hg : ErrSmall g) :
    ErrSmall fun ε m d q =>
      2 - 2 * Real.sqrt (1 - (2 * Real.sqrt (g ε m d q) + 2 * g ε m d q)) := by
  have hη : ErrSmall fun ε m d q => 2 * Real.sqrt (g ε m d q) + 2 * g ε m d q :=
    (hg.sqrt.const_mul (by norm_num)).add (hg.const_mul (by norm_num))
  exact (hη.const_mul (c := 2) (by norm_num)).mono fun ε m d q hε0 hε1 hm hd hq =>
    two_sub_two_sqrt_one_sub (hη.nonneg hε0 hε1 hm hd hq)

/-- **The quantity `η = 2 √X + 2 X` item 1 asks to be below one**, at the chain's `X`. -/
theorem errSmall_itemOneEta :
    ErrSmall fun ε m d q =>
      2 * Real.sqrt (deltaSelfCons (deltaS q (deltaLD q m d ε) ε) ε m d q)
        + 2 * deltaSelfCons (deltaS q (deltaLD q m d ε) ε) ε m d q :=
  (errSmall_deltaSelfCons.sqrt.const_mul (by norm_num)).add
    (errSmall_deltaSelfCons.const_mul (by norm_num))

/-- **Item 1 of `lem:qld-swap` has the error shape of `thm:qld`.** The bound
`MirrorSimul.exists_aux_close` gives on `‖endState - aux ⊗ EPR‖²`, at the `MirrorSimul` that
`exists_mirrorSimul` builds, is at most `a (md)^a (ε^b + q^{-b} + 2^{-bmd})` for universal
constants `a ≥ 1` and `0 < b < 1`. -/
theorem errSmall_swapItemOne :
    ErrSmall fun ε m d q =>
      2 - 2 * Real.sqrt (1 - (2 * Real.sqrt (deltaSelfCons (deltaS q (deltaLD q m d ε) ε) ε m d q)
        + 2 * deltaSelfCons (deltaS q (deltaLD q m d ε) ε) ε m d q)) :=
  errSmall_deltaSelfCons.itemOne_comp

/-- **The same for the distance itself**, rather than its square. -/
theorem errSmall_swapItemOne_sqrt :
    ErrSmall fun ε m d q =>
      Real.sqrt (2 - 2 * Real.sqrt (1 - (2 * Real.sqrt
        (deltaSelfCons (deltaS q (deltaLD q m d ε) ε) ε m d q)
          + 2 * deltaSelfCons (deltaS q (deltaLD q m d ε) ε) ε m d q))) :=
  errSmall_swapItemOne.sqrt

/-! ## Trivial bounds outside a regime

Two moves the proof of `thm:qld` makes on top of the chain: outside the regime where the chain
applies it takes the trivial bound, and it reads a failure probability `ε > 1` as `ε = 1`. -/

namespace ErrSmall

variable {f g h : ℝ → ℕ → ℕ → ℕ → ℝ}

/-- **A bounded error that is small wherever a small quantity is below one is small.** Where
`g ≥ 1` the trivial bound `C ≤ C g` is itself small. -/
theorem of_cases (hh : ErrSmall h) (hg : ErrSmall g) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ (ε : ℝ) (m d q : ℕ), 0 ≤ ε → ε ≤ 1 → 1 ≤ m → 1 ≤ d → 2 ≤ q →
      0 ≤ f ε m d q ∧ f ε m d q ≤ C ∧ (g ε m d q < 1 → f ε m d q ≤ h ε m d q)) :
    ErrSmall f := by
  refine (hh.add (hg.const_mul hC)).mono fun ε m d q hε0 hε1 hm hd hq => ?_
  obtain ⟨hf0, hfC, hfh⟩ := hf ε m d q hε0 hε1 hm hd hq
  have hh0 := hh.nonneg hε0 hε1 hm hd hq
  have hg0 := hg.nonneg hε0 hε1 hm hd hq
  refine ⟨hf0, ?_⟩
  rcases lt_or_ge (g ε m d q) 1 with hlt | hge
  · have := hfh hlt
    have : 0 ≤ C * g ε m d q := mul_nonneg hC hg0
    linarith
  · have : C ≤ C * g ε m d q := le_mul_of_one_le_right hC hge
    linarith

/-- **The regime `k m d ≤ q`.** A bounded error that is small wherever `k m d ≤ q` is small:
outside the regime `1 < k m d / q`, which is small. -/
theorem of_regime (hh : ErrSmall h) (k : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ (ε : ℝ) (m d q : ℕ), 0 ≤ ε → ε ≤ 1 → 1 ≤ m → 1 ≤ d → 2 ≤ q →
      0 ≤ f ε m d q ∧ f ε m d q ≤ C ∧ (k * m * d ≤ q → f ε m d q ≤ h ε m d q)) :
    ErrSmall f := by
  refine hh.of_cases (errSmall_md_div_q.const_mul (c := (k : ℝ)) (Nat.cast_nonneg _)) hC
    fun ε m d q hε0 hε1 hm hd hq => ?_
  obtain ⟨hf0, hfC, hfh⟩ := hf ε m d q hε0 hε1 hm hd hq
  refine ⟨hf0, hfC, fun hlt => hfh ?_⟩
  have hq0 : (0 : ℝ) < q := by linarith [one_le_q_real hq]
  rw [← mul_div_assoc, div_lt_one hq0] at hlt
  have : ((k * m * d : ℕ) : ℝ) < q := by push_cast; linarith
  exact_mod_cast this.le

end ErrSmall

/-- **The shape is monotone in `ε`**, so a bound at `min ε 1` is a bound at `ε`. -/
theorem errShape_mono_eps {a b ε ε' : ℝ} {m d q : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hε : 0 ≤ ε)
    (hεε : ε ≤ ε') : errShape a b ε m d q ≤ errShape a b ε' m d q := by
  rw [errShape_eq, errShape_eq]
  have : ε ^ b ≤ ε' ^ b := Real.rpow_le_rpow hε hεε hb
  have hX : 0 ≤ a * ((m : ℝ) * d) ^ a := by positivity
  unfold errSum
  gcongr

/-- **The bound at every `ε ≥ 0`**: a small error, evaluated at `min ε 1`, is below the shape at
`ε`. A strategy's failure probability is at most one, so `min ε 1` is as good a failure bound as
`ε`. -/
theorem ErrSmall.exists_le_min_one {f : ℝ → ℕ → ℕ → ℕ → ℝ} (hf : ErrSmall f) :
    ∃ a b : ℝ, 1 ≤ a ∧ 0 < b ∧ b < 1 ∧ ∀ (ε : ℝ) (m d q : ℕ), 0 ≤ ε → 1 ≤ m → 1 ≤ d → 2 ≤ q →
      0 ≤ f (min ε 1) m d q ∧ f (min ε 1) m d q ≤ errShape a b ε m d q := by
  obtain ⟨a, b, ha, hb0, hb1, hf⟩ := hf
  refine ⟨a, b, ha, hb0, hb1, fun ε m d q hε hm hd hq => ?_⟩
  obtain ⟨h0, h1⟩ := hf (min ε 1) m d q (le_min hε zero_le_one) (min_le_right _ _) hm hd hq
  exact ⟨h0, h1.trans (errShape_mono_eps (by linarith) hb0.le (le_min hε zero_le_one)
    (min_le_left _ _))⟩

end MIPRE.QLD

end
end

/- MIPRE.Background.QLD.QLDError -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The error of `thm:qld`, named once

Blueprint `lem:qld-error`, with `MIPRE/Background/QLD/ErrorShape.lean`.

`MirrorSimul.swap_isometry` (`MIPRE/Background/QLD/SwapItemTwo.lean`) closes the swap isometry
lemma `lem:qld-swap` for a legal projective strategy, at the `MirrorSimul` that
`exists_mirrorSimul` builds. Its two bounds, and the hypothesis it needs, are explicit expressions
in the chain's constants. What `thm:qld` asserts is one function of `(ε, m, d, q)`, of the closed
form `a (md)^a (ε^b + q^{-b} + 2^{-bmd})` (`errShape`). This file names that function, `qldErr`,
and proves it is of the closed form (`exists_qldErr_le`). The assembly of `thm:qld` then only has
to show that each of the theorem's two items is at most `qldErr`, for which `le_qldErr` is the
interface.

## The constants

Along the chain, with `q` standing for `Fintype.card F`:

* `qldDelta = δ_S(δ_ld)`, the error of the `MirrorSimul` that `exists_mirrorSimul` returns;
* `qldHlt = 2 √X + 2 X` at `X = deltaSelfCons qldDelta`, the quantity `swap_isometry` needs below
  one (its hypothesis `hlt`);
* `qldEta = etaItemOne qldDelta`, item 1's bound on the **squared** distance to the product state
  `|aux> ⊗ |EPR_q>^M`;
* `qldBound = deltaItemTwo qldDelta … qldEta + √qldEta`.

`qldBound` is chosen to dominate both items of the theorem at once. Item 1 of `thm:qld` bounds the
distance itself, not its square, so it costs `√qldEta` (`sqrt_qldEta_le_qldBound`). Item 2 is
item 2 of `lem:qld-swap` as it stands (`itemTwo_le_qldBound`): the swap isometry
(`MirrorSimul.swapPhi`) is a local isometry of the strategy's own model, and the measurements item 2
is about are the strategy's own, so nothing follows it. The matrix statement this replaces was about
an arbitrary POVM strategy, conjugated by an embedding of its space, and paid `8 √qldEta` for the
descent from its projective dilation to the POVM; a strategy in a model is projective, and that
descent is gone.

## Outside the regime

Two hypotheses stand between a strategy and `swap_isometry`: the regime `48 m d ≤ q`, which
`exists_mirrorSimul` needs (the paper's appendix works under `16 m d ≤ q`; the constant `48` is
where `lem:qld-global-separate` is formalized, `GlobalPair.one_sub_two_eta_ge`), and `qldHlt < 1`.
Where either fails, `thm:qld` takes a trivial bound: the distance between two unit vectors is at
most `2`, and the summed squared distance between two projective measurements on a unit vector is
at most `4` (`BipartiteModel.sum_stateSqNorm_sub_le_four`). The cap is `4`, the paper's bound on
the state-dependent distance between any two POVMs. So `qldErr` is `min qldBound 4` inside and `4` outside (`qldErr_of_regime`,
`qldErr_of_not`).

That this costs nothing is `ErrSmall.of_cases` at the small quantity `g = 48 md/q + qldHlt`: where
`g < 1` both hypotheses hold, since each summand is nonnegative; and where `g ≥ 1` the constant
`4` is at most `4 g`, which is itself of the shape. This is the paper's own move in the proof of
`thm:pauli-appendix` --- enlarge `a` until the shape exceeds the trivial bound outside the
regime --- written as a closure property rather than a choice of `a`. The `min … 4` inside is what
makes `qldErr` bounded everywhere, which `of_cases` needs.

## Why every link is small

`qldDelta` is `errSmall_deltaS`, `qldHlt` is `errSmall_itemOneEta` and `qldEta` is
`errSmall_swapItemOne`, all from `MIPRE/Background/QLD/ErrorShape.lean`. The two constants of item 2
join by the same combinators: `deltaLegs δ` is linear in `δ`, `ε`, `√(688 ε)` and `md/q`
(`ErrSmall.deltaLegs_comp`), and `deltaItemTwo` is linear in `deltaLegs`, `md/q` and `√η`
(`ErrSmall.deltaItemTwo_comp`). Nonnegativity, which the assembly needs at every `ε ≥ 0` and not
only on `[0, 1]`, is proved directly (`qldDelta_nonneg`, `qldHlt_nonneg`, `qldEta_nonneg`, ...).
-/

noncomputable section

namespace MIPRE.QLD

open MIPRE.LIDT

/-! ## The constants -/

/-- **`δ` of the `MirrorSimul` the chain builds**: `δ_S` at the `GlobalPair` error `δ_ld`, as
`exists_mirrorSimul` returns it. -/
def qldDelta (ε : ℝ) (m d q : ℕ) : ℝ := deltaS q (deltaLD q m d ε) ε

/-- **The quantity `swap_isometry` needs below one** (its hypothesis `hlt`): `2 √X + 2 X` at
`X = deltaSelfCons qldDelta`. -/
def qldHlt (ε : ℝ) (m d q : ℕ) : ℝ :=
  2 * Real.sqrt (deltaSelfCons (qldDelta ε m d q) ε m d q)
    + 2 * deltaSelfCons (qldDelta ε m d q) ε m d q

/-- **Item 1's bound on the squared distance** to `|aux> ⊗ |EPR_q>^M`, along the chain. -/
def qldEta (ε : ℝ) (m d q : ℕ) : ℝ := etaItemOne (qldDelta ε m d q) ε m d q

/-- **The bound on both items of `thm:qld` inside the regime**: item 2 of `lem:qld-swap` plus
`√η`, which dominates item 1's `√η` and item 2's `deltaItemTwo`. -/
def qldBound (ε : ℝ) (m d q : ℕ) : ℝ :=
  deltaItemTwo (qldDelta ε m d q) ε m d q (qldEta ε m d q) + Real.sqrt (qldEta ε m d q)

/-- **`δ_qld`, the error of `thm:qld`.** Inside the regime `48 m d ≤ q` where `swap_isometry`'s
hypothesis `qldHlt < 1` also holds, the chain's bound, capped at the trivial bound `4`; outside,
the trivial bound. -/
def qldErr (ε : ℝ) (m d q : ℕ) : ℝ :=
  if 48 * m * d ≤ q ∧ qldHlt ε m d q < 1 then min (qldBound ε m d q) 4 else 4

theorem qldDelta_eq (ε : ℝ) (m d q : ℕ) : qldDelta ε m d q = deltaS q (deltaLD q m d ε) ε := rfl

theorem qldHlt_eq (ε : ℝ) (m d q : ℕ) :
    qldHlt ε m d q = 2 * Real.sqrt (deltaSelfCons (qldDelta ε m d q) ε m d q)
      + 2 * deltaSelfCons (qldDelta ε m d q) ε m d q := rfl

theorem qldEta_eq (ε : ℝ) (m d q : ℕ) :
    qldEta ε m d q = etaItemOne (qldDelta ε m d q) ε m d q := rfl

/-! ## Nonnegativity, at every `ε ≥ 0` -/

section Nonneg

variable {ε : ℝ}

theorem deltaLD_nonneg {q m d : ℕ} (hε : 0 ≤ ε) : 0 ≤ deltaLD q m d ε := by
  have hx := deltaGS_nonneg (q := q) (m := m) (d := d) hε
  have hA : 0 ≤ Simul.simA := by linarith [Simul.forty_le_simA]
  unfold deltaLD Simul.deltaSim
  positivity

theorem deltaS_nonneg {q : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) : 0 ≤ deltaS q δ ε := by
  unfold deltaS deltaSep deltaProd
  positivity

theorem qldDelta_nonneg (hε : 0 ≤ ε) (m d q : ℕ) : 0 ≤ qldDelta ε m d q :=
  deltaS_nonneg (deltaLD_nonneg hε) hε

theorem qldHlt_nonneg (hε : 0 ≤ ε) (m d q : ℕ) : 0 ≤ qldHlt ε m d q := by
  have h := deltaSelfCons_nonneg (qldDelta_nonneg hε m d q) hε m d q
  rw [qldHlt_eq]
  positivity

/-- **Item 1's bound is nonnegative, and at most twice `qldHlt`** (`two_sub_two_sqrt_one_sub`). -/
theorem qldEta_nonneg (hε : 0 ≤ ε) (m d q : ℕ) : 0 ≤ qldEta ε m d q :=
  (two_sub_two_sqrt_one_sub (qldHlt_nonneg hε m d q)).1

theorem qldEta_le_two_mul_qldHlt (hε : 0 ≤ ε) (m d q : ℕ) :
    qldEta ε m d q ≤ 2 * qldHlt ε m d q :=
  (two_sub_two_sqrt_one_sub (qldHlt_nonneg hε m d q)).2

theorem deltaLegs_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (m d q : ℕ) :
    0 ≤ deltaLegs δ ε m d q := by
  unfold deltaLegs
  positivity

theorem deltaItemTwo_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (m d q : ℕ) (η : ℝ) :
    0 ≤ deltaItemTwo δ ε m d q η := by
  have h := deltaLegs_nonneg hδ hε m d q
  unfold deltaItemTwo
  positivity

/-- Item 2's bound of `lem:qld-swap`, along the chain, is nonnegative. -/
theorem qldItemTwo_nonneg (hε : 0 ≤ ε) (m d q : ℕ) :
    0 ≤ deltaItemTwo (qldDelta ε m d q) ε m d q (qldEta ε m d q) :=
  deltaItemTwo_nonneg (qldDelta_nonneg hε m d q) hε m d q _

theorem qldBound_nonneg (hε : 0 ≤ ε) (m d q : ℕ) : 0 ≤ qldBound ε m d q := by
  have h := qldItemTwo_nonneg hε m d q
  unfold qldBound
  positivity

end Nonneg

/-! ## `qldBound` dominates both items -/

section Bound

variable {ε : ℝ}

/-- **Item 1 of `thm:qld`**: the distance itself, the square root of item 1's bound, is at most
`qldBound`. -/
theorem sqrt_qldEta_le_qldBound (hε : 0 ≤ ε) (m d q : ℕ) :
    Real.sqrt (qldEta ε m d q) ≤ qldBound ε m d q := by
  have h := qldItemTwo_nonneg hε m d q
  have hs := Real.sqrt_nonneg (qldEta ε m d q)
  unfold qldBound
  linarith

/-- **Item 2 of `thm:qld`**: item 2 of `lem:qld-swap` is at most `qldBound`. -/
theorem itemTwo_le_qldBound (ε : ℝ) (m d q : ℕ) :
    deltaItemTwo (qldDelta ε m d q) ε m d q (qldEta ε m d q) ≤ qldBound ε m d q := by
  have hs := Real.sqrt_nonneg (qldEta ε m d q)
  unfold qldBound
  linarith

end Bound

/-! ## `qldErr`: the chain inside the regime, the trivial bound outside -/

section Err

variable {ε : ℝ} {m d q : ℕ}

/-- **Outside the regime, the trivial bound.** -/
theorem qldErr_of_not (h : ¬ (48 * m * d ≤ q ∧ qldHlt ε m d q < 1)) : qldErr ε m d q = 4 :=
  if_neg h

/-- **Inside the regime, the chain's bound, capped at the trivial one.** -/
theorem qldErr_of_regime (hq : 48 * m * d ≤ q) (hlt : qldHlt ε m d q < 1) :
    qldErr ε m d q = min (qldBound ε m d q) 4 :=
  if_pos ⟨hq, hlt⟩

theorem qldErr_le_four : qldErr ε m d q ≤ 4 := by
  unfold qldErr
  split_ifs
  · exact min_le_right _ _
  · exact le_rfl

theorem qldErr_le_qldBound (hq : 48 * m * d ≤ q) (hlt : qldHlt ε m d q < 1) :
    qldErr ε m d q ≤ qldBound ε m d q := by
  rw [qldErr_of_regime hq hlt]
  exact min_le_left _ _

theorem qldErr_nonneg (hε : 0 ≤ ε) : 0 ≤ qldErr ε m d q := by
  have h := qldBound_nonneg hε m d q
  unfold qldErr
  split_ifs
  · exact le_min h (by norm_num)
  · norm_num

/-- **The interface for the assembly of `thm:qld`.** A quantity that is at most the trivial bound
`4`, and at most `qldBound` wherever the chain applies, is at most `qldErr`. -/
theorem le_qldErr {x : ℝ} (h4 : x ≤ 4)
    (hB : 48 * m * d ≤ q → qldHlt ε m d q < 1 → x ≤ qldBound ε m d q) : x ≤ qldErr ε m d q := by
  by_cases h : 48 * m * d ≤ q ∧ qldHlt ε m d q < 1
  · rw [qldErr_of_regime h.1 h.2]
    exact le_min (hB h.1 h.2) h4
  · rw [qldErr_of_not h]
    exact h4

end Err

/-! ## Every link is small -/

namespace ErrSmall

variable {g η : ℝ → ℕ → ℕ → ℕ → ℝ}

/-- **The legs of `eq:qld-unitary-5`, at any small `MirrorSimul` error**: `deltaLegs` is linear in
`δ`, `ε`, `√(688 ε)` and `md/q`. -/
theorem deltaLegs_comp (hg : ErrSmall g) :
    ErrSmall fun ε m d q => deltaLegs (g ε m d q) ε m d q := by
  unfold deltaLegs
  exact (hg.add (((hg.add (errSmall_eps.const_mul (by norm_num)).sqrt).add
    errSmall_md_div_q).const_mul (by norm_num))).add (errSmall_eps.const_mul (by norm_num))

/-- **Item 2's bound of `lem:qld-swap`, at any small `MirrorSimul` error and item-1 bound.** -/
theorem deltaItemTwo_comp (hg : ErrSmall g) (hη : ErrSmall η) :
    ErrSmall fun ε m d q => deltaItemTwo (g ε m d q) ε m d q (η ε m d q) := by
  unfold deltaItemTwo
  exact (((hg.deltaLegs_comp.const_mul (by norm_num)).add errSmall_md_div_q).add
    (hη.sqrt.const_mul (by norm_num))).const_mul (by norm_num)

end ErrSmall

theorem errSmall_qldDelta : ErrSmall qldDelta := errSmall_deltaS

theorem errSmall_qldHlt : ErrSmall qldHlt := errSmall_itemOneEta

/-- **Item 1's bound, along the chain, is of the shape of `thm:qld`.** -/
theorem errSmall_qldEta : ErrSmall qldEta := errSmall_swapItemOne

theorem errSmall_deltaLegs : ErrSmall fun ε m d q => deltaLegs (qldDelta ε m d q) ε m d q :=
  errSmall_qldDelta.deltaLegs_comp

/-- **Item 2's bound, along the chain, is of the shape of `thm:qld`.** -/
theorem errSmall_deltaItemTwo :
    ErrSmall fun ε m d q => deltaItemTwo (qldDelta ε m d q) ε m d q (qldEta ε m d q) :=
  errSmall_qldDelta.deltaItemTwo_comp errSmall_qldEta

theorem errSmall_qldBound : ErrSmall qldBound :=
  (errSmall_deltaItemTwo.add errSmall_qldEta.sqrt).congr fun _ _ _ _ _ _ _ _ _ => rfl

/-- **`δ_qld` is of the shape of `thm:qld`.** `ErrSmall.of_cases` at `g = 48 md/q + qldHlt`:
where `g < 1` both summands are below one, so the chain applies and `qldErr ≤ qldBound`; and
`qldErr ≤ 4` everywhere. -/
theorem errSmall_qldErr : ErrSmall qldErr := by
  refine errSmall_qldBound.of_cases
    ((errSmall_md_div_q.const_mul (c := 48) (by norm_num)).add errSmall_qldHlt) (C := 4)
    (by norm_num) fun ε m d q hε0 _ _ _ hq => ⟨qldErr_nonneg hε0, qldErr_le_four, fun hlt => ?_⟩
  have hlt' : 48 * ((m : ℝ) * d / q) + qldHlt ε m d q < 1 := hlt
  have hH := qldHlt_nonneg hε0 m d q
  have hq0 : (0 : ℝ) < q := by linarith [one_le_q_real hq]
  have hmd0 : 0 ≤ 48 * ((m : ℝ) * d / q) := by positivity
  have hmd : 48 * ((m : ℝ) * d / q) < 1 := by linarith
  rw [← mul_div_assoc, div_lt_one hq0] at hmd
  have hreg : 48 * m * d ≤ q := by
    have : ((48 * m * d : ℕ) : ℝ) < q := by push_cast; linarith
    exact_mod_cast this.le
  exact qldErr_le_qldBound hreg (by linarith)

/-- **`thm:qld`'s error, in closed form.** There are universal constants `a ≥ 1` and `0 < b < 1`
such that, for every `ε ≥ 0`, `m, d ≥ 1` and `q ≥ 2`, the error `qldErr` at the failure
probability `min ε 1` is at most `a (md)^a (ε^b + q^{-b} + 2^{-bmd})`. A strategy's failure
probability is at most one, so `min ε 1` is as good a failure bound as `ε`. -/
theorem exists_qldErr_le :
    ∃ a b : ℝ, 1 ≤ a ∧ 0 < b ∧ b < 1 ∧ ∀ (ε : ℝ) (m d q : ℕ), 0 ≤ ε → 1 ≤ m → 1 ≤ d → 2 ≤ q →
      qldErr (min ε 1) m d q ≤ errShape a b ε m d q := by
  obtain ⟨a, b, ha, hb0, hb1, h⟩ := errSmall_qldErr.exists_le_min_one
  exact ⟨a, b, ha, hb0, hb1, fun ε m d q hε hm hd hq => (h ε m d q hε hm hd hq).2⟩

end MIPRE.QLD

end

end

/- MIPRE.Background.QLD.ModelSoundness -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/






section

/-!
# The Pauli basis test in a bipartite model

Phase 4 of `planning/mipco-track.md`. Introspection's soundness uses one fact about the Pauli
basis test, its soundness `thm:qld`, and uses it only through its conclusion: a local isometry
into the EPR register and an ancilla, the state carried near `|EPR⟩ ⊗ |aux⟩`, and each player's
Pauli measurements carried near the honest ones. This file states that conclusion for a projective
strategy in a bipartite model, as the property `QLD.SoundIn ω M` of the model, at the error
`qldErr` of `thm:qld`:

* **the ancilla** is a bipartite model `N` on a Hilbert space of `Type`, with ordered, proper
  algebras (`QLD.AncillaModel`), in place of the ancilla spaces `H_A`, `H_B` and the state
  `|aux⟩`;
* **the local isometries** are one local isometry of models (`BipartiteModel.LocalIsometry`) from
  `M` into `N` with the EPR register `Anc F m` adjoined (`BipartiteModel.reg`), in place of
  `V_A ⊗ V_B`; the players' operators move by its homomorphisms, as `X ↦ V_A X V_Aᴴ` does;
* **the errors** are the distance of the transported state to the state of the register model,
  and each player's summed squared state norms of the transported Pauli measurements minus the
  honest projectors `smulKron 1 (proj (weylOf W) h)` (`QLD.Extraction`);
* **the value model** `ω` dominates the POVM strategies of the ancilla model
  (`ValueModel.DominatesPOVM`): the strategy introspection extracts lives there, and its value
  has to count in `ω`.

**`thm:qld` is `SoundIn`** in every model in which the seeded low individual degree test is
sound, in every extension by a unit vector, and whose extensions the value model dominates
(`QLD.soundIn_of_lidt`, `MIPRE/Background/QLD/Soundness.lean`, Phase 5 of the plan). Its
tensor-product instance (`QLD.soundIn_tensor`) is the one the main theorem uses, through
introspection. **Its commuting-operator form** (`QLD.SoundCo`: the test is sound in the model of
every commuting-operator strategy, with `ω_co`) is the hypothesis on the Pauli basis test of
`MIPRE.mipco_eq_core_of_stages`, and follows from the seeded test's (`QLD.soundCo_of_lidt`).

The constants of `thm:qld` in closed form (`exists_qldErr_le`) are a fact about the function
`qldErr` alone, so the hypothesis at `qldErr` gives the introspection compiler's constants in any
model.
-/

noncomputable section

namespace MIPRE.QLD

open Finset Matrix Weyl BipartiteModel
open scoped Kronecker ComplexOrder MatrixOrder

/-! ## The ancilla -/

/-- **An ancilla model**: a bipartite model on a Hilbert space of `Type`, with ordered, proper
algebras compatible with the scalars (`StarModule ℂ`, which register measurements need) and a unit
state, packed with its algebras. -/
structure AncillaModel where
  /-- The algebra represented on the Hilbert space. -/
  𝒞 : Type
  /-- The first player's algebra. -/
  𝒜 : Type
  /-- The second player's algebra. -/
  ℬ : Type
  [instRing𝒞 : Ring 𝒞]
  [instStarRing𝒞 : StarRing 𝒞]
  [instAlgebra𝒞 : Algebra ℂ 𝒞]
  [instRing𝒜 : Ring 𝒜]
  [instStarRing𝒜 : StarRing 𝒜]
  [instAlgebra𝒜 : Algebra ℂ 𝒜]
  [instStarModule𝒜 : StarModule ℂ 𝒜]
  [instPartialOrder𝒜 : PartialOrder 𝒜]
  [instStarOrderedRing𝒜 : StarOrderedRing 𝒜]
  [instStarProper𝒜 : StarProper 𝒜]
  [instRingℬ : Ring ℬ]
  [instStarRingℬ : StarRing ℬ]
  [instAlgebraℬ : Algebra ℂ ℬ]
  [instStarModuleℬ : StarModule ℂ ℬ]
  [instPartialOrderℬ : PartialOrder ℬ]
  [instStarOrderedRingℬ : StarOrderedRing ℬ]
  [instStarProperℬ : StarProper ℬ]
  /-- The model. -/
  N : BipartiteModel.{0} 𝒞 𝒜 ℬ
  /-- Its state is a unit vector. -/
  unit : ‖N.ψ‖ = 1

attribute [instance] AncillaModel.instRing𝒞 AncillaModel.instStarRing𝒞 AncillaModel.instAlgebra𝒞
  AncillaModel.instRing𝒜 AncillaModel.instStarRing𝒜 AncillaModel.instAlgebra𝒜
  AncillaModel.instStarModule𝒜 AncillaModel.instPartialOrder𝒜 AncillaModel.instStarOrderedRing𝒜
  AncillaModel.instStarProper𝒜 AncillaModel.instRingℬ AncillaModel.instStarRingℬ
  AncillaModel.instAlgebraℬ AncillaModel.instStarModuleℬ AncillaModel.instPartialOrderℬ AncillaModel.instStarOrderedRingℬ AncillaModel.instStarProperℬ

/-- **A bipartite model as an ancilla model**: a model on a Hilbert space of `Type`, with ordered,
proper algebras compatible with the scalars, in a unit state. -/
abbrev AncillaModel.of {𝒞 𝒜 ℬ : Type} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
    [Algebra ℂ 𝒜] [StarModule ℂ 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜] [Ring ℬ]
    [StarRing ℬ] [Algebra ℂ ℬ] [StarModule ℂ ℬ] [PartialOrder ℬ] [StarOrderedRing ℬ] [StarProper ℬ]
    (N : BipartiteModel.{0} 𝒞 𝒜 ℬ) (h : ‖N.ψ‖ = 1) : AncillaModel where
  𝒞 := 𝒞
  𝒜 := 𝒜
  ℬ := ℬ
  N := N
  unit := h

/-! ## The conclusion of the Pauli basis test in a model -/

section Extraction

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m]

/-- **The conclusion of the Pauli basis test** for a projective strategy `S` in the model `M`, at
error `δ`: an ancilla model `N` and a local isometry of `M` into `N` with the EPR register
`Anc F m` adjoined, carrying the state of `M` within `δ` of the state of the register model, and
carrying each player's coarse `(Pauli, W)` measurement within `δ` of the honest projectors on the
player's register, in summed squared state norm. -/
structure Extraction (M : BipartiteModel 𝒞 𝒜 ℬ) (hm : m ∣ Fintype.card F)
    (S : M.ProjStrat (qldGame (d := d) hm)) (δ : ℝ) where
  /-- The ancilla model. -/
  N : AncillaModel
  /-- The local isometry into the ancilla model with the EPR register adjoined. -/
  Φ : LocalIsometry M (N.N.reg (Anc F m))
  /-- The transported state is near `|EPR⟩ ⊗ ψ_N`. -/
  state_error : ‖Φ.W M.ψ - (N.N.reg (Anc F m)).ψ‖ ≤ δ
  /-- The first player's transported Pauli measurements are near the honest ones. -/
  alice_error : ∀ W : Bas, ∑ h : Anc F m, (N.N.reg (Anc F m)).stateSqNorm
    (Φ.ΦA (((S.PA (.pauli W)).map rdPauliVec).op h) - smulKron 1 (proj (weylOf W) h)) ≤ δ
  /-- The second player's transported Pauli measurements are near the honest ones. -/
  bob_error : ∀ W : Bas, ∑ h : Anc F m, (N.N.reg (Anc F m)).swap.stateSqNorm
    (Φ.ΦB (((S.PB (.pauli W)).map rdPauliVec).op h) - smulKron 1 (proj (weylOf W) h)) ≤ δ

/-- Increasing the error bound keeps the extraction. -/
def Extraction.mono {M : BipartiteModel 𝒞 𝒜 ℬ} {hm : m ∣ Fintype.card F}
    {S : M.ProjStrat (qldGame (d := d) hm)} {δ δ' : ℝ} (E : Extraction M hm S δ) (h : δ ≤ δ') :
    Extraction M hm S δ' where
  N := E.N
  Φ := E.Φ
  state_error := E.state_error.trans h
  alice_error W := (E.alice_error W).trans h
  bob_error W := (E.bob_error W).trans h

end Extraction

/-! ## Soundness in a model -/

/-- **The Pauli basis test is sound in the bipartite model `M`** (`def:qld-sound-in`), with the
value model `ω`: for every admissible `(q, m, d)`, a projective strategy in `M` failing the test
with probability at most `ε` has an extraction at error `qldErr ε m d q` whose ancilla model `ω`
dominates. -/
def SoundIn {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
    [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
    [PartialOrder ℬ] [StarOrderedRing ℬ] (ω : ValueModel) (M : BipartiteModel 𝒞 𝒜 ℬ) : Prop :=
  ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ} [NeZero m]
    (hm : m ∣ Fintype.card F), 1 ≤ d →
    ∀ (S : M.ProjStrat (qldGame (d := d) hm)) {ε : ℝ}, 0 ≤ ε → 1 - S.value ≤ ε →
      ∃ E : Extraction M hm S (qldErr ε m d (Fintype.card F)), ω.DominatesPOVM E.N.N

/-! ## The commuting-operator model -/

/-- **The Pauli basis test is sound in the commuting-operator model** (`def:qld-sound-in`): in the
model of every commuting-operator strategy, with `ω_co`. It is the hypothesis on the Pauli basis
test of `MIPRE.mipco_eq_core_of_stages`, and follows from the soundness of the seeded test in the
commuting-operator model (`QLD.soundCo_of_lidt`, Phase 5 of `planning/mipco-track.md`). -/
def SoundCo : Prop :=
  ∀ {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (S : CommutingOperatorStrategy X Y A B), SoundIn .commuting S.toModel

/-! ## Values approached in models where the test is sound -/

/-- **The value model is approached by projective strategies in models where the Pauli basis test
is sound**: below the value of a game, and above `0`, lies the value of a projective strategy for
it in a bipartite model on a Hilbert space of `Type` in which the test is sound with `ω`.
Introspection applies the test inside the model of such a strategy. `val*` has it through the
tensor-product models of tensor-product strategies (`approxSoundIn_tensor`, in
`MIPRE/Background/QLD/Soundness.lean`), and `ω_co` whenever the test is sound in the model of every
commuting-operator strategy (`approxSoundIn_commuting`). -/
def ApproxSoundIn (ω : ValueModel) : Prop :=
  ∀ {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] (G : Game X Y A B) {t : ℝ},
    0 ≤ t → t < ω.val G →
      ∃ (𝒞 𝒜 ℬ : Type) (_ : Ring 𝒞) (_ : StarRing 𝒞) (_ : Algebra ℂ 𝒞) (_ : Ring 𝒜)
        (_ : StarRing 𝒜) (_ : Algebra ℂ 𝒜) (_ : Ring ℬ) (_ : StarRing ℬ) (_ : Algebra ℂ ℬ)
        (_ : PartialOrder 𝒜) (_ : StarOrderedRing 𝒜) (_ : PartialOrder ℬ)
        (_ : StarOrderedRing ℬ) (M : BipartiteModel.{0} 𝒞 𝒜 ℬ),
        SoundIn ω M ∧ ∃ S : M.ProjStrat G, t < S.value

/-- **`ω_co` is approached in the models of commuting-operator strategies**
(`exists_projStrat_lt_commutingOperatorValue`), where the test is sound if it is sound in every
such model. -/
theorem approxSoundIn_commuting (h : SoundCo) : ApproxSoundIn .commuting := fun G t ht hv => by
  obtain ⟨S, R, hR⟩ := exists_projStrat_lt_commutingOperatorValue ht hv
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, S.toModel, h S, R, hR⟩

end MIPRE.QLD

end
end

/- MIPRE.Background.QLD.Soundness -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/







section

/-!
# `thm:qld`: soundness of the Pauli basis test, in a bipartite model

Phase 5 of `planning/mipco-track.md`. This file proves `thm:qld` for the projective strategies of
a bipartite model, in the form `QLD.SoundIn ω M` in which introspection takes it
(`MIPRE/Background/QLD/ModelSoundness.lean`), from two hypotheses on the model:

* **the seeded low individual degree test is sound** (`LIDT.Simul.SoundIn`) in every extension
  `M.expand e` of the model by a unit vector: stage 4 runs the seeded test on the padded strategy,
  which lives in such an extension (`exists_globalPair`);
* **the value model dominates** the POVM strategies of every model obtained from such an extension
  by replacing its state with a unit vector: the ancilla model the theorem produces is one, the
  extension by the padding registers in the auxiliary state of the swap isometry lemma.

The headline is `soundIn_of_lidt`. Its two instances are the two models the project needs.

* **`soundIn_tensor`**: in the tensor-product model of every state, with `val*`. An extension of
  a tensor-product model is the tensor-product model of the expanded vector
  (`BipartiteModel.tensorExpandIso`), in which the seeded test is sound
  (`LIDT.Simul.soundIn_expand_tensor`) and which `val*` dominates
  (`ValueModel.tensor_dominatesPOVM`). The main theorem uses it, through introspection
  (`approxSoundIn_tensor`).
* **`soundCo_of_lidt`**: in the model of every commuting-operator strategy, with `ω_co`, as soon as
  the seeded test is sound in the commuting-operator model (`LIDT.Simul.SoundCo`): an extension of
  a commuting-operator model is again one (`LIDT.Simul.SoundCo.expand`), and `ω_co` dominates
  every model in a unit state (`ValueModel.commuting_dominatesPOVM`). So the Pauli basis test adds
  no hypothesis to `MIP^co = coRE` (`MIPRE.mipco_eq_core_of_lidt`).

## The route

Inside the regime --- `48 m d ≤ q`, where the chain runs, and `qldHlt < 1`, where the swap
isometry lemma applies --- three steps (`exists_extraction_of_regime`).

1. **Legalize** (`legalStrat`). Sending each answer of the wrong format to the question's default
   makes the strategy legally supported, which stage 4 needs. It keeps the strategy projective,
   does not raise its failure probability (`one_sub_povmValue_legalizeStrat_le`), and does not
   change the cube data a Pauli answer carries (`rdPauliVec_legalize_pauli`), which is all the
   conclusion is about (`legalStrat_pauli_A`, `legalStrat_pauli_B`).
2. **Both cuts on one state** (`exists_mirrorSimul`): `lem:qld-global-pvm` at the strategy and at
   the strategy with the players exchanged, at one padding size.
3. **The swap isometry** (`MirrorSimul.swap_isometry`): a local isometry `swapPhi aux` of the
   model into the register model over the padded extension in an auxiliary unit state `aux`, with
   item 1 on the squared distance and item 2 for both players.

The extraction is that local isometry, with the padded extension in the state `aux` as its ancilla
model. Item 1 of `thm:qld` is the distance itself, at most `√qldEta`, and item 2 is the swap
lemma's: both are at most `qldBound`, and both are at most the trivial bound `4`
(`sum_stateSqNorm_alice_le_four`, `sum_stateSqNorm_bob_le_four`), so at most `qldErr`
(`le_qldErr`). Outside the regime `qldErr = 4`, and the model itself with the EPR register adjoined
inertly is an extraction at the trivial bound (`Extraction.trivial`).

## What changed from the matrix statement

The matrix `thm:qld` this replaces (`qld_soundness`, removed in Phase 5) was about an arbitrary
POVM strategy on finite-dimensional spaces. It dilated the strategy to a projective one, ran the
chain on the dilation, and carried item 2 back down to the original POVM through the agreement
with `τ^W` on the other half of the pair, at a cost of `8 √η`. Introspection, its one consumer,
applies it to projective strategies only, so the descent is gone, and with it the explicit
embedding of the original space and the register-first reading of the isometries. The error is
the same function `qldErr`, of the closed form `a (md)^a (ε^b + q^{-b} + 2^{-bmd})`
(`exists_qldErr_le`).

## What differs from the paper's statement

* The strategy is projective, in a bipartite model satisfying the two hypotheses, rather than a
  POVM strategy on a tensor product of finite-dimensional spaces.
* The regime is `48 m d ≤ q`, not `16 m d ≤ q`: `48` is where `lem:qld-global-separate` is
  formalized. The error absorbs the difference, as the paper's own `a ≥ 64` does.
* `m ≥ 1` is the instance `[NeZero m]`, which `qldGame` needs to be stated at all.
* The `(Pauli, W)` measurement is read as cube data through `rdPauliVec`, which reads an answer of
  the wrong format as `h = 0`. The paper assumes well-formatted answers; this is a relabelling of
  outcomes, not a restriction.
-/

noncomputable section

namespace MIPRE.BipartiteModel.LocalIsometry

variable {𝒞 𝒜 ℬ 𝒞' 𝒜' ℬ' : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [Ring 𝒞'] [StarRing 𝒞'] [Algebra ℂ 𝒞']
  [Ring 𝒜'] [StarRing 𝒜'] [Algebra ℂ 𝒜'] [Ring ℬ'] [StarRing ℬ'] [Algebra ℂ ℬ']
  {M : BipartiteModel 𝒞 𝒜 ℬ} {M' : BipartiteModel 𝒞' 𝒜' ℬ'}

/-- **A local isometry between the two models with their states replaced**: the same isometry and
homomorphisms, the states playing no part in a local isometry (`toWithState` replaces the target's
alone). -/
def withStates (Φ : LocalIsometry M M') (v : M.H) (w : M'.H) :
    LocalIsometry (M.withState v) (M'.withState w) where
  W := Φ.W
  ΦA := Φ.ΦA
  ΦB := Φ.ΦB
  intertwineA := Φ.intertwineA
  intertwineB := Φ.intertwineB

end MIPRE.BipartiteModel.LocalIsometry

namespace MIPRE.QLD

open Finset Matrix MIPRE MIPRE.LIDT MIPRE.Weyl MIPRE.Introspection BipartiteModel
open scoped Kronecker ComplexOrder MatrixOrder

/-! ## Legalizing the strategy -/

section Legal

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ}

omit [Fintype F] [DecidableEq F] in
/-- **Legalizing a `(Pauli, W)` answer does not change the cube data it reports**: an answer of
the wrong format reads as `0`, and so does the default. -/
theorem rdPauliVec_legalize_pauli (W : Bas) (a : Answer F m d) :
    rdPauliVec (legalize (.pauli W) a) = rdPauliVec a := by
  cases a <;> simp [legalize, Question.fmtOk, Question.defaultAns, rdPauliVec]

variable [Algebra (ZMod 2) F] [NeZero m]
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] {M : BipartiteModel 𝒞 𝒜 ℬ} {hm : m ∣ Fintype.card F}

/-- **The legalized strategy**: each measurement relabelled along `legalize`, which sends an
answer of the wrong format for the question to the question's default (`legalizeStrat`). A
coarse-graining of a projective strategy is projective. -/
def legalStrat (S : M.ProjStrat (qldGame (d := d) hm)) : M.ProjStrat (qldGame (d := d) hm) :=
  S.adapt (qldGame hm) id id legalize legalize

theorem legalStrat_PA (S : M.ProjStrat (qldGame (d := d) hm)) (q : Question F m) :
    (legalStrat S).PA q = legalizeStrat S.PA q := rfl

theorem legalStrat_PB (S : M.ProjStrat (qldGame (d := d) hm)) (q : Question F m) :
    (legalStrat S).PB q = legalizeStrat S.PB q := rfl

/-- **Legalizing does not raise the failure probability** (`one_sub_povmValue_legalizeStrat_le`). -/
theorem one_sub_value_legalStrat_le (S : M.ProjStrat (qldGame (d := d) hm)) {ε : ℝ}
    (hfail : 1 - S.value ≤ ε) : 1 - (legalStrat S).value ≤ ε :=
  one_sub_povmValue_legalizeStrat_le hm M S.PA S.PB hfail

theorem legalSupport_legalStrat_A (S : M.ProjStrat (qldGame (d := d) hm)) :
    LegalSupport (legalStrat S).PA :=
  legalSupport_legalizeStrat S.PA

theorem legalSupport_legalStrat_B (S : M.ProjStrat (qldGame (d := d) hm)) :
    LegalSupport (legalStrat S).PB :=
  legalSupport_legalizeStrat S.PB

/-- **The first player's coarse `(Pauli, W)` measurement is unchanged by legalizing.** -/
theorem legalStrat_pauli_A (S : M.ProjStrat (qldGame (d := d) hm)) (W : Bas) :
    ((legalStrat S).PA (.pauli W)).map rdPauliVec = (S.PA (.pauli W)).map rdPauliVec :=
  legalizeStrat_map S.PA _ rdPauliVec (rdPauliVec_legalize_pauli W)

/-- **The second player's coarse `(Pauli, W)` measurement is unchanged by legalizing.** -/
theorem legalStrat_pauli_B (S : M.ProjStrat (qldGame (d := d) hm)) (W : Bas) :
    ((legalStrat S).PB (.pauli W)).map rdPauliVec = (S.PB (.pauli W)).map rdPauliVec :=
  legalizeStrat_map S.PB _ rdPauliVec (rdPauliVec_legalize_pauli W)

end Legal

/-! ## The trivial bound -/

section Trivial

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m]
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] {M : BipartiteModel 𝒞 𝒜 ℬ}

omit [StarOrderedRing 𝒜] [PartialOrder ℬ] [StarOrderedRing ℬ] in
/-- **The first player's error of an extraction is at most `4`**, for a local isometry into the
register model of an ancilla model whose first homomorphism preserves the unit: the transported
Pauli measurement and the honest one are projective, on a unit vector
(`BipartiteModel.sum_stateSqNorm_sub_le_four`). -/
theorem sum_stateSqNorm_alice_le_four (N : AncillaModel) (Φ : LocalIsometry M (N.N.reg (Anc F m)))
    (hΦ : Φ.ΦA 1 = 1) {P : POVMIn (Anc F m) 𝒜} (hP : IsPVMIn P.op) (W : Bas) :
    ∑ h : Anc F m, (N.N.reg (Anc F m)).stateSqNorm
      (Φ.ΦA (P.op h) - smulKron 1 (proj (weylOf W) h)) ≤ 4 :=
  (N.N.reg (Anc F m)).sum_stateSqNorm_sub_le_four ((norm_reg_ψ N.N).trans N.unit)
    (hP.pushforward hΦ) (IsPVMIn.smulKron_one (isPVM_proj (isWeylFamily_weylOf W)).toIn)

omit [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarOrderedRing ℬ] in
/-- **The second player's error of an extraction is at most `4`.** -/
theorem sum_stateSqNorm_bob_le_four (N : AncillaModel) (Φ : LocalIsometry M (N.N.reg (Anc F m)))
    (hΦ : Φ.ΦB 1 = 1) {P : POVMIn (Anc F m) ℬ} (hP : IsPVMIn P.op) (W : Bas) :
    ∑ h : Anc F m, (N.N.reg (Anc F m)).swap.stateSqNorm
      (Φ.ΦB (P.op h) - smulKron 1 (proj (weylOf W) h)) ≤ 4 :=
  (N.N.reg (Anc F m)).swap.sum_stateSqNorm_sub_le_four ((norm_reg_ψ N.N).trans N.unit)
    (hP.pushforward hΦ) (IsPVMIn.smulKron_one (isPVM_proj (isWeylFamily_weylOf W)).toIn)

variable {𝒞 𝒜 ℬ : Type} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] [StarModule ℂ 𝒜] [StarProper 𝒜] [StarModule ℂ ℬ]
  [StarProper ℬ] {M : BipartiteModel.{0} 𝒞 𝒜 ℬ} {hm : m ∣ Fintype.card F}

omit [Algebra (ZMod 2) F] [NeZero m] [PartialOrder 𝒜] [StarOrderedRing 𝒜] [PartialOrder ℬ]
  [StarOrderedRing ℬ] [StarModule ℂ 𝒜] [StarProper 𝒜] [StarModule ℂ ℬ] [StarProper ℬ] in
/-- The inert EPR register carries the state exactly to the state of the register model. -/
theorem norm_inert_reg_sub_le_four :
    ‖(M.inert (registerEPR (Anc F m)) registerEPR_norm).W M.ψ - (M.reg (Anc F m)).ψ‖ ≤ 4 := by
  rw [inert_W_ψ, sub_self, norm_zero]
  norm_num

omit [Algebra (ZMod 2) F] [NeZero m] [PartialOrder 𝒜] [StarOrderedRing 𝒜] [PartialOrder ℬ]
  [StarOrderedRing ℬ] [StarModule ℂ 𝒜] [StarProper 𝒜] [StarModule ℂ ℬ] [StarProper ℬ] in
theorem inert_reg_ΦA_one : (M.inert (registerEPR (Anc F m)) registerEPR_norm).ΦA 1 = 1 := by
  rw [inert_ΦA, diagonal_one]

omit [Algebra (ZMod 2) F] [NeZero m] [PartialOrder 𝒜] [StarOrderedRing 𝒜] [PartialOrder ℬ]
  [StarOrderedRing ℬ] [StarModule ℂ 𝒜] [StarProper 𝒜] [StarModule ℂ ℬ] [StarProper ℬ] in
theorem inert_reg_ΦB_one : (M.inert (registerEPR (Anc F m)) registerEPR_norm).ΦB 1 = 1 := by
  rw [inert_ΦB, diagonal_one]

/-- **The trivial extraction**, at the trivial bound `4`: the model itself is the ancilla model,
and the local isometry adjoins the EPR register inertly, carrying the state exactly to the
register model's. -/
def Extraction.trivial (S : M.ProjStrat (qldGame (d := d) hm)) : Extraction M hm S 4 where
  N := AncillaModel.of M S.ψ_unit
  Φ := M.inert (registerEPR (Anc F m)) registerEPR_norm
  state_error := norm_inert_reg_sub_le_four
  alice_error W := sum_stateSqNorm_alice_le_four (AncillaModel.of M S.ψ_unit)
    (M.inert (registerEPR (Anc F m)) registerEPR_norm) inert_reg_ΦA_one
    (POVMIn.isPVMIn_map (S.projA _) _) W
  bob_error W := sum_stateSqNorm_bob_le_four (AncillaModel.of M S.ψ_unit)
    (M.inert (registerEPR (Anc F m)) registerEPR_norm) inert_reg_ΦB_one
    (POVMIn.isPVMIn_map (S.projB _) _) W

/-- The one-point unit vector. -/
theorem norm_evec_unitPoint : ‖evec (fun _ : Unit × Unit => (1 : ℂ))‖ = 1 :=
  norm_evec_eq_one (by simp [dotProduct])

omit [StarModule ℂ 𝒜] [StarModule ℂ ℬ] in
/-- **A value model dominating the extensions of a model in unit states dominates the model**, in
a unit state: the model reduces to its extension by one-point registers, which is itself in its
own state. -/
theorem dominatesPOVM_of_expand {ω : ValueModel}
    (hω : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (e : α × β → ℂ), ‖evec e‖ = 1 → ∀ v : (M.expand e).H, ‖v‖ = 1 →
        ω.DominatesPOVM ((M.expand e).withState v))
    (hψ : ‖M.ψ‖ = 1) : ω.DominatesPOVM M :=
  ValueModel.DominatesPOVM.of_povmReduces
    (((M.inert _ norm_evec_unitPoint).toWithState
      (M.expand fun _ : Unit × Unit => (1 : ℂ)).ψ).povmReduces rfl (by simp) (by simp))
    (hω _ norm_evec_unitPoint _
      (by rw [norm_expand_state, norm_evec_unitPoint, one_mul, hψ]))

end Trivial

/-! ## Inside the regime -/

section Regime

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m] {hm : m ∣ Fintype.card F}
variable {𝒞 𝒜 ℬ : Type} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] [StarModule ℂ 𝒜] [StarProper 𝒜] [StarModule ℂ ℬ]
  [StarProper ℬ] {M : BipartiteModel.{0} 𝒞 𝒜 ℬ}

namespace MirrorSimul

variable {S : M.ProjStrat (qldGame (d := d) hm)} {δ : ℝ} (Mi : MirrorSimul M S δ)

/-- The swap isometry preserves the first player's unit. -/
theorem swapPhi_ΦA_one (aux : (M.expand (padE (Anc F m) F m d Mi.K)).H) :
    (Mi.swapPhi aux).ΦA 1 = 1 := by
  rw [swapPhi_ΦA, physInert_ΦA, diagonal_one, mul_one, Mi.aliceSwap_mul_conjTranspose,
    uncompHom_one]

/-- The swap isometry preserves the second player's unit. -/
theorem swapPhi_ΦB_one (aux : (M.expand (padE (Anc F m) F m d Mi.K)).H) :
    (Mi.swapPhi aux).ΦB 1 = 1 := by
  rw [swapPhi_ΦB, physInert_ΦB, diagonal_one, mul_one, Mi.bobSwap_mul_conjTranspose,
    uncompHom_one]

end MirrorSimul

variable {ω : ValueModel}

/-- **`thm:qld` inside the regime.** For a projective strategy failing with probability at most
`ε`, when `48 m d ≤ q` and `qldHlt < 1`: the swap isometry of the legalized strategy
(`MirrorSimul.swap_isometry`, at the `MirrorSimul` of `exists_mirrorSimul`), with the extension by
the padding registers in the swap lemma's auxiliary state as the ancilla model, is an extraction at
error `qldErr`. Item 1 is the swap lemma's at the cost of a square root, and item 2 is the swap
lemma's on the nose, the legalized strategy having the strategy's Pauli measurements. -/
theorem exists_extraction_of_regime
    (hL : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (e : α × β → ℂ), ‖evec e‖ = 1 → LIDT.Simul.SoundIn (M.expand e))
    (hω : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (e : α × β → ℂ), ‖evec e‖ = 1 → ∀ v : (M.expand e).H, ‖v‖ = 1 →
        ω.DominatesPOVM ((M.expand e).withState v))
    (hd : 1 ≤ d) (S : M.ProjStrat (qldGame (d := d) hm)) {ε : ℝ} (hε : 0 ≤ ε)
    (hfail : 1 - S.value ≤ ε) (hq : 48 * m * d ≤ Fintype.card F)
    (hlt : qldHlt ε m d (Fintype.card F) < 1) :
    ∃ E : Extraction M hm S (qldErr ε m d (Fintype.card F)), ω.DominatesPOVM E.N.N := by
  have hfail' := one_sub_value_legalStrat_le S hfail
  obtain ⟨Mi⟩ := exists_mirrorSimul hL (legalStrat S) hε hfail' (legalSupport_legalStrat_A S)
    (legalSupport_legalStrat_B S) hd hq
  obtain ⟨aux, haux, h1, h2⟩ := Mi.swap_isometry hfail' hd (qldDelta_nonneg hε m d _) hε hlt
  have hR : ‖(((M.expand (padE (Anc F m) F m d Mi.K)).withState aux).reg (Anc F m)).ψ‖ = 1 :=
    (norm_reg_ψ _).trans haux
  refine ⟨⟨AncillaModel.of ((M.expand (padE (Anc F m) F m d Mi.K)).withState aux) haux,
    Mi.swapPhi aux, ?_, fun W => ?_, fun W => ?_⟩, hω _ norm_padE aux haux⟩
  · refine le_qldErr ?_ fun _ _ => ?_
    · calc _ ≤ ‖(Mi.swapPhi aux).W M.ψ‖
            + ‖(((M.expand (padE (Anc F m) F m d Mi.K)).withState aux).reg (Anc F m)).ψ‖ :=
          norm_sub_le _ _
        _ = 2 := by rw [LinearIsometry.norm_map, S.ψ_unit, hR]; norm_num
        _ ≤ 4 := by norm_num
    · exact (Real.le_sqrt_of_sq_le h1).trans (sqrt_qldEta_le_qldBound hε _ _ _)
  · refine le_qldErr (sum_stateSqNorm_alice_le_four _ _ (Mi.swapPhi_ΦA_one aux)
      (POVMIn.isPVMIn_map (S.projA _) _) W) fun _ _ => ?_
    have h := (h2 W).1
    rw [legalStrat_pauli_A] at h
    exact h.trans (itemTwo_le_qldBound _ _ _ _)
  · refine le_qldErr (sum_stateSqNorm_bob_le_four _ _ (Mi.swapPhi_ΦB_one aux)
      (POVMIn.isPVMIn_map (S.projB _) _) W) fun _ _ => ?_
    have h := (h2 W).2
    rw [legalStrat_pauli_B] at h
    exact h.trans (itemTwo_le_qldBound _ _ _ _)

end Regime

/-! ## `thm:qld` -/

section Theorem

variable {𝒞 𝒜 ℬ : Type} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] [StarModule ℂ 𝒜] [StarProper 𝒜] [StarModule ℂ ℬ]
  [StarProper ℬ] {M : BipartiteModel.{0} 𝒞 𝒜 ℬ} {ω : ValueModel}

/-- **`thm:qld`: the Pauli basis test is sound in a bipartite model** (the paper's
`thm:pauli-appendix`), with the value model `ω`, when the seeded low individual degree test is
sound in every extension of the model by a unit vector and `ω` dominates every such extension in
every unit state. For every admissible `(q, m, d)` and every projective strategy in the model that
fails with probability at most `ε`, there are an ancilla model, which `ω` dominates, and a local
isometry of the model into it with the EPR register `|EPR_q>^{⊗M}` adjoined, such that

1. the transported state is within `qldErr ε m d q` of `|EPR_q>^{⊗M} ⊗ |aux>`, the state of the
   register model; and
2. for each basis `W ∈ {X, Z}`, each player's own `(Pauli, W)` measurement, read as cube data and
   transported, is within `qldErr ε m d q` of the honest Pauli basis measurement `τ^W_h` on that
   player's register, in summed squared state norm on that state.

`qldErr` is of the closed form `a (md)^a (ε^b + q^{-b} + 2^{-bmd})` (`exists_qldErr_le`). Inside
the regime this is `exists_extraction_of_regime`; outside it, `Extraction.trivial`. -/
theorem soundIn_of_lidt
    (hL : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (e : α × β → ℂ), ‖evec e‖ = 1 → LIDT.Simul.SoundIn (M.expand e))
    (hω : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (e : α × β → ℂ), ‖evec e‖ = 1 → ∀ v : (M.expand e).H, ‖v‖ = 1 →
        ω.DominatesPOVM ((M.expand e).withState v)) :
    SoundIn ω M := by
  intro F _ _ _ _ m d _ hm hd S ε hε hfail
  by_cases hreg : 48 * m * d ≤ Fintype.card F ∧ qldHlt ε m d (Fintype.card F) < 1
  · exact exists_extraction_of_regime hL hω hd S hε hfail hreg.1 hreg.2
  · exact ⟨(Extraction.trivial S).mono (qldErr_of_not hreg).ge,
      dominatesPOVM_of_expand hω S.ψ_unit⟩

end Theorem

/-! ## The tensor-product instance -/

section Tensor

variable {dA dB : Type} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

/-- **The Pauli basis test is sound in the tensor-product model** of every state, with `val*`.
An extension of a tensor-product model by a unit vector is the tensor-product model of the
expanded vector (`BipartiteModel.tensorExpandIso`), in which the seeded test is sound
(`LIDT.Simul.soundIn_expand_tensor`), and which `val*` dominates in every unit state
(`ValueModel.tensor_dominatesPOVM`). -/
theorem soundIn_tensor (ψ : dA × dB → ℂ) : SoundIn .tensor (BipartiteModel.tensor ψ) := by
  refine soundIn_of_lidt (fun e _ => LIDT.Simul.soundIn_expand_tensor ψ e) ?_
  intro α β _ _ _ _ e _ v hv
  have hw : ‖(BipartiteModel.tensorExpandIso ψ e).W v‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, hv]
  have hR : (((BipartiteModel.tensor ψ).expand e).withState v).POVMReduces
      ((BipartiteModel.tensor (expVec e ψ)).withState ((BipartiteModel.tensorExpandIso ψ e).W v)) :=
    (LocalIsometry.withStates (BipartiteModel.tensorExpandIso ψ e).toLocalIsometry v
      ((BipartiteModel.tensorExpandIso ψ e).W v)).povmReduces rfl
      (Iso.toLocalIsometry_ΦA_one (BipartiteModel.tensorExpandIso ψ e))
      (Iso.toLocalIsometry_ΦB_one (BipartiteModel.tensorExpandIso ψ e))
  have hD : ValueModel.tensor.DominatesPOVM
      ((BipartiteModel.tensor (expVec e ψ)).withState ((BipartiteModel.tensorExpandIso ψ e).W v)) :=
    ValueModel.tensor_dominatesPOVM (dA := α × dA) (dB := β × dB)
      (WithLp.ofLp ((BipartiteModel.tensorExpandIso ψ e).W v)) (star_dotProduct_self_eq_one hw)
  intro X Y A B _ _ _ _ G PA PB
  obtain ⟨QA, QB, hQ⟩ := hR G PA PB
  exact hQ.trans (hD G QA QB)

end Tensor

/-- **`val*` is approached in tensor-product models**, where the test is sound
(`soundIn_tensor`): a tensor-product strategy near the supremum is a projective strategy of its
model, of the same value. -/
theorem approxSoundIn_tensor : ApproxSoundIn .tensor := fun G t ht h => by
  rw [ValueModel.tensor_val, quantumValue] at h
  rcases isEmpty_or_nonempty (TensorProductStrategy G) with hG | hG
  · rw [Real.iSup_of_isEmpty] at h
    exact absurd ht (not_le.mpr h)
  obtain ⟨T, hT⟩ := exists_lt_of_lt_ciSup h
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, BipartiteModel.tensor T.ψ,
    soundIn_tensor T.ψ, T.toModel, by rwa [T.value_toModel]⟩

/-! ## The commuting-operator instance -/

/-- **The Pauli basis test is sound in the commuting-operator model** as soon as the seeded low
individual degree test is: an extension of the model of a commuting-operator strategy by a unit
vector is the model of a commuting-operator strategy (`LIDT.Simul.SoundCo.expand`), and `ω_co`
dominates every model in a unit state (`ValueModel.commuting_dominatesPOVM`). -/
theorem soundCo_of_lidt (h : LIDT.Simul.SoundCo) : SoundCo := fun S =>
  soundIn_of_lidt (fun e he => h.expand S e he) fun _ _ _ hv =>
    ValueModel.commuting_dominatesPOVM _ hv

end MIPRE.QLD

end

end


