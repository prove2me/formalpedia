-- Prove2me | Definitions.hex_a6.hex_09.Def_NCTBatch045
-- name    : NCTBatch045
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:16:44.851927+00:00
-- url     : https://prove2.me/theorems/a609e4c0-9a36-57b8-b403-62c9fa2b1703
-- title:
--   Seeded tests of low individual degree
-- statement:
--   A change of coordinates identifies the lines and point queries of two descriptions of the low individual degree game. The soundness estimate supplies polynomial measurements with controlled consistency errors. Uniform seeds and the honest answers give the corresponding conditionally linear test.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/LIDT/PresentationQueries.lean
--   Companion modules in the same revision include MIPRE.Background.LIDT.Adapter.Parameters, MIPRE.Background.LIDT.CLGame, MIPRE.Background.LIDT.Adapter.Geometry, MIPRE.Background.LIDT.Soundness, MIPRE.Background.LIDT.Adapter.Seeds.

import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_fc.hex_fb.Def_NCTBatch037
import Definitions.hex_94.hex_aa.Def_NCTSof01
import Definitions.hex_06.hex_b2.Def_NCTBatch038
import Definitions.hex_22.hex_c6.Def_NCTBatch043
import Definitions.hex_f4.hex_19.Def_NCTSof02
import Definitions.hex_47.hex_74.Def_NCTBatch025
import Definitions.hex_3f.hex_38.Def_NCTBatch047

/- MIPRE.Background.LIDT.Adapter.Parameters -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The seeded-CL adapter, part 7: the parameter corollary

The reduction of `Adapter/Reduction.lean` concludes with the *canonical-line* error
`lidtError m d q k (3m ε)`, with `k` free subject to `k ≥ 400 m d`. Blueprint
`thm:lidt-cl-soundness` asks instead for

`δ_CL(ε, q, m, d, 1) = a (dm)^a (ε^b + q^{-b} + 2^{-bmd})`,

for universal `a ≥ 1` and `0 < b < 1`. `rem:lidt-cl-adapter` lists turning one into the other as
a separate quantitative obligation, to be done "honestly against the explicit constants"; this
file does it, and is stated separately from the reduction so that a failure here could not
silently weaken the reduction.

The choice is `b = 1/40000`, `a = 2·10^11` and `k = 400 m³ d + 400 m`. Term by term, with
`ε' = 3 m ε`:

* `ε'^b = (3m)^b ε^b ≤ 3m · ε^b`, since `x^b ≤ x` for `x ≥ 1` and `b ≤ 1`;
* `(d/q)^b = d^b · q^{-b} ≤ d · q^{-b}`, likewise;
* `exp(-k / (2560000 m²)) ≤ 2^{-bmd}`, which is where `k` is chosen: it needs
  `k ≥ 2560000 · b · m³ d · ln 2 = 64 (ln 2) m³ d ≈ 44.4 m³ d`, and `400 m³ d` clears it with
  room. The `400 m` summand is there only so that `k > 0` and `k ≥ 400 m d` hold for every
  `m, d ≥ 1`.

The prefactor is then `100000 k² m⁴ · 3md ≤ 1.92·10^11 (dm)^11`, using `k ≤ 800 m³ d`, and
`(dm)^11 ≤ (dm)^a`.

`d ≥ 1` is needed and not cosmetic: at `d = 0` the blueprint's `δ_CL` is identically zero, so no
positive error can be bounded by it.
-/

namespace MIPRE.LIDT

/-! ## The constants -/

/-- The exponent of `δ_CL`. -/
noncomputable def clB : ℝ := 1 / 40000

/-- The constant of `δ_CL`. -/
def clA : ℝ := 2 * 10 ^ 11

/-- The sampling parameter the corollary chooses for the canonical-line theorem. -/
def clK (m d : ℕ) : ℕ := 400 * m ^ 3 * d + 400 * m

/-- **`δ_CL` at `ldc = 1`** (blueprint `thm:lidt-cl-soundness`). -/
noncomputable def deltaCL (q m d : ℕ) (ε : ℝ) : ℝ :=
  clA * ((d * m : ℕ) : ℝ) ^ clA *
    (ε ^ clB + (q : ℝ) ^ (-clB) + (2 : ℝ) ^ (-(clB * m * d)))

theorem clB_eq : clB = 1 / 40000 := rfl

theorem clB_pos : 0 < clB := by rw [clB]; norm_num

theorem clB_lt_one : clB < 1 := by rw [clB]; norm_num

theorem one_le_clA : (1 : ℝ) ≤ clA := by rw [clA]; norm_num

/-! ## The sampling parameter -/

/-- `clK` clears the canonical-line theorem's hypothesis. -/
theorem le_clK (m d : ℕ) (hm : 1 ≤ m) : 400 * m * d ≤ clK m d := by
  have h1 : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  have e1 : 400 * m ^ 3 * d = 400 * m * d * m ^ 2 := by ring
  rw [clK]
  have h2 : 400 * m * d ≤ 400 * m * d * m ^ 2 :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos hm)
  omega

theorem clK_pos (m d : ℕ) (_hm : 1 ≤ m) : 0 < clK m d := by
  rw [clK]
  have : 0 < 400 * m := by omega
  omega

/-- `clK` is at most `800 m³ d`, which is what bounds the prefactor. -/
theorem clK_le (m d : ℕ) (_hm : 1 ≤ m) (hd : 1 ≤ d) : clK m d ≤ 800 * m ^ 3 * d := by
  have h1 : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  have h2 : m ^ 3 ≤ m ^ 3 * d := Nat.le_mul_of_pos_right _ hd
  have h3 : m ≤ m ^ 3 * d := le_trans h1 h2
  have e1 : 400 * m ^ 3 * d = 400 * (m ^ 3 * d) := by ring
  have e2 : 800 * m ^ 3 * d = 400 * (m ^ 3 * d) + 400 * (m ^ 3 * d) := by ring
  rw [clK, e1, e2]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 400 h3) _

/-! ## The three terms -/

/-- **The exponential term.** This is where `clK` is chosen. -/
theorem exp_le_two_rpow (m d : ℕ) (hm : 1 ≤ m) :
    Real.exp (-(clK m d : ℝ) / (2560000 * (m : ℝ) ^ 2))
      ≤ (2 : ℝ) ^ (-(clB * m * d)) := by
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hD : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hlog : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog0 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  -- `clK` is at least `400 m³ d`
  have hK : 400 * (m : ℝ) ^ 3 * d ≤ (clK m d : ℝ) := by
    rw [clK]
    push_cast
    nlinarith [hM, hD]
  have h1 : (m : ℝ) * d / 6400 ≤ (clK m d : ℝ) / (2560000 * (m : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [hK, hM, hD, sq_nonneg ((m : ℝ) - 1)]
  have h2 : Real.log 2 * (clB * m * d) ≤ (m : ℝ) * d / 6400 := by
    rw [clB]
    nlinarith [hlog, hM, hD, mul_nonneg (le_trans zero_le_one hM) hD]
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), mul_neg]
  refine Real.exp_le_exp.mpr ?_
  rw [neg_div]
  linarith [h2.trans h1]

/-- **The `ε` term**: the adapter's factor `3m` comes out of the exponent. -/
theorem rpow_mul_le (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 ≤ ε) :
    (3 * (m : ℝ) * ε) ^ clB ≤ 3 * (m : ℝ) * ε ^ clB := by
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h3m : (1 : ℝ) ≤ 3 * m := by linarith
  rw [Real.mul_rpow (by linarith) hε]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hε _)
  calc (3 * (m : ℝ)) ^ clB ≤ (3 * (m : ℝ)) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h3m (by rw [clB]; norm_num)
    _ = 3 * m := Real.rpow_one _

/-- **The `d/q` term.** -/
theorem rpow_div_le (d q : ℕ) (hd : 1 ≤ d) :
    ((d : ℝ) / (q : ℝ)) ^ clB ≤ (d : ℝ) * (q : ℝ) ^ (-clB) := by
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [Real.div_rpow (by linarith) (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _),
    div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc (d : ℝ) ^ clB ≤ (d : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hD (by rw [clB]; norm_num)
    _ = d := Real.rpow_one _

/-! ## The prefactor -/

/-- **The prefactor.** `100000 k² m⁴ · 3md ≤ 1.92·10^11 (dm)^11 ≤ a (dm)^a`. -/
theorem prefactor_le (m d : ℕ) (hm : 1 ≤ m) (hd : 1 ≤ d) :
    100000 * (clK m d : ℝ) ^ 2 * (m : ℝ) ^ 4 * (3 * (m : ℝ) * d)
      ≤ clA * ((d * m : ℕ) : ℝ) ^ clA := by
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hKR : (clK m d : ℝ) ≤ 800 * (m : ℝ) ^ 3 * d := by
    have h := clK_le m d hm hd
    exact_mod_cast h
  have hKnn : (0 : ℝ) ≤ (clK m d : ℝ) := Nat.cast_nonneg _
  have hdm : 1 ≤ d * m := le_trans hd (Nat.le_mul_of_pos_right d hm)
  have hdm1 : (1 : ℝ) ≤ ((d * m : ℕ) : ℝ) := by exact_mod_cast hdm
  have hcast : ((d * m : ℕ) : ℝ) = (d : ℝ) * (m : ℝ) := by push_cast; ring
  have h11 : ((d * m : ℕ) : ℝ) ^ (11 : ℕ) ≤ ((d * m : ℕ) : ℝ) ^ clA := by
    rw [← Real.rpow_natCast (((d * m : ℕ) : ℝ)) 11]
    refine Real.rpow_le_rpow_of_exponent_le hdm1 ?_
    rw [clA]; norm_num
  calc 100000 * (clK m d : ℝ) ^ 2 * (m : ℝ) ^ 4 * (3 * (m : ℝ) * d)
      ≤ 100000 * (800 * (m : ℝ) ^ 3 * d) ^ 2 * (m : ℝ) ^ 4 * (3 * (m : ℝ) * d) := by
        gcongr
    _ = 192000000000 * ((m : ℝ) ^ 11 * (d : ℝ) ^ 3) := by ring
    _ ≤ 192000000000 * ((d : ℝ) * (m : ℝ)) ^ (11 : ℕ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have h3 : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ (11 : ℕ) := pow_le_pow_right₀ hD (by norm_num)
        calc (m : ℝ) ^ 11 * (d : ℝ) ^ 3 ≤ (m : ℝ) ^ 11 * (d : ℝ) ^ (11 : ℕ) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = ((d : ℝ) * (m : ℝ)) ^ (11 : ℕ) := by ring
    _ = 192000000000 * ((d * m : ℕ) : ℝ) ^ (11 : ℕ) := by rw [hcast]
    _ ≤ clA * ((d * m : ℕ) : ℝ) ^ clA := by
        refine mul_le_mul ?_ h11 (by positivity) (by rw [clA]; norm_num)
        rw [clA]; norm_num

/-! ## The corollary -/

/-- **The parameter corollary.** At `k = clK m d` the canonical-line error on the adapter's
inflated failure `3 m ε` is below the blueprint's `δ_CL` at `ldc = 1`, with the explicit
constants `a = 2·10^11` and `b = 1/40000`. -/
theorem lidtError_le_deltaCL (m d q : ℕ) (hm : 1 ≤ m) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 ≤ ε) :
    lidtError m d q (clK m d) (3 * m * ε) ≤ deltaCL q m d ε := by
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have t1 : (3 * (m : ℝ) * ε) ^ clB ≤ 3 * (m : ℝ) * ε ^ clB := rpow_mul_le m hm ε hε
  have t2 : ((d : ℝ) / (q : ℝ)) ^ clB ≤ (d : ℝ) * (q : ℝ) ^ (-clB) := rpow_div_le d q hd
  have t3 : Real.exp (-(clK m d : ℝ) / (2560000 * (m : ℝ) ^ 2)) ≤ (2 : ℝ) ^ (-(clB * m * d)) :=
    exp_le_two_rpow m d hm
  rw [lidtError, deltaCL, ← clB_eq]
  set E : ℝ := ε ^ clB with hE
  set Q : ℝ := (q : ℝ) ^ (-clB) with hQ
  set T : ℝ := (2 : ℝ) ^ (-(clB * (m : ℝ) * (d : ℝ))) with hT
  have hEnn : (0 : ℝ) ≤ E := by rw [hE]; exact Real.rpow_nonneg hε _
  have hQnn : (0 : ℝ) ≤ Q := by rw [hQ]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hTnn : (0 : ℝ) ≤ T := by rw [hT]; exact Real.rpow_nonneg (by norm_num) _
  have hbr : (3 * (m : ℝ) * ε) ^ clB + ((d : ℝ) / (q : ℝ)) ^ clB
        + Real.exp (-(clK m d : ℝ) / (2560000 * (m : ℝ) ^ 2))
      ≤ 3 * (m : ℝ) * (d : ℝ) * (E + Q + T) := by
    have hmd1 : (1 : ℝ) ≤ (m : ℝ) * d := by nlinarith [hM, hD]
    have h1 : 3 * (m : ℝ) * E ≤ 3 * (m : ℝ) * (d : ℝ) * E := by
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 3 * (m : ℝ))
        (by linarith : (0:ℝ) ≤ (d : ℝ) - 1)) hEnn]
    have h2 : (d : ℝ) * Q ≤ 3 * (m : ℝ) * (d : ℝ) * Q := by
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ (d : ℝ))
        (by linarith : (0:ℝ) ≤ 3 * (m : ℝ) - 1)) hQnn]
    have h3 : T ≤ 3 * (m : ℝ) * (d : ℝ) * T := by
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 3 * ((m : ℝ) * d) - 1) hTnn]
    calc (3 * (m : ℝ) * ε) ^ clB + ((d : ℝ) / (q : ℝ)) ^ clB
          + Real.exp (-(clK m d : ℝ) / (2560000 * (m : ℝ) ^ 2))
        ≤ 3 * (m : ℝ) * E + (d : ℝ) * Q + T := by linarith [t1, t2, t3]
      _ ≤ 3 * (m : ℝ) * (d : ℝ) * E + 3 * (m : ℝ) * (d : ℝ) * Q
            + 3 * (m : ℝ) * (d : ℝ) * T := by linarith
      _ = 3 * (m : ℝ) * (d : ℝ) * (E + Q + T) := by ring
  have hPnn : (0 : ℝ) ≤ 100000 * (clK m d : ℝ) ^ 2 * (m : ℝ) ^ 4 := by positivity
  have hSnn : (0 : ℝ) ≤ E + Q + T := by linarith
  calc 100000 * (clK m d : ℝ) ^ 2 * (m : ℝ) ^ 4 *
          ((3 * (m : ℝ) * ε) ^ clB + ((d : ℝ) / (q : ℝ)) ^ clB
            + Real.exp (-(clK m d : ℝ) / (2560000 * (m : ℝ) ^ 2)))
      ≤ 100000 * (clK m d : ℝ) ^ 2 * (m : ℝ) ^ 4 * (3 * (m : ℝ) * (d : ℝ) * (E + Q + T)) :=
        mul_le_mul_of_nonneg_left hbr hPnn
    _ = (100000 * (clK m d : ℝ) ^ 2 * (m : ℝ) ^ 4 * (3 * (m : ℝ) * (d : ℝ))) * (E + Q + T) := by
        ring
    _ ≤ (clA * ((d * m : ℕ) : ℝ) ^ clA) * (E + Q + T) :=
        mul_le_mul_of_nonneg_right (prefactor_le m d hm hd) hSnn

end MIPRE.LIDT

end

/- MIPRE.Background.LIDT.CLGame -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The seeded CL low individual degree test

Blueprint `def:lidt-cl`, the paper's typed low-degree game `game^ld` (`ldt.tex`,
`sec:ld-game` and `fig:ld-decider`), with parameters `(q, m, d, ldc)`, `q = #F` admissible
and `m ∣ q`. This is the test the paper's padded and simultaneous Pauli uses, and it is *not*
the canonical-line test `MIPRE.LIDT.lidtGame` whose soundness is formalized: the two differ in
which lines they sample and in how they label answers, which is the whole content of
`lem:lidt-reduction-setup`.

## What makes it "seeded"

A question of type `ALine` is a pair `(u₀, s) ∈ F^m × F`, not a line. The seed `s` selects the
direction `e_{χ(s)}`, where `χ(s)` reads off which of the `m` equal blocks of `F` (there are
`q/m` elements each, using `m ∣ q`) the element `s` falls into. So `q/m` seeds describe the
same geometric line, **and they remain different questions**: a strategy is free to answer
differently on two descriptions of one line, which is exactly why the reduction to the
canonical-line test needs a choice or averaging argument.

`DLine` questions are triples `(u₀, s, v')` where `v'` is `v` with its first `χ(s)` coordinates
zeroed. Base points are the canonical representatives `u₀ = L^Ln_w(u)` of
`MIPRE.CL.canonLin` (blueprint `def:cl-canonical`), `w` being the direction.

## The distribution

The verifier samples the ordered type pair uniformly from the nine possibilities and
`(u, s, v)` uniformly from `F^m × F × F^m`, then hands each player the content its type
prescribes. Every sample has the same weight, so normalization is one division rather than the
subtest bookkeeping the canonical-line game needs.

## The decision predicate

`fig:ld-decider` is a format check and then three numbered subtests. The check is the table at
the top of the figure, and the text around it is explicit that it *rejects*: "If the answers
returned by the players do not fit this format the decision procedure rejects." The subtests
are: equal types, accept iff the answers agree; a line type against `Point`, accept iff every
one of the `ldc` polynomials evaluated at the parameter of the point gives the corresponding
coordinate of the point answer; and "in all cases where no action is indicated, accept".

`Question.fmtOk` is the check and `subtests` the rest, with `accepts` their conjunction. The
separation matters because the two clauses that look alike are not: an answer of the wrong
format for its question type is *rejected*, while a well-formatted answer to one of the two
cross type pairs `(ALine, DLine)` and `(DLine, ALine)` is *accepted* --- that is the `2/9` of
the question mass on which this test checks nothing.

Leaving the format check out makes the test vacuous, and an earlier version of this file did
leave it out. The constant strategy answering `values 0` to *every* question, the two line
types included, then passes every subtest through the catch-all, so the game has a value-`1`
strategy whose point measurements are an arbitrary function of the point --- and
`thm:lidt-cl-soundness`, which concludes that those measurements are consistent with
evaluations of a low-individual-degree polynomial measurement, is false for it.
`accepts_aline_values_eq_false` and `accepts_point_apolys_eq_false` pin the two rejections, and
`accepts_aline_dline` pins the acceptance that must survive.

## The one place this file is stricter than the paper

Where the paper writes "`t ∈ F` is such that `x = u₀ + t w`", the point may fail to lie on the
line, and the condition is then vacuous. This file requires membership, as
`MIPRE.LIDT.lidtGame` already does for the canonical-line test: the two agree on the support of
the question distribution, where the point is always on the line, and keeping the convention of
the test whose soundness is proved is what makes the two comparable at all.
-/

noncomputable section

namespace MIPRE.LIDT.CL

open Finset MIPRE.LIDT

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m d ldc : ℕ)

/-! ## The seed function -/

variable {F m}

/-- `χ(s)`: which of the `m` blocks of `q/m` field elements the seed `s` falls into, under the
fixed bijection `F ≃ Fin q`. The paper's `eq:chi-func`, `0`-indexed. Needs `m ∣ q`. -/
def chi [NeZero m] (hm : m ∣ Fintype.card F) (s : F) : Fin m :=
  ⟨(Fintype.equivFin F s).val / (Fintype.card F / m), by
    obtain ⟨c, hc⟩ := hm
    have hq : 0 < Fintype.card F := Fintype.card_pos
    have hc0 : 0 < c := by
      rcases Nat.eq_zero_or_pos c with rfl | h
      · simp [hc] at hq
      · exact h
    have hdiv : Fintype.card F / m = c := by
      rw [hc]; exact Nat.mul_div_cancel_left c (Nat.pos_of_ne_zero (NeZero.ne m))
    rw [hdiv]
    exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; simpa [hc, mul_comm] using
      (Fintype.equivFin F s).isLt)⟩

omit [DecidableEq F] in
/-- The block size `q / m`, positive and with `m * (q/m) = q`. -/
theorem card_div_pos [NeZero m] (hm : m ∣ Fintype.card F) : 0 < Fintype.card F / m := by
  have hq : 0 < Fintype.card F := Fintype.card_pos
  exact Nat.div_pos (Nat.le_of_dvd hq hm) (Nat.pos_of_ne_zero (NeZero.ne m))

omit [DecidableEq F] in
theorem chi_val [NeZero m] (hm : m ∣ Fintype.card F) (s : F) :
    (chi hm s : ℕ) = (Fintype.equivFin F s).val / (Fintype.card F / m) := rfl

omit [DecidableEq F] in
/-- **Each seed block has exactly `q / m` elements.** This is what makes the axis-parallel
line distribution the seeded test induces uniform over lines, and it is the input
`lem:lidt-test-transfer` consumes: `q/m` seeds describe each line, so a uniform seed gives a
uniform direction index. It is where `m ∣ q` earns its place among the hypotheses. -/
theorem card_chi_fiber [NeZero m] (hm : m ∣ Fintype.card F) (i : Fin m) :
    #{s : F | chi hm s = i} = Fintype.card F / m := by
  classical
  have hc0 : 0 < Fintype.card F / m := card_div_pos hm
  have hmc : m * (Fintype.card F / m) = Fintype.card F := Nat.mul_div_cancel' hm
  rw [← Fintype.card_subtype]
  refine (Fintype.card_congr ?_).trans (Fintype.card_fin _)
  refine
    { toFun := fun s => ⟨(Fintype.equivFin F s).val % (Fintype.card F / m),
        Nat.mod_lt _ hc0⟩
      invFun := fun r => ⟨(Fintype.equivFin F).symm
        ⟨(i : ℕ) * (Fintype.card F / m) + (r : ℕ), ?_⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · -- the index is below `q`
    have : (i : ℕ) + 1 ≤ m := i.isLt
    calc (i : ℕ) * (Fintype.card F / m) + (r : ℕ)
        < (i : ℕ) * (Fintype.card F / m) + (Fintype.card F / m) := by omega
      _ = ((i : ℕ) + 1) * (Fintype.card F / m) := by ring
      _ ≤ m * (Fintype.card F / m) := Nat.mul_le_mul_right _ this
      _ = Fintype.card F := hmc
  · -- it lands in the `i`-th block
    apply Fin.ext
    rw [chi_val]
    simp only [Equiv.apply_symm_apply]
    rw [mul_comm ((i : ℕ)) (Fintype.card F / m), Nat.mul_add_div hc0,
      Nat.div_eq_of_lt r.isLt, add_zero]
  · -- left inverse
    intro s
    obtain ⟨s, hs⟩ := s
    apply Subtype.ext
    apply (Fintype.equivFin F).injective
    simp only [Equiv.apply_symm_apply]
    apply Fin.ext
    have hdiv : (Fintype.equivFin F s).val / (Fintype.card F / m) = (i : ℕ) := by
      rw [← chi_val hm s, hs]
    have hdam := Nat.div_add_mod (Fintype.equivFin F s).val (Fintype.card F / m)
    rw [hdiv, mul_comm] at hdam
    exact hdam
  · -- right inverse
    intro r
    apply Fin.ext
    simp only [Equiv.apply_symm_apply]
    rw [mul_comm ((i : ℕ)) (Fintype.card F / m), Nat.mul_add_mod,
      Nat.mod_eq_of_lt r.isLt]

/-- `π_i(v)`: `v` with its first `i` coordinates zeroed (the paper's `π_{i-1}` at a `0`-indexed
`i`). -/
def zeroBelow (i : Fin m) (v : Point F m) : Point F m :=
  fun k => if (k : ℕ) < (i : ℕ) then 0 else v k

/-- The canonical representative of the line through `u` in direction `w`: the paper's
`L^Ln_w(u)`, the canonical linear map with kernel `span{w}` applied to `u`. -/
def rep (w u : Point F m) : Point F m :=
  MIPRE.CL.canonLin (Submodule.span F {w}) u

/-- The parameter of `x` on the line `u₀ + t · w`: with `j` the first nonzero coordinate of
`w`, the unique `t` with `x j = u₀ j + t · w j`; `0` for a singleton line. Unlike
`MIPRE.LIDT.Line.param` this does not assume the direction normalized, the seeded test's
diagonal directions being arbitrary. -/
def lineParam (u₀ w x : Point F m) : F :=
  if h : ∃ j, w j ≠ 0 then
    (x (Fin.find (fun j => w j ≠ 0) h) - u₀ (Fin.find (fun j => w j ≠ 0) h))
      / w (Fin.find (fun j => w j ≠ 0) h)
  else 0

/-! ## Questions, answers, and samples -/

variable (F m)

/-- The three question types. -/
inductive Ty
  | point
  | aline
  | dline
  deriving DecidableEq

instance : Fintype Ty where
  elems := {Ty.point, Ty.aline, Ty.dline}
  complete t := by cases t <;> simp

/-- Questions: a point, a seeded axis-parallel line, or a seeded diagonal line. -/
inductive Question
  | point (u : Point F m)
  | aline (u₀ : Point F m) (s : F)
  | dline (u₀ : Point F m) (s : F) (v : Point F m)
  deriving DecidableEq, Fintype

/-- Answers: `ldc` field elements, or `ldc` polynomials of degree `≤ d` or `≤ m·d`. -/
inductive Answer
  | values (a : Fin ldc → F)
  | apolys (f : Fin ldc → LinePoly F d)
  | dpolys (f : Fin ldc → LinePoly F (m * d))
  deriving DecidableEq, Fintype

/-- The verifier's random choices: the ordered pair of types, and the ambient
`(u, s, v) ∈ F^m × F × F^m`. -/
structure Sample where
  /-- Alice's type. -/
  tyA : Ty
  /-- Bob's type. -/
  tyB : Ty
  /-- The point. -/
  u : Point F m
  /-- The seed. -/
  s : F
  /-- The raw diagonal direction. -/
  v : Point F m
  deriving DecidableEq, Fintype

variable {F m d ldc}

/-- The question a player of type `t` receives. The paper's typed CL functions `L_Point`,
`L_ALine`, `L_DLine` of `eq:cl-ptf`–`eq:cl-dlnf`, read off the ambient sample. -/
def Sample.question [NeZero m] (hm : m ∣ Fintype.card F) (sm : Sample F m) :
    Ty → Question F m
  | .point => .point sm.u
  | .aline => .aline (rep (Pi.single (chi hm sm.s) 1) sm.u) sm.s
  | .dline =>
      let v' := zeroBelow (chi hm sm.s) sm.v
      .dline (rep v' sm.u) sm.s v'

/-- The direction a line question describes. -/
def Question.dir [NeZero m] (hm : m ∣ Fintype.card F) : Question F m → Point F m
  | .point _ => 0
  | .aline _ s => Pi.single (chi hm s) 1
  | .dline _ _ v => v

/-- The base point a question carries. -/
def Question.base : Question F m → Point F m
  | .point u => u
  | .aline u₀ _ => u₀
  | .dline u₀ _ _ => u₀

omit [DecidableEq F] in
/-- Two seeds in the same block of `q/m` describe the *same* geometric line --- the base point
and the direction agree --- but are *different questions*. This is the "seeded" in the test's
name, and the reason `lem:lidt-reduction-setup` needs a choice or averaging argument to convert
a seeded strategy into one for the canonical-line test: a strategy may answer differently on
two descriptions of one line. -/
theorem aline_question_ne [NeZero m] (hm : m ∣ Fintype.card F) (sm : Sample F m) (s' : F)
    (hs : chi hm s' = chi hm sm.s) (hne : s' ≠ sm.s) :
    ({sm with s := s'} : Sample F m).question hm .aline ≠ sm.question hm .aline := by
  simp [Sample.question, hs, hne]

/-! ## The decision predicate -/

/-- A line answer against a point answer: the point lies on the line, and each of the `ldc`
polynomials evaluated at the parameter of the point gives the corresponding coordinate. -/
def lineVsPoint (u₀ w x : Point F m) {n : ℕ} (f : Fin ldc → LinePoly F n)
    (a : Fin ldc → F) : Bool :=
  decide ((∃ t : F, x = u₀ + t • w) ∧ ∀ j, (f j).eval (lineParam u₀ w x) = a j)

/-- Whether an answer has the format the question's type prescribes, which is the table at the
top of `fig:ld-decider`: a `Point` question is answered by `ldc` field elements, an `ALine`
question by `ldc` polynomials of degree `≤ d`, a `DLine` question by `ldc` polynomials of
degree `≤ m·d`. The decider's first step checks this and **rejects** if it fails ("If the
answers returned by the players do not fit this format the decision procedure rejects"). -/
def Question.fmtOk : Question F m → Answer F m d ldc → Bool
  | .point _, .values _ => true
  | .aline _ _, .apolys _ => true
  | .dline _ _ _, .dpolys _ => true
  | _, _ => false

/-- The three numbered subtests of `fig:ld-decider`, on correctly formatted answers: equal
types accept iff the answers agree, a line type against `Point` accepts iff each polynomial
evaluated at the parameter of the point gives the corresponding coordinate, and "in all cases
where no action is indicated, accept" --- which after the format check of `accepts` means
exactly the two cross type pairs `(ALine, DLine)` and `(DLine, ALine)`. -/
def subtests [NeZero m] (hm : m ∣ Fintype.card F) :
    Question F m → Question F m → Answer F m d ldc → Answer F m d ldc → Bool
  | .point _, .point _, .values a, .values b => decide (a = b)
  | .aline _ _, .aline _ _, .apolys f, .apolys g => decide (f = g)
  | .dline _ _ _, .dline _ _ _, .dpolys f, .dpolys g => decide (f = g)
  | .aline u₀ s, .point x, .apolys f, .values a =>
      lineVsPoint u₀ (Pi.single (chi hm s) 1) x f a
  | .point x, .aline u₀ s, .values a, .apolys f =>
      lineVsPoint u₀ (Pi.single (chi hm s) 1) x f a
  | .dline u₀ _ v, .point x, .dpolys f, .values a => lineVsPoint u₀ v x f a
  | .point x, .dline u₀ _ v, .values a, .dpolys f => lineVsPoint u₀ v x f a
  | _, _, _, _ => true

/-- The decision predicate of `fig:ld-decider`: the format check, then the subtests. -/
def accepts [NeZero m] (hm : m ∣ Fintype.card F)
    (x y : Question F m) (a b : Answer F m d ldc) : Bool :=
  x.fmtOk a && y.fmtOk b && subtests hm x y a b

/-! ### The format check rejects

These are the cases the catch-all of `subtests` would otherwise accept, and they are why the
check cannot be left out: without it the constant strategy answering `values 0` to *every*
question --- including the two line types, for which that is the wrong format --- passes every
subtest, so the test has a value-`1` strategy whose point measurements are an arbitrary
function of the point, and `thm:lidt-cl-soundness` is false for the game. -/

@[simp] theorem accepts_eq_false_left [NeZero m] (hm : m ∣ Fintype.card F)
    {x y : Question F m} {a b : Answer F m d ldc} (h : x.fmtOk a = false) :
    accepts hm x y a b = false := by
  simp [accepts, h]

@[simp] theorem accepts_eq_false_right [NeZero m] (hm : m ∣ Fintype.card F)
    {x y : Question F m} {a b : Answer F m d ldc} (h : y.fmtOk b = false) :
    accepts hm x y a b = false := by
  simp [accepts, h]

/-- A line question answered in the point format is rejected --- the case that made the test
vacuous before the format check was added. -/
theorem accepts_aline_values_eq_false [NeZero m] (hm : m ∣ Fintype.card F)
    (u₀ : Point F m) (s : F) (y : Question F m) (a : Fin ldc → F) (b : Answer F m d ldc) :
    accepts hm (.aline u₀ s) y (.values a) b = false :=
  accepts_eq_false_left hm rfl

/-- A point question answered in a line format is rejected. -/
theorem accepts_point_apolys_eq_false [NeZero m] (hm : m ∣ Fintype.card F)
    (u : Point F m) (y : Question F m) (f : Fin ldc → LinePoly F d)
    (b : Answer F m d ldc) :
    accepts hm (.point u) y (.apolys f) b = false :=
  accepts_eq_false_left hm rfl

/-- The two cross type pairs are still accepted on well-formatted answers, as
`fig:ld-decider`'s "in all cases where no action is indicated, accept" prescribes. This is the
`2/9` of the question mass on which the test checks nothing. -/
theorem accepts_aline_dline [NeZero m] (hm : m ∣ Fintype.card F)
    (u₀ : Point F m) (s : F) (u₀' : Point F m) (s' : F) (v : Point F m)
    (f : Fin ldc → LinePoly F d) (g : Fin ldc → LinePoly F (m * d)) :
    accepts hm (.aline u₀ s) (.dline u₀' s' v) (.apolys f) (.dpolys g) = true := rfl

/-! ## The game -/

/-- The **seeded CL low individual degree test** as a game (blueprint `def:lidt-cl`). -/
def clGame [NeZero m] (hm : m ∣ Fintype.card F) :
    Game (Question F m) (Question F m) (Answer F m d ldc) (Answer F m d ldc) where
  μ x y := ∑ sm : Sample F m,
    (Fintype.card (Sample F m) : ℝ)⁻¹ *
      if (sm.question hm sm.tyA, sm.question hm sm.tyB) = (x, y) then 1 else 0
  μ_nonneg _ _ := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by positivity) (by split_ifs <;> norm_num)
  μ_sum_one := by
    rw [← Fintype.sum_prod_type', Finset.sum_comm]
    simp only [← Finset.mul_sum, Prod.mk.eta, Fintype.sum_ite_eq, mul_one]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by
      simpa using (Fintype.card_pos_iff.mpr ⟨⟨.point, .point, 0, 0, 0⟩⟩ :
        0 < Fintype.card (Sample F m)).ne')
  D := accepts hm

/-! ## Vocabulary for the soundness statement

The reduction to the canonical-line test (`MIPRE.LIDT.Adapter`) concludes about the players'
*point* measurements, so those need a name on this side too. `MIPRE.LIDT.Answer.toValue` is the
same reading for the canonical-line test. -/

/-- The field element a point answer carries, for `ldc = 1`; answers of the wrong format are
read as `0`, which only helps the strategy since the test rejects them (`Question.fmtOk`). -/
def Answer.toValue : Answer F m d 1 → F
  | .values a => a 0
  | _ => 0

/-- The point measurements of player A in a strategy for the seeded test, as POVMs with
outcomes in `F`. -/
noncomputable def pointPOVMA [NeZero m] {hm : m ∣ Fintype.card F}
    (S : TensorProductStrategy (clGame (d := d) (ldc := 1) hm)) (u : Point F m) :
    POVM F (Fin S.dA) :=
  (S.PA.toPOVM (.point u)).map Answer.toValue

/-- The point measurements of player B in a strategy for the seeded test, as POVMs with
outcomes in `F`. -/
noncomputable def pointPOVMB [NeZero m] {hm : m ∣ Fintype.card F}
    (S : TensorProductStrategy (clGame (d := d) (ldc := 1) hm)) (u : Point F m) :
    POVM F (Fin S.dB) :=
  (S.PB.toPOVM (.point u)).map Answer.toValue

end MIPRE.LIDT.CL

end

end

/- MIPRE.Background.LIDT.Adapter.Geometry -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The seeded-CL adapter, part 1: the two games describe the same lines

The seeded CL test `MIPRE.LIDT.CL.clGame` and the canonical-line test
`MIPRE.LIDT.lidtGame` present a line differently, and the adapter of
`planning/lidt-cl-adapter.md` has to know that the two presentations agree where they should.
This file settles the axis-parallel case, which is the one that needs the canonical
representative of `def:cl-canonical` to be *computed* rather than used abstractly.

The seeded test's base point for direction `w` is `rep w u = canonLin (span {w}) u`, the
canonical linear map with kernel `span {w}` applied to `u`. The canonical-line test's is the
first component of `Line.through u w`, which for a normalized direction moves `u` so that the
coordinate of the direction's first nonzero entry vanishes. For `w = eᵢ` both are
`u - uᵢ • eᵢ` (`rep_single`, `through_single`),
so on axis-parallel lines the two games agree on the base point exactly, with no choice
involved. The seed is the only thing the seeded question carries beyond the line.

Getting `rep` to compute means computing the pivot set: `pivots (span {eᵢ}) = {i}`
(`pivots_line`), from the dimension sequence `dim (span {eᵢ} ⊓ tail n k)`, which is `1` for
`k ≤ i` (`inf_tail_of_le`) and `0` above (`inf_tail_of_gt`), so the sequence drops exactly at
`i`. `card_pivots` then pins the set, since a line has rank one.

`projection_eq_of` is the uniqueness of a complementary decomposition, stated as a rewriting
rule because that is how `canonLin` is pinned down: `canonLin S u` is *the* element of the
canonical complement congruent to `u` modulo `S`.

Two further discrepancies are settled here, both of them differences of presentation rather
than of content.

**The diagonal convention.** The seeded test's diagonal directions have their *first* `i`
coordinates zero (`CL.zeroBelow`), the canonical-line test's have their coordinates *past* `j`
zero (`Sample.extend`). Coordinate reversal exchanges them, and is the
`ρ` of the paper's own reduction, there for the same reason against the tensor code test.

**The direction scale.** A `DLine` question of the seeded test carries the direction itself,
scale included, while the canonical-line test normalizes it. So the seeded questions
`(u₀, s, c • w)`, `c ≠ 0`, all describe one canonical line, and an answer in the parameter of
`u₀ + t (c • w)` has to be reparametrized. The parameter scales inversely and the polynomial
follows by `rescale`, which is a bijection of the coefficient vectors preserving the degree
bound --- so no answer alphabet
changes and no degree is lost.

What is *not* here is the reconciliation of `CL.lineParam` with `Line.param`, the last of the
geometric discrepancies, nor anything about strategies or values.
-/

namespace MIPRE.LIDT.Adapter

open Finset Submodule Module MIPRE.CL

variable {F : Type*} [Field F] {n : ℕ}

/-! ## The pivot set of a coordinate line -/

/-- The coordinate line `span {eᵢ}` meets `tail n k` in itself when `k ≤ i`: a multiple of
`eᵢ` has all its other coordinates zero already. -/
theorem inf_tail_of_le (i : Fin n) (k : ℕ) (hk : k ≤ (i : ℕ)) :
    (span F {(Pi.single i 1 : Fin n → F)} ⊓ tail n k : Submodule F (Fin n → F))
      = span F {(Pi.single i 1 : Fin n → F)} := by
  refine inf_eq_left.mpr ?_
  rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_tail]
  intro j hj
  rw [Pi.single_apply, if_neg (fun h : j = i => by subst h; omega)]

/-- And meets it in `⊥` when `k > i`: the `i`-th coordinate is then forced to vanish. -/
theorem inf_tail_of_gt (i : Fin n) (k : ℕ) (hk : (i : ℕ) < k) :
    (span F {(Pi.single i 1 : Fin n → F)} ⊓ tail n k : Submodule F (Fin n → F)) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨hxs, hxt⟩ := hx
  simp only [SetLike.mem_coe] at hxs hxt
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hxs
  rw [mem_tail] at hxt
  have hi := hxt i hk
  rw [← hc] at hi ⊢
  simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hi
  simp [hi]

theorem single_ne_zero (i : Fin n) : (Pi.single i 1 : Fin n → F) ≠ 0 := by
  intro h
  have := congrFun h i
  simp at this

theorem finrank_line (i : Fin n) :
    finrank F (span F {(Pi.single i 1 : Fin n → F)}) = 1 :=
  finrank_span_singleton (single_ne_zero i)

/-- **The pivot set of a coordinate line is the coordinate.** The dimension sequence of
`span {eᵢ}` is `1` up to `i` and `0` after it, so it drops exactly once, at `i`; and a line
has one pivot in all, by `card_pivots`. -/
theorem pivots_line (i : Fin n) :
    pivots (span F {(Pi.single i 1 : Fin n → F)}) = {i} := by
  classical
  set S := span F {(Pi.single i 1 : Fin n → F)} with hS
  have hmem : i ∈ pivots S := by
    rw [mem_pivots, dimTail, dimTail, hS, inf_tail_of_le i (i : ℕ) le_rfl,
      inf_tail_of_gt i ((i : ℕ) + 1) (Nat.lt_succ_self _)]
    rw [finrank_bot, ← hS, finrank_line]
    exact Nat.zero_lt_one
  have hcard : (pivots S).card = 1 := by rw [card_pivots, hS, finrank_line]
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
  rw [hj] at hmem ⊢
  rw [Finset.mem_singleton] at hmem
  rw [hmem]

/-! ## The two base points -/

/-- Uniqueness of the decomposition along complementary submodules, as a rewriting rule:
an element of `p` congruent to `x` modulo `q` *is* the projection of `x`. This is how
`canonLin` is computed, since `canonLin S` is the projection onto the canonical complement
along `S`. -/
theorem projection_eq_of {E : Type*} [AddCommGroup E] [Module F E] {p q : Submodule F E}
    (hpq : IsCompl p q) {x y : E} (hy : y ∈ p) (hxy : x - y ∈ q) :
    p.projection q hpq x = y := by
  have h1 : (p.projection q hpq x : E) - y ∈ p :=
    Submodule.sub_mem _ (Submodule.projection_apply_mem hpq x) hy
  have h2 : (p.projection q hpq x : E) - y ∈ q := by
    have e : (p.projection q hpq x : E) - y = -(x - (p.projection q hpq x : E)) + (x - y) := by
      abel
    rw [e]
    exact Submodule.add_mem _ (Submodule.neg_mem _ (Submodule.sub_projection_mem hpq x)) hxy
  have hbot := hpq.inf_eq_bot
  rw [Submodule.eq_bot_iff] at hbot
  exact sub_eq_zero.mp (hbot _ ⟨h1, h2⟩)

/-- The seeded test's canonical base point for an axis-parallel direction: `rep eᵢ u`
zeroes the `i`-th coordinate of `u`. -/
theorem rep_single (i : Fin n) (u : Fin n → F) :
    canonLin (span F {(Pi.single i 1 : Fin n → F)}) u
      = u - u i • (Pi.single i 1 : Fin n → F) := by
  classical
  refine projection_eq_of
    (isCompl_canonCompl (span F {(Pi.single i 1 : Fin n → F)})).symm ?_ ?_
  · rw [canonCompl, mem_coordSub]
    intro j hj
    rw [pivots_line, Finset.mem_singleton] at hj
    subst hj
    simp
  · rw [sub_sub_cancel]
    exact Submodule.mem_span_singleton.mpr ⟨u i, rfl⟩

/-- The canonical-line test's presentation of an axis-parallel line: the direction is already
normalized, so it is unchanged, and the base point zeroes the `i`-th coordinate. -/
theorem through_single [DecidableEq F] (i : Fin n) (u : Fin n → F) :
    Line.through u (Pi.single i 1)
      = (u - u i • (Pi.single i 1 : Fin n → F), (Pi.single i 1 : Fin n → F)) := by
  classical
  have hex : ∃ j, (Pi.single i 1 : Fin n → F) j ≠ 0 := ⟨i, by simp⟩
  have hfind : Fin.find (fun j => (Pi.single i 1 : Fin n → F) j ≠ 0) hex = i := by
    rw [Fin.find_eq_iff]
    refine ⟨by simp, fun j hj => ?_⟩
    simp only [Pi.single_apply, ne_eq, ite_eq_right_iff, not_forall]
    intro hcon
    exact absurd hcon.1 (fun h : j = i => by subst h; exact absurd hj (lt_irrefl _))
  rw [Line.through, dif_pos hex]
  simp only [hfind, Pi.single_eq_same, inv_one, one_smul]

/-! ## Coordinate reversal, and the two diagonal conventions

The seeded test's diagonal directions have their *first* `i` coordinates zero
(`CL.zeroBelow`); the canonical-line test's have their coordinates *past* `j` zero
(`Sample.extend`). Coordinate reversal exchanges the two, and is the `ρ` of the paper's own
reduction (there it exchanges the seeded test's convention with the tensor code test's, for the
same reason). -/

/-- Coordinate reversal of `F^n`, an involution. -/
def revPoint : (Fin n → F) ≃ (Fin n → F) where
  toFun x := fun j => x (Fin.rev j)
  invFun x := fun j => x (Fin.rev j)
  left_inv x := by funext j; simp [Fin.rev_rev]
  right_inv x := by funext j; simp [Fin.rev_rev]

omit [Field F] in
@[simp] theorem revPoint_apply (x : Fin n → F) (j : Fin n) :
    revPoint x j = x (Fin.rev j) := rfl

omit [Field F] in
@[simp] theorem revPoint_revPoint (x : Fin n → F) : revPoint (revPoint x) = x :=
  revPoint.left_inv x

@[simp] theorem revPoint_add (x y : Fin n → F) :
    revPoint (x + y) = revPoint x + revPoint y := rfl

@[simp] theorem revPoint_smul (c : F) (x : Fin n → F) :
    revPoint (c • x) = c • revPoint x := rfl

@[simp] theorem revPoint_sub (x y : Fin n → F) :
    revPoint (x - y) = revPoint x - revPoint y := rfl

/-- Reversal sends the `i`-th coordinate direction to the `rev i`-th. -/
theorem revPoint_single [DecidableEq F] (i : Fin n) :
    revPoint (Pi.single i 1 : Fin n → F) = Pi.single (Fin.rev i) 1 := by
  funext j
  rw [revPoint_apply, Pi.single_apply, Pi.single_apply]
  by_cases h : j = Fin.rev i
  · rw [if_pos h, if_pos (by rw [h, Fin.rev_rev])]
  · rw [if_neg h, if_neg (fun hc : Fin.rev j = i => h (by rw [← hc, Fin.rev_rev]))]

/-- **Reversal exchanges the two tests' base points on an axis-parallel line.** The adapter sends
the canonical line through `u` in direction `eᵢ` to a seeded question with base point
`rep e_{rev i} (ρ u)`; reversing that back gives exactly the base point the *seeded* test
produces for the unreversed data. This is the form the weight bookkeeping needs, since the
seeded test's own samples carry the unreversed point. -/
theorem revPoint_rep_single [DecidableEq F] (i : Fin n) (u : Fin n → F) :
    revPoint (canonLin (span F {(Pi.single (Fin.rev i) 1 : Fin n → F)}) (revPoint u))
      = canonLin (span F {(Pi.single i 1 : Fin n → F)}) u := by
  rw [rep_single, rep_single, revPoint_sub, revPoint_revPoint, revPoint_smul, revPoint_single,
    Fin.rev_rev, revPoint_apply, Fin.rev_rev]

/-! ## The direction scale

A `DLine` question of the seeded test carries the direction `v'` itself, scale included, while
the canonical-line test normalizes the direction. So one canonical diagonal line is described
by the seeded questions `(u₀, s, c • w)` for every `c ≠ 0`, and an answer given in the
parameter of `u₀ + t (c • w)` has to be reparametrized into that of `u₀ + t w`; `rescale` does
it for the polynomial. -/

/-- Rescaling the variable of a polynomial: `rescale c f` is `t ↦ f (c t)`, on coefficients. -/
def rescale (c : F) {k : ℕ} (f : LinePoly F k) : LinePoly F k :=
  fun i => f i * c ^ (i : ℕ)

@[simp] theorem eval_rescale (c : F) {k : ℕ} (f : LinePoly F k) (t : F) :
    (rescale c f).eval t = f.eval (c * t) := by
  simp only [LinePoly.eval, rescale, mul_pow]
  exact Finset.sum_congr rfl fun i _ => by ring

section Scale

variable [DecidableEq F]

/-- Scaling the direction does not move the first nonzero coordinate. -/
theorem find_smul {c : F} (hc : c ≠ 0) {w : Fin n → F}
    (hex : ∃ j, w j ≠ 0) (hex' : ∃ j, (c • w) j ≠ 0) :
    Fin.find (fun j => (c • w) j ≠ 0) hex' = Fin.find (fun j => w j ≠ 0) hex := by
  rw [Fin.find_eq_iff]
  refine ⟨?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, not_or]
    exact ⟨hc, Fin.find_spec hex⟩
  · have h0 : w j = 0 := not_not.mp (Fin.find_min hex hj)
    simp [h0]

/-! ## The two parameter conventions

`CL.lineParam u₀ w x` divides by the direction's first nonzero coordinate; `Line.param ℓ x`
reads off that coordinate of `x`, which is correct only because the canonical-line test's
directions are normalized and its base points vanish there. Both compute *the* parameter `t` of
a point `u₀ + t w` on the line, and that is the form in which they can be compared. -/

/-- `CL.lineParam` recovers the parameter of a point on the line. -/
theorem lineParam_eq_of_mem {w : Fin n → F} (hw : ∃ j, w j ≠ 0) (u₀ : Fin n → F) (t : F) :
    CL.lineParam u₀ w (u₀ + t • w) = t := by
  simp only [CL.lineParam, dif_pos hw]
  set j := Fin.find (fun j => w j ≠ 0) hw with hj
  have hwj : w j ≠ 0 := Fin.find_spec hw
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
  exact mul_div_cancel_right₀ t hwj

/-- And so does `Line.param`, on the canonical presentation the canonical-line test uses: the
direction's first nonzero coordinate is `1` and the base point vanishes there, which is what
makes reading off that one coordinate correct. -/
theorem param_through_eq_of_mem {v : Fin n → F} (hv : ∃ j, v j ≠ 0) (u : Fin n → F) (t : F) :
    Line.param (Line.through u v) ((Line.through u v).1 + t • (Line.through u v).2) = t := by
  classical
  set j := Fin.find (fun k => v k ≠ 0) hv with hj
  have hvj : v j ≠ 0 := Fin.find_spec hv
  have hthr : Line.through u v = (u - u j • ((v j)⁻¹ • v), (v j)⁻¹ • v) := by
    rw [Line.through, dif_pos hv]
  have hd2 : (Line.through u v).2 = (v j)⁻¹ • v := by rw [hthr]
  have hex' : ∃ k, ((Line.through u v).2) k ≠ 0 := by
    refine ⟨j, ?_⟩
    rw [hd2]
    simpa using mul_ne_zero (inv_ne_zero hvj) hvj
  have hfind : Fin.find (fun k => ((Line.through u v).2) k ≠ 0) hex' = j := by
    rw [Fin.find_eq_iff]
    refine ⟨?_, fun k hk => ?_⟩
    · rw [hd2]
      simpa using mul_ne_zero (inv_ne_zero hvj) hvj
    · have h0 : v k = 0 := not_not.mp (Fin.find_min hv (hj ▸ hk))
      rw [hd2]
      simp [h0]
  have hb : (Line.through u v).1 j = 0 := by
    rw [hthr]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [inv_mul_cancel₀ hvj, mul_one, sub_self]
  have hd : (Line.through u v).2 j = 1 := by
    rw [hd2]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hvj
  simp only [Line.param, dif_pos hex', hfind, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb, hd,
    mul_one, zero_add]

/-! ## The seeded test's canonical representative, in general

`rep w x` zeroes the coordinate of `x` at the *first nonzero coordinate of `w`*. Under
reversal, the first nonzero coordinate of `ρ dir` is the reversal of the **last** nonzero
coordinate of `dir`, whereas `Line.through` zeroes the coordinate at the **first** nonzero
coordinate of `dir`. So on a diagonal line the two tests pick *different* base points, and the
reparametrization between their answer polynomials is affine rather than linear --- this is the
"canonicalization and rebasing" of `rem:lidt-cl-adapter`. On an axis-parallel line the first and
last nonzero coordinates coincide and the shift vanishes, which is why the two base points agree
there. -/

/-- The pivot set of any line is its direction's first nonzero coordinate. -/
theorem pivots_span_singleton {w : Fin n → F} (hw : ∃ j, w j ≠ 0) :
    pivots (span F {w}) = {Fin.find (fun j => w j ≠ 0) hw} := by
  classical
  set p := Fin.find (fun j => w j ≠ 0) hw with hp
  have hwp : w p ≠ 0 := Fin.find_spec hw
  have hle : ∀ k ≤ (p : ℕ), (span F {w} ⊓ tail n k : Submodule F (Fin n → F)) = span F {w} := by
    intro k hk
    refine inf_eq_left.mpr ?_
    rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_tail]
    intro i hi
    exact not_not.mp (Fin.find_min hw (by rw [hp] at *; omega))
  have hgt : (span F {w} ⊓ tail n ((p : ℕ) + 1) : Submodule F (Fin n → F)) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨hxs, hxt⟩ := hx
    simp only [SetLike.mem_coe] at hxs hxt
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hxs
    rw [mem_tail] at hxt
    have hzero := hxt p (Nat.lt_succ_self _)
    rw [← hc] at hzero ⊢
    simp only [Pi.smul_apply, smul_eq_mul] at hzero
    rcases mul_eq_zero.mp hzero with h | h
    · simp [h]
    · exact absurd h hwp
  have hrank : finrank F (span F {w}) = 1 := finrank_span_singleton (by
    intro h
    exact hwp (by rw [h]; rfl))
  have hmem : p ∈ pivots (span F {w}) := by
    rw [mem_pivots, dimTail, dimTail, hle (p : ℕ) le_rfl, hgt, finrank_bot, hrank]
    exact Nat.zero_lt_one
  have hcard : (pivots (span F {w})).card = 1 := by rw [card_pivots, hrank]
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
  rw [hj] at hmem ⊢
  rw [Finset.mem_singleton] at hmem
  rw [hmem]

/-- **The seeded test's base point, in closed form.** -/
theorem rep_eq {w : Fin n → F} (hw : ∃ j, w j ≠ 0) (x : Fin n → F) :
    canonLin (span F {w}) x
      = x - (x (Fin.find (fun j => w j ≠ 0) hw)
          / w (Fin.find (fun j => w j ≠ 0) hw)) • w := by
  classical
  set p := Fin.find (fun j => w j ≠ 0) hw with hp
  have hwp : w p ≠ 0 := Fin.find_spec hw
  refine projection_eq_of (isCompl_canonCompl (span F {w})).symm ?_ ?_
  · rw [canonCompl, mem_coordSub]
    intro i hi
    rw [pivots_span_singleton hw, Finset.mem_singleton] at hi
    subst hi
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_cancel₀ _ hwp, sub_self]
  · rw [sub_sub_cancel]
    exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩

omit [DecidableEq F] in
/-- The base point depends only on the line, not on the point of it that produced it. -/
theorem rep_add_smul (w x : Fin n → F) (t : F) :
    canonLin (span F {w}) (x + t • w) = canonLin (span F {w}) x := by
  have hker : (t • w) ∈ LinearMap.ker (canonLin (span F {w})) := by
    rw [ker_canonLin]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)
  rw [map_add, (LinearMap.mem_ker).mp hker, add_zero]

/-! ## When two lines through a point coincide

The diagonal weight count needs this: the canonical-line test's diagonal samples `(j, v)` that
produce a given line are exactly those whose direction is *proportional* to it, which is why
several of them contribute and the weight is a sum rather than a single term. -/

/-- The canonical presentation, unfolded. -/
theorem through_eq {u z : Fin n → F} (hz : ∃ k, z k ≠ 0) :
    Line.through u z
      = (u - u (Fin.find (fun k => z k ≠ 0) hz) •
            ((z (Fin.find (fun k => z k ≠ 0) hz))⁻¹ • z),
          (z (Fin.find (fun k => z k ≠ 0) hz))⁻¹ • z) := by
  rw [Line.through, dif_pos hz]

/-- The canonical direction, projected out. -/
theorem through_snd {u z : Fin n → F} (hz : ∃ k, z k ≠ 0) :
    (Line.through u z).2 = (z (Fin.find (fun k => z k ≠ 0) hz))⁻¹ • z := by
  rw [through_eq hz]

/-- The canonical base point, projected out. -/
theorem through_fst {u z : Fin n → F} (hz : ∃ k, z k ≠ 0) :
    (Line.through u z).1 = u - u (Fin.find (fun k => z k ≠ 0) hz) •
      ((z (Fin.find (fun k => z k ≠ 0) hz))⁻¹ • z) := by
  rw [through_eq hz]

/-- The point a canonical presentation was built from lies on the line it presents. -/
theorem through_mem {u z : Fin n → F} (hz : ∃ k, z k ≠ 0) :
    u = (Line.through u z).1
      + (u (Fin.find (fun k => z k ≠ 0) hz)) • (Line.through u z).2 := by
  rw [through_fst hz, through_snd hz, sub_add_cancel]

/-- **Two lines through the same point coincide exactly when their directions are
proportional.** -/
theorem through_eq_through_iff {u w z : Fin n → F} (hw : ∃ k, w k ≠ 0) (hz : ∃ k, z k ≠ 0) :
    Line.through u z = Line.through u w ↔ ∃ c : F, c ≠ 0 ∧ z = c • w := by
  classical
  constructor
  · intro h
    set pz := Fin.find (fun k => z k ≠ 0) hz with hpz
    set pw := Fin.find (fun k => w k ≠ 0) hw with hpw
    have hzp : z pz ≠ 0 := Fin.find_spec hz
    have hwp : w pw ≠ 0 := Fin.find_spec hw
    have hdir : (z pz)⁻¹ • z = (w pw)⁻¹ • w := by
      have h2 := congrArg Prod.snd h
      rwa [through_eq hz, through_eq hw] at h2
    refine ⟨z pz * (w pw)⁻¹, mul_ne_zero hzp (inv_ne_zero hwp), ?_⟩
    have h4 : (z pz) • ((z pz)⁻¹ • z) = (z pz) • ((w pw)⁻¹ • w) := by rw [hdir]
    rw [smul_smul, mul_inv_cancel₀ hzp, one_smul, smul_smul] at h4
    exact h4
  · rintro ⟨c, hc, rfl⟩
    have hcw : ∃ k, (c • w) k ≠ 0 := by
      obtain ⟨k, hk⟩ := hw
      exact ⟨k, by simpa using mul_ne_zero hc hk⟩
    have hfind : Fin.find (fun k => (c • w) k ≠ 0) hcw
        = Fin.find (fun k => w k ≠ 0) hw := find_smul hc hw hcw
    have hwp : w (Fin.find (fun k => w k ≠ 0) hw) ≠ 0 := Fin.find_spec hw
    have hsame : ((c • w) (Fin.find (fun k => (c • w) k ≠ 0) hcw))⁻¹ • (c • w)
        = (w (Fin.find (fun k => w k ≠ 0) hw))⁻¹ • w := by
      rw [hfind]
      simp only [Pi.smul_apply, smul_eq_mul, smul_smul, mul_inv_rev]
      congr 1
      field_simp
    rw [through_eq hcw, through_eq hw, hsame, hfind]

end Scale

end MIPRE.LIDT.Adapter

end

/- MIPRE.Background.LIDT.Soundness -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Quantum soundness of the classical low individual degree test

Theorem `thm:main-formal` of Ji, Natarajan, Vidick, Wright, Yuen, *Quantum soundness of
the classical low individual degree test* (arXiv:2009.12982), for the game
`MIPRE.LIDT.lidtGame`: a strategy passing the test with probability `≥ 1 - ε` has point
measurements consistent, up to the error `lidtError`, with the evaluations of a single
projective measurement with outcomes in the polynomials of individual degree `≤ d` (one
per player, the two being consistent with each other).

Two corrections to the printed statement, established by the MIPStarRE formalization
(`MIPRE.Background.LIDT.MIPStarRE`), are built in: the sampling parameter `k` satisfies
`400·m·d ≤ k` (the paper prints `m·d ≤ k`) and `0 < k`. The parameter `k` is free, since
the error has both a factor `k²` and a term `exp(−k / (2560000 m²))`.

The proof is delegated to `MIPStarRE.LDT.Test.mainFormal` through the bridge in
`MIPRE.Background.LIDT.Bridge` (`Bridge.soundness`), which translates our game,
strategies, measurements and consistency relation into MIPStarRE's and back.
-/

namespace MIPRE.LIDT

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ} [NeZero m]

/-- **Quantum soundness of the classical low individual degree test**
(JNVWY21qld, `thm:main-formal`, with the corrections `400·m·d ≤ k` and `0 < k`).

If a strategy `S` for the `(m, q, d)`-low individual degree test, `q = |F|`, passes with
probability at least `1 - ε`, and `k ≥ 400·m·d` is positive, then there are projective
measurements `GA`, `GB` on the two players' spaces with outcomes in the polynomials of
individual degree at most `d` such that, with `δ = lidtError m d q k ε` and for a uniform
point `u`: A's point measurement at `u` is `δ`-consistent with `GB` evaluated at `u`,
`GA` evaluated at `u` is `δ`-consistent with B's point measurement at `u`, and `GA` and
`GB` are `δ`-consistent. Consistency is `MIPRE.inconsistency`,
`𝔼_{x∼μ} ∑_{a≠b} ⟨ψ| M^x_a ⊗ N^x_b |ψ⟩`. -/
theorem lowIndividualDegree_soundness
    (S : TensorProductStrategy (lidtGame F m d)) (ε : ℝ) (hS : 1 - ε ≤ S.value)
    (k : ℕ) (hk : 400 * m * d ≤ k) (hk0 : 0 < k) :
    ∃ GA : ProjectiveMeasurement Unit (LowIndDegPoly (F := F) (m := m) (d := d))
        (Matrix (Fin S.dA) (Fin S.dA) ℂ),
    ∃ GB : ProjectiveMeasurement Unit (LowIndDegPoly (F := F) (m := m) (d := d))
        (Matrix (Fin S.dB) (Fin S.dB) ℂ),
      inconsistency (uniform (Point F m)) S.ψ (pointPOVMA S) (evalPOVM GB) ≤
          lidtError m d (Fintype.card F) k ε ∧
        inconsistency (uniform (Point F m)) S.ψ (evalPOVM GA) (pointPOVMB S) ≤
          lidtError m d (Fintype.card F) k ε ∧
        inconsistency (uniform Unit) S.ψ (fun _ => GA.toPOVM ()) (fun _ => GB.toPOVM ()) ≤
          lidtError m d (Fintype.card F) k ε :=
  Bridge.soundness S ε hS k hk hk0

end MIPRE.LIDT

end

/- MIPRE.Background.LIDT.Adapter.Seeds -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The seeded-CL adapter, part 3: choosing a seed

The adapter must turn a line of the canonical-line test into a *seeded* description of that
line, which means choosing one of the `q/m` seeds in the relevant `χ`-fibre
(`MIPRE.LIDT.CL.card_chi_fiber`). `seedOf` is the explicit choice, indexed by the fibre
position: `seedOf hm i r` is the `r`-th seed with `χ = i`, and `chi_seedOf` says so.

`card_chi_fiber` proves the fibre has `q/m` elements by exhibiting an equivalence with
`Fin (q/m)`; `seedOf` is that equivalence's inverse, extracted so that the adapter can name a
seed rather than merely know one exists. `seedOf_injective` is the other half, and it is what
makes the averaging count: the `q/m` seeds `seedOf hm i r` are distinct, so averaging a choice
over `r` is averaging over the whole fibre, which is where the reduction pays back the factor
`q/m` that a fixed choice would cost (see `MIPRE.TensorProductStrategy.exists_one_sub_value_adapt_le`
and the discussion in `planning/lidt-cl-adapter.md`).
-/

namespace MIPRE.LIDT.Adapter

open Finset MIPRE.LIDT MIPRE.LIDT.CL

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ} [NeZero m]

/-- The `r`-th seed of the `χ`-fibre over `i`, under the fixed bijection `F ≃ Fin q`. -/
noncomputable def seedOf (hm : m ∣ Fintype.card F) (i : Fin m) (r : Fin (Fintype.card F / m)) : F :=
  (Fintype.equivFin F).symm ⟨(i : ℕ) * (Fintype.card F / m) + (r : ℕ), by
    have hmc : m * (Fintype.card F / m) = Fintype.card F := Nat.mul_div_cancel' hm
    have hi : (i : ℕ) + 1 ≤ m := i.isLt
    calc (i : ℕ) * (Fintype.card F / m) + (r : ℕ)
        < (i : ℕ) * (Fintype.card F / m) + (Fintype.card F / m) := by omega
      _ = ((i : ℕ) + 1) * (Fintype.card F / m) := by ring
      _ ≤ m * (Fintype.card F / m) := Nat.mul_le_mul_right _ hi
      _ = Fintype.card F := hmc⟩

omit [Field F] [DecidableEq F] [NeZero m] in
@[simp] theorem equivFin_seedOf (hm : m ∣ Fintype.card F) (i : Fin m)
    (r : Fin (Fintype.card F / m)) :
    ((Fintype.equivFin F) (seedOf hm i r) : ℕ)
      = (i : ℕ) * (Fintype.card F / m) + (r : ℕ) := by
  rw [seedOf, Equiv.apply_symm_apply]

omit [DecidableEq F] in
/-- **`seedOf hm i r` lies in the fibre over `i`.** -/
@[simp] theorem chi_seedOf (hm : m ∣ Fintype.card F) (i : Fin m)
    (r : Fin (Fintype.card F / m)) : chi hm (seedOf hm i r) = i := by
  have hr : (r : ℕ) < Fintype.card F / m := r.isLt
  refine Fin.ext ?_
  rw [chi_val, equivFin_seedOf, mul_comm, Nat.mul_add_div (card_div_pos hm),
    Nat.div_eq_of_lt hr, add_zero]

omit [Field F] [DecidableEq F] [NeZero m] in
/-- The `q/m` seeds of a fibre are distinct, so averaging a choice over `r` averages over the
whole fibre. -/
theorem seedOf_injective (hm : m ∣ Fintype.card F) (i : Fin m) :
    Function.Injective (seedOf hm i) := by
  intro r r' h
  have h' := congrArg (fun s => ((Fintype.equivFin F) s : ℕ)) h
  simp only [equivFin_seedOf] at h'
  exact Fin.ext (by omega)

end MIPRE.LIDT.Adapter

end

/- MIPRE.Background.LIDT.Presentation -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The seeded low-degree questions as CL functions, on any registers

The paper's typed CL functions `L_Point`, `L_ALine`, `L_DLine` (`ldt.tex`, `eq:cl-ptf` to
`eq:cl-dlnf`) act on three registers of an ambient space: a point register `V_pt ≅ F^n`, a
coordinate (seed) register `V_coord ≅ F` and a direction register `V_dir ≅ F^n`. The answer-reduced
sampler (`sec:ar-verifier`) uses six copies of them on *overlapping* registers of one ambient
space, so the registers are data here: `Regs ι n` places them in the coordinates `ι` of the
ambient space by two injections and a coordinate.

Every type gets a three-level presentation (`pres`), the levels being the seed, then the
direction, then everything else; the paper's one- and two-level functions are the same with
trivial levels, as in `QLD.PauliCL.presentation`. The presentations are exact on the whole space
(`pres_exactlyOn`), and their full evaluation, read back through the registers (`questionOf`), is
the seeded test's question `LIDT.CL.Sample.question` for the sample the registers carry
(`questionOf_eval`).
-/

noncomputable section

namespace MIPRE.CL

open Finset

/-- **Summing over vectors through an injection of coordinates**: `x ↦ x ∘ e` has fibres of
size `q^{|ι| - |κ|}`. -/
theorem sum_comp_injective {κ ι F M : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F] [AddCommMonoid M] (e : κ → ι)
    (he : Function.Injective e) (g : (κ → F) → M) :
    ∑ x : ι → F, g (x ∘ e)
      = (Fintype.card F ^ (Fintype.card ι - Fintype.card κ)) • ∑ y : κ → F, g y := by
  classical
  rw [← Finset.sum_fiberwise (univ : Finset (ι → F)) (fun x => x ∘ e) (fun x => g (x ∘ e)),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2], Finset.sum_const]
  congr 1
  have hc : (univ.filter fun x : ι → F => x ∘ e = y).card
      = Fintype.card ({c : ι // c ∉ Set.range e} → F) := by
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun x c => x.1 c.1
        invFun := fun z => ⟨fun c => if h : ∃ k, e k = c then y h.choose
          else z ⟨c, fun ⟨k, hk⟩ => h ⟨k, hk⟩⟩, ?_⟩
        left_inv := ?_
        right_inv := ?_ }
    · funext k
      have h : ∃ k', e k' = e k := ⟨k, rfl⟩
      simp only [Function.comp_apply, dif_pos h]
      rw [he h.choose_spec]
    · rintro ⟨x, hx⟩
      apply Subtype.ext
      funext c
      simp only
      split_ifs with h
      · rw [← hx, Function.comp_apply, h.choose_spec]
      · rfl
    · intro z
      funext c
      simp only
      rw [dif_neg fun ⟨k, hk⟩ => c.2 ⟨k, hk⟩]
  rw [hc, Fintype.card_fun, Fintype.card_subtype_compl, Set.card_range_of_injective he]

end MIPRE.CL

namespace MIPRE.LIDT.CL

open Finset MIPRE.CL

/-- The three registers of a copy of the low-degree test in an ambient space with coordinates
`ι`: the point and direction registers, each `n` coordinates, and the seed coordinate. -/
structure Regs (ι : Type*) (n : ℕ) where
  /-- The point register. -/
  pt : Fin n → ι
  /-- The direction register. -/
  dir : Fin n → ι
  /-- The coordinate (seed) register. -/
  coord : ι
  pt_injective : Function.Injective pt
  dir_injective : Function.Injective dir
  pt_ne_dir : ∀ i j, pt i ≠ dir j
  pt_ne_coord : ∀ i, pt i ≠ coord
  dir_ne_coord : ∀ j, dir j ≠ coord

/-- **A seed selector**: the block index `χ(s)` a sampler computes from a seed, with a
permutation `π` of the seeds under which it is the test's own `chi`. The test's `chi` numbers the
field by `Fintype.equivFin`, which no program can compute; an effective sampler uses an explicit
selector with the same block sizes, and the permutation, which only the analysis sees, carries
its questions to the test's (`questionOf_eval`). `Sel.canonical` is the test's own selector. -/
structure Sel (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) [NeZero n]
    (hn : n ∣ Fintype.card F) where
  /-- The selector. -/
  χ : F → Fin n
  /-- The permutation of the seeds. -/
  π : F ≃ F
  chi_π : ∀ s, chi hn (π s) = χ s

namespace Sel

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ} [NeZero n]

/-- The test's own selector. -/
def canonical (hn : n ∣ Fintype.card F) : Sel F n hn := ⟨chi hn, Equiv.refl F, fun _ => rfl⟩

omit [DecidableEq F] in
/-- **Any selector with blocks of size `q / n`** is a seed selector: the permutation matching it
to the test's `chi` exists. -/
theorem exists_perm (hn : n ∣ Fintype.card F) (χ : F → Fin n)
    (hχ : ∀ i, (Finset.univ.filter fun s => χ s = i).card = Fintype.card F / n) :
    ∃ π : F ≃ F, ∀ s, chi hn (π s) = χ s := by
  classical
  have hfib : ∀ i : Fin n, {s // χ s = i} ≃ {s // chi hn s = i} := fun i =>
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype, hχ i, card_chi_fiber hn i])
  exact ⟨Equiv.ofFiberEquiv hfib, fun s => Equiv.ofFiberEquiv_map hfib s⟩

/-- The seed selector of a selector with blocks of size `q / n`. -/
noncomputable def ofSelector (hn : n ∣ Fintype.card F) (χ : F → Fin n)
    (hχ : ∀ i, (Finset.univ.filter fun s => χ s = i).card = Fintype.card F / n) : Sel F n hn :=
  ⟨χ, (exists_perm hn χ hχ).choose, (exists_perm hn χ hχ).choose_spec⟩

end Sel

namespace Regs

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {n : ℕ} (R : Regs ι n)
variable {F : Type*} [Field F]

/-! ## Reading and writing registers -/

/-- The point a vector carries. -/
def ptOf (x : ι → F) : Point F n := fun i => x (R.pt i)

/-- The direction a vector carries. -/
def dirOf (x : ι → F) : Point F n := fun i => x (R.dir i)

/-- Write a point into the point register, zero elsewhere. -/
def putPt : Point F n →ₗ[F] (ι → F) := Function.ExtendByZero.linearMap F R.pt

/-- Write a direction into the direction register, zero elsewhere. -/
def putDir : Point F n →ₗ[F] (ι → F) := Function.ExtendByZero.linearMap F R.dir

omit [DecidableEq ι] [Fintype ι] in
@[simp] theorem putPt_pt (w : Point F n) (i : Fin n) : R.putPt w (R.pt i) = w i := by
  simp [putPt, R.pt_injective.extend_apply]

omit [DecidableEq ι] [Fintype ι] in
@[simp] theorem putDir_dir (w : Point F n) (i : Fin n) : R.putDir w (R.dir i) = w i := by
  simp [putDir, R.dir_injective.extend_apply]

omit [DecidableEq ι] [Fintype ι] in
theorem putPt_of_not {c : ι} (h : ∀ i, R.pt i ≠ c) (w : Point F n) : R.putPt w c = 0 := by
  simp only [putPt, Function.ExtendByZero.linearMap_apply]
  rw [Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => h i hi]
  rfl

omit [DecidableEq ι] [Fintype ι] in
theorem putDir_of_not {c : ι} (h : ∀ i, R.dir i ≠ c) (w : Point F n) : R.putDir w c = 0 := by
  simp only [putDir, Function.ExtendByZero.linearMap_apply]
  rw [Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => h i hi]
  rfl

omit [DecidableEq ι] [Fintype ι] in
@[simp] theorem ptOf_putPt (w : Point F n) : R.ptOf (R.putPt w) = w := by
  funext i; simp [ptOf]

omit [DecidableEq ι] [Fintype ι] in
@[simp] theorem dirOf_putDir (w : Point F n) : R.dirOf (R.putDir w) = w := by
  funext i; simp [dirOf]

omit [DecidableEq ι] [Fintype ι] in
@[simp] theorem dirOf_putPt (w : Point F n) : R.dirOf (R.putPt w) = 0 := by
  funext j; exact R.putPt_of_not (fun i => R.pt_ne_dir i j) w

omit [DecidableEq ι] [Fintype ι] in
@[simp] theorem ptOf_putDir (w : Point F n) : R.ptOf (R.putDir w) = 0 := by
  funext i; exact R.putDir_of_not (fun j h => R.pt_ne_dir i j h.symm) w

omit [DecidableEq ι] [Fintype ι] in
@[simp] theorem putPt_coord (w : Point F n) : R.putPt w R.coord = 0 :=
  R.putPt_of_not R.pt_ne_coord w

omit [DecidableEq ι] [Fintype ι] in
@[simp] theorem putDir_coord (w : Point F n) : R.putDir w R.coord = 0 :=
  R.putDir_of_not R.dir_ne_coord w

/-! ## The register sets -/

/-- The seed register. -/
def coordSet : Finset ι := {R.coord}

/-- The direction register. -/
def dirSet : Finset ι := univ.image R.dir

/-- Everything else: the point register and the coordinates no copy of the test reads. -/
def finalSet : Finset ι := (univ \ R.coordSet) \ R.dirSet

theorem dirSet_subset : R.dirSet ⊆ univ \ R.coordSet := by
  intro c hc
  obtain ⟨j, -, rfl⟩ := mem_image.mp hc
  simp [coordSet, R.dir_ne_coord j]

theorem pt_mem_finalSet (i : Fin n) : R.pt i ∈ R.finalSet := by
  simp only [finalSet, coordSet, dirSet, mem_sdiff, mem_univ, mem_singleton, mem_image,
    true_and, not_exists]
  exact ⟨R.pt_ne_coord i, fun j h => R.pt_ne_dir i j h.symm⟩

omit [Fintype ι] in
theorem dir_mem_dirSet (j : Fin n) : R.dir j ∈ R.dirSet := mem_image_of_mem _ (mem_univ j)

theorem proj_finalSet_putPt (w : Point F n) : proj R.finalSet (R.putPt w) = R.putPt w := by
  refine proj_eq_self_iff.mpr fun c hc =>
    R.putPt_of_not (fun i h => hc (by subst h; exact R.pt_mem_finalSet i)) w

omit [Fintype ι] in
theorem proj_dirSet_putDir (w : Point F n) : proj R.dirSet (R.putDir w) = R.putDir w := by
  refine proj_eq_self_iff.mpr fun c hc =>
    R.putDir_of_not (fun j h => hc (by subst h; exact R.dir_mem_dirSet j)) w

theorem ptOf_proj_finalSet (x : ι → F) : R.ptOf (proj R.finalSet x) = R.ptOf x := by
  funext i; simp [ptOf, proj_apply_of_mem (R.pt_mem_finalSet i)]

omit [Fintype ι] in
theorem dirOf_proj_dirSet (x : ι → F) : R.dirOf (proj R.dirSet x) = R.dirOf x := by
  funext j; simp [dirOf, proj_apply_of_mem (R.dir_mem_dirSet j)]

/-! ## The stage maps -/

/-- `π_i`, zeroing the first `i` coordinates, as a linear map. -/
def zeroBelowLin (i : Fin n) : Point F n →ₗ[F] Point F n where
  toFun := zeroBelow i
  map_add' x y := by funext k; simp only [zeroBelow, Pi.add_apply]; split_ifs <;> simp
  map_smul' c x := by funext k; simp only [zeroBelow, Pi.smul_apply]; split_ifs <;> simp

/-- A linear map of the point register, as a map on the final register. -/
def ptLin (A : Point F n →ₗ[F] Point F n) : RegLinear F R.finalSet :=
  RegLinear.ofLinearMap R.finalSet (R.putPt ∘ₗ A ∘ₗ LinearMap.funLeft F F R.pt)

theorem ptLin_apply (A : Point F n →ₗ[F] Point F n) (x : ι → F) :
    R.ptLin A x = R.putPt (A (R.ptOf x)) := by
  simp only [ptLin, RegLinear.ofLinearMap_apply, LinearMap.comp_apply]
  rw [show (LinearMap.funLeft F F R.pt) (proj R.finalSet x) = R.ptOf (proj R.finalSet x) from rfl,
    R.ptOf_proj_finalSet, R.proj_finalSet_putPt]

/-- `π_i` of the direction register. -/
def dirLin (i : Fin n) : RegLinear F R.dirSet :=
  RegLinear.ofLinearMap R.dirSet (R.putDir ∘ₗ zeroBelowLin i ∘ₗ LinearMap.funLeft F F R.dir)

omit [Fintype ι] in
theorem dirLin_apply (i : Fin n) (x : ι → F) :
    R.dirLin i x = R.putDir (zeroBelow i (R.dirOf x)) := by
  simp only [dirLin, RegLinear.ofLinearMap_apply, LinearMap.comp_apply]
  rw [show (LinearMap.funLeft F F R.dir) (proj R.dirSet x) = R.dirOf (proj R.dirSet x) from rfl,
    R.dirOf_proj_dirSet]
  exact R.proj_dirSet_putDir _

variable [Fintype F] [DecidableEq F] [NeZero n] {hn : n ∣ Fintype.card F} (S : Sel F n hn)

/-- The first stage: the seed, for the two line types. -/
def seedLin : Ty → RegLinear F R.coordSet
  | .point => 0
  | _ => RegLinear.id _

/-- The second stage: `π_{χ(s)}` of the direction, for the diagonal type. -/
def secondLin : Ty → F → RegLinear F R.dirSet
  | .dline, s => R.dirLin (S.χ s)
  | _, _ => 0

/-- The third stage: the canonical base point of the line through the point. -/
def finalLin : Ty → F → Point F n → RegLinear F R.finalSet
  | .point, _, _ => R.ptLin LinearMap.id
  | .aline, s, _ => R.ptLin (MIPRE.CL.canonLin (Submodule.span F {Pi.single (S.χ s) 1}))
  | .dline, _, v => R.ptLin (MIPRE.CL.canonLin (Submodule.span F {v}))

/-- **The three-level presentation** of the question of type `t`: seed, then direction, then
the point register and everything else. -/
def pres (t : Ty) : CLFun F ι 3 :=
  .cons R.coordSet (R.seedLin t) fun y =>
    .cons R.dirSet (R.secondLin S t (y R.coord)) fun z =>
      .cons R.finalSet (R.finalLin S t (y R.coord) (R.dirOf z)) fun _ => .zero

theorem pres_exactlyOn (t : Ty) : (R.pres S t).ExactlyOn univ :=
  ⟨subset_univ _, fun _ => ⟨R.dirSet_subset, fun _ => ⟨Subset.rfl, fun _ => Finset.sdiff_self _⟩⟩⟩

/-- Read the question of type `t` off a vector, the seed decoded by the selector's permutation. -/
def questionOf (t : Ty) (x : ι → F) : Question F n :=
  match t with
  | .point => .point (R.ptOf x)
  | .aline => .aline (R.ptOf x) (S.π (x R.coord))
  | .dline => .dline (R.ptOf x) (S.π (x R.coord)) (R.dirOf x)

/-- The sample a vector carries, with both types `t`, the seed decoded by the selector's
permutation. -/
def sampleOf (t : Ty) (x : ι → F) : Sample F n := ⟨t, t, R.ptOf x, S.π (x R.coord), R.dirOf x⟩

omit [DecidableEq ι] [Fintype ι] [NeZero n] in
theorem not_mem_coordSet_pt (i : Fin n) : R.pt i ∉ R.coordSet := by
  simp [coordSet, R.pt_ne_coord i]

omit [Fintype ι] [NeZero n] in
theorem not_mem_dirSet_pt (i : Fin n) : R.pt i ∉ R.dirSet := by
  simp only [dirSet, mem_image, mem_univ, true_and, not_exists]
  exact fun j h => R.pt_ne_dir i j h.symm

omit [DecidableEq ι] [Fintype ι] [NeZero n] in
theorem not_mem_coordSet_dir (j : Fin n) : R.dir j ∉ R.coordSet := by
  simp [coordSet, R.dir_ne_coord j]

omit [DecidableEq ι] [Fintype ι] [NeZero n] in
theorem coord_mem_coordSet : R.coord ∈ R.coordSet := mem_singleton_self _

/-- **The presentation computes the seeded question** of the sample the registers carry. -/
theorem questionOf_eval (t : Ty) (x : ι → F) :
    R.questionOf S t ((R.pres S t).eval x) = (R.sampleOf S t x).question hn t := by
  have hpt : ∀ i, (proj R.dirSetᶜ (proj R.coordSetᶜ x)) (R.pt i) = x (R.pt i) := fun i => by
    rw [proj_apply_of_mem (by simpa using R.not_mem_dirSet_pt i),
      proj_apply_of_mem (by simpa using R.not_mem_coordSet_pt i)]
  have hptOf : R.ptOf (proj R.dirSetᶜ (proj R.coordSetᶜ x)) = R.ptOf x := funext hpt
  have hdirOf : R.dirOf (proj R.coordSetᶜ x) = R.dirOf x := by
    funext j
    simp only [dirOf]
    rw [proj_apply_of_mem (by simpa using R.not_mem_coordSet_dir j)]
  have hcoord : (proj R.coordSet x) R.coord = x R.coord := proj_apply_of_mem R.coord_mem_coordSet x
  cases t with
  | point =>
    simp only [pres, CLFun.eval_cons, CLFun.eval_zero, seedLin, secondLin, finalLin,
      RegLinear.zero_apply, zero_add, add_zero, ptLin_apply, LinearMap.id_apply, hptOf]
    simp [questionOf, sampleOf, Sample.question]
  | aline =>
    simp only [pres, CLFun.eval_cons, CLFun.eval_zero, seedLin, secondLin, finalLin,
      RegLinear.zero_apply, RegLinear.id_apply, zero_add, add_zero, ptLin_apply, hptOf, hcoord]
    simp only [questionOf, sampleOf, Sample.question, rep, S.chi_π]
    congr 1
    · funext i
      simp only [ptOf, Pi.add_apply]
      rw [proj_apply_of_not_mem (R.not_mem_coordSet_pt i), zero_add, R.putPt_pt]
    · simp [hcoord]
  | dline =>
    simp only [pres, CLFun.eval_cons, CLFun.eval_zero, seedLin, secondLin, finalLin,
      RegLinear.id_apply, add_zero, ptLin_apply, dirLin_apply, hptOf, hcoord, hdirOf]
    simp only [dirOf_putDir]
    simp only [questionOf, sampleOf, Sample.question, rep, S.chi_π]
    congr 1
    · funext i
      simp only [ptOf, Pi.add_apply]
      rw [proj_apply_of_not_mem (R.not_mem_coordSet_pt i), R.putDir_of_not
        (fun j h => R.pt_ne_dir i j h.symm), R.putPt_pt]
      simp
    · simp [hcoord]
    · funext j
      simp only [dirOf, Pi.add_apply]
      rw [proj_apply_of_not_mem (R.not_mem_coordSet_dir j), R.putDir_dir,
        R.putPt_of_not (fun i => R.pt_ne_dir i j)]
      simp

/-! ## The law of the sample -/

omit [DecidableEq ι] [Fintype ι] [DecidableEq F] [NeZero n] in
/-- The registers, as one injection of `Fin n ⊕ (Unit ⊕ Fin n)`. -/
theorem embed_injective :
    Function.Injective (Sum.elim R.pt (Sum.elim (fun _ : Unit => R.coord) R.dir)) := by
  rintro (i | _ | j) (i' | _ | j') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
  · rw [R.pt_injective h]
  · exact absurd h (R.pt_ne_coord i)
  · exact absurd h (R.pt_ne_dir i j')
  · exact absurd h.symm (R.pt_ne_coord i')
  · rfl
  · exact absurd h.symm (R.dir_ne_coord j')
  · exact absurd h.symm (R.pt_ne_dir i' j)
  · exact absurd h (R.dir_ne_coord j)
  · rw [R.dir_injective h]

/-- **Uniform content gives a uniform sample**: summing a function of the sample the registers
carry over all vectors is summing it over all samples, `q^{|ι| - (2n+1)}` times. -/
theorem sum_sampleOf {M : Type*} [AddCommMonoid M] (t : Ty) (g : Sample F n → M) :
    ∑ x : ι → F, g (R.sampleOf S t x)
      = (Fintype.card F ^ (Fintype.card ι - (2 * n + 1))) •
          ∑ u : Point F n, ∑ s : F, ∑ v : Point F n, g ⟨t, t, u, s, v⟩ := by
  classical
  set e := Sum.elim R.pt (Sum.elim (fun _ : Unit => R.coord) R.dir)
  let G : (Fin n ⊕ (Unit ⊕ Fin n) → F) → M := fun y =>
    g ⟨t, t, fun i => y (.inl i), S.π (y (.inr (.inl ()))), fun j => y (.inr (.inr j))⟩
  rw [show (∑ x : ι → F, g (R.sampleOf S t x)) = ∑ x : ι → F, G (x ∘ e) from rfl,
    MIPRE.CL.sum_comp_injective e R.embed_injective G]
  congr 1
  · simp [Fintype.card_sum]; ring_nf
  · rw [← (Equiv.sumArrowEquivProdArrow _ _ F).symm.sum_comp]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← (Equiv.sumArrowEquivProdArrow _ _ F).symm.sum_comp]
    simp only [Fintype.sum_prod_type]
    rw [← (Equiv.funUnique Unit F).symm.sum_comp]
    exact S.π.sum_comp (fun s => ∑ v : Point F n, g ⟨t, t, u, s, v⟩)

end Regs

end MIPRE.LIDT.CL

end

end

/- MIPRE.Background.LIDT.CLHonest -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Honest answers in the seeded CL low-degree test

Piece AR-4 of `planning/answer-reduction.md` needs the completeness of the seeded CL test
(`def:lidt-cl`, `MIPRE.LIDT.CL.accepts`): a tuple of polynomials of individual degree at most `d`,
answered honestly — its values at a point, its restrictions to a line — passes the test on any
two questions of one sample.

* `honest` — the honest answer of a tuple `G` of `ldc` polynomials to a question: the values at
  a point, the coefficients of the restrictions (`MIPRE.LowDegree.lineRestrict`) to an axis-parallel
  or diagonal line.
* `accepts_honest` — the test accepts the honest answers to the two questions of a sample.
* `Regs.sampleOf_eval_question` — reading a sample back off the presentation's output gives the
  question the presentation computes: the base points it outputs are already canonical, so the
  decider's re-derivation of the base point (`rep`) changes nothing. This is what lets a decider
  that reads the sample off a question vector be fed the presentation's questions.
-/

noncomputable section

namespace MIPRE.LIDT.CL

open Finset MIPRE.CL MIPRE.LowDegree

variable {F : Type*} [Field F] {m : ℕ}

/-! ## The canonical base point -/

theorem canonLin_canonLin (S : Submodule F (Fin m → F)) (x : Fin m → F) :
    canonLin S (canonLin S x) = canonLin S x := by
  have h : canonLin S (x - canonLin S x) = 0 := by
    rw [← LinearMap.mem_ker, ker_canonLin]
    exact sub_canonLin_mem S x
  rw [map_sub, sub_eq_zero] at h
  exact h.symm

theorem rep_rep (w u : Point F m) : rep w (rep w u) = rep w u := canonLin_canonLin _ u

/-- A point lies on the line through its canonical base point. -/
theorem exists_eq_rep_add (w u : Point F m) : ∃ t : F, u = rep w u + t • w := by
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (sub_canonLin_mem (Submodule.span F {w}) u)
  exact ⟨t, by rw [rep, ht]; abel⟩

theorem zeroBelow_zeroBelow (i : Fin m) (v : Point F m) :
    zeroBelow i (zeroBelow i v) = zeroBelow i v := by
  funext k
  simp only [zeroBelow]
  split_ifs <;> rfl

/-- The parameter of a point of a line is its parameter, when the line is not a point. -/
theorem add_lineParam_smul [DecidableEq F] (u₀ w : Point F m) (t : F) :
    u₀ + lineParam u₀ w (u₀ + t • w) • w = u₀ + t • w := by
  unfold lineParam
  split_ifs with h
  · have hw := Fin.find_spec h
    congr 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
    field_simp
  · simp only [not_exists, not_not] at h
    have : w = 0 := funext h
    simp [this]

/-! ## Line polynomials -/

/-- The coefficients of the restriction of `p` to the line `u₀ + t w`, as a `LinePoly` of
degree `n`. -/
def lineCo (n : ℕ) (u₀ w : Point F m) (p : MvPolynomial (Fin m) F) : LinePoly F n :=
  fun i => (lineRestrict u₀ w p).coeff i

theorem eval_lineCo {n : ℕ} {u₀ w : Point F m} {p : MvPolynomial (Fin m) F}
    (h : (lineRestrict u₀ w p).natDegree ≤ n) (t : F) :
    (lineCo n u₀ w p).eval t = MvPolynomial.eval (u₀ + t • w) p := by
  rw [LinePoly.eval, ← eval_lineRestrict u₀ w p t]
  change ∑ i : Fin (n + 1), (lineRestrict u₀ w p).coeff i * t ^ (i : ℕ) = _
  rw [Fin.sum_univ_eq_sum_range
    (fun i => (lineRestrict u₀ w p).coeff i * t ^ i) (n + 1)]
  exact (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le h) t).symm

/-- Individual degree at most `d` in each of `m` variables is total degree at most `m d`. -/
theorem totalDegree_le_of_degreeOf_le {d : ℕ} {p : MvPolynomial (Fin m) F}
    (h : ∀ i, p.degreeOf i ≤ d) : p.totalDegree ≤ m * d := by
  classical
  refine Finset.sup_le fun s hs => ?_
  calc (s.sum fun _ e => e) = ∑ i ∈ s.support, s i := rfl
    _ ≤ ∑ i : Fin m, s i := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ ∑ _i : Fin m, d :=
        Finset.sum_le_sum fun i _ => (MvPolynomial.monomial_le_degreeOf i hs).trans (h i)
    _ = m * d := by simp

/-! ## Honest answers -/

variable [Fintype F] [DecidableEq F] [NeZero m] (hm : m ∣ Fintype.card F) {d ldc : ℕ}

/-- **The honest answer** of the tuple `G` to a question: its values at a point, its
restrictions to a line. -/
def honest (G : Fin ldc → MvPolynomial (Fin m) F) : Question F m → Answer F m d ldc
  | .point u => .values fun j => MvPolynomial.eval u (G j)
  | .aline u₀ s => .apolys fun j => lineCo d u₀ (Pi.single (chi hm s) 1) (G j)
  | .dline u₀ _ v => .dpolys fun j => lineCo (m * d) u₀ v (G j)

omit [DecidableEq F] in
theorem fmtOk_honest (G : Fin ldc → MvPolynomial (Fin m) F) (q : Question F m) :
    q.fmtOk (honest hm (d := d) G q) = true := by
  cases q <;> rfl

variable {hm}

omit [NeZero m] in
/-- A line answer against a point on the line: the honest answers agree. -/
theorem lineVsPoint_honest {n : ℕ} {G : Fin ldc → MvPolynomial (Fin m) F} {u₀ w x : Point F m}
    (hx : ∃ t : F, x = u₀ + t • w) (hG : ∀ j, (lineRestrict u₀ w (G j)).natDegree ≤ n) :
    lineVsPoint u₀ w x (fun j => lineCo n u₀ w (G j)) (fun j => MvPolynomial.eval x (G j))
      = true := by
  obtain ⟨t, rfl⟩ := hx
  simp only [lineVsPoint, decide_eq_true_eq]
  refine ⟨⟨t, rfl⟩, fun j => ?_⟩
  rw [eval_lineCo (hG j), add_lineParam_smul]

/-- **The seeded CL test accepts honest answers** to the two questions of a sample, for any tuple
of polynomials of individual degree at most `d`. -/
theorem accepts_honest {G : Fin ldc → MvPolynomial (Fin m) F}
    (hG : ∀ j i, (G j).degreeOf i ≤ d) (sm : Sample F m) (τ τ' : Ty) :
    accepts hm (sm.question hm τ) (sm.question hm τ')
      (honest hm (d := d) G (sm.question hm τ)) (honest hm (d := d) G (sm.question hm τ'))
      = true := by
  have hA : ∀ j, (lineRestrict (rep (Pi.single (chi hm sm.s) 1) sm.u)
      (Pi.single (chi hm sm.s) 1) (G j)).natDegree ≤ d := fun j =>
    (natDegree_lineRestrict_single_le _ _ _).trans (hG j _)
  have hD : ∀ (u₀ v : Point F m) j, (lineRestrict u₀ v (G j)).natDegree ≤ m * d := fun u₀ v j =>
    (natDegree_lineRestrict_le _ _ _).trans (totalDegree_le_of_degreeOf_le (hG j))
  have hlA := exists_eq_rep_add (Pi.single (chi hm sm.s) 1) sm.u
  have hlD := exists_eq_rep_add (zeroBelow (chi hm sm.s) sm.v) sm.u
  simp only [accepts, fmtOk_honest, Bool.true_and]
  cases τ <;> cases τ' <;>
    simp only [Sample.question, honest, subtests, decide_true]
  · exact lineVsPoint_honest hlA hA
  · exact lineVsPoint_honest hlD (hD _ _)
  · exact lineVsPoint_honest hlA hA
  · exact lineVsPoint_honest hlD (hD _ _)

/-! ## Reading the sample back -/

/-- The decider's re-derivation of a question from the sample it reads: the base point made
canonical, the diagonal direction zeroed below the seed's block. -/
def recanon (q : Question F m) : Question F m :=
  match q with
  | .point u => .point u
  | .aline u₀ s => .aline (rep (Pi.single (chi hm s) 1) u₀) s
  | .dline u₀ s v =>
      .dline (rep (zeroBelow (chi hm s) v) u₀) s (zeroBelow (chi hm s) v)

omit [DecidableEq F] in
/-- The sample's own questions are already canonical. -/
theorem recanon_question (sm : Sample F m) (τ : Ty) :
    recanon (hm := hm) (sm.question hm τ) = sm.question hm τ := by
  cases τ <;> simp [recanon, Sample.question, rep_rep, zeroBelow_zeroBelow]

namespace Regs

variable {ι : Type*} [DecidableEq ι] [Fintype ι] (R : Regs ι m) (S : Sel F m hm)

omit [DecidableEq ι] [Fintype ι] in
theorem sampleOf_question (τ : Ty) (y : ι → F) :
    (R.sampleOf S τ y).question hm τ = recanon (hm := hm) (R.questionOf S τ y) := by
  cases τ <;> rfl

/-- **Reading the sample back off the presentation's output** gives the question it computes. -/
theorem sampleOf_eval_question (τ : Ty) (x : ι → F) :
    (R.sampleOf S τ ((R.pres S τ).eval x)).question hm τ = (R.sampleOf S τ x).question hm τ := by
  rw [sampleOf_question, questionOf_eval, recanon_question]

end Regs

end MIPRE.LIDT.CL

end

end

/- MIPRE.Background.LIDT.PresentationQueries -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The queries of the three-level presentation of the seeded test

What a sampler program must compute for `Regs.pres` (`MIPRE/Background/LIDT/Presentation`), level
by level: its marginals (`eval_truncate_one`, `eval_truncate_two`, `eval_pres`), its stage maps
read off a prefix (`mapOfPrefix_zero`, `mapOfPrefix_one`, `mapOfPrefix_two`) and its factor
spaces (`factorOfPrefix_zero`, `factorOfPrefix_one`, `factorOfPrefix_two`); from the fourth level
on there is nothing (`mapOfPrefix_three_le`, `factorOfPrefix_three_le`).

The seed a stage map reads is the prefix's seed coordinate, and the diagonal line's direction is
the prefix's direction register, already cut down by the selector.
-/

noncomputable section

namespace MIPRE.LIDT.CL.Regs

open Finset MIPRE.CL MIPRE.CL.CLFun

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {n : ℕ} (R : Regs ι n)
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [NeZero n] {hn : n ∣ Fintype.card F}
  (S : Sel F n hn)

/-- The linear map of the point register applied at the third stage. -/
def ptMap : Ty → F → Point F n → (Point F n →ₗ[F] Point F n)
  | .point, _, _ => LinearMap.id
  | .aline, s, _ => MIPRE.CL.canonLin (Submodule.span F {Pi.single (S.χ s) 1})
  | .dline, _, v => MIPRE.CL.canonLin (Submodule.span F {v})

omit [Fintype ι] [Fintype F] [DecidableEq F] [NeZero n] in
theorem seedLin_apply (t : Ty) (x : ι → F) :
    R.seedLin t x = if t = .point then 0 else proj R.coordSet x := by
  cases t <;> rfl

omit [Fintype ι] in
theorem secondLin_apply (t : Ty) (s : F) (x : ι → F) :
    R.secondLin S t s x = if t = .dline then R.putDir (zeroBelow (S.χ s) (R.dirOf x)) else 0 := by
  cases t
  · rfl
  · rfl
  · exact R.dirLin_apply _ x

theorem finalLin_apply (t : Ty) (s : F) (v : Point F n) (x : ι → F) :
    R.finalLin S t s v x = R.putPt (ptMap S t s v (R.ptOf x)) := by
  cases t <;> exact R.ptLin_apply _ x

omit [Fintype ι] in
theorem coord_seedLin (t : Ty) (x : ι → F) (s : F) (h : t ≠ .point → x R.coord = s) :
    R.secondLin S t ((R.seedLin t x) R.coord) = R.secondLin S t s := by
  cases t with
  | point => rfl
  | aline => rfl
  | dline =>
    change R.secondLin S _ ((proj R.coordSet x) R.coord) = _
    rw [proj_apply_of_mem R.coord_mem_coordSet, h (by simp)]

omit [NeZero n] in
theorem dirSet_subset_compl : R.dirSet ⊆ R.coordSetᶜ := fun c hc => by
  have := R.dirSet_subset hc
  simp only [mem_sdiff, mem_univ, true_and] at this
  exact mem_compl.mpr this

omit [NeZero n] in
theorem finalSet_subset_compl : R.finalSet ⊆ R.dirSetᶜ ∩ R.coordSetᶜ := fun c hc => by
  simp only [finalSet, mem_sdiff, mem_univ, true_and] at hc
  exact mem_inter.mpr ⟨mem_compl.mpr hc.2, mem_compl.mpr hc.1⟩

/-! ## The marginals -/

theorem eval_truncate_one (t : Ty) (x : ι → F) :
    ((R.pres S t).truncate 1).eval x = R.seedLin t x := by
  simp [pres]

theorem eval_truncate_two (t : Ty) (x : ι → F) :
    ((R.pres S t).truncate 2).eval x = R.seedLin t x + R.secondLin S t (x R.coord) x := by
  simp only [pres, truncate_succ_cons, eval_cons, truncate_zero, eval_zero, add_zero]
  rw [R.coord_seedLin S t x (x R.coord) (fun _ => rfl),
    (R.secondLin S t (x R.coord)).apply_proj_of_subset R.dirSet_subset_compl]

omit [Fintype ι] in
theorem dirOf_secondLin (t : Ty) (s : F) (x : ι → F) :
    R.dirOf (R.secondLin S t s x) = if t = .dline then zeroBelow (S.χ s) (R.dirOf x) else 0 := by
  rw [secondLin_apply]
  split_ifs
  · exact R.dirOf_putDir _
  · rfl

theorem eval_pres (t : Ty) (x : ι → F) :
    (R.pres S t).eval x = R.seedLin t x + R.secondLin S t (x R.coord) x +
      R.putPt (ptMap S t (x R.coord)
        (if t = .dline then zeroBelow (S.χ (x R.coord)) (R.dirOf x) else 0) (R.ptOf x)) := by
  simp only [pres, eval_cons, eval_zero, add_zero]
  rw [R.coord_seedLin S t x (x R.coord) (fun _ => rfl),
    (R.secondLin S t (x R.coord)).apply_proj_of_subset R.dirSet_subset_compl, add_assoc]
  congr 2
  have hsd : proj R.dirSetᶜ (proj R.coordSetᶜ x) = proj (R.dirSetᶜ ∩ R.coordSetᶜ) x := by
    rw [proj_proj]
  rw [hsd, (R.finalLin S t _ _).apply_proj_of_subset R.finalSet_subset_compl, finalLin_apply]
  have h1 : (proj R.coordSet x) R.coord = x R.coord := proj_apply_of_mem R.coord_mem_coordSet x
  cases t with
  | point => rfl
  | aline =>
    change R.putPt (ptMap S .aline ((proj R.coordSet x) R.coord) _ _) = _
    rw [h1]
    rfl
  | dline =>
    change R.putPt (ptMap S .dline ((proj R.coordSet x) R.coord) _ _) = _
    rw [h1, dirOf_secondLin]

theorem eval_truncate_three_le (t : Ty) {j : ℕ} (hj : 3 ≤ j) (x : ι → F) :
    ((R.pres S t).truncate j).eval x = (R.pres S t).eval x :=
  eval_truncate_of_le _ hj x

/-! ## The stage maps and factor spaces, read off a prefix -/

theorem mapOfPrefix_zero (t : Ty) (u : ι → F) :
    (R.pres S t).mapOfPrefix 0 u = (R.seedLin t).toLinearMap := rfl

theorem mapOfPrefix_one (t : Ty) (u : ι → F) :
    (R.pres S t).mapOfPrefix 1 u = (R.secondLin S t (u R.coord)).toLinearMap := by
  simp only [pres, mapOfPrefix_cons_succ, mapOfPrefix_cons_zero]
  rw [proj_apply_of_mem R.coord_mem_coordSet]

theorem mapOfPrefix_two (t : Ty) (u : ι → F) :
    (R.pres S t).mapOfPrefix 2 u = (R.finalLin S t (u R.coord) (R.dirOf u)).toLinearMap := by
  simp only [pres, mapOfPrefix_cons_succ, mapOfPrefix_cons_zero]
  rw [proj_apply_of_mem R.coord_mem_coordSet]
  congr 2
  funext j
  simp only [dirOf]
  rw [proj_apply_of_mem (R.dir_mem_dirSet j),
    proj_apply_of_mem (by simpa using R.not_mem_coordSet_dir j)]

theorem mapOfPrefix_three_le (t : Ty) {j : ℕ} (hj : 3 ≤ j) (u : ι → F) :
    (R.pres S t).mapOfPrefix j u = 0 :=
  mapOfPrefix_of_le _ hj u

theorem factorOfPrefix_zero (t : Ty) (u : ι → F) :
    (R.pres S t).factorOfPrefix 0 u = R.coordSet := rfl

theorem factorOfPrefix_one (t : Ty) (u : ι → F) :
    (R.pres S t).factorOfPrefix 1 u = R.dirSet := rfl

theorem factorOfPrefix_two (t : Ty) (u : ι → F) :
    (R.pres S t).factorOfPrefix 2 u = R.finalSet := rfl

theorem factorOfPrefix_three_le (t : Ty) {j : ℕ} (hj : 3 ≤ j) (u : ι → F) :
    (R.pres S t).factorOfPrefix j u = ∅ :=
  factorOfPrefix_of_le _ hj u

end MIPRE.LIDT.CL.Regs

end

end


