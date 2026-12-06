-- Prove2me | Definitions.hex_5d.hex_56.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_Lemmas
-- name    : RNotes_PartIII_Chapter06_Entry_6_4_3_Lemmas
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:03:37.001963+00:00
-- url     : https://prove2.me/theorems/5d56ea82-deb7-542f-9357-f48bfe1b7f66
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.Entry_6_4_3_Lemmas
-- statement:
--   Support module `RNotes.PartIII.Chapter06.Entry_6_4_3_Lemmas` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 15 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.Entry_6_4_3_Lemmas of the rnote repository at 10f18208.

import Definitions.hex_8e.hex_70.Def_RNotes_PartIII_Chapter06_Entry_6_4_2
import Definitions.hex_be.hex_48.Def_RNotesQseries_Chapter20

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 6.4.3: coefficient layer (plan Q8473, Lemmas 1–15)

Reduces `entry_6_4_3` to the single modular input
`coeff s (uPS643 s * eisensteinClearedPS643 (12 s + 2)) = 0` (Q8473 Lemma 18,
equation (6.4.7) with the Bernoulli denominator cleared). Coordinator sprint 2026-09-30.
-/

namespace RNotes.PartIII.Chapter06.Entry_6_4_3_Lemmas

open RNotes.PartIII.Chapter06.Entry_6_4_2
open scoped BigOperators

/-- `1/(q;q)_∞^{24s}` as a rational formal power series. -/
noncomputable def uPS643 (s : ℕ) : PowerSeries ℚ :=
  PowerSeries.map (Int.castRingHom ℚ)
    (RNotes.PartIII.Chapter06.GeneralizedPartition.eulerZPow
      (-(24 * (s : ℤ))))

/-- The cleared Eisenstein series `B_m E_m = B_m - 2m Σ σ_{m-1}(n) qⁿ`. -/
noncomputable def eisensteinClearedPS643 (m : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    if n = 0 then bernoulli m
    else -(2 * (m : ℚ)) * (ArithmeticFunction.sigma (m - 1) n : ℚ)

lemma u_eq_eulerZPow_coeff643 (s n : ℕ) :
    u s n =
      PowerSeries.coeff n
        (RNotes.PartIII.Chapter06.GeneralizedPartition.eulerZPow
          (-(24 * (s : ℤ)))) := by
  simp [u, RNotes.PartIII.Chapter06.GeneralizedPartition.genPartition]

lemma uPS643_coeff (s n : ℕ) :
    PowerSeries.coeff n (uPS643 s) = (u s n : ℚ) := by
  unfold uPS643
  rw [PowerSeries.coeff_map, ← u_eq_eulerZPow_coeff643]
  rfl

@[simp] lemma eisensteinClearedPS643_coeff_zero (m : ℕ) :
    PowerSeries.coeff 0 (eisensteinClearedPS643 m) = bernoulli m := by
  simp [eisensteinClearedPS643]

lemma eisensteinClearedPS643_coeff_pos (m n : ℕ) (hn : 0 < n) :
    PowerSeries.coeff n (eisensteinClearedPS643 m) =
      -(2 * (m : ℚ)) * (ArithmeticFunction.sigma (m - 1) n : ℚ) := by
  simp [eisensteinClearedPS643, Nat.pos_iff_ne_zero.mp hn]

lemma coeff_uPS643_mul_eisensteinClearedPS643 (s m : ℕ) :
    PowerSeries.coeff s (uPS643 s * eisensteinClearedPS643 m) =
      ∑ k ∈ Finset.range (s + 1),
        (u s k : ℚ) * PowerSeries.coeff (s - k) (eisensteinClearedPS643 m) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [uPS643_coeff]

/-- Lemma 9: closed coefficient formula. -/
lemma coeff_product_formula643 (s m : ℕ) :
    PowerSeries.coeff s (uPS643 s * eisensteinClearedPS643 m) =
      bernoulli m * (u s s : ℚ) -
        (2 * (m : ℚ)) *
          ∑ k ∈ Finset.range s,
            (ArithmeticFunction.sigma (m - 1) (s - k) : ℚ) * (u s k : ℚ) := by
  rw [coeff_uPS643_mul_eisensteinClearedPS643, Finset.sum_range_succ, Nat.sub_self,
    eisensteinClearedPS643_coeff_zero, Finset.mul_sum]
  have h : ∀ k ∈ Finset.range s,
      (u s k : ℚ) * PowerSeries.coeff (s - k) (eisensteinClearedPS643 m) =
        -(2 * (m : ℚ) * ((ArithmeticFunction.sigma (m - 1) (s - k) : ℚ) * (u s k : ℚ))) := by
    intro k hk
    rw [eisensteinClearedPS643_coeff_pos m (s - k)
      (by have := Finset.mem_range.mp hk; omega)]
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_neg_distrib]
  ring

/-- Lemma 13: the special weight `m = 12 s + 2`. -/
lemma coeff_product_formula643_special (s : ℕ) :
    PowerSeries.coeff s (uPS643 s * eisensteinClearedPS643 (12 * s + 2)) =
      bernoulli (12 * s + 2) * (u s s : ℚ) -
        (24 * (s : ℚ) + 4) *
          ∑ k ∈ Finset.range s,
            (ArithmeticFunction.sigma (12 * s + 1) (s - k) : ℚ) * (u s k : ℚ) := by
  rw [coeff_product_formula643, show 12 * s + 2 - 1 = 12 * s + 1 by omega]
  push_cast
  ring

/-- Lemmas 14–15: vanishing of the degree-`s` coefficient (equation (6.4.7))
gives the printed Entry 6.4.3. -/
theorem entry643_of_coeff_zero (s : ℕ)
    (hzero : PowerSeries.coeff s (uPS643 s * eisensteinClearedPS643 (12 * s + 2)) = 0) :
    bernoulli (12 * s + 2) / (24 * (s : ℚ) + 4) * (u s s : ℚ) =
      ∑ k ∈ Finset.range s,
        (ArithmeticFunction.sigma (12 * s + 1) (s - k) : ℚ) * (u s k : ℚ) := by
  rw [coeff_product_formula643_special] at hzero
  have hd : (24 * (s : ℚ) + 4) ≠ 0 := by positivity
  field_simp
  linear_combination hzero

/-- Lemma 16: the weight satisfies the hypotheses of Mathlib's Eisenstein q-expansion. -/
lemma weight643_ge_three (s : ℕ) (hs : 0 < s) : 3 ≤ 12 * s + 2 := by omega

lemma weight643_even (s : ℕ) : Even (12 * s + 2) := ⟨6 * s + 1, by ring⟩


/-- Lemma 17 (first half): `(q;q)_∞^{24s} · uPS643 s = 1` over `ℚ`. -/
lemma qPochInfPS_pow_mul_uPS643 (s : ℕ) :
    (RNotesQseries.PartIV.Ch19.qPochInfPS ℚ) ^ (24 * s) * uPS643 s = 1 := by
  have hint : (RNotesQseries.PartIV.Ch19.qPochInfPS ℤ) ^ (24 * s) *
      RNotes.PartIII.Chapter06.GeneralizedPartition.eulerZPow (-(24 * (s : ℤ))) = 1 := by
    have hneg : ¬ (0 : ℤ) ≤ -(24 * (s : ℤ)) ∨ s = 0 := by omega
    unfold RNotes.PartIII.Chapter06.GeneralizedPartition.eulerZPow
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    · rw [if_neg (by omega), show (-(-(24 * (s : ℤ)))).toNat = 24 * s by omega]
      apply PowerSeries.mul_invOfUnit
      simp [map_pow, RNotesQseries.PartIV.Ch19.constantCoeff_qPochInfPS]
  have := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hint
  rw [map_mul, map_pow, RNotesQseries.PartIV.Ch19.map_qPochInfPS, map_one] at this
  exact this

/-- Lemma 17 (second half): `Δ^s · uPS643 s = X^s` with Chan's formal discriminant. -/
lemma discriminantPS_pow_mul_uPS643 (s : ℕ) :
    (RNotesQseries.PartIV.Ch20.discriminantPS ℚ) ^ s * uPS643 s = PowerSeries.X ^ s := by
  have h := qPochInfPS_pow_mul_uPS643 s
  unfold RNotesQseries.PartIV.Ch20.discriminantPS RNotesQseries.PartIV.Ch20.etaPS
  rw [mul_pow, ← pow_mul, mul_assoc, h, mul_one]


/-- Lemma 17 (plan form): `uPS643 s = (partitionGenFun ℚ)^(24 s)`. -/
lemma uPS643_eq_partition_pow (s : ℕ) :
    uPS643 s = (RNotesQseries.PartIV.Ch19.partitionGenFun ℚ) ^ (24 * s) := by
  have h1 := qPochInfPS_pow_mul_uPS643 s
  have h2 : RNotesQseries.PartIV.Ch19.partitionGenFun ℚ *
      RNotesQseries.PartIV.Ch19.qPochInfPS ℚ = 1 :=
    RNotesQseries.PartIV.Ch19.partitionGenFun_mul_qPochInfPS ℚ
  calc uPS643 s
      = (RNotesQseries.PartIV.Ch19.partitionGenFun ℚ *
          RNotesQseries.PartIV.Ch19.qPochInfPS ℚ) ^ (24 * s) * uPS643 s := by
        rw [h2, one_pow, one_mul]
    _ = (RNotesQseries.PartIV.Ch19.partitionGenFun ℚ) ^ (24 * s) *
          ((RNotesQseries.PartIV.Ch19.qPochInfPS ℚ) ^ (24 * s) * uPS643 s) := by
        rw [mul_pow, mul_assoc]
    _ = (RNotesQseries.PartIV.Ch19.partitionGenFun ℚ) ^ (24 * s) := by
        rw [h1, mul_one]

end RNotes.PartIII.Chapter06.Entry_6_4_3_Lemmas


