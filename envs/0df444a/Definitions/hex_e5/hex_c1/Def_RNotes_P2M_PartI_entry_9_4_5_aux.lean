-- Prove2me | Definitions.hex_e5.hex_c1.Def_RNotes_P2M_PartI_entry_9_4_5_aux
-- name    : RNotes_P2M_PartI_entry_9_4_5_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-09T23:08:02.066024+00:00
-- url     : https://prove2.me/theorems/e5c14a91-99e7-5050-a789-afb0a073f0f4
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_9_4_5_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_9_4_5_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 8 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_9_4_5_aux of the rnote repository at 29d55d38.

import Definitions.hex_be.hex_24.Def_RamanujanLostNotebook_PartI_ch09_ch09G
import Definitions.hex_6e.hex_1b.Def_RamanujanLostNotebook_PartI_ch09_ch09GTerm
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_85.hex_6a.Def_RNotes_PartII_Chapter06_Entry_6_3_2_Auxiliary

import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

open scoped BigOperators
namespace RamanujanLostNotebook.PartI

/-- The summands of `g(-a)` are `(-1)^n` times those of `g(a)`. -/
lemma ch09GTerm_neg (q a : ℂ) (n : ℕ) :
    ch09GTerm q (-a) n = (-1 : ℂ)^n * ch09GTerm q a n := by
  unfold ch09GTerm
  have hsign : (-1 : ℂ)^(3*n) = (-1 : ℂ)^n := by
    rw [show 3*n = n + 2*n by ring, pow_add,
      show (-1 : ℂ)^(2*n) = 1 by rw [pow_mul]; norm_num]
    ring
  rw [show (-a : ℂ)^(3*n) = (-1 : ℂ)^(3*n) * a^(3*n) by
        rw [show -a = (-1:ℂ)*a by ring, mul_pow],
      show (-a : ℂ)^2 = a^2 by ring, hsign]
  ring

/-- The parameter pentagonal series converges for every `a`, when `‖q‖ < 1`. -/
lemma ch09GTerm_summable (q a : ℂ) (hq : ‖q‖ < 1) :
    Summable (ch09GTerm q a) := by
  have h := RNotes.PartII.Chapter06.Entry_6_3_2_Auxiliary.partialThetaTerm_summable a q hq
  refine h.congr ?_
  intro n
  unfold ch09GTerm RNotes.PartII.Chapter06.Entry_6_3_2_Auxiliary.partialThetaTerm
  rw [RNotes.PartII.Chapter06.Entry_6_3_2_Auxiliary.partialThetaExponent_eq_printed]

/-- Explicit form of the even summands. -/
lemma ch09GTerm_even (q a : ℂ) (m : ℕ) :
    ch09GTerm q a (2*m) = a^(6*m) * q^(6*m^2 + m) * (1 - a^2 * q^(4*m+1)) := by
  unfold ch09GTerm
  have hexp : 2*m*(3*(2*m)+1)/2 = 6*m^2 + m := by
    have h : 2*m*(3*(2*m)+1) = 2*(6*m^2+m) := by ring
    rw [h, Nat.mul_div_cancel_left (6*m^2+m) (by norm_num : 0 < 2)]
  rw [hexp, show 3*(2*m) = 6*m by ring, show 2*(2*m)+1 = 4*m+1 by ring]

/-- Explicit form of the odd summands. -/
lemma ch09GTerm_odd (q a : ℂ) (m : ℕ) :
    ch09GTerm q a (2*m+1) = a^(6*m+3) * q^(6*m^2 + 7*m + 2) * (1 - a^2 * q^(4*m+3)) := by
  unfold ch09GTerm
  have hexp : (2*m+1)*(3*(2*m+1)+1)/2 = 6*m^2 + 7*m + 2 := by
    have h : (2*m+1)*(3*(2*m+1)+1) = 2*(6*m^2+7*m+2) := by ring
    rw [h, Nat.mul_div_cancel_left (6*m^2+7*m+2) (by norm_num : 0 < 2)]
  rw [hexp, show 3*(2*m+1) = 6*m+3 by ring, show 2*(2*m+1)+1 = 4*m+3 by ring]

/-- The even half of `g(a)`. -/
lemma ch09G_even (q a : ℂ) (hq : ‖q‖ < 1) :
    (ch09G q a + ch09G q (-a))/2 = ∑' m : ℕ, ch09GTerm q a (2*m) := by
  have hf := ch09GTerm_summable q a hq
  have hfneg := ch09GTerm_summable q (-a) hq
  have hev : Summable (fun m => ch09GTerm q a (2*m)) :=
    hf.comp_injective (fun x y h => by omega)
  have hod : Summable (fun m => ch09GTerm q a (2*m+1)) :=
    hf.comp_injective (fun x y h => by omega)
  have hev2 : Summable (fun m => ch09GTerm q (-a) (2*m)) :=
    hfneg.comp_injective (fun x y h => by omega)
  have hod2 : Summable (fun m => ch09GTerm q (-a) (2*m+1)) :=
    hfneg.comp_injective (fun x y h => by omega)
  have hsum1 : (∑' n : ℕ, ch09GTerm q a n) =
      (∑' m : ℕ, ch09GTerm q a (2*m)) + (∑' m : ℕ, ch09GTerm q a (2*m+1)) :=
    (tsum_even_add_odd hev hod).symm
  have hsum2 : (∑' n : ℕ, ch09GTerm q (-a) n) =
      (∑' m : ℕ, ch09GTerm q (-a) (2*m)) + (∑' m : ℕ, ch09GTerm q (-a) (2*m+1)) :=
    (tsum_even_add_odd hev2 hod2).symm
  have hneg_even : (∑' m : ℕ, ch09GTerm q (-a) (2*m)) =
      ∑' m : ℕ, ch09GTerm q a (2*m) := by
    apply tsum_congr
    intro m
    rw [ch09GTerm_neg, show (-1 : ℂ)^(2*m) = 1 by rw [pow_mul]; norm_num, one_mul]
  have hneg_odd : (∑' m : ℕ, ch09GTerm q (-a) (2*m+1)) =
      - ∑' m : ℕ, ch09GTerm q a (2*m+1) := by
    have h : (fun m : ℕ => ch09GTerm q (-a) (2*m+1)) =
        fun m : ℕ => - ch09GTerm q a (2*m+1) := by
      funext m
      rw [ch09GTerm_neg]
      have hsign : (-1 : ℂ)^(2*m+1) = -1 := by
        rw [pow_succ, show (-1 : ℂ)^(2*m) = 1 by rw [pow_mul]; norm_num]
        ring
      rw [hsign, neg_mul, one_mul]
    rw [h, tsum_neg]
  unfold ch09G
  rw [hsum1, hsum2, hneg_even, hneg_odd]
  ring

/-- The odd half of `g(a)`. -/
lemma ch09G_odd (q a : ℂ) (hq : ‖q‖ < 1) :
    (ch09G q a - ch09G q (-a))/2 = ∑' m : ℕ, ch09GTerm q a (2*m+1) := by
  have hf := ch09GTerm_summable q a hq
  have hfneg := ch09GTerm_summable q (-a) hq
  have hev : Summable (fun m => ch09GTerm q a (2*m)) :=
    hf.comp_injective (fun x y h => by omega)
  have hod : Summable (fun m => ch09GTerm q a (2*m+1)) :=
    hf.comp_injective (fun x y h => by omega)
  have hev2 : Summable (fun m => ch09GTerm q (-a) (2*m)) :=
    hfneg.comp_injective (fun x y h => by omega)
  have hod2 : Summable (fun m => ch09GTerm q (-a) (2*m+1)) :=
    hfneg.comp_injective (fun x y h => by omega)
  have hsum1 : (∑' n : ℕ, ch09GTerm q a n) =
      (∑' m : ℕ, ch09GTerm q a (2*m)) + (∑' m : ℕ, ch09GTerm q a (2*m+1)) :=
    (tsum_even_add_odd hev hod).symm
  have hsum2 : (∑' n : ℕ, ch09GTerm q (-a) n) =
      (∑' m : ℕ, ch09GTerm q (-a) (2*m)) + (∑' m : ℕ, ch09GTerm q (-a) (2*m+1)) :=
    (tsum_even_add_odd hev2 hod2).symm
  have hneg_even : (∑' m : ℕ, ch09GTerm q (-a) (2*m)) =
      ∑' m : ℕ, ch09GTerm q a (2*m) := by
    apply tsum_congr
    intro m
    rw [ch09GTerm_neg, show (-1 : ℂ)^(2*m) = 1 by rw [pow_mul]; norm_num, one_mul]
  have hneg_odd : (∑' m : ℕ, ch09GTerm q (-a) (2*m+1)) =
      - ∑' m : ℕ, ch09GTerm q a (2*m+1) := by
    have h : (fun m : ℕ => ch09GTerm q (-a) (2*m+1)) =
        fun m : ℕ => - ch09GTerm q a (2*m+1) := by
      funext m
      rw [ch09GTerm_neg]
      have hsign : (-1 : ℂ)^(2*m+1) = -1 := by
        rw [pow_succ, show (-1 : ℂ)^(2*m) = 1 by rw [pow_mul]; norm_num]
        ring
      rw [hsign, neg_mul, one_mul]
    rw [h, tsum_neg]
  unfold ch09G
  rw [hsum1, hsum2, hneg_even, hneg_odd]
  ring

/-- The finite denominator `(−a²q³; q⁴)_n` is nonzero when all its factors are. -/
lemma qPoch_shift_ne_zero (q a : ℂ) (n : ℕ)
    (hden : ∀ k : ℕ, 1 + a^2 * q^(4*k+3) ≠ 0) :
    qPoch (-(a^2) * q^3) (q^4) n ≠ 0 := by
  induction n with
  | zero => simp [qPoch]
  | succ n ih =>
    rw [qPoch, Finset.prod_range_succ]
    refine mul_ne_zero ih ?_
    have hf : (1 : ℂ) - (-(a^2) * q^3) * (q^4)^n = 1 + a^2 * q^(4*n+3) := by
      rw [← pow_mul]
      have h3 : q^3 * q^(4*n) = q^(4*n+3) := by
        rw [show (4:ℕ)*n+3 = 3 + 4*n by ring, ← pow_add]
      rw [show -a^2 * q^3 * q^(4*n) = -(a^2 * (q^3 * q^(4*n))) by ring, h3]
      ring
    rw [hf]
    exact hden n

/-- The finite denominator `(−a²q; q⁴)_n` is nonzero when all its factors are. -/
lemma qPoch_shift_ne_zero' (q a : ℂ) (n : ℕ)
    (hden : ∀ k : ℕ, 1 + a^2 * q^(4*k+1) ≠ 0) :
    qPoch (-(a^2) * q) (q^4) n ≠ 0 := by
  induction n with
  | zero => simp [qPoch]
  | succ n ih =>
    rw [qPoch, Finset.prod_range_succ]
    refine mul_ne_zero ih ?_
    have hf : (1 : ℂ) - (-(a^2) * q) * (q^4)^n = 1 + a^2 * q^(4*n+1) := by
      rw [← pow_mul]
      rw [show -a^2 * q * q^(4*n) = -(a^2 * (q * q^(4*n))) by ring]
      rw [show q * q^(4*n) = q^(4*n+1) by rw [← pow_succ']]
      ring
    rw [hf]
    exact hden n

end RamanujanLostNotebook.PartI


