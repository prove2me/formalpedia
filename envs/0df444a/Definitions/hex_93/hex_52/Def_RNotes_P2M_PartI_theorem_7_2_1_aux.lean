-- Prove2me | Definitions.hex_93.hex_52.Def_RNotes_P2M_PartI_theorem_7_2_1_aux
-- name    : RNotes_P2M_PartI_theorem_7_2_1_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T03:03:03.7115+00:00
-- url     : https://prove2.me/theorems/93528e3a-d91f-58be-81fb-11cabd1f1844
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_7_2_1_aux
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_7_2_1_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 8 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_7_2_1_aux of the rnote repository at 4d5ddaa8.

import Mathlib
import Definitions.hex_7a.hex_45.Def_RamanujanLostNotebook_PartI_ch07_ch07Character
import Definitions.hex_32.hex_0b.Def_RamanujanLostNotebook_PartI_ch07_ch07Gauss
import Definitions.hex_2d.hex_ce.Def_RamanujanLostNotebook_PartI_ch07_ch07L
import Definitions.hex_6f.hex_53.Def_RamanujanLostNotebook_PartI_ch07_ch07LTerm
import Definitions.hex_c3.hex_00.Def_RamanujanLostNotebook_PartI_ch07_ch07Moment
import Definitions.hex_83.hex_35.Def_RamanujanLostNotebook_PartI_ch07_ch07OddG
import Definitions.hex_d6.hex_4b.Def_RamanujanLostNotebook_PartI_ch07_ch07Poch
import Definitions.hex_8d.hex_29.Def_RamanujanLostNotebook_PartI_ch07_ch07Product
import Definitions.hex_8b.hex_45.Def_RamanujanLostNotebook_PartI_ch07_ch07Zeta
import Definitions.hex_b3.hex_24.Def_RNotes_P2M_PartI_lemma_7_3_1_aux
import Definitions.hex_b3.hex_29.Def_RNotes_P2M_PartI_theorem_7_3_1_aux
import Definitions.hex_ce.hex_ef.Def_RNotes_P2M_PartI_theorem_7_2_1_gauss_sign
import Definitions.hex_ed.hex_9e.Def_RamanujanLostNotebook_PartI_ch07_ch07Coefficient

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliary machinery for Theorem 7.2.1 (odd-character all-orders expansion, general k)

Helper file (no Prove2Me node header), imported by `theorem_7_2_1_expansion`.
-/

noncomputable section
open Filter Asymptotics
open scoped BigOperators
namespace RamanujanLostNotebook.PartI

namespace Ch721Exp

open RNotes.P2M.PartI.Lemma731 RNotes.P2M.PartI.Theorem731 RNotes.P2M.PartI.GaussSign

variable {k : ℕ} {χ : ℕ → ℝ}

/-- L1: for an odd primitive character, `χ (k - r) = -χ r` for `r < k`. -/
lemma chi_neg [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) {r : ℕ} (hr : r < k) : χ (k - r) = -χ r :=
  ch07_neg hk hprim hodd hr

/-- L2: the sum of a primitive character over one period is zero. -/
lemma chi_sum_zero [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ) :
    (∑ r ∈ Finset.Icc 1 (k - 1), χ r) = 0 :=
  ch07_sum_zero hk hprim

/-- A period sum starting at `0` equals the sum over `Icc 1 (k-1)` when the value at `0`
is zero. -/
lemma sum_range_eq_sum_Icc (hk : 3 ≤ k) (f : ℕ → ℝ) (hf : f 0 = 0) :
    (∑ r ∈ Finset.range k, f r) = ∑ r ∈ Finset.Icc 1 (k - 1), f r := by
  have hrange : Finset.range k = insert 0 (Finset.Icc 1 (k - 1)) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp), hf, zero_add]

/-- The character vanishes at `0`. -/
lemma chi_zero (hchar : ch07Character k χ) (hk : 3 ≤ k) : χ 0 = 0 := by
  rw [hchar.2.2.2.2.1, Nat.gcd_zero_left]
  omega

/-- `ch07SineValue k r j` equals the constant times the Bernoulli polynomial at `r/k`. -/
lemma ch07SineValue_eq (r j : ℕ) :
    ch07SineValue k r j =
      ((-1 : ℝ) ^ (j + 1) * (2 * Real.pi) ^ (2 * j + 1) / 2 /
        ((2 * j + 1).factorial : ℝ)) * bernoulliFun (2 * j + 1) ((r : ℝ) / k) := by
  simp only [ch07SineValue, bernoulliFun]

/-- L7: `ζ(2j) = (-1)^{j+1} (2π)^{2j} B_{2j} / (2 (2j)!)`. -/
lemma zeta_bernoulli (j : ℕ) (hj : j ≠ 0) :
    ch07Zeta (2 * j) =
      (-1 : ℝ) ^ (j + 1) * (2 * Real.pi) ^ (2 * j) / 2 /
        ((2 * j).factorial : ℝ) * (bernoulli (2 * j) : ℝ) := by
  have h := hasSum_one_div_nat_pow_mul_cos hj (x := (0 : ℝ))
    (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)
  change HasSum
    (fun n : ℕ => 1 / (n : ℝ) ^ (2 * j) *
      Real.cos (2 * Real.pi * (n : ℝ) * 0))
    ((-1 : ℝ) ^ (j + 1) * (2 * Real.pi) ^ (2 * j) / 2 /
      ((2 * j).factorial : ℝ) * bernoulliFun (2 * j) 0) at h
  rw [bernoulliFun_eval_zero] at h
  simp only [mul_zero, Real.cos_zero, mul_one] at h
  have h0 : (1 : ℝ) / (0 : ℝ) ^ (2 * j) = 0 := by
    rw [zero_pow (by omega : 2 * j ≠ 0), div_zero]
  have he : (∑' n : ℕ, 1 / (n : ℝ) ^ (2 * j)) = ch07Zeta (2 * j) := by
    rw [h.summable.tsum_eq_zero_add]
    simp only [Nat.cast_zero, h0, zero_add, ch07Zeta]
  exact he.symm.trans h.tsum_eq

/-- L6: the odd `L`-value `L(2j+1, χ)` as a HasSum, for `j ≥ 1`. -/
lemma L_odd_value [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) (j : ℕ) (hj : 1 ≤ j) :
    HasSum (fun m : ℕ => ch07LTerm k χ (2 * j + 1) m)
      ((1 / Real.sqrt k) *
        ((-1 : ℝ) ^ (j + 1) * (2 * Real.pi) ^ (2 * j + 1) / 2 /
          ((2 * j + 1).factorial : ℝ)) *
        (∑ r ∈ Finset.Icc 1 (k - 1), χ r * bernoulliFun (2 * j + 1) ((r : ℝ) / k))) := by
  have hj0 : j ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast (Nat.pos_of_ne_zero hk0)
  have hsqrtk : Real.sqrt k ≠ 0 := Real.sqrt_ne_zero'.mpr hkR
  have hsqrtkC : (Real.sqrt k : ℂ) ≠ 0 := by exact_mod_cast hsqrtk
  let C : ℝ := (-1 : ℝ) ^ (j + 1) * (2 * Real.pi) ^ (2 * j + 1) / 2 /
    ((2 * j + 1).factorial : ℝ)
  let B : ℕ → ℝ := fun r => bernoulliFun (2 * j + 1) ((r : ℝ) / k)
  have h0 : χ 0 = 0 := chi_zero hprim.1 hk
  have hsine : (∑ r ∈ Finset.range k, (χ r : ℂ) * (ch07SineValue k r j : ℂ)) =
      ((C * (∑ r ∈ Finset.Icc 1 (k - 1), χ r * B r) : ℝ) : ℂ) := by
    have hpoint : ∀ r, (χ r : ℂ) * (ch07SineValue k r j : ℂ) =
        ((χ r * (C * B r) : ℝ) : ℂ) := by
      intro r
      rw [ch07SineValue_eq]
      simp only [C, B]
      push_cast
      ring
    calc
      (∑ r ∈ Finset.range k, (χ r : ℂ) * (ch07SineValue k r j : ℂ))
          = ∑ r ∈ Finset.range k, ((χ r * (C * B r) : ℝ) : ℂ) :=
            Finset.sum_congr rfl (fun r hr => hpoint r)
      _ = ((∑ r ∈ Finset.range k, χ r * (C * B r) : ℝ) : ℂ) := by
            rw [Complex.ofReal_sum]
      _ = ((∑ r ∈ Finset.range k, C * (χ r * B r) : ℝ) : ℂ) := by
            congr 1
            apply Finset.sum_congr rfl
            intro r hr; ring
      _ = ((C * ∑ r ∈ Finset.range k, χ r * B r : ℝ) : ℂ) := by
            rw [Finset.mul_sum]
      _ = ((C * ∑ r ∈ Finset.Icc 1 (k - 1), χ r * B r : ℝ) : ℂ) := by
            rw [sum_range_eq_sum_Icc hk (fun r => χ r * B r) (by simp [h0])]
  have hfac : (-Complex.I * (ch07Gauss k χ) / (k : ℂ)) *
      (∑ r ∈ Finset.range k, (χ r : ℂ) * (ch07SineValue k r j : ℂ)) =
      (((1 / Real.sqrt k) * (C * (∑ r ∈ Finset.Icc 1 (k - 1), χ r * B r)) : ℝ) : ℂ) := by
    rw [hsine]
    have hII : -Complex.I * Complex.I = 1 := by
      rw [neg_mul, Complex.I_mul_I]
      ring
    have hI : -Complex.I * (Complex.I * (Real.sqrt k : ℂ)) = (Real.sqrt k : ℂ) := by
      rw [← mul_assoc, hII, one_mul]
    have hk_eq : (k : ℂ) = (Real.sqrt k : ℂ) * (Real.sqrt k : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hkR.le]
      simp
    have hcalc : (-Complex.I * (Complex.I * (Real.sqrt k : ℂ)) / (k : ℂ)) =
        ((1 / Real.sqrt k : ℝ) : ℂ) := by
      rw [hI, hk_eq]
      rw [show ((1 / Real.sqrt k : ℝ) : ℂ) = 1 / (Real.sqrt k : ℂ) by push_cast; ring]
      field_simp [hsqrtkC]
    rw [gauss_sign k χ hk hprim hodd]
    rw [hcalc]
    push_cast
    ring
  have hs := chi_series_hasSum (k := k) (χ := χ) hk hprim hodd j hj0
  have hs' : HasSum (fun n : ℕ => (χ n : ℂ) / (n : ℂ) ^ (2 * j + 1))
      (((1 / Real.sqrt k) * (C * (∑ r ∈ Finset.Icc 1 (k - 1), χ r * B r)) : ℝ) : ℂ) := by
    convert hs using 1
    rw [hfac]
  have hcomplex := hasSum_lTerm_of_hasSum (k := k) (χ := χ) hk hprim.1 (2 * j + 1) hs'
  have hreal := Complex.hasSum_ofReal.mp hcomplex
  convert hreal using 1
  simp only [C, B]
  ring

/-- L8: the coefficient identity `a_{2j} = B_{2j} k^{2j} S_{2j+1} / ((2j)(2j+1)!)`. -/
lemma coefficient_bernoulli [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) (j : ℕ) (hj : 1 ≤ j) :
    ch07Coefficient k χ (2 * j) =
      (bernoulli (2 * j) : ℝ) * (k : ℝ) ^ (2 * j) *
        (∑ r ∈ Finset.Icc 1 (k - 1), χ r * bernoulliFun (2 * j + 1) ((r : ℝ) / k)) /
        (((2 * j : ℕ) : ℝ) * ((2 * j + 1).factorial : ℝ)) := by
  have hj0 : j ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast (Nat.pos_of_ne_zero hk0)
  have hsqrtk : Real.sqrt k ≠ 0 := Real.sqrt_ne_zero'.mpr hkR
  have hGamma : Real.Gamma ((2 * j : ℕ) : ℝ) = ((2 * j - 1).factorial : ℝ) := by
    have h2j : ((2 * j : ℕ) : ℝ) = ((2 * j - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * j)]
      push_cast
      ring
    rw [h2j, Real.Gamma_nat_eq_factorial]
  have hL := (L_odd_value (k := k) (χ := χ) hk hprim hodd j hj).tsum_eq
  have hzeta := zeta_bernoulli j hj0
  let C : ℝ := (-1 : ℝ) ^ (j + 1) * (2 * Real.pi) ^ (2 * j + 1) / 2 /
    ((2 * j + 1).factorial : ℝ)
  let S : ℝ := ∑ r ∈ Finset.Icc 1 (k - 1), χ r * bernoulliFun (2 * j + 1) ((r : ℝ) / k)
  have hL' : ch07L k χ (2 * j + 1) = (1 / Real.sqrt k) * (C * S) := by
    rw [show ch07L k χ (2 * j + 1) = ∑' m : ℕ, ch07LTerm k χ (2 * j + 1) m from rfl]
    rw [hL]
    simp only [C, S]
    ring
  unfold ch07Coefficient
  rw [hGamma, hzeta, hL']
  simp only [C, S]
  have hfac : (2 * j).factorial = (2 * j) * (2 * j - 1).factorial := by
    have h := Nat.factorial_succ (2 * j - 1)
    rw [show (2 * j - 1) + 1 = 2 * j by omega] at h
    exact h
  have hfac' : ((2 * j).factorial : ℝ) = (2 * j : ℝ) * ((2 * j - 1).factorial : ℝ) := by
    rw [hfac]; push_cast; ring
  have hfac2 : ((2 * j + 1).factorial : ℝ) = (2 * j + 1 : ℝ) * ((2 * j).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hden : (2 * Real.pi / Real.sqrt k) ^ (2 * (2 * j) + 1) =
      (2 * Real.pi) ^ (4 * j + 1) / ((k : ℝ) ^ (2 * j) * Real.sqrt k) := by
    have h4 : 2 * (2 * j) + 1 = 4 * j + 1 := by ring
    rw [div_pow, h4]
    have hpow : (Real.sqrt k) ^ (4 * j + 1) = (k : ℝ) ^ (2 * j) * Real.sqrt k := by
      rw [show 4 * j + 1 = 2 * (2 * j) + 1 by ring, pow_succ]
      conv_lhs => rw [pow_mul, Real.sq_sqrt hkR.le]
    rw [hpow]
  rw [hden]
  have hfac_ne : ((2 * j : ℕ) : ℝ) ≠ 0 := by positivity
  have hfac2_ne : ((2 * j + 1).factorial : ℝ) ≠ 0 := by positivity
  have hsqrt_ne : (Real.sqrt k : ℝ) ≠ 0 := hsqrtk
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hkpow_ne : (k : ℝ) ^ (2 * j) ≠ 0 := by positivity
  have hpi_ne : (2 * Real.pi) ≠ 0 := by positivity
  have h2jfac : ((2 * j).factorial : ℝ) = (2 * j : ℝ) * ((2 * j - 1).factorial : ℝ) := by
    rw [hfac]
    push_cast
    ring
  have h2jcast : ((2 * j : ℕ) : ℝ) = 2 * (j : ℝ) := by
    push_cast
    ring
  have h2jodd : ((-1 : ℝ) ^ (j + 1)) ^ 2 = 1 := by
    rw [pow_two, ← pow_add, show j + 1 + (j + 1) = 2 * (j + 1) by ring, pow_mul]
    norm_num
  field_simp [hfac_ne, hfac2_ne, hsqrt_ne, hk_ne, hkpow_ne, hpi_ne]
  rw [h2jfac, h2jcast, h2jodd]
  ring

end Ch721Exp
end RamanujanLostNotebook.PartI
end


