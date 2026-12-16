-- Prove2me | Definitions.hex_e7.hex_45.Def_RNotes_PartII_Chapter06_Entry_6_3_15_Products
-- name    : RNotes_PartII_Chapter06_Entry_6_3_15_Products
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:58:47.647777+00:00
-- url     : https://prove2.me/theorems/e7458ee6-2177-5fd0-a504-8f2404aa4560
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_3_15_Products
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_3_15_Products` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 7 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_3_15_Products of the rnote repository at ff7e780a.

import Definitions.hex_e8.hex_38.Def_RNotes_PartII_Chapter06_Entry_6_3_15_Cube

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-! # Matching the cubic-root specialization to the literal Euler products -/
namespace RNotes.PartII.Chapter06.Entry_6_3_15_Products
open RNotes Entry_6_3_15_Cube Entry_6_3_15_Analytic
open scoped BigOperators

/-- Norm-one parameters give all ordinary denominator obligations at base q-squared. -/
theorem unit_admissible (a q : ℂ) (ha : ‖a‖=1) (hq : ‖q‖<1) :
    Entry_6_3_9.LiteralAdmissible a q := by
  have h2 := norm_sq_lt q hq
  have hl : ‖-a*q^2‖<1 := by simpa [norm_mul,ha] using h2
  have hr : ‖-(q^2/a)‖<1 := by simpa [norm_div,ha] using h2
  have hfl := finiteQPoch_ne_zero_of_norm_lt_one (-a*q^2) (q^2) hl h2
  have hfr := finiteQPoch_ne_zero_of_norm_lt_one (-(q^2/a)) (q^2) hr h2
  exact ⟨hfl,hfr,qPochhammerInfinity_ne_zero_of_finiteQPoch _ _ h2 hfl,
    qPochhammerInfinity_ne_zero_of_finiteQPoch _ _ h2 hfr⟩

/-- The reciprocal of the second cubic root is the first. -/
theorem omega3_sq_inv : (omega3^2)⁻¹=omega3 := by
  rw [← inv_pow,omega3_inv]
  calc
    _ = omega3^3*omega3 := by ring
    _ = _ := by rw [omega3_cube,one_mul]

/-- The source denominator product at either complementary cubic root is the same. -/
theorem clearing_symm (q : ℂ) :
    Entry_6_3_9_Proof.clearingProduct (-omega3^2) q=
      Entry_6_3_9_Proof.clearingProduct (-omega3) q := by
  simp only [Entry_6_3_9_Proof.clearingProduct,neg_neg,div_eq_mul_inv,inv_neg,
    omega3_inv,omega3_sq_inv,mul_neg,neg_neg]
  simp only [mul_comm]

/-- Cubic finite factorization identifies the first source left row exactly. -/
theorem leftTerm_first (q : ℂ) (hq : ‖q‖<1) (n : ℕ) :
    Entry_6_3_9.leftTerm (-omega3) q n=Entry_6_3_15.leftTerm q n := by
  have hf := finite_cubic_product (q^2) n
  have h6 : (q^2)^3=q^6 := by ring
  rw [h6] at hf
  have h2 := norm_sq_lt q hq
  have h6q : ‖q^6‖<1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hreg := unit_admissible (-omega3) q (by simpa using omega3_norm) hq
  have hd := mul_ne_zero (hreg.1 n) (hreg.2.1 n)
  have he := finiteEulerPochhammer_ne_zero (q^6) h6q n
  have hden : Upstream.finiteQPoch (-(-omega3)*q^2) (q^2) n*
      Upstream.finiteQPoch (-(q^2/(-omega3))) (q^2) n=
      Upstream.finiteQPoch (omega3*q^2) (q^2) n*
      Upstream.finiteQPoch (omega3^2*q^2) (q^2) n := by
    simp [div_eq_mul_inv,omega3_inv,mul_comm]
  rw [hden] at hd
  unfold Entry_6_3_9.leftTerm Entry_6_3_15.leftTerm
  rw [hden,finiteQPoch_even_odd,show q*q=q^2 by ring]
  apply (div_eq_div_iff hd he).2
  linear_combination -(Upstream.finiteQPoch q (q^2) n*q^(2*n))*hf

/-- The second root has the same finite denominators in reverse order. -/
theorem leftTerm_second (q : ℂ) (hq : ‖q‖<1) (n : ℕ) :
    Entry_6_3_9.leftTerm (-omega3^2) q n=Entry_6_3_15.leftTerm q n := by
  rw [← leftTerm_first q hq n]
  simp only [Entry_6_3_9.leftTerm,neg_neg,div_eq_mul_inv,inv_neg,omega3_inv,
    omega3_sq_inv,mul_neg,neg_neg]
  simp only [mul_comm]

/-- The source left series is absolutely summable on the full q-disk. -/
theorem leftTerm_summable (q : ℂ) (hq : ‖q‖<1) : Summable (Entry_6_3_15.leftTerm q) :=
  (Entry_6_3_9_Proof.leftTerm_summable (-omega3) q hq
    (unit_admissible (-omega3) q (by simpa using omega3_norm) hq)).congr
      (fun n => leftTerm_first q hq n)

/-- The correction product normalizes to the exact Euler quotient in the source. -/
theorem correction_factor (q : ℂ) (hq : ‖q‖<1) :
    oddProduct q/Entry_6_3_9_Proof.clearingProduct (-omega3) q=
      Entry_6_3_15.rightProductFactor q := by
  have hf := infinite_cubic_product (q^2) (norm_sq_lt q hq)
  have hp := qPochhammerInfinity_even_odd q q hq
  have h6 : (q^2)^3=q^6 := by ring
  rw [h6] at hf
  have hd := Entry_6_3_9_Proof.clearingProduct_ne_zero (-omega3) q
    (unit_admissible (-omega3) q (by simpa using omega3_norm) hq)
  have he := eulerPochhammerInfinity_ne_zero (q^6)
    (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num))
  have hD : Entry_6_3_9_Proof.clearingProduct (-omega3) q=
      qPochhammerInfinity (omega3*q^2) (q^2)*qPochhammerInfinity (omega3^2*q^2) (q^2) := by
    simp only [Entry_6_3_9_Proof.clearingProduct,neg_neg,div_eq_mul_inv,inv_neg,
      omega3_inv,mul_neg,neg_neg]
    congr 1
    congr 1
    ring
  unfold oddProduct Entry_6_3_15.rightProductFactor
  apply (div_eq_div_iff hd he).2
  rw [hD,← hf,hp]
  have hqq : q*q=q^2 := by ring
  rw [hqq]
  ring

end RNotes.PartII.Chapter06.Entry_6_3_15_Products


