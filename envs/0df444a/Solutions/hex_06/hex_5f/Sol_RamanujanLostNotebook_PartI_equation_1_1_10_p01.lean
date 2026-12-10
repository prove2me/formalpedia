-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.equation_1_1_10_p01
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:33:52.553154+00:00
-- url     : https://prove2.me/submissions/46bfa364-9360-462c-af91-83ea443cb578

import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_ce.hex_02.Def_RNotes_PartI_Chapter01_Entry_1_3_1_Products
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.equation_1_1_10_p01`

Title: First reciprocal Rogers–Ramanujan identity.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Equation 1.1.10, p. 11, eq. (1.1.10).
Follows from: `RNotes.PartI.Chapter01.Entry_1_3_1_Products.reciprocal_identity`. Same identity 1/R-1-R = f(-r)/(r f(-r^25)) in the fifth-root variable r (q=r^5, R(q)=r*U(r^5) with U the product ratio (q;q^5)(q^4;q^5)/((q^2;q^5)(q^3;q^5))); rnote states it denominator-cleared. Confidence medium-high (ch1R is not vendored in p2m/Definitions; I read it from the node text as exp(t/5) times the pochhammer ratio). Entry_1_3_1_Products_Proof.reciprocal_identity_entry is an alias.
Difference: the rnote theorem is stated in the fifth-root variable `r` with `‖r‖ < 1` (including `r = 0`) and `eulerFunction r = eulerFunction (r^25) * (1/U (r^5) - r - r^2 * U (r^5))`; take `r = Complex.exp (t / 5)`, so `r ^ 5 = Complex.exp t`, `r ^ 25 = (Complex.exp t) ^ 5`, and `‖r‖ < 1` follows from `t.re < 0`
Difference: rnote `U (r^5)` is the bare product ratio `residueProduct`s (natural powers, `qPochhammerInfinity (q^k) (q^5)`), while the node's `ch1R t` carries the factor `q^(1/5)`: `ch1R t = r * U (r^5)`; the node form `1/R - 1 - R = f(-r)/(r f(-q^5))` is obtained by dividing the rnote equation by `r * eulerFunction (r^25)`, which is nonzero on the disk
Difference: the rnote equation is denominator-cleared (no division by `eulerFunction (r^25)`); the node states the quotient form `eulerF r / (r * eulerF (q^5))`
Difference: platform `eulerF` (= `qPochInf q q`) versus rnote `RNotes.eulerFunction` (= `qPochhammerInfinity q q`); same product after unfolding
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (t : ℂ) (ht : t.re < 0) :
    (((1 / (ch1R (t))) - 1) - (ch1R (t))) = ((eulerF ((Complex.exp ((t / 5))))) / ((Complex.exp ((t / 5))) * (eulerF (((Complex.exp (t)) ^ 5))))) := by
  let r : ℂ := Complex.exp (t / 5)
  let q : ℂ := Complex.exp t
  let U := RNotes.PartI.Chapter01.Entry_1_3_1_Products.U
  have hr5 : r ^ 5 = q := by
    dsimp [r, q]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hq5 : r ^ 25 = q ^ 5 := by
    calc
      r ^ 25 = (r ^ 5) ^ 5 := by ring
      _ = q ^ 5 := by rw [hr5]
  have hrnorm : ‖r‖ < 1 := by
    dsimp [r]
    rw [Complex.norm_exp]
    apply Real.exp_lt_one_iff.mpr
    have hneg : t.re / (5 : ℝ) < 0 :=
      div_neg_of_neg_of_pos ht (by norm_num)
    simpa [Complex.div_re] using hneg
  have hqnorm : ‖q‖ < 1 := by
    rw [← hr5]
    exact RNotes.PartI.Chapter01.Entry_1_3_1_Products.norm_power_lt_one
      r hrnorm 5 (by norm_num)
  have hU : U q ≠ 0 :=
    RNotes.PartI.Chapter01.Entry_1_3_1_Products.U_ne_zero q hqnorm
  have he : RNotes.eulerFunction (q ^ 5) ≠ 0 := by
    apply RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one
    · exact RNotes.PartI.Chapter01.Entry_1_3_1_Products.norm_power_lt_one
        q hqnorm 5 (by norm_num)
    · exact RNotes.PartI.Chapter01.Entry_1_3_1_Products.norm_power_lt_one
        q hqnorm 5 (by norm_num)
  have hr : r ≠ 0 := Complex.exp_ne_zero _
  have hch : ch1R t = r * U q := by
    dsimp [r, q, U]
    unfold ch1R RNotes.PartI.Chapter01.Entry_1_3_1_Products.U
      RNotes.PartI.Chapter01.Entry_1_3_1_Products.residueProduct
      qPochInf RNotes.qPochhammerInfinity RNotes.qPochhammerFactor
    simp only [← Complex.exp_nat_mul]
    congr 1
    all_goals
      congr 1
      ring_nf
  have hf (z : ℂ) : eulerF z = RNotes.eulerFunction z := by
    rfl
  have hrec := RNotes.PartI.Chapter01.Entry_1_3_1_Products.reciprocal_identity r hrnorm
  rw [hq5, hr5] at hrec
  have hne : r * U q ≠ 0 := mul_ne_zero hr hU
  have hden : r * RNotes.eulerFunction (q ^ 5) ≠ 0 := mul_ne_zero hr he
  change 1 / ch1R t - 1 - ch1R t =
    eulerF r / (r * eulerF (q ^ 5))
  rw [hch, hf, hf]
  have hrec' : RNotes.eulerFunction r =
      RNotes.eulerFunction (q ^ 5) * (1 / U q - r - r ^ 2 * U q) := hrec
  apply (eq_div_iff hden).2
  rw [hrec']
  field_simp [hr, hU] <;> ring
