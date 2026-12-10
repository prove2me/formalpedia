-- Prove2me | Definitions.hex_7f.hex_dc.Def_RNotes_P2M_PartI_entry_1_9_1_p01_aux
-- name    : RNotes_P2M_PartI_entry_1_9_1_p01_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T19:17:26.199768+00:00
-- url     : https://prove2.me/theorems/7fdc4ae6-2879-5911-bf13-9e72f4c8a1ba
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_1_9_1_p01_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_1_9_1_p01_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 6 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_1_9_1_p01_aux of the rnote repository at 2f29395f.

import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_4b.hex_d0.Def_RNotes_P2M_PartI_entry_1_7_1_aux
import Definitions.hex_2d.hex_55.Def_RNotes_PartI_Chapter01_Probe_class_sum
import Definitions.hex_a9.hex_64.Def_RNotes_PartII_Chapter01_Entry_1_7_13
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliary machinery for `entry_1_9_1_p01`

Entry 1.9.1 component 1 is the mod-5 dissection of `φ(-r)` with `q = r^5`:
splitting the bilateral index `m` of `φ(-r) = f(-r,-r)` into the five residue
classes mod 5 gives
```text
φ(-r) = φ(-r^25) - 2 r f(-r^15,-r^35) + 2 r^4 f(-r^5,-r^45).
```
The class sums are obtained by applying the general mod-5 dissection
`RNotes.Entry_1_2_2_Probe.Tterm_dissection` to `T(λ,r) = f(-r,-λr²)` at
`λ = r⁻¹`, so that `-λr² = -r`.
-/
namespace RamanujanLostNotebook.PartI

/-- `r⁻¹ ^ a * r ^ (a + c) = r ^ c`. -/
theorem e191p01_inv_pow_mul (r : ℂ) (hr0 : r ≠ 0) (a c : ℕ) :
    r⁻¹ ^ a * r ^ (a + c) = r ^ c := by
  rw [pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hr0, one_pow, one_mul]

/-- At `λ = r⁻¹` the term series of `T(λ,r)` is that of `φ(-r) = f(-r,-r)`. -/
theorem e191p01_Tterm_eq (r : ℂ) (hr0 : r ≠ 0) :
    RNotes.Entry_1_2_2_Probe.Tterm r⁻¹ r = RNotes.ramanujanThetaTerm (-r) (-r) := by
  have h1 : r⁻¹ * r ^ 2 = r := by
    have := e191p01_inv_pow_mul r hr0 1 1
    rwa [pow_one, pow_one] at this
  funext m
  unfold RNotes.Entry_1_2_2_Probe.Tterm
  rw [h1]

theorem e191p01_Tterm_summable (r : ℂ) (hr0 : r ≠ 0) (hr : ‖r‖ < 1) :
    Summable (RNotes.Entry_1_2_2_Probe.Tterm r⁻¹ r) := by
  rw [e191p01_Tterm_eq r hr0]
  exact RNotes.thetaSummable_of_norm_mul_lt_one (-r) (-r) (by
    rw [show (-r) * (-r) = r ^ 2 by ring, norm_pow]
    exact pow_lt_one₀ (norm_nonneg r) hr (by norm_num))

/-- The five class sums at `λ = r⁻¹`, all exponents simplified (rnote `f`). -/
theorem e191p01_classes (r : ℂ) (hr0 : r ≠ 0) (hr : ‖r‖ < 1) :
    RNotes.ramanujanTheta (-r) (-r) =
      RNotes.ramanujanTheta (-(r ^ 25)) (-(r ^ 25)) +
      r ^ 4 * RNotes.ramanujanTheta (-(r ^ 5)) (-(r ^ 45)) +
      r ^ 4 * RNotes.ramanujanTheta (-(r ^ 5)) (-(r ^ 45)) +
      (-r) * RNotes.ramanujanTheta (-(r ^ 15)) (-(r ^ 35)) +
      (-r) * RNotes.ramanujanTheta (-(r ^ 15)) (-(r ^ 35)) := by
  have h := RNotes.Entry_1_2_2_Probe.Tterm_dissection r⁻¹ r
    (e191p01_Tterm_summable r hr0 hr)
  have e1 : r⁻¹ * r ^ 2 = r := by
    have := e191p01_inv_pow_mul r hr0 1 1
    rwa [pow_one, pow_one] at this
  have e2 : r⁻¹ * r ^ 5 = r ^ 4 := by
    have := e191p01_inv_pow_mul r hr0 1 4
    rwa [pow_one] at this
  have e3 : r⁻¹ ^ 3 * r ^ 7 = r ^ 4 := e191p01_inv_pow_mul r hr0 3 4
  have e4 : r⁻¹ ^ 5 * r ^ 10 = r ^ 5 := e191p01_inv_pow_mul r hr0 5 5
  have e5 : r⁻¹ ^ 5 * r ^ 20 = r ^ 15 := e191p01_inv_pow_mul r hr0 5 15
  have e6 : r⁻¹ ^ 10 * r ^ 25 = r ^ 15 := e191p01_inv_pow_mul r hr0 10 15
  have e7 : r⁻¹ ^ 10 * r ^ 35 = r ^ 25 := e191p01_inv_pow_mul r hr0 10 25
  have e8 : r⁻¹ ^ 15 * r ^ 40 = r ^ 25 := e191p01_inv_pow_mul r hr0 15 25
  have e9 : r⁻¹ ^ 15 * r ^ 50 = r ^ 35 := e191p01_inv_pow_mul r hr0 15 35
  have e10 : r⁻¹ ^ 20 * r ^ 55 = r ^ 35 := e191p01_inv_pow_mul r hr0 20 35
  have e11 : r⁻¹ ^ 20 * r ^ 65 = r ^ 45 := e191p01_inv_pow_mul r hr0 20 45
  have e12 : r⁻¹ ^ 25 * r ^ 70 = r ^ 45 := e191p01_inv_pow_mul r hr0 25 45
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12] at h
  exact h

theorem e191p01_dissection (r : ℂ) (hr0 : r ≠ 0) (hr : ‖r‖ < 1) :
    thetaPhi (-r) =
      thetaPhi (-(r ^ 25)) +
        (-2 * r) * ramanujanTheta (-(r ^ 15)) (-(r ^ 35)) +
        2 * r ^ 4 * ramanujanTheta (-(r ^ 5)) (-(r ^ 45)) := by
  have h := e191p01_classes r hr0 hr
  rw [p71_thetaPhi_eq (-r), p71_thetaPhi_eq (-(r ^ 25)),
    p71_ramanujanTheta_eq (-(r ^ 15)) (-(r ^ 35)),
    p71_ramanujanTheta_eq (-(r ^ 5)) (-(r ^ 45))]
  linear_combination h

theorem e191p01_main (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    thetaPhi (-Complex.exp (((Real.log q : ℂ) / 5))) /
        thetaPhi (-((q : ℂ) ^ 5)) =
      1 +
        ((-2 * Complex.exp (((Real.log q : ℂ) / 5)) *
          ramanujanTheta (-((q : ℂ) ^ 3)) (-((q : ℂ) ^ 7))) /
          thetaPhi (-((q : ℂ) ^ 5))) +
        ((2 * (Complex.exp (((Real.log q : ℂ) / 5)) ^ 4) *
          ramanujanTheta (-(q : ℂ)) (-((q : ℂ) ^ 9))) /
          thetaPhi (-((q : ℂ) ^ 5))) := by
  let r : ℂ := Complex.exp (((Real.log q : ℂ) / 5))
  have hr0 : r ≠ 0 := by
    dsimp [r]
    exact Complex.exp_ne_zero _
  have hr : ‖r‖ < 1 := by
    dsimp [r]
    rw [Complex.norm_exp]
    apply Real.exp_lt_one_iff.mpr
    have hreal : (((Real.log q : ℂ) / 5)).re = Real.log q / 5 := by
      simp
    rw [hreal]
    exact div_neg_of_neg_of_pos (Real.log_neg h0 h1) (by norm_num)
  have hr5 : r ^ 5 = (q : ℂ) := by
    dsimp [r]
    rw [← Complex.exp_nat_mul]
    have he : (↑(5 : ℕ) : ℂ) * ((Real.log q : ℂ) / 5) =
        (Real.log q : ℂ) := by norm_num <;> ring
    rw [he, ← Complex.ofReal_exp, Real.exp_log h0]
  have h15 : r ^ 15 = (q : ℂ) ^ 3 := by
    calc
      r ^ 15 = (r ^ 5) ^ 3 := by ring
      _ = _ := by rw [hr5]
  have h25 : r ^ 25 = (q : ℂ) ^ 5 := by
    calc
      r ^ 25 = (r ^ 5) ^ 5 := by ring
      _ = _ := by rw [hr5]
  have h35 : r ^ 35 = (q : ℂ) ^ 7 := by
    calc
      r ^ 35 = (r ^ 5) ^ 7 := by ring
      _ = _ := by rw [hr5]
  have h45 : r ^ 45 = (q : ℂ) ^ 9 := by
    calc
      r ^ 45 = (r ^ 5) ^ 9 := by ring
      _ = _ := by rw [hr5]
  have hC : thetaPhi (-((q : ℂ) ^ 5)) ≠ 0 := by
    rw [p71_thetaPhi_eq]
    exact RNotes.PartII.Chapter01.Entry_1_7_13.phiNeg_ne_zero ((q : ℂ) ^ 5) (by
      change ‖(q : ℂ) ^ 5‖ < 1
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
        exact h1) (by norm_num))
  have hdis := e191p01_dissection r hr0 hr
  rw [h15, h25, h35, hr5, h45] at hdis
  change thetaPhi (-r) / thetaPhi (-((q : ℂ) ^ 5)) =
    1 + ((-2 * r * ramanujanTheta (-((q : ℂ) ^ 3)) (-((q : ℂ) ^ 7))) /
          thetaPhi (-((q : ℂ) ^ 5))) +
      ((2 * r ^ 4 * ramanujanTheta (-(q : ℂ)) (-((q : ℂ) ^ 9))) /
        thetaPhi (-((q : ℂ) ^ 5)))
  rw [hdis]
  rw [add_div, add_div, div_self hC]

end RamanujanLostNotebook.PartI


