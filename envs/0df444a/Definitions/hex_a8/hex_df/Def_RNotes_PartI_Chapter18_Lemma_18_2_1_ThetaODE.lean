-- Prove2me | Definitions.hex_a8.hex_df.Def_RNotes_PartI_Chapter18_Lemma_18_2_1_ThetaODE
-- name    : RNotes_PartI_Chapter18_Lemma_18_2_1_ThetaODE
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T18:57:13.507294+00:00
-- url     : https://prove2.me/theorems/a8df20cd-dd49-5914-bfaf-b60187f6d00d
-- title:
--   Lost Notebook formalization support module PartI.Chapter18.Lemma_18_2_1_ThetaODE
-- statement:
--   Support module `RNotes.PartI.Chapter18.Lemma_18_2_1_ThetaODE` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 49 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter18.Lemma_18_2_1_ThetaODE of the rnote repository at 61546221.

import Definitions.hex_04.hex_ec.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaAddition
import Definitions.hex_81.hex_fc.Def_RNotes_PartIII_Chapter04_Entry_4_2_2
import Definitions.hex_55.hex_e8.Def_RNotes_PartII_Chapter03_RamanujanOnePsiOne
import Definitions.hex_05.hex_8e.Def_RNotes_P2M_PartI_lemma_18_2_1_a
import Definitions.hex_62.hex_bd.Def_RNotes_PartI_Chapter18_Lemma_18_2_1_Moments
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-! The theta-quotient form of the generating function of the alternating
hyperbolic moments, and the two differential equations it satisfies.

The generating function `G u = ∑ (-1)^n cosh((2n+1)u)/sinh((2n+1)Y/2)` is a
theta quotient (Kronecker's identity) and satisfies
`G'' = (Z^2 + 4A^2) G - 8 G^3` and `G'^2 = (G^2 - A^2)(Z^2 - 4G^2)`,
with `A = G 0 = Z sqrt(x)/2`. These are the analytic inputs for the moment
formulas of Lemma 18.2.1.
-/

namespace RNotes.PartI.Chapter18.Lemma_18_2_1

open Filter
open scoped Topology BigOperators
open RNotes.PartIII.Basic.QSeries
open RNotes.PartIII.Chapter02.Entry_2_1_2.GDup
open RNotes.PartII.Chapter03.RamanujanOnePsiOne
open RNotes.PartIII.Chapter04.Entry_4_2_2
open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter05.ThetaConstants

/-- The real identity `1/sinh((2n+1)Y/2) = 2 e^{-Y/2} p^n/(1-p^{2n+1})`,
with `p = e^{-Y}`. -/
theorem ch18_inv_sinh (hY : 0 < Y) (n : ℕ) :
    1 / Real.sinh (((2*n+1 : ℕ) : ℝ) * Y / 2) =
      2 * Real.exp (-Y/2) * (Real.exp (-Y))^n / (1 - (Real.exp (-Y))^(2*n+1)) := by
  have hp0 : 0 < Real.exp (-Y) := Real.exp_pos _
  have hp1 : Real.exp (-Y) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden : 1 - (Real.exp (-Y))^(2*n+1) ≠ 0 := by
    have : (Real.exp (-Y))^(2*n+1) < 1 := pow_lt_one₀ hp0.le hp1 (by omega)
    linarith
  have hsinh : Real.sinh (((2*n+1 : ℕ) : ℝ) * Y / 2) ≠ 0 := by
    have : 0 < ((2*n+1 : ℕ) : ℝ) * Y / 2 := by positivity
    exact ne_of_gt (Real.sinh_pos_iff.mpr this)
  have hexp1 : Real.exp (-Y/2) * (Real.exp (-Y))^n *
      Real.exp ((((2*n+1:ℕ):ℝ) * Y / 2)) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    have : -Y / 2 + (n : ℝ) * -Y + ((2*n+1 : ℕ) : ℝ) * Y / 2 = 0 := by push_cast; ring
    rw [this, Real.exp_zero]
  have hexp2 : Real.exp (-Y/2) * (Real.exp (-Y))^n *
      Real.exp (-(((2*n+1:ℕ):ℝ) * Y / 2)) = (Real.exp (-Y))^(2*n+1) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    push_cast; ring
  have hkey : Real.exp (-Y/2) * (Real.exp (-Y))^n *
      (Real.exp ((((2*n+1:ℕ):ℝ) * Y / 2)) - Real.exp (-(((2*n+1:ℕ):ℝ) * Y / 2)))
      = 1 - Real.exp (-Y) * (Real.exp (-Y))^(n*2) := by
    rw [mul_sub, hexp1, hexp2]
    rw [pow_succ]
    rw [show 2 * n = n * 2 by ring]
    ring
  have hne : Real.exp ((((2*n+1:ℕ):ℝ) * Y / 2)) - Real.exp (-(((2*n+1:ℕ):ℝ) * Y / 2)) ≠ 0 := by
    intro h
    apply hsinh
    rw [Real.sinh_eq, h]
    ring
  rw [Real.sinh_eq]
  have hdiv : (1:ℝ) /
      ((Real.exp ((((2*n+1:ℕ):ℝ) * Y / 2)) - Real.exp (-(((2*n+1:ℕ):ℝ) * Y / 2))) / 2)
      = 2 / (Real.exp ((((2*n+1:ℕ):ℝ) * Y / 2)) - Real.exp (-(((2*n+1:ℕ):ℝ) * Y / 2))) := by
    field_simp [hne]
  rw [hdiv, div_eq_div_iff hne hden]
  nlinarith [hkey]

/-- The nome `p = e^{-Y}` as a complex number. -/
noncomputable def ch18P (Y : ℝ) : ℂ := (Real.exp (-Y) : ℂ)

/-- The base `Q = p^2`. -/
noncomputable def ch18Q (Y : ℝ) : ℂ := (ch18P Y)^2

/-- The theta pair `B = thetaPair212 Q`. -/
noncomputable def ch18B (Y : ℝ) : ℂ → ℂ := thetaPair212 (ch18Q Y)

/-- `(Q;Q)_∞`. -/
noncomputable def ch18E (Y : ℝ) : ℂ := qPochhammerInf (ch18Q Y) (ch18Q Y)

/-- The constant `c0 = e^{-Y/2} E^2 / B(p)`. -/
noncomputable def ch18C0 (Y : ℝ) : ℂ :=
  (Real.exp (-Y/2) : ℂ) * (ch18E Y)^2 / ch18B Y (ch18P Y)

/-- The radius `r = min (Y/4) 1` of the `u`-ball. -/
noncomputable def ch18Radius (Y : ℝ) : ℝ := min (Y/4) 1

/-- The theta quotient `Π(ζ)` (the book's `Π`). -/
noncomputable def ch18Pi (Y : ℝ) (ζ : ℂ) : ℂ :=
  (ch18E Y)^2 * ch18B Y (ch18P Y) * ch18B Y ζ * ch18B Y (ch18P Y * ζ) /
    (ch18B Y (-1) * ch18B Y (-(ch18P Y)) * ch18B Y (-ζ) * ch18B Y (-(ch18P Y * ζ)))

/-- The Kronecker summand in simplified form. -/
lemma ch18_kronecker_summand (hY : 0 < Y) (m : ℤ) (u : ℂ) :
    (1 - ch18P Y) / (1 - ch18P Y * ch18Q Y ^ m) *
        (-(ch18P Y) * Complex.exp (2*u)) ^ m
    = (1 - ch18P Y) * (-1:ℂ)^m * (ch18P Y)^m * Complex.exp (2*u)^m /
      (1 - (ch18P Y)^(2*m + 1)) := by
  have hp0 : ch18P Y ≠ 0 := by
    rw [ch18P]
    exact_mod_cast Real.exp_ne_zero (-Y)
  have hQ : ch18Q Y ^ m = (ch18P Y)^(2*m) := by
    rw [ch18Q, zpow_mul]
    rfl
  have hX : (-(ch18P Y) * Complex.exp (2*u)) ^ m =
      (-1:ℂ)^m * (ch18P Y)^m * Complex.exp (2*u)^m := by
    rw [show -(ch18P Y) * Complex.exp (2*u) = (-1:ℂ) * (ch18P Y * Complex.exp (2*u)) by ring,
      mul_zpow, mul_zpow]
    ring
  have hden : 1 - ch18P Y * (ch18P Y)^(2*m) = 1 - (ch18P Y)^(2*m + 1) := by
    have h : ch18P Y * (ch18P Y)^(2*m) = (ch18P Y)^(2*m+1) := by
      rw [show (2*m+1 : ℤ) = 2*m + 1 by ring, zpow_add₀ hp0, zpow_one, mul_comm]
    rw [h]
  rw [hQ, hX, hden]
  ring

/-- The `n`-th and `-(n+1)`-st Kronecker summands combine to a `cosh`-free form. -/
lemma ch18_kronecker_pair (p ζ : ℂ) (n : ℕ) (hp : p ≠ 0)
    (hden : 1 - p^(2*n+1) ≠ 0) :
    (1-p)*(-1:ℂ)^n*p^n*ζ^n/(1-p^(2*n+1))
    + (1-p)*(-1:ℂ)^(-((n+1:ℕ):ℤ))*p^(-((n+1:ℕ):ℤ))*ζ^(-((n+1:ℕ):ℤ)) /
        (1-p^(-((2*n+1:ℕ):ℤ)))
    = (1-p)*(-1:ℂ)^n*p^n*(ζ^n + ζ^(-((n+1:ℕ):ℤ)))/(1-p^(2*n+1)) := by
  have hneg : (-1:ℂ)^(-((n+1:ℕ):ℤ)) = -(-1:ℂ)^n := by
    rw [zpow_neg, zpow_natCast]
    have hsq : ((-1:ℂ)^(n+1))^2 = 1 := by rw [← pow_mul]; norm_num
    have hinv : ((-1:ℂ)^(n+1))⁻¹ = (-1:ℂ)^(n+1) := by
      rw [inv_eq_of_mul_eq_one_right]
      rw [← pow_two, hsq]
    rw [hinv, pow_succ]
    ring
  have hdenz : 1 - p^(-(((2*n+1:ℕ):ℤ))) = -(1 - p^(2*n+1)) / p^(2*n+1) := by
    rw [zpow_neg, zpow_natCast, inv_eq_one_div]
    field_simp [pow_ne_zero _ hp]
    ring
  have hfac : (-1:ℂ)^(-((n+1:ℕ):ℤ)) * p^(-((n+1:ℕ):ℤ)) / (1 - p^(-(((2*n+1:ℕ):ℤ))))
      = (-1:ℂ)^n * p^n / (1 - p^(2*n+1)) := by
    have hsplit : p^(2*n+1) = p^(n+1) * p^n := by
      rw [← pow_add]; congr 1; ring
    have h1 : p^(n+1) ≠ 0 := pow_ne_zero _ hp
    have h2 : p^n ≠ 0 := pow_ne_zero _ hp
    have hden' : 1 - p^(n+1) * p^n ≠ 0 := by rw [← hsplit]; exact hden
    rw [hneg, hdenz, zpow_neg, zpow_natCast, hsplit]
    field_simp [hden', h1, h2]
    <;> ring
  calc
    (1-p)*(-1:ℂ)^n*p^n*ζ^n/(1-p^(2*n+1))
    + (1-p)*(-1:ℂ)^(-((n+1:ℕ):ℤ))*p^(-((n+1:ℕ):ℤ))*ζ^(-((n+1:ℕ):ℤ)) /
        (1-p^(-((2*n+1:ℕ):ℤ)))
        = (1-p)*(-1:ℂ)^n*p^n*ζ^n/(1-p^(2*n+1))
          + (1-p) * ((-1:ℂ)^(-((n+1:ℕ):ℤ)) * p^(-((n+1:ℕ):ℤ)) /
              (1 - p^(-(((2*n+1:ℕ):ℤ))))) * ζ^(-((n+1:ℕ):ℤ)) := by ring
    _ = (1-p)*(-1:ℂ)^n*p^n*ζ^n/(1-p^(2*n+1))
          + (1-p) * ((-1:ℂ)^n * p^n / (1 - p^(2*n+1))) * ζ^(-((n+1:ℕ):ℤ)) := by rw [hfac]
    _ = (1-p)*(-1:ℂ)^n*p^n*(ζ^n + ζ^(-((n+1:ℕ):ℤ)))/(1-p^(2*n+1)) := by ring

/-- The scaled pair of Kronecker summands is the `n`-th cosh-moment summand. -/
lemma ch18_kronecker_term (hY : 0 < Y) (n : ℕ) (u : ℂ) :
    (Real.exp (-Y/2) : ℂ) * Complex.exp u / (1 - ch18P Y) *
      ((1 - ch18P Y) / (1 - ch18P Y * ch18Q Y ^ (n : ℤ)) * (-(ch18P Y) * Complex.exp (2*u)) ^ (n : ℤ)
      + (1 - ch18P Y) / (1 - ch18P Y * ch18Q Y ^ (-(((n+1:ℕ):ℤ)))) * (-(ch18P Y) * Complex.exp (2*u)) ^ (-(((n+1:ℕ):ℤ))))
    = (-1:ℂ)^n * Complex.cosh (((2*n+1:ℕ):ℂ) * u) / ((Real.sinh (((2*n+1:ℕ):ℝ) * Y / 2) : ℝ) : ℂ) := by
  have hp0 : ch18P Y ≠ 0 := by
    rw [ch18P]; exact_mod_cast Real.exp_ne_zero (-Y)
  have hp1 : ‖ch18P Y‖ < 1 := by
    rw [ch18P, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hden : 1 - (ch18P Y)^(2*n+1) ≠ 0 := by
    have hlt : ‖(ch18P Y)^(2*n+1)‖ < 1 := by
      rw [show ‖(ch18P Y)^(2*n+1)‖ = ‖ch18P Y‖^(2*n+1) from norm_pow _ _]
      exact pow_lt_one₀ (norm_nonneg _) hp1 (by omega)
    intro h
    have h' : (ch18P Y)^(2*n+1) = 1 := (sub_eq_zero.mp h).symm
    rw [h'] at hlt
    norm_num at hlt
  have hp1' : 1 - ch18P Y ≠ 0 := by
    intro h
    have h' : ch18P Y = 1 := (sub_eq_zero.mp h).symm
    rw [h'] at hp1
    simp at hp1
  rw [ch18_kronecker_summand hY (n:ℤ) u, ch18_kronecker_summand hY (-(((n+1:ℕ):ℤ))) u]
  rw [show (2*(n:ℤ)+1) = ((2*n+1:ℕ):ℤ) by push_cast; ring]
  rw [show (2*(-(((n+1:ℕ):ℤ)))+1) = -(((2*n+1:ℕ):ℤ)) by push_cast; ring]
  simp only [zpow_natCast]
  rw [ch18_kronecker_pair (ch18P Y) (Complex.exp (2*u)) n hp0 hden]
  have hpexp : ch18P Y = Complex.exp (-(Y:ℂ)) := by
    rw [ch18P, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hAn : (Real.exp (-Y/2) : ℂ) * Complex.exp u * (ch18P Y)^n
      = Complex.exp u * Complex.exp (-(((2*n+1:ℕ):ℂ) * Y / 2)) := by
    rw [hpexp, Complex.ofReal_exp, ← Complex.exp_nat_mul]
    simp only [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hζn : (Complex.exp (2*u))^n = Complex.exp ((n:ℂ) * (2*u)) := by
    rw [← Complex.exp_nat_mul]
  have hζneg : (Complex.exp (2*u))^(-((n+1:ℕ):ℤ))
      = Complex.exp (((-((n+1:ℕ):ℤ)) : ℂ) * (2*u)) := by
    rw [← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  have hpc : (ch18P Y)^(2*n+1) = Complex.exp (-(((2*n+1:ℕ):ℂ) * Y)) := by
    rw [hpexp, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hcos : Complex.cosh (((2*n+1:ℕ):ℂ) * u)
      = (Complex.exp (((2*n+1:ℕ):ℂ) * u) + Complex.exp (-((((2*n+1:ℕ):ℂ) * u)))) / 2 := by
    rw [← Complex.two_cosh]; ring
  have hsinh : ((Real.sinh (((2*n+1:ℕ):ℝ) * Y / 2) : ℝ) : ℂ)
      = (Complex.exp ((((2*n+1:ℕ):ℂ) * Y / 2)) - Complex.exp (-((((2*n+1:ℕ):ℂ) * Y / 2)))) / 2 := by
    rw [Real.sinh_eq, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_exp, Complex.ofReal_neg]
    push_cast
    ring
  rw [show (Real.exp (-Y/2) : ℂ) * Complex.exp u / (1 - ch18P Y) *
      ((1 - ch18P Y) * (-1:ℂ)^n * (ch18P Y)^n * ((Complex.exp (2*u))^n + (Complex.exp (2*u))^(-((n+1:ℕ):ℤ))) / (1 - (ch18P Y)^(2*n+1)))
      = (-1:ℂ)^n * ((Real.exp (-Y/2) : ℂ) * Complex.exp u * (ch18P Y)^n * ((Complex.exp (2*u))^n + (Complex.exp (2*u))^(-((n+1:ℕ):ℤ))) / (1 - (ch18P Y)^(2*n+1))) by
        field_simp [hden, hp1']]
  rw [hAn, hζn, hζneg, hpc, hcos, hsinh]
  have hkey : 1 - Complex.exp (-(((2*n+1:ℕ):ℂ) * Y))
      = Complex.exp (-(((2*n+1:ℕ):ℂ) * Y / 2)) *
        (Complex.exp ((((2*n+1:ℕ):ℂ) * Y / 2)) - Complex.exp (-(((2*n+1:ℕ):ℂ) * Y / 2))) := by
    have h1 : Complex.exp (-(((2*n+1:ℕ):ℂ) * Y / 2)) *
        Complex.exp ((((2*n+1:ℕ):ℂ) * Y / 2)) = 1 := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
      rw [Complex.exp_zero]
    have h2 : Complex.exp (-(((2*n+1:ℕ):ℂ) * Y / 2)) *
        Complex.exp (-(((2*n+1:ℕ):ℂ) * Y / 2)) =
        Complex.exp (-(((2*n+1:ℕ):ℂ) * Y)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [mul_sub, h1, h2]
  rw [hkey]
  field_simp [Complex.exp_ne_zero]
  have h1 : Complex.exp u * Complex.exp (2 * (n:ℂ) * u) =
      Complex.exp (((2*n+1:ℕ):ℂ) * u) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : Complex.exp u * Complex.exp (-(2 * u * (((n+1:ℕ):ℤ):ℂ))) =
      Complex.exp (-(((2*n+1:ℕ):ℂ) * u)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [mul_add, h1, h2]

/-- The product side of Kronecker's identity, in the form needed for
`ch18_coshMoment_product`. -/
theorem ch18_productValue (hY : 0 < Y) (u : ℂ) :
    (Real.exp (-Y/2) : ℂ) * Complex.exp u / (1 - ch18P Y) *
      productValue (ch18P Y) ((ch18P Y) * ch18Q Y) (ch18Q Y)
        (-((ch18P Y) * Complex.exp (2*u)))
    = ch18C0 Y * ch18B Y (-(Complex.exp (2*u))) /
        (Complex.exp u * ch18B Y (-((ch18P Y) * Complex.exp (2*u)))) := by
  have hp0 : ch18P Y ≠ 0 := by
    rw [ch18P]; exact_mod_cast Real.exp_ne_zero (-Y)
  have hp1 : ‖ch18P Y‖ < 1 := by
    rw [ch18P, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hpne1 : 1 - ch18P Y ≠ 0 := by
    intro h
    have h' : ch18P Y = 1 := (sub_eq_zero.mp h).symm
    rw [h'] at hp1
    simp at hp1
  have hQ1 : ‖ch18Q Y‖ < 1 := by
    rw [ch18Q, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hp1 (by norm_num)
  have hQ0 : ch18Q Y ≠ 0 := by
    rw [ch18Q]; exact pow_ne_zero 2 hp0
  have hζ0 : Complex.exp (2*u) ≠ 0 := Complex.exp_ne_zero _
  have hQA : ch18Q Y / ch18P Y = ch18P Y := by
    rw [ch18Q]; field_simp [hp0]
  have hQA' : (ch18P Y * ch18Q Y) / ch18P Y = ch18Q Y := by
    field_simp [hp0]
  have hAQ : ch18P Y * (-((ch18P Y) * Complex.exp (2*u))) = -(ch18Q Y * Complex.exp (2*u)) := by
    rw [ch18Q]; ring
  have hBQ : (ch18P Y) * ch18Q Y = (ch18P Y)^3 := by
    rw [ch18Q]; ring
  have hQAz : ch18Q Y / (-(ch18Q Y * Complex.exp (2*u))) = -(1/Complex.exp (2*u)) := by
    field_simp [hQ0, hζ0]
  have hBz : ((ch18P Y)^3) / (-(ch18Q Y * Complex.exp (2*u))) =
      -(ch18P Y / Complex.exp (2*u)) := by
    rw [ch18Q]
    field_simp [hp0, hζ0]
  have hcomb1 : qPochhammerInf (-(ch18Q Y * Complex.exp (2*u))) (ch18Q Y) *
      qPochhammerInf (-(1/Complex.exp (2*u))) (ch18Q Y)
      = ch18B Y (-(ch18Q Y * Complex.exp (2*u))) := by
    rw [ch18B, thetaPair212]
    congr 1
    field_simp [hζ0]
  have hcomb2 : qPochhammerInf (-((ch18P Y) * Complex.exp (2*u))) (ch18Q Y) *
      qPochhammerInf (-(ch18P Y / Complex.exp (2*u))) (ch18Q Y)
      = ch18B Y (-((ch18P Y) * Complex.exp (2*u))) := by
    rw [ch18B, thetaPair212]
    congr 1
    rw [ch18Q]
    field_simp [hp0, hζ0]
  have hcomb3 : qPochhammerInf ((ch18P Y)^3) (ch18Q Y) * qPochhammerInf (ch18P Y) (ch18Q Y)
      = ch18B Y (ch18P Y)/(1 - ch18P Y) := by
    have hhead := poch_head212 (ch18Q Y) (ch18P Y) hQ1
    have hQp : ch18Q Y * ch18P Y = (ch18P Y)^3 := by rw [ch18Q]; ring
    rw [hQp] at hhead
    have hBp : ch18B Y (ch18P Y) = qPochhammerInf (ch18P Y) (ch18Q Y)^2 := by
      change thetaPair212 (ch18Q Y) (ch18P Y) = _
      rw [thetaPair212]
      have h : ch18Q Y / ch18P Y = ch18P Y := by rw [ch18Q]; field_simp [hp0]
      rw [h]
      ring
    rw [hBp, hhead]
    field_simp [hpne1]
  have hBshift : ch18B Y (-(ch18Q Y * Complex.exp (2*u))) =
      ch18B Y (-(Complex.exp (2*u))) / Complex.exp (2*u) := by
    have h := thetaPair_shift212 (ch18Q Y) (-(Complex.exp (2*u))) hQ1 hQ0
      (neg_ne_zero.mpr hζ0)
    rw [show ch18Q Y * (-(Complex.exp (2*u))) = -(ch18Q Y * Complex.exp (2*u)) by ring] at h
    change thetaPair212 (ch18Q Y) (-(ch18Q Y * Complex.exp (2*u))) =
      thetaPair212 (ch18Q Y) (-(Complex.exp (2*u))) / Complex.exp (2*u)
    rw [h]
    field_simp [hζ0]
  have hPV : productValue (ch18P Y) ((ch18P Y) * ch18Q Y) (ch18Q Y)
      (-((ch18P Y) * Complex.exp (2*u)))
      = (ch18E Y)^2 * ch18B Y (-(ch18Q Y * Complex.exp (2*u))) /
          ((ch18B Y (ch18P Y)/(1 - ch18P Y)) * ch18B Y (-((ch18P Y) * Complex.exp (2*u)))) := by
    unfold productValue
    rw [hAQ, hQA', hBQ, hQAz, hQA, hBz]
    set c := qPochhammerInfinity (-(ch18Q Y * Complex.exp (2 * u))) (ch18Q Y) with hc
    set d := qPochhammerInfinity (-(1 / Complex.exp (2 * u))) (ch18Q Y) with hd
    set a := qPochhammerInfinity (ch18P Y ^ 3) (ch18Q Y) with ha
    set b := qPochhammerInfinity (ch18P Y) (ch18Q Y) with hb
    set e2 := qPochhammerInfinity (-(ch18P Y * Complex.exp (2 * u))) (ch18Q Y) with he2
    set f := qPochhammerInfinity (-(ch18P Y / Complex.exp (2 * u))) (ch18Q Y) with hf
    have h1 : c * d = ch18B Y (-(ch18Q Y * Complex.exp (2*u))) := by
      rw [hc, hd]; exact hcomb1
    have h2 : e2 * f = ch18B Y (-((ch18P Y) * Complex.exp (2*u))) := by
      rw [he2, hf]; exact hcomb2
    have h3 : a * b = ch18B Y (ch18P Y)/(1 - ch18P Y) := by
      rw [ha, hb]; exact hcomb3
    have hE : qPochhammerInfinity (ch18Q Y) (ch18Q Y) = ch18E Y := rfl
    rw [hE]
    rw [← h1, ← h2, ← h3]
    ring
  rw [hPV, hBshift, ch18C0]
  field_simp [hp0, hζ0]
  have hsq : Complex.exp u ^ 2 = Complex.exp (2 * u) := by
    rw [sq, ← Complex.exp_add, two_mul]
  rw [hsq]
  ring

/-- Kronecker's identity: the alternating cosh-moment series is a theta quotient. -/
theorem ch18_coshMoment_product (hY : 0 < Y) (u : ℂ) (hu : ‖u‖ < ch18Radius Y) :
    ch18CoshMoment Y 0 u =
      ch18C0 Y * ch18B Y (-(Complex.exp (2*u))) /
        (Complex.exp u * ch18B Y (-((ch18P Y) * Complex.exp (2*u)))) := by
  let T : ℤ → ℂ := fun m => (1 - ch18P Y) / (1 - ch18P Y * ch18Q Y ^ m) *
    (-((ch18P Y) * Complex.exp (2*u))) ^ m
  let scale : ℂ := (Real.exp (-Y/2) : ℂ) * Complex.exp u / (1 - ch18P Y)
  have hp0 : ch18P Y ≠ 0 := by rw [ch18P]; exact_mod_cast Real.exp_ne_zero (-Y)
  have hp1 : ‖ch18P Y‖ < 1 := by
    rw [ch18P, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hQ0 : ch18Q Y ≠ 0 := by rw [ch18Q]; exact pow_ne_zero 2 hp0
  have hQ1 : ‖ch18Q Y‖ < 1 := by
    rw [ch18Q, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hp1 (by norm_num)
  have hpne1 : ch18P Y ≠ 1 := by
    intro h; rw [h] at hp1; simp at hp1
  have hp_norm : ‖ch18P Y‖ = Real.exp (-Y) := by
    rw [ch18P, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hQ_norm : ‖ch18Q Y‖ = (Real.exp (-Y))^2 := by
    rw [ch18Q, norm_pow, hp_norm]
  have huY : ‖u‖ < Y/4 := lt_of_lt_of_le hu (min_le_left _ _)
  have hRe : |u.re| < Y/4 := lt_of_le_of_lt (Complex.abs_re_le_norm u) huY
  have hRe_lt : u.re < Y/4 := (abs_lt.mp hRe).2
  have hRe_gt : -(Y/4) < u.re := (abs_lt.mp hRe).1
  have hPQ1 : ‖ch18P Y * ch18Q Y‖ < 1 := by
    rw [norm_mul, hp_norm, hQ_norm]
    have hp0' : 0 < Real.exp (-Y) := Real.exp_pos _
    have hp1' : Real.exp (-Y) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith [pow_pos hp0' 2, pow_lt_one₀ hp0'.le hp1' (by norm_num : 3 ≠ 0)]
  have hQP1 : ‖ch18Q Y / ch18P Y‖ < 1 := by
    rw [norm_div, hQ_norm, hp_norm]
    have hp0' : 0 < Real.exp (-Y) := Real.exp_pos _
    field_simp [ne_of_gt hp0']
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hX1 : ‖-((ch18P Y) * Complex.exp (2*u))‖ < 1 := by
    rw [norm_neg, norm_mul, hp_norm, Complex.norm_exp]
    have h2re : (2 * u).re = 2 * u.re := by simp [Complex.mul_re]
    rw [h2re]
    have h1 : Real.exp (2 * u.re) < Real.exp (Y/2) := Real.exp_lt_exp.mpr (by linarith [hRe_lt])
    calc Real.exp (-Y) * Real.exp (2 * u.re) < Real.exp (-Y) * Real.exp (Y/2) :=
          mul_lt_mul_of_pos_left h1 (Real.exp_pos _)
      _ = Real.exp (-Y/2) := by rw [← Real.exp_add]; ring_nf
      _ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hQX1 : ‖ch18Q Y / (-((ch18P Y) * Complex.exp (2*u)))‖ < 1 := by
    rw [norm_div, hQ_norm, norm_neg, norm_mul, hp_norm, Complex.norm_exp]
    have h2re : (2 * u).re = 2 * u.re := by simp [Complex.mul_re]
    rw [h2re]
    have hlt : -Y < 2 * u.re := by linarith [hRe_gt]
    calc (Real.exp (-Y))^2 / (Real.exp (-Y) * Real.exp (2 * u.re))
        = Real.exp (-Y) / Real.exp (2 * u.re) := by
          field_simp [ne_of_gt (Real.exp_pos (-Y))]
      _ < 1 := by
        rw [div_lt_one (Real.exp_pos _)]
        exact Real.exp_lt_exp.mpr hlt
  have hX0 : -((ch18P Y) * Complex.exp (2*u)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero hp0 (Complex.exp_ne_zero _))
  have hK : HasSum T (productValue (ch18P Y) ((ch18P Y) * ch18Q Y) (ch18Q Y)
      (-((ch18P Y) * Complex.exp (2*u)))) := by
    simpa [T] using kronecker_hasSum (ch18P Y) (ch18Q Y) (-((ch18P Y) * Complex.exp (2*u)))
      hp0 hQ0 hQ1 hPQ1 hQP1 hX0 hX1 hQX1 hpne1
  have hK2 : HasSum (fun n : ℕ => T (n:ℤ) + T (-((n+1:ℕ):ℤ)))
      (productValue (ch18P Y) ((ch18P Y) * ch18Q Y) (ch18Q Y)
        (-((ch18P Y) * Complex.exp (2*u)))) := hK.nat_add_neg_add_one
  have hK3 : HasSum (fun n : ℕ => scale * (T (n:ℤ) + T (-((n+1:ℕ):ℤ))))
      (scale * productValue (ch18P Y) ((ch18P Y) * ch18Q Y) (ch18Q Y)
        (-((ch18P Y) * Complex.exp (2*u)))) := hK2.mul_left scale
  have hK4 : HasSum (fun n : ℕ => (-1:ℂ)^n * Complex.cosh (((2*n+1:ℕ):ℂ) * u) /
      ((Real.sinh (((2*n+1:ℕ):ℝ) * Y / 2) : ℝ) : ℂ))
      (scale * productValue (ch18P Y) ((ch18P Y) * ch18Q Y) (ch18Q Y)
        (-((ch18P Y) * Complex.exp (2*u)))) := by
    have hfun : (fun n : ℕ => scale * (T (n:ℤ) + T (-((n+1:ℕ):ℤ)))) =
        (fun n : ℕ => (-1:ℂ)^n * Complex.cosh (((2*n+1:ℕ):ℂ) * u) /
          ((Real.sinh (((2*n+1:ℕ):ℝ) * Y / 2) : ℝ) : ℂ)) := by
      funext n
      have h := ch18_kronecker_term hY n u
      simp only [neg_mul] at h
      exact h
    rw [hfun] at hK3
    exact hK3
  have hleft : ch18CoshMoment Y 0 u = scale *
      productValue (ch18P Y) ((ch18P Y) * ch18Q Y) (ch18Q Y)
        (-((ch18P Y) * Complex.exp (2*u))) := by
    unfold ch18CoshMoment
    simp only [mul_zero, pow_zero, mul_one]
    exact hK4.tsum_eq
  rw [hleft]
  dsimp only [scale]
  exact ch18_productValue hY u

/-! ## Step 3.1  Theta identities at the constants `-1`, `±p`, `-Q`. -/

lemma ch18_P_ne_zero (Y : ℝ) : ch18P Y ≠ 0 := by
  rw [ch18P]
  exact_mod_cast Real.exp_ne_zero (-Y)

lemma ch18_Q_ne_zero (Y : ℝ) : ch18Q Y ≠ 0 := by
  rw [ch18Q]
  exact pow_ne_zero 2 (ch18_P_ne_zero Y)

lemma ch18_P_norm_lt_one (hY : 0 < Y) : ‖ch18P Y‖ < 1 := by
  rw [ch18P, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_lt_one_iff.mpr (by linarith)

lemma ch18_Q_norm_lt_one (hY : 0 < Y) : ‖ch18Q Y‖ < 1 := by
  rw [ch18Q, norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (ch18_P_norm_lt_one hY) (by norm_num)

lemma ch18E_ne_zero (hY : 0 < Y) : ch18E Y ≠ 0 := by
  rw [ch18E]
  exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (ch18Q Y) (ch18Q Y)
    (ch18_Q_norm_lt_one hY) (ch18_Q_norm_lt_one hY)

lemma ch18_P_re (Y : ℝ) : (ch18P Y).re = Real.exp (-Y) := by
  rw [ch18P, Complex.ofReal_re]

lemma ch18_Q_re (Y : ℝ) : (ch18Q Y).re = (Real.exp (-Y))^2 := by
  rw [ch18Q, ch18P, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- The real part of `Q^m` is the positive real `e^{-2Ym}`. -/
lemma ch18_Q_zpow_re (Y : ℝ) (m : ℤ) :
    (ch18Q Y ^ m).re = (Real.exp (-Y)) ^ (2*m : ℤ) := by
  have hQ : ch18Q Y = (((Real.exp (-Y)) ^ 2 : ℝ) : ℂ) := by
    rw [ch18Q, ch18P, Complex.ofReal_pow]
  rw [hQ, ← Complex.ofReal_zpow, Complex.ofReal_re, zpow_mul, zpow_ofNat]

lemma ch18_Q_zpow_re_pos (Y : ℝ) (m : ℤ) : 0 < (ch18Q Y ^ m).re := by
  rw [ch18_Q_zpow_re]
  exact zpow_pos (Real.exp_pos _) _

/-- The constants `-1`, `p`, `-p`, `-Q` are off the orbit of `Q`. -/
lemma ch18_neg_one_orbit (hY : 0 < Y) : ∀ m : ℤ, (-1:ℂ) ≠ ch18Q Y ^ m := by
  intro m h
  have hre := congrArg Complex.re h
  rw [ch18_Q_zpow_re] at hre
  simp at hre
  have hp := ch18_Q_zpow_re_pos Y m
  rw [ch18_Q_zpow_re] at hp
  linarith

lemma ch18_P_orbit (hY : 0 < Y) : ∀ m : ℤ, ch18P Y ≠ ch18Q Y ^ m := by
  intro m h
  have hre := congrArg Complex.re h
  rw [ch18_Q_zpow_re, ch18_P_re] at hre
  have hpos : 0 < Real.exp (-Y) := Real.exp_pos _
  have hne1 : Real.exp (-Y) ≠ 1 := by
    have hlt : Real.exp (-Y) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have h1 : (Real.exp (-Y))^(1:ℤ) = (Real.exp (-Y))^(2*m : ℤ) := by
    rw [zpow_one]
    exact hre
  have hm : (1:ℤ) = 2*m := zpow_right_injective₀ hpos hne1 h1
  omega

lemma ch18_neg_P_orbit (hY : 0 < Y) : ∀ m : ℤ, -(ch18P Y) ≠ ch18Q Y ^ m := by
  intro m h
  have hre := congrArg Complex.re h
  rw [ch18_Q_zpow_re] at hre
  rw [Complex.neg_re, ch18_P_re] at hre
  have hp := ch18_Q_zpow_re_pos Y m
  rw [ch18_Q_zpow_re] at hp
  have hpe : 0 < Real.exp (-Y) := Real.exp_pos _
  linarith

lemma ch18_neg_Q_orbit (hY : 0 < Y) : ∀ m : ℤ, -(ch18Q Y) ≠ ch18Q Y ^ m := by
  intro m h
  have hre := congrArg Complex.re h
  rw [ch18_Q_zpow_re] at hre
  rw [Complex.neg_re, ch18_Q_re] at hre
  have hp := ch18_Q_zpow_re_pos Y m
  rw [ch18_Q_zpow_re] at hp
  have hpe : 0 < Real.exp (-Y) := Real.exp_pos _
  nlinarith [sq_pos_of_pos hpe]

/-- If `z` is off the orbit of `Q`, so is `Q * z`. -/
lemma ch18_orbit_mul_Q (Y : ℝ) (z : ℂ) (hz : ∀ m : ℤ, z ≠ ch18Q Y ^ m) :
    ∀ m : ℤ, ch18Q Y * z ≠ ch18Q Y ^ m := by
  intro m hm
  apply hz (m-1)
  rw [zpow_sub₀ (ch18_Q_ne_zero Y) m 1, zpow_one]
  rw [eq_div_iff (ch18_Q_ne_zero Y), mul_comm]
  exact hm

theorem ch18_thetaLog_neg_one (hY : 0 < Y) :
    thetaLog212 (ch18Q Y) (-1) = -(1/2) := by
  have h := thetaLog_inv212 (ch18Q Y) (-1) (ch18_Q_norm_lt_one hY)
    (ch18_Q_ne_zero Y) (neg_ne_zero.mpr one_ne_zero) (ch18_neg_one_orbit hY)
  rw [inv_neg_one] at h
  linear_combination (1/2 : ℂ) * h

theorem ch18_thetaLog_p (hY : 0 < Y) :
    thetaLog212 (ch18Q Y) (ch18P Y) = 0 := by
  have hQA : ch18Q Y / ch18P Y = ch18P Y := by
    rw [ch18Q]; field_simp [ch18_P_ne_zero Y]
  have h := thetaLog_reflect212 (ch18Q Y) (ch18P Y) (ch18_Q_norm_lt_one hY)
    (ch18_Q_ne_zero Y) (ch18_P_ne_zero Y)
  rw [hQA] at h
  linear_combination (1/2 : ℂ) * h

theorem ch18_thetaLog_neg_p (hY : 0 < Y) :
    thetaLog212 (ch18Q Y) (-(ch18P Y)) = 0 := by
  have hQA : ch18Q Y / (-(ch18P Y)) = -(ch18P Y) := by
    rw [ch18Q]; field_simp [ch18_P_ne_zero Y]
  have h := thetaLog_reflect212 (ch18Q Y) (-(ch18P Y)) (ch18_Q_norm_lt_one hY)
    (ch18_Q_ne_zero Y) (neg_ne_zero.mpr (ch18_P_ne_zero Y))
  rw [hQA] at h
  linear_combination (1/2 : ℂ) * h

theorem ch18_thetaPair_neg_Q (Y : ℝ) :
    thetaPair212 (ch18Q Y) (-(ch18Q Y)) = thetaPair212 (ch18Q Y) (-1) := by
  have h := thetaPair_reflect212 (ch18Q Y) (-1) (ch18_Q_ne_zero Y)
    (neg_ne_zero.mpr one_ne_zero)
  rw [show ch18Q Y / (-1) = -(ch18Q Y) by ring] at h
  exact h

/-! ## Step 3.2  The theta-logarithm difference at `-pζ`. -/

theorem ch18_thetaLog_sub (hY : 0 < Y) (ζ : ℂ) (hζ : ζ ≠ 0)
    (h1 : ∀ m : ℤ, -ζ ≠ ch18Q Y ^ m)
    (h2 : ∀ m : ℤ, -((ch18P Y) * ζ) ≠ ch18Q Y ^ m) :
    thetaLog212 (ch18Q Y) (-((ch18P Y) * ζ)) - thetaLog212 (ch18Q Y) (-ζ)
      = 1/2 - ch18Pi Y ζ := by
  have hyz : ∀ m : ℤ, (-1:ℂ) * (-(ch18P Y)) ≠ ch18Q Y ^ m := by
    intro m hm
    apply ch18_P_orbit hY m
    rwa [show (-1:ℂ) * (-(ch18P Y)) = ch18P Y by ring] at hm
  have hxyz : ∀ m : ℤ, (-ζ) * (-1) * (-(ch18P Y)) ≠ ch18Q Y ^ m := by
    intro m hm
    apply h2 m
    rwa [show (-ζ) * (-1) * (-(ch18P Y)) = -((ch18P Y) * ζ) by ring] at hm
  have h := theta_addition212 (ch18Q Y) (-ζ) (-1) (-(ch18P Y))
    (ch18_Q_norm_lt_one hY) (ch18_Q_ne_zero Y)
    (neg_ne_zero.mpr hζ) (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr (ch18_P_ne_zero Y))
    h1 (ch18_neg_one_orbit hY) (ch18_neg_P_orbit hY) hyz hxyz
  rw [ch18_thetaLog_neg_one hY, ch18_thetaLog_neg_p hY] at h
  rw [show (-ζ) * (-1) * (-(ch18P Y)) = -((ch18P Y) * ζ) by ring,
      show (-ζ) * (-1) = ζ by ring,
      show (-ζ) * (-(ch18P Y)) = (ch18P Y) * ζ by ring,
      show (-1:ℂ) * (-(ch18P Y)) = ch18P Y by ring] at h
  have hPi : qPochhammerInf (ch18Q Y) (ch18Q Y) ^ 2 * thetaPair212 (ch18Q Y) ζ *
      thetaPair212 (ch18Q Y) ((ch18P Y) * ζ) * thetaPair212 (ch18Q Y) (ch18P Y) /
      (thetaPair212 (ch18Q Y) (-ζ) * thetaPair212 (ch18Q Y) (-1) *
        thetaPair212 (ch18Q Y) (-(ch18P Y)) * thetaPair212 (ch18Q Y) (-((ch18P Y) * ζ)))
      = ch18Pi Y ζ := by
    rw [ch18Pi, ch18E, ch18B]; ring
  rw [hPi] at h
  linear_combination -h

/-! ## Step 3.3  First quadratic relation `T_A`. -/

theorem ch18_theta_quadA (hY : 0 < Y) (ζ : ℂ) (hζ : ζ ≠ 0)
    (h0 : ∀ m : ℤ, ζ ≠ ch18Q Y ^ m) (h1 : ∀ m : ℤ, -ζ ≠ ch18Q Y ^ m)
    (h2 : ∀ m : ℤ, -((ch18P Y) * ζ) ≠ ch18Q Y ^ m)
    (h3 : ∀ m : ℤ, ((ch18P Y) * ζ) ≠ ch18Q Y ^ m) :
    ch18B Y (-(ch18P Y))^2 * ch18B Y (-ζ)^2 - ch18B Y (ch18P Y)^2 * ch18B Y ζ^2
      = ζ * ch18B Y (-1)^2 * ch18B Y (-((ch18P Y) * ζ))^2 := by
  have hQ := ch18_Q_norm_lt_one hY
  have hQ0 := ch18_Q_ne_zero Y
  have hp0 := ch18_P_ne_zero Y
  have hE2 : (ch18E Y)^2 ≠ 0 := pow_ne_zero 2 (ch18E_ne_zero hY)
  have hBp : ch18B Y (ch18P Y) ≠ 0 :=
    thetaPair_ne_zero212 (ch18Q Y) (ch18P Y) hQ hQ0 hp0 (ch18_P_orbit hY)
  have hBm : ch18B Y (-(ch18P Y)) ≠ 0 :=
    thetaPair_ne_zero212 (ch18Q Y) (-(ch18P Y)) hQ hQ0
      (neg_ne_zero.mpr hp0) (ch18_neg_P_orbit hY)
  have hd : ch18B Y (-1) ≠ 0 :=
    thetaPair_ne_zero212 (ch18Q Y) (-1) hQ hQ0 (neg_ne_zero.mpr one_ne_zero)
      (ch18_neg_one_orbit hY)
  have hBz : ch18B Y ζ ≠ 0 :=
    thetaPair_ne_zero212 (ch18Q Y) ζ hQ hQ0 hζ h0
  have hBzm : ch18B Y (-ζ) ≠ 0 :=
    thetaPair_ne_zero212 (ch18Q Y) (-ζ) hQ hQ0 (neg_ne_zero.mpr hζ) h1
  have hBγ : ch18B Y ((ch18P Y) * ζ) ≠ 0 :=
    thetaPair_ne_zero212 (ch18Q Y) ((ch18P Y) * ζ) hQ hQ0
      (mul_ne_zero hp0 hζ) h3
  have hBγm : ch18B Y (-((ch18P Y) * ζ)) ≠ 0 :=
    thetaPair_ne_zero212 (ch18Q Y) (-((ch18P Y) * ζ)) hQ hQ0
      (neg_ne_zero.mpr (mul_ne_zero hp0 hζ)) h2
  -- `-(Q*ζ)` is off the orbit: it equals `Q*(-ζ)`, and `-ζ` is off the orbit.
  have hQζm : ∀ m : ℤ, -(ch18Q Y * ζ) ≠ ch18Q Y ^ m := by
    intro m hm
    have h := ch18_orbit_mul_Q Y (-ζ) h1 m
    rw [show ch18Q Y * (-ζ) = -(ch18Q Y * ζ) by ring] at h
    exact h hm
  -- The shift identities at `-ζ`.
  have hshiftQ : thetaLog212 (ch18Q Y) (-(ch18Q Y * ζ))
      = thetaLog212 (ch18Q Y) (-ζ) + 1 := by
    have h := thetaLog_shift212 (ch18Q Y) (-ζ) hQ hQ0 (neg_ne_zero.mpr hζ) h1
    rwa [show ch18Q Y * (-ζ) = -(ch18Q Y * ζ) by ring] at h
  have hBshiftQ : thetaPair212 (ch18Q Y) (-(ch18Q Y * ζ))
      = thetaPair212 (ch18Q Y) (-ζ) / ζ := by
    have h := thetaPair_shift212 (ch18Q Y) (-ζ) hQ hQ0 (neg_ne_zero.mpr hζ)
    rw [show ch18Q Y * (-ζ) = -(ch18Q Y * ζ) by ring] at h
    rw [h]
    field_simp [hζ]
  -- Instance I(ζ, p, -p) of `theta_addition212`.
  have hA1raw := theta_addition212 (ch18Q Y) ζ (ch18P Y) (-(ch18P Y))
    hQ hQ0 hζ hp0 (neg_ne_zero.mpr hp0)
    h0 (ch18_P_orbit hY) (ch18_neg_P_orbit hY)
    (by intro m hm
        apply ch18_neg_Q_orbit hY m
        rwa [show ch18P Y * (-(ch18P Y)) = -(ch18Q Y) by rw [ch18Q]; ring] at hm)
    (by intro m hm
        apply hQζm m
        rwa [show ζ * ch18P Y * (-(ch18P Y)) = -(ch18Q Y * ζ) by rw [ch18Q]; ring] at hm)
  have hA1 : thetaLog212 (ch18Q Y) ζ - thetaLog212 (ch18Q Y) (-ζ)
      = ζ * (ch18E Y)^2 * ch18B Y (-1) * ch18B Y ((ch18P Y) * ζ)
          * ch18B Y (-((ch18P Y) * ζ))
        / (ch18B Y (ch18P Y) * ch18B Y (-(ch18P Y)) * ch18B Y ζ * ch18B Y (-ζ)) := by
    have h := hA1raw
    rw [ch18_thetaLog_p hY, ch18_thetaLog_neg_p hY] at h
    rw [show ζ * ch18P Y * (-(ch18P Y)) = -(ch18Q Y * ζ) by rw [ch18Q]; ring,
        show ζ * ch18P Y = (ch18P Y) * ζ by ring,
        show ζ * (-(ch18P Y)) = -((ch18P Y) * ζ) by ring,
        show ch18P Y * (-(ch18P Y)) = -(ch18Q Y) by rw [ch18Q]; ring] at h
    rw [hshiftQ, ch18_thetaPair_neg_Q, hBshiftQ] at h
    rw [← ch18E, ← ch18B] at h
    linear_combination (norm := skip) h
    field_simp [hζ, hBp, hBm, hBz, hBzm]
    ring
  -- Instance I(ζ, -1, p) of `theta_addition212`.
  have hA2raw := theta_addition212 (ch18Q Y) ζ (-1) (ch18P Y)
    hQ hQ0 hζ (neg_ne_zero.mpr one_ne_zero) hp0
    h0 (ch18_neg_one_orbit hY) (ch18_P_orbit hY)
    (by intro m hm
        apply ch18_neg_P_orbit hY m
        rwa [show (-1:ℂ) * ch18P Y = -(ch18P Y) by ring] at hm)
    (by intro m hm
        apply h2 m
        rwa [show ζ * (-1) * ch18P Y = -((ch18P Y) * ζ) by ring] at hm)
  have hA2 : 1/2 + thetaLog212 (ch18Q Y) ζ - thetaLog212 (ch18Q Y) (-((ch18P Y) * ζ))
      = (ch18E Y)^2 * ch18B Y (-ζ) * ch18B Y ((ch18P Y) * ζ) * ch18B Y (-(ch18P Y))
        / (ch18B Y ζ * ch18B Y (-1) * ch18B Y (ch18P Y)
            * ch18B Y (-((ch18P Y) * ζ))) := by
    have h := hA2raw
    rw [ch18_thetaLog_neg_one hY, ch18_thetaLog_p hY] at h
    rw [show ζ * (-1) * ch18P Y = -((ch18P Y) * ζ) by ring,
        show ζ * (-1) = -ζ by ring,
        show ζ * ch18P Y = (ch18P Y) * ζ by ring,
        show (-1:ℂ) * ch18P Y = -(ch18P Y) by ring] at h
    rw [← ch18E, ← ch18B] at h
    linear_combination h
  have hA3 := ch18_thetaLog_sub hY ζ hζ h1 h2
  have hA1b : thetaLog212 (ch18Q Y) ζ - thetaLog212 (ch18Q Y) (-ζ)
      = (ch18E Y)^2 * ch18B Y (-ζ) * ch18B Y ((ch18P Y) * ζ) * ch18B Y (-(ch18P Y))
        / (ch18B Y ζ * ch18B Y (-1) * ch18B Y (ch18P Y)
            * ch18B Y (-((ch18P Y) * ζ)))
        - ch18Pi Y ζ := by
    linear_combination hA2 + hA3
  have hEq := hA1.symm.trans hA1b
  rw [ch18Pi] at hEq
  have hE : ch18E Y ≠ 0 := ch18E_ne_zero hY
  linear_combination (norm := skip)
    (-(ch18B Y (ch18P Y) * ch18B Y (-(ch18P Y)) * ch18B Y ζ * ch18B Y (-ζ)
        * ch18B Y (-1) * ch18B Y (-((ch18P Y) * ζ)))
      / ((ch18E Y)^2 * ch18B Y ((ch18P Y) * ζ))) * hEq
  field_simp [hζ, hE, hE2, hBp, hBm, hd, hBz, hBzm, hBγ, hBγm]
  ring

/-! ## Step 3.4  Second quadratic relation `T_C`. -/

theorem ch18_theta_quadC (hY : 0 < Y) (ζ : ℂ) (hζ : ζ ≠ 0)
    (h0 : ∀ m : ℤ, ζ ≠ ch18Q Y ^ m)
    (h1 : ∀ m : ℤ, -ζ ≠ ch18Q Y ^ m)
    (h2 : ∀ m : ℤ, -((ch18P Y) * ζ) ≠ ch18Q Y ^ m)
    (h3 : ∀ m : ℤ, ((ch18P Y) * ζ) ≠ ch18Q Y ^ m) :
    ch18B Y (ch18P Y)^2 * ch18B Y ((ch18P Y) * ζ)^2
      - ch18B Y (-(ch18P Y))^2 * ch18B Y (-((ch18P Y) * ζ))^2
      = -((ch18P Y) * ch18B Y (-1)^2 * ch18B Y (-ζ)^2 / ζ) := by
  have hQ := ch18_Q_norm_lt_one hY
  have hQ0 := ch18_Q_ne_zero Y
  have hp0 := ch18_P_ne_zero Y
  have hE2 : (ch18E Y)^2 ≠ 0 := pow_ne_zero 2 (ch18E_ne_zero hY)
  have hBp : ch18B Y (ch18P Y) ≠ 0 :=
    thetaPair_ne_zero212 (ch18Q Y) (ch18P Y) hQ hQ0 hp0 (ch18_P_orbit hY)
  have hBm : ch18B Y (-(ch18P Y)) ≠ 0 :=
    thetaPair_ne_zero212 (ch18Q Y) (-(ch18P Y)) hQ hQ0
      (neg_ne_zero.mpr hp0) (ch18_neg_P_orbit hY)
  have hd : ch18B Y (-1) ≠ 0 :=
    thetaPair_ne_zero212 (ch18Q Y) (-1) hQ hQ0 (neg_ne_zero.mpr one_ne_zero)
      (ch18_neg_one_orbit hY)
  have hBz : ch18B Y ζ ≠ 0 :=
    thetaPair_ne_zero212 (ch18Q Y) ζ hQ hQ0 hζ h0
  have hBzm : ch18B Y (-ζ) ≠ 0 :=
    thetaPair_ne_zero212 (ch18Q Y) (-ζ) hQ hQ0 (neg_ne_zero.mpr hζ) h1
  have hBγ : ch18B Y ((ch18P Y) * ζ) ≠ 0 :=
    thetaPair_ne_zero212 (ch18Q Y) ((ch18P Y) * ζ) hQ hQ0
      (mul_ne_zero hp0 hζ) h3
  have hBγm : ch18B Y (-((ch18P Y) * ζ)) ≠ 0 :=
    thetaPair_ne_zero212 (ch18Q Y) (-((ch18P Y) * ζ)) hQ hQ0
      (neg_ne_zero.mpr (mul_ne_zero hp0 hζ)) h2
  -- `-(Q*(p*ζ))` is off the orbit: it equals `Q*(-(p*ζ))`, and `-(p*ζ)` is off the orbit.
  have hQpζm : ∀ m : ℤ, -(ch18Q Y * ((ch18P Y) * ζ)) ≠ ch18Q Y ^ m := by
    intro m hm
    have h := ch18_orbit_mul_Q Y (-((ch18P Y) * ζ)) h2 m
    rw [show ch18Q Y * (-((ch18P Y) * ζ)) = -(ch18Q Y * ((ch18P Y) * ζ)) by ring] at h
    exact h hm
  -- The shift identities.
  have hshiftQp : thetaLog212 (ch18Q Y) (-(ch18Q Y * ((ch18P Y) * ζ)))
      = thetaLog212 (ch18Q Y) (-((ch18P Y) * ζ)) + 1 := by
    have h := thetaLog_shift212 (ch18Q Y) (-((ch18P Y) * ζ)) hQ hQ0
      (neg_ne_zero.mpr (mul_ne_zero hp0 hζ)) h2
    rwa [show ch18Q Y * (-((ch18P Y) * ζ)) = -(ch18Q Y * ((ch18P Y) * ζ)) by ring] at h
  have hBshiftQp : thetaPair212 (ch18Q Y) (-(ch18Q Y * ((ch18P Y) * ζ)))
      = thetaPair212 (ch18Q Y) (-((ch18P Y) * ζ)) / ((ch18P Y) * ζ) := by
    have h := thetaPair_shift212 (ch18Q Y) (-((ch18P Y) * ζ)) hQ hQ0
      (neg_ne_zero.mpr (mul_ne_zero hp0 hζ))
    rw [show ch18Q Y * (-((ch18P Y) * ζ)) = -(ch18Q Y * ((ch18P Y) * ζ)) by ring] at h
    rw [h]
    field_simp [hζ, hp0]
  have hBshiftQz : thetaPair212 (ch18Q Y) (ch18Q Y * ζ)
      = -thetaPair212 (ch18Q Y) ζ / ζ :=
    thetaPair_shift212 (ch18Q Y) ζ hQ hQ0 hζ
  have hBshiftQzm : thetaPair212 (ch18Q Y) (-(ch18Q Y * ζ))
      = thetaPair212 (ch18Q Y) (-ζ) / ζ := by
    have h := thetaPair_shift212 (ch18Q Y) (-ζ) hQ hQ0 (neg_ne_zero.mpr hζ)
    rw [show ch18Q Y * (-ζ) = -(ch18Q Y * ζ) by ring] at h
    rw [h]
    field_simp [hζ]
  -- Instance I(-ζ, -1, p) of `theta_addition212`.
  have hA2raw := theta_addition212 (ch18Q Y) (-ζ) (-1) (ch18P Y)
    hQ hQ0 (neg_ne_zero.mpr hζ) (neg_ne_zero.mpr one_ne_zero) hp0
    h1 (ch18_neg_one_orbit hY) (ch18_P_orbit hY)
    (by intro m hm
        apply ch18_neg_P_orbit hY m
        rwa [show (-1:ℂ) * ch18P Y = -(ch18P Y) by ring] at hm)
    (by intro m hm
        apply h3 m
        rwa [show (-ζ) * (-1) * ch18P Y = (ch18P Y) * ζ by ring] at hm)
  have hA2 : 1/2 + thetaLog212 (ch18Q Y) (-ζ) - thetaLog212 (ch18Q Y) ((ch18P Y) * ζ)
      = (ch18E Y)^2 * ch18B Y ζ * ch18B Y (-((ch18P Y) * ζ)) * ch18B Y (-(ch18P Y))
        / (ch18B Y (-ζ) * ch18B Y (-1) * ch18B Y (ch18P Y)
            * ch18B Y ((ch18P Y) * ζ)) := by
    have h := hA2raw
    rw [ch18_thetaLog_neg_one hY, ch18_thetaLog_p hY] at h
    rw [show (-ζ) * (-1) * ch18P Y = (ch18P Y) * ζ by ring,
        show (-ζ) * (-1) = ζ by ring,
        show (-ζ) * ch18P Y = -((ch18P Y) * ζ) by ring,
        show (-1:ℂ) * ch18P Y = -(ch18P Y) by ring] at h
    rw [← ch18E, ← ch18B] at h
    linear_combination h
  have hA3 := ch18_thetaLog_sub hY ζ hζ h1 h2
  -- Instance I(pζ, p, -p) of `theta_addition212`.
  have hA4raw := theta_addition212 (ch18Q Y) ((ch18P Y) * ζ) (ch18P Y) (-(ch18P Y))
    hQ hQ0 (mul_ne_zero hp0 hζ) hp0 (neg_ne_zero.mpr hp0)
    h3 (ch18_P_orbit hY) (ch18_neg_P_orbit hY)
    (by intro m hm
        apply ch18_neg_Q_orbit hY m
        rwa [show ch18P Y * (-(ch18P Y)) = -(ch18Q Y) by rw [ch18Q]; ring] at hm)
    (by intro m hm
        apply hQpζm m
        rwa [show (ch18P Y * ζ) * ch18P Y * (-(ch18P Y)) = -(ch18Q Y * ((ch18P Y) * ζ)) by
          rw [ch18Q]; ring] at hm)
  have hA4 : thetaLog212 (ch18Q Y) ((ch18P Y) * ζ)
        - thetaLog212 (ch18Q Y) (-((ch18P Y) * ζ))
      = -(ch18P Y) * (ch18E Y)^2 * ch18B Y (-1) * ch18B Y ζ * ch18B Y (-ζ)
        / (ζ * ch18B Y (ch18P Y) * ch18B Y (-(ch18P Y))
            * ch18B Y ((ch18P Y) * ζ) * ch18B Y (-((ch18P Y) * ζ))) := by
    have h := hA4raw
    rw [ch18_thetaLog_p hY, ch18_thetaLog_neg_p hY] at h
    rw [show (ch18P Y * ζ) * ch18P Y * (-(ch18P Y)) = -(ch18Q Y * ((ch18P Y) * ζ)) by
          rw [ch18Q]; ring,
        show (ch18P Y * ζ) * ch18P Y = ch18Q Y * ζ by rw [ch18Q]; ring,
        show (ch18P Y * ζ) * (-(ch18P Y)) = -(ch18Q Y * ζ) by rw [ch18Q]; ring,
        show ch18P Y * (-(ch18P Y)) = -(ch18Q Y) by rw [ch18Q]; ring] at h
    rw [hshiftQp, hBshiftQz, hBshiftQzm, ch18_thetaPair_neg_Q, hBshiftQp] at h
    rw [← ch18E, ← ch18B] at h
    linear_combination (norm := skip) h
    field_simp [hζ, hp0, hBp, hBm, hBzm, hBγ, hBγm]
    ring
  have hA1b : thetaLog212 (ch18Q Y) ((ch18P Y) * ζ)
        - thetaLog212 (ch18Q Y) (-((ch18P Y) * ζ))
      = ch18Pi Y ζ
        - (ch18E Y)^2 * ch18B Y ζ * ch18B Y (-((ch18P Y) * ζ)) * ch18B Y (-(ch18P Y))
          / (ch18B Y (-ζ) * ch18B Y (-1) * ch18B Y (ch18P Y)
              * ch18B Y ((ch18P Y) * ζ)) := by
    linear_combination -hA2 - hA3
  have hEq := hA4.symm.trans hA1b
  rw [ch18Pi] at hEq
  have hE : ch18E Y ≠ 0 := ch18E_ne_zero hY
  linear_combination (norm := skip)
    (-(ch18B Y (ch18P Y) * ch18B Y (-(ch18P Y)) * ch18B Y (-ζ)
        * ch18B Y ((ch18P Y) * ζ) * ch18B Y (-((ch18P Y) * ζ)) * ch18B Y (-1))
      / ((ch18E Y)^2 * ch18B Y ζ)) * hEq
  field_simp [hζ, hE, hE2, hBp, hBm, hd, hBzm, hBγ, hBγm]
  ring

/-- The ODE algebra: a pure field identity behind the two theta-quotient ODEs. -/
theorem ch18_ode_algebra (z s E bp bm d β βm γ γm : ℂ) (p : ℂ) (hs : s^2 = p)
    (hz : z ≠ 0) (hbp : bp ≠ 0) (hbm : bm ≠ 0) (hd : d ≠ 0) (hβm : βm ≠ 0) (hγm : γm ≠ 0)
    (hA : bm^2 * βm^2 - bp^2 * β^2 = z^2 * d^2 * γm^2)
    (hC : bp^2 * γ^2 - bm^2 * γm^2 = -(p * d^2 * βm^2 / z^2)) :
    let c0 := s * E^2 / bp
    let G := c0 * βm / (z * γm)
    let ρ := E^2 * bp * β * γ / (d * bm * βm * γm)
    (-2 * ρ * G)^2 = (G^2 - (c0 * d / bm)^2) * ((2 * E^2 * bm / (bp * d))^2 - 4 * G^2) := by
  dsimp only
  have hC' : bp^2 * γ^2 * z^2 - bm^2 * γm^2 * z^2 + p * d^2 * βm^2 = 0 := by
    field_simp [hz] at hC ⊢
    linear_combination hC
  field_simp [hz, hbp, hbm, hd, hβm, hγm]
  linear_combination (norm := ring_nf)
    (-4 * E^8 * s^2 * γ^2 * bp^2 * z^2) * hA
    + (-4 * E^8 * s^2 * (d^2 * γm^2 * z^2 - βm^2 * bm^2)) * hC'
    + (-4 * E^8 * s^2 * βm^2 * d^2 * (d^2 * γm^2 * z^2 - βm^2 * bm^2)) * hs

/-- Orbit avoidance on the ball: the only point of the orbit `±p^j e^{2u}` with
`‖u‖ < r` is the origin (with `s = 1`, `j = 2m`, `u = 0`). -/
theorem ch18_orbit_ball (hY : 0 < Y) {u : ℂ} (hu : ‖u‖ < ch18Radius Y)
    (s : ℂ) (hs : s = 1 ∨ s = -1) (j m : ℤ)
    (h : s * (ch18P Y)^j * Complex.exp (2*u) = (ch18Q Y)^m) :
    s = 1 ∧ j = 2*m ∧ u = 0 := by
  have hpexp : ch18P Y = Complex.exp (-(Y:ℂ)) := by
    rw [ch18P, Complex.ofReal_exp]; congr 1; push_cast; ring
  have hQexp : ch18Q Y = Complex.exp (-(2*Y:ℂ)) := by
    rw [ch18Q, hpexp, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [hpexp, hQexp] at h
  rw [← Complex.exp_int_mul, ← Complex.exp_int_mul] at h
  have hs_norm : ‖s‖ = 1 := by
    rcases hs with rfl | rfl <;> simp
  have hnorm := congrArg (fun z => ‖z‖) h
  simp only [norm_mul, hs_norm, one_mul, Complex.norm_exp] at hnorm
  have hjre : ((j:ℂ) * (-(Y:ℂ))).re = -(j:ℝ) * Y := by
    rw [Complex.mul_re]; norm_num
  have hure : (2*u).re = 2 * u.re := by
    rw [Complex.mul_re]; norm_num
  have hmre : ((m:ℂ) * (-(2*Y:ℂ))).re = -(m:ℝ) * (2*Y) := by
    rw [Complex.mul_re]; norm_num
  rw [hjre, hure, hmre] at hnorm
  rw [← Real.exp_add] at hnorm
  have hre : -(j:ℝ) * Y + 2 * u.re = -(m:ℝ) * (2*Y) := Real.exp_injective hnorm
  have hre' : 2 * u.re = ((j:ℝ) - 2*(m:ℝ)) * Y := by linarith
  have hbound : |2 * u.re| < Y/2 := by
    have h1 : |2 * u.re| ≤ 2 * ‖u‖ := by
      calc |2 * u.re| = 2 * |u.re| := by
              rw [abs_mul]; norm_num
        _ ≤ 2 * ‖u‖ := by
              have := Complex.abs_re_le_norm u; linarith
    have hr : ch18Radius Y ≤ Y/4 := by rw [ch18Radius]; exact min_le_left _ _
    linarith
  have habs : |((j - 2*m : ℤ) : ℝ)| < 1/2 := by
    have h' : 2 * u.re = ((j - 2*m : ℤ) : ℝ) * Y := by
      rw [hre']; push_cast; ring
    rw [h', abs_mul, abs_of_pos hY] at hbound
    nlinarith [abs_nonneg ((j - 2*m : ℤ) : ℝ)]
  have hj : j = 2*m := by
    have h6 : ((|j - 2*m| : ℤ) : ℝ) < 1 := by
      rw [Int.cast_abs]
      have hcast : ((j - 2*m : ℤ) : ℝ) = (j:ℝ) - 2*(m:ℝ) := by push_cast; ring
      rw [hcast] at habs ⊢
      linarith
    have h7 : |j - 2*m| < 1 := by exact_mod_cast h6
    rw [abs_lt] at h7
    omega
  rw [hj] at h
  have hExpEq : Complex.exp (((2*m:ℤ):ℂ) * (-(Y:ℂ))) = Complex.exp ((m:ℂ) * (-(2*Y:ℂ))) := by
    congr 1; push_cast; ring
  rw [hExpEq] at h
  have hE : Complex.exp ((m:ℂ) * (-(2*Y:ℂ))) ≠ 0 := Complex.exp_ne_zero _
  have h2 : s * Complex.exp (2*u) = 1 := by
    rw [← div_self hE]
    rw [eq_div_iff hE]
    rw [mul_assoc, mul_comm (Complex.exp (2*u)) (Complex.exp ((m:ℂ) * (-(2*Y:ℂ)))), ← mul_assoc]
    exact h
  have hs_eq : s = Complex.exp (-(2*u)) := by
    have h' := congrArg (fun z => z * Complex.exp (-(2*u))) h2
    rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one, one_mul] at h'
    exact h'
  have hu_re : u.re = 0 := by
    have h' := congrArg (fun z => ‖z‖) hs_eq
    rw [hs_norm, Complex.norm_exp] at h'
    have hre2 : (-(2*u)).re = -2 * u.re := by
      rw [Complex.neg_re, Complex.mul_re]; norm_num
    rw [hre2] at h'
    have h'' : Real.exp (-2 * u.re) = 1 := h'.symm
    have := (Real.exp_eq_one_iff _).mp h''
    linarith
  have exp_eq_one_of_norm_lt_four : ∀ {w : ℂ}, ‖w‖ < 4 → Complex.exp w = 1 → w = 0 := by
    intro w hw h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
    have hw_eq : w = (n:ℂ) * (2 * Real.pi * Complex.I) := hn
    have hnorm_w : ‖w‖ = |(n:ℝ)| * (2 * Real.pi) := by
      rw [hw_eq]
      have hcast : (n:ℂ) * (2 * Real.pi * Complex.I) =
          (((n:ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hcast, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
    have hn0 : n = 0 := by
      have h1 : |(n:ℝ)| * (2 * Real.pi) < 4 := by rw [← hnorm_w]; exact hw
      have hpi : 3 < Real.pi := Real.pi_gt_three
      have h2' : |(n:ℝ)| < 1 := by nlinarith [abs_nonneg (n:ℝ)]
      have h3 : |n| < 1 := by exact_mod_cast h2'
      rw [abs_lt] at h3
      omega
    subst hn0
    simp [hw_eq]
  rcases hs with hs1 | hs1
  · subst hs1
    have hexp : Complex.exp (2*u) = 1 := by simpa using h2
    have hnorm2 : ‖2*u‖ < 4 := by
      have h1 : ‖2*u‖ = 2 * ‖u‖ := by rw [norm_mul]; simp
      have hr : ch18Radius Y ≤ 1 := by rw [ch18Radius]; exact min_le_right _ _
      rw [h1]; linarith
    have h2u : 2*u = 0 := exp_eq_one_of_norm_lt_four hnorm2 hexp
    have hu0 : u = 0 := by linear_combination h2u / 2
    exact ⟨rfl, by omega, hu0⟩
  · subst hs1
    have hexp : Complex.exp (2*u) = -1 := by
      have h' := h2
      simp only [neg_one_mul] at h'
      linear_combination -h'
    have hexp4 : Complex.exp (4*u) = 1 := by
      rw [show (4:ℂ) * u = 2*u + 2*u by ring, Complex.exp_add, hexp]
      norm_num
    have hnorm4 : ‖4*u‖ < 4 := by
      have h1 : ‖4*u‖ = 4 * ‖u‖ := by rw [norm_mul]; simp
      have hr : ch18Radius Y ≤ 1 := by rw [ch18Radius]; exact min_le_right _ _
      rw [h1]; linarith
    have h4u : 4*u = 0 := exp_eq_one_of_norm_lt_four hnorm4 hexp4
    have hu0 : u = 0 := by linear_combination h4u / 4
    rw [hu0] at hexp
    norm_num at hexp

/-- The theta-product form of `G` has derivative `-2 Π G`. -/
theorem ch18_product_hasDerivAt (hY : 0 < Y) {u : ℂ} (hu : ‖u‖ < ch18Radius Y) :
    HasDerivAt (fun w : ℂ => ch18C0 Y * ch18B Y (-(Complex.exp (2*w))) /
        (Complex.exp w * ch18B Y (-((ch18P Y) * Complex.exp (2*w)))))
      (-2 * ch18Pi Y (Complex.exp (2*u)) *
        (ch18C0 Y * ch18B Y (-(Complex.exp (2*u))) /
          (Complex.exp u * ch18B Y (-((ch18P Y) * Complex.exp (2*u)))))) u := by
  set B := ch18B Y with hBdef
  set p := ch18P Y with hpdef
  have hp0 : p ≠ 0 := by rw [hpdef]; exact ch18_P_ne_zero Y
  set c0 := ch18C0 Y with hc0def
  set ζ := Complex.exp (2*u) with hζdef
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  -- orbit avoidance
  have h1 : ∀ m : ℤ, -ζ ≠ ch18Q Y ^ m := by
    intro m hm
    have hm' : (-1:ℂ) * (ch18P Y)^0 * Complex.exp (2*u) = (ch18Q Y)^m := by
      rw [hζdef] at hm
      simpa using hm
    have h := ch18_orbit_ball hY hu (-1) (Or.inr rfl) 0 m hm'
    exact absurd h.1 (by norm_num)
  have h2 : ∀ m : ℤ, -((p) * ζ) ≠ ch18Q Y ^ m := by
    intro m hm
    have hm' : (-1:ℂ) * (ch18P Y)^1 * Complex.exp (2*u) = (ch18Q Y)^m := by
      rw [hζdef] at hm
      simpa using hm
    have h := ch18_orbit_ball hY hu (-1) (Or.inr rfl) 1 m hm'
    exact absurd h.1 (by norm_num)
  -- nonzero B-values
  have hB1 : B (-ζ) ≠ 0 := by
    rw [hBdef]
    exact thetaPair_ne_zero212 (ch18Q Y) (-Complex.exp (2*u)) (ch18_Q_norm_lt_one hY)
      (ch18_Q_ne_zero Y) (neg_ne_zero.mpr (Complex.exp_ne_zero _)) h1
  have hB2 : B (-(p * ζ)) ≠ 0 := by
    rw [hBdef]
    exact thetaPair_ne_zero212 (ch18Q Y) (-((ch18P Y) * Complex.exp (2*u)))
      (ch18_Q_norm_lt_one hY) (ch18_Q_ne_zero Y)
      (neg_ne_zero.mpr (mul_ne_zero (ch18_P_ne_zero Y) (Complex.exp_ne_zero _))) h2
  have hBp : B p ≠ 0 := by
    rw [hBdef]
    exact thetaPair_ne_zero212 (ch18Q Y) (ch18P Y) (ch18_Q_norm_lt_one hY)
      (ch18_Q_ne_zero Y) (ch18_P_ne_zero Y) (ch18_P_orbit hY)
  have hc0 : c0 ≠ 0 := by
    rw [hc0def, ch18C0]
    exact div_ne_zero (mul_ne_zero (by exact_mod_cast Real.exp_ne_zero _)
      (pow_ne_zero 2 (ch18E_ne_zero hY))) hBp
  -- differentiability
  have hB1_diff : DifferentiableAt ℂ B (-ζ) := by
    rw [hBdef]
    exact thetaPair_differentiableAt212 (ch18Q Y) (-Complex.exp (2*u))
      (ch18_Q_norm_lt_one hY) (neg_ne_zero.mpr (Complex.exp_ne_zero _))
  have hB2_diff : DifferentiableAt ℂ B (-(p * ζ)) := by
    rw [hBdef]
    exact thetaPair_differentiableAt212 (ch18Q Y) (-((ch18P Y) * Complex.exp (2*u)))
      (ch18_Q_norm_lt_one hY)
      (neg_ne_zero.mpr (mul_ne_zero (ch18_P_ne_zero Y) (Complex.exp_ne_zero _)))
  -- the log-derivative of B
  have hlogB : ∀ t : ℂ, t ≠ 0 → B t ≠ 0 →
      logDeriv B t = -thetaLog212 (ch18Q Y) t / t := by
    intro t ht hBt
    rw [hBdef, ch18B] at hBt ⊢
    rw [logDeriv_apply]
    unfold thetaLog212
    field_simp [ht, hBt]
    rw [logDeriv_apply]
    field_simp [hBt]
  -- inner derivatives
  have hf1 : HasDerivAt (fun w : ℂ => -(Complex.exp (2*w))) (-2 * ζ) u := by
    have h2 : HasDerivAt (fun y : ℂ => 2 * y) 2 u := by
      simpa using (hasDerivAt_id u).const_mul 2
    have h : HasDerivAt (fun w : ℂ => Complex.exp (2*w)) (Complex.exp (2*u) * 2) u :=
      (Complex.hasDerivAt_exp (2*u)).comp u h2
    exact h.neg.congr_deriv (by rw [hζdef]; ring)
  have hf2 : HasDerivAt (fun w : ℂ => -((p) * Complex.exp (2*w))) (-2 * p * ζ) u := by
    have h2 : HasDerivAt (fun y : ℂ => 2 * y) 2 u := by
      simpa using (hasDerivAt_id u).const_mul 2
    have h : HasDerivAt (fun w : ℂ => (p) * Complex.exp (2*w)) (p * (Complex.exp (2*u) * 2)) u :=
      ((Complex.hasDerivAt_exp (2*u)).comp u h2).const_mul p
    exact h.neg.congr_deriv (by rw [hζdef]; ring)
  have hlog_g : logDeriv (fun w : ℂ => Complex.exp w) u = 1 := by
    rw [logDeriv_apply, (Complex.hasDerivAt_exp u).deriv]
    exact div_self (Complex.exp_ne_zero u)
  let A : ℂ → ℂ := fun w => B (-(Complex.exp (2*w)))
  let D : ℂ → ℂ := fun w => Complex.exp w * B (-((p) * Complex.exp (2*w)))
  let F : ℂ → ℂ := fun w => c0 * A w / D w
  have hA_diff : DifferentiableAt ℂ A u := hB1_diff.comp u hf1.differentiableAt
  have hD_diff : DifferentiableAt ℂ D u :=
    (Complex.hasDerivAt_exp u).differentiableAt.mul (hB2_diff.comp u hf2.differentiableAt)
  have hD_ne_zero : D u ≠ 0 := by
    dsimp [D]
    exact mul_ne_zero (Complex.exp_ne_zero u) hB2
  have hA_log : logDeriv A u = -2 * thetaLog212 (ch18Q Y) (-ζ) := by
    have hcomp := logDeriv_comp (f := B) (g := fun w : ℂ => -(Complex.exp (2*w)))
      hB1_diff hf1.differentiableAt
    have hcomp' : logDeriv (fun w : ℂ => B (-(Complex.exp (2*w)))) u
        = -thetaLog212 (ch18Q Y) (-ζ) / (-ζ) * (-2 * ζ) := by
      change logDeriv (B ∘ (fun w : ℂ => -(Complex.exp (2*w)))) u
          = logDeriv B (-(Complex.exp (2*u))) * deriv (fun w : ℂ => -(Complex.exp (2*w))) u at hcomp
      rw [hf1.deriv, show -(Complex.exp (2*u)) = -ζ by rw [hζdef],
        hlogB (-ζ) (neg_ne_zero.mpr hζ0) hB1] at hcomp
      exact hcomp
    change logDeriv (fun w : ℂ => B (-(Complex.exp (2*w)))) u = -2 * thetaLog212 (ch18Q Y) (-ζ)
    rw [hcomp']
    field_simp [hζ0]
  have hD_log : logDeriv D u = 1 - 2 * thetaLog212 (ch18Q Y) (-(p * ζ)) := by
    have hcomp := logDeriv_comp (f := B) (g := fun w : ℂ => -((p) * Complex.exp (2*w)))
      hB2_diff hf2.differentiableAt
    have hcomp' : logDeriv (fun w : ℂ => B (-((p) * Complex.exp (2*w)))) u
        = -thetaLog212 (ch18Q Y) (-(p * ζ)) / (-(p * ζ)) * (-2 * p * ζ) := by
      change logDeriv (B ∘ (fun w : ℂ => -((p) * Complex.exp (2*w)))) u
          = logDeriv B (-((p) * Complex.exp (2*u))) * deriv (fun w : ℂ => -((p) * Complex.exp (2*w))) u at hcomp
      rw [hf2.deriv, show -((p) * Complex.exp (2*u)) = -(p * ζ) by rw [hζdef],
        hlogB (-(p * ζ)) (neg_ne_zero.mpr (mul_ne_zero (ch18_P_ne_zero Y) hζ0)) hB2] at hcomp
      exact hcomp
    have hmul := logDeriv_mul (x := u) (f := fun w : ℂ => Complex.exp w)
      (g := fun w : ℂ => B (-((p) * Complex.exp (2*w))))
      (Complex.exp_ne_zero u) hB2 (Complex.hasDerivAt_exp u).differentiableAt
      (hB2_diff.comp u hf2.differentiableAt)
    have hmul' : logDeriv (fun w : ℂ => Complex.exp w * B (-((p) * Complex.exp (2*w)))) u
        = 1 + logDeriv (fun w : ℂ => B (-((p) * Complex.exp (2*w)))) u := by
      rw [hmul, hlog_g]
    change logDeriv (fun w : ℂ => Complex.exp w * B (-((p) * Complex.exp (2*w)))) u
        = 1 - 2 * thetaLog212 (ch18Q Y) (-(p * ζ))
    rw [hmul', hcomp']
    field_simp [hζ0, hp0]
    ring
  have hF_log : logDeriv F u = -2 * ch18Pi Y ζ := by
    have hdiv := logDeriv_div (x := u) (f := fun w : ℂ => c0 * A w) (g := D)
      (mul_ne_zero hc0 hB1) hD_ne_zero
      ((differentiableAt_const c0).mul hA_diff) hD_diff
    have hdiv' : logDeriv (fun w : ℂ => c0 * A w / D w) u
        = logDeriv (fun w : ℂ => c0 * A w) u - logDeriv D u := hdiv
    change logDeriv (fun w : ℂ => c0 * A w / D w) u = -2 * ch18Pi Y ζ
    rw [hdiv', logDeriv_const_mul u c0 hc0, hA_log, hD_log]
    have hsub := ch18_thetaLog_sub hY ζ hζ0 h1 h2
    linear_combination 2 * hsub
  have hF_diff : DifferentiableAt ℂ F u :=
    ((differentiableAt_const c0).mul hA_diff).div hD_diff hD_ne_zero
  have hF_ne_zero : F u ≠ 0 := by
    dsimp [F]
    exact div_ne_zero (mul_ne_zero hc0 hB1) hD_ne_zero
  have hderiv : deriv F u = -2 * ch18Pi Y ζ * F u := by
    have h := hF_log
    rw [logDeriv_apply] at h
    field_simp [hF_ne_zero] at h
    rw [h]
    ring
  have hF_hasDeriv : HasDerivAt F (-2 * ch18Pi Y ζ * F u) u := by
    rw [← hderiv]
    exact hF_diff.hasDerivAt
  exact hF_hasDeriv

/-- On the ball, `G' = -2 Π G` (Kronecker derivative). -/
theorem ch18_sinhMoment_eq (hY : 0 < Y) {u : ℂ} (hu : ‖u‖ < ch18Radius Y) :
    ch18SinhMoment Y 0 u = -2 * ch18Pi Y (Complex.exp (2*u)) * ch18CoshMoment Y 0 u := by
  have hball : u ∈ Metric.ball (0:ℂ) (Y/4) := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_lt_of_le hu (min_le_left _ _)
  have hG := (ch18_moment_hasDerivAt hY 0 hball).1
  have hP := ch18_product_hasDerivAt hY hu
  have hev : ch18CoshMoment Y 0 =ᶠ[𝓝 u]
      (fun w : ℂ => ch18C0 Y * ch18B Y (-(Complex.exp (2*w))) /
        (Complex.exp w * ch18B Y (-((ch18P Y) * Complex.exp (2*w))))) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (by
        rw [Metric.mem_ball, dist_zero_right]; exact hu)] with w hw
    exact ch18_coshMoment_product hY w (by simpa [Metric.mem_ball, dist_zero_right] using hw)
  have h := hG.unique (hP.congr_of_eventuallyEq hev)
  rw [← ch18_coshMoment_product hY u hu] at h
  exact h

/-! ## Step 4.4  The two constants `A = G(0)` and `Z` -/

private lemma ch18_pair_half (Q a : ℂ) (ha0 : a ≠ 0) (h : Q = a^2) :
    thetaPair212 Q a = (qPochhammerInf a Q)^2 := by
  have he : Q/a = a := by rw [h]; field_simp [ha0]
  rw [thetaPair212, he]
  ring

private lemma ch18_pair_at_neg_one (Q : ℂ) (hQ : ‖Q‖ < 1) :
    thetaPair212 Q (-1) = 2 * (qPochhammerInf (-Q) Q)^2 := by
  unfold thetaPair212
  rw [poch_head212 Q (-1) hQ]
  simp only [mul_neg, mul_one, div_neg, div_one, sub_neg_eq_add]
  ring

/-- `G(0) = Z sqrt(x) / 2`. -/
theorem ch18_G_zero (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    ch18CoshMoment (ch18EllipticY x) 0 0 =
      ((ch18EllipticZ x * Real.sqrt x / 2 : ℝ) : ℂ) := by
  obtain ⟨hZ0, hY0, hsx, hs1x⟩ := ch18_lemma_prelude x hx0 hx1
  have hA := (lemma_18_2_1_a x hx0 hx1).2.2.2.2
  have hz0 := (ch18_coshMoment_zero hY0 0)
  rw [show (2:ℕ) * 0 = 0 from rfl] at hz0
  have ha0 : (ch18CoshMoment (ch18EllipticY x) 0 0).re =
      ch18EllipticZ x * Real.sqrt x / 2 := by
    have := hA.unique hz0.1
    simp only [pow_one, mul_one] at this
    exact this.symm
  refine Complex.ext ha0 ?_
  simpa using hz0.2

/-- The constant `c0 * B(-1) / B(-p)` equals `A = Z sqrt(x)/2`. -/
theorem ch18_const_c0 (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    ch18C0 (ch18EllipticY x) * ch18B (ch18EllipticY x) (-1) /
      ch18B (ch18EllipticY x) (-(ch18P (ch18EllipticY x))) =
      ((ch18EllipticZ x * Real.sqrt x / 2 : ℝ) : ℂ) := by
  obtain ⟨hZ0, hY0, hsx, hs1x⟩ := ch18_lemma_prelude x hx0 hx1
  set Y := ch18EllipticY x with hYdef
  have hG0 : ch18CoshMoment Y 0 0 = ((ch18EllipticZ x * Real.sqrt x / 2 : ℝ) : ℂ) := by
    rw [hYdef]; exact ch18_G_zero x hx0 hx1
  have hprod : ch18CoshMoment Y 0 0 =
      ch18C0 Y * ch18B Y (-1) / ch18B Y (-(ch18P Y)) := by
    have h := ch18_coshMoment_product hY0 0
      (by rw [norm_zero]; exact lt_min (by positivity) one_pos)
    simpa using h
  exact hprod.symm.trans hG0

/-- The constant `2 E^2 B(-p) / (B(p) B(-1))` equals `Z`. -/
theorem ch18_const_Z (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    2 * (ch18E (ch18EllipticY x))^2 * ch18B (ch18EllipticY x) (-(ch18P (ch18EllipticY x))) /
      (ch18B (ch18EllipticY x) (ch18P (ch18EllipticY x)) * ch18B (ch18EllipticY x) (-1)) =
      (ch18EllipticZ x : ℂ) := by
  obtain ⟨hZ0, hY0, hsx, hs1x⟩ := ch18_lemma_prelude x hx0 hx1
  set Y := ch18EllipticY x with hYdef
  set q : ℝ := Real.exp (-Y) with hqdef
  set p : ℂ := ch18P Y with hpdef
  set Q : ℂ := ch18Q Y with hQdef
  set E : ℂ := ch18E Y with hEdef
  have hq0 : 0 < q := by rw [hqdef]; exact Real.exp_pos _
  have hq1 : q < 1 := by rw [hqdef, Real.exp_lt_one_iff]; linarith
  have hq2abs : |(q^2 : ℝ)| < 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_lt_one₀ hq0.le hq1 (by norm_num)
  have hpq : (q : ℂ) = p := by rw [hpdef, hqdef, ch18P]
  have hQQ : (q : ℂ)^2 = Q := by rw [hQdef, ch18Q, ← hpdef, ← hpq]
  have hp0 : p ≠ 0 := by rw [hpdef]; exact ch18_P_ne_zero Y
  have hQeq : Q = p^2 := by rw [hQdef, hpdef, ch18Q]
  have hE : E = qPochhammerInfinity Q Q := rfl
  have hun : qPochhammerInfinity p Q * qPochhammerInfinity (-p) Q *
      qPochhammerInfinity (-Q) Q = 1 := by
    have h := ch18_unit_product q hq0 hq1
    rw [hpq, ← hQeq] at h
    exact h
  have hBp : ch18B Y p = (qPochhammerInfinity p Q)^2 := by
    change thetaPair212 Q p = (qPochhammerInfinity p Q)^2
    exact ch18_pair_half Q p hp0 hQeq
  have hBm : ch18B Y (-p) = (qPochhammerInfinity (-p) Q)^2 := by
    change thetaPair212 Q (-p) = (qPochhammerInfinity (-p) Q)^2
    exact ch18_pair_half Q (-p) (neg_ne_zero.mpr hp0) (by rw [hQeq]; ring)
  have hB1 : ch18B Y (-1) = 2 * (qPochhammerInfinity (-Q) Q)^2 := by
    change thetaPair212 Q (-1) = 2 * (qPochhammerInfinity (-Q) Q)^2
    exact ch18_pair_at_neg_one Q (ch18_Q_norm_lt_one hY0)
  have hcast1 : ((realQPoch (q^2) (q^2) : ℝ) : ℂ) = E := by
    rw [ofReal_realQPoch (q^2) (q^2) hq2abs, Complex.ofReal_pow, hQQ]
    exact hE.symm
  have hcast2 : ((realQPoch (-q) (q^2) : ℝ) : ℂ) = qPochhammerInfinity (-p) Q := by
    rw [ofReal_realQPoch (-q) (q^2) hq2abs, Complex.ofReal_pow, ← hQQ, ← hpq, ← Complex.ofReal_neg]
  have hZ : (ch18EllipticZ x : ℂ) = (E * (qPochhammerInfinity (-p) Q)^2)^2 := by
    have hZth := ch18_nome_thetaThree x hx0 hx1
    have hqY : q = Real.exp (-ch18EllipticY x) := by rw [hqdef, hYdef]
    have hZth' : (ch18EllipticZ x : ℂ) = ((thetaThree q : ℝ) : ℂ)^2 := by
      rw [hqY, ← Complex.ofReal_pow, ← hZth]
    have htth := thetaThree_product q hq0 hq1
    have htth' : ((thetaThree q : ℝ) : ℂ) = E * (qPochhammerInfinity (-p) Q)^2 := by
      rw [htth, Complex.ofReal_mul, Complex.ofReal_pow, hcast1, hcast2]
    rw [hZth', htth']
  have hne1 : qPochhammerInfinity p Q ≠ 0 := by
    intro h; rw [h] at hun; simp at hun
  have hne2 : qPochhammerInfinity (-p) Q ≠ 0 := by
    intro h; rw [h] at hun; simp at hun
  have hne3 : qPochhammerInfinity (-Q) Q ≠ 0 := by
    intro h; rw [h] at hun; simp at hun
  have ha : qPochhammerInfinity p Q =
      1 / (qPochhammerInfinity (-p) Q * qPochhammerInfinity (-Q) Q) := by
    rw [eq_div_iff (mul_ne_zero hne2 hne3)]
    linear_combination hun
  have halg : 2 * E^2 * (qPochhammerInfinity (-p) Q)^2 /
      ((qPochhammerInfinity p Q)^2 * (2 * (qPochhammerInfinity (-Q) Q)^2)) =
      E^2 * (qPochhammerInfinity (-p) Q)^4 := by
    rw [ha]
    field_simp [hne2, hne3]
  rw [hBp, hBm, hB1, hZ, hE]
  rw [hE] at halg
  rw [halg]
  ring

/-- The first-order ODE `S^2 = (G^2 - A^2) * (Z^2 - 4G^2)` on the ball. -/
theorem ch18_ode_first (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) {u : ℂ}
    (hu : ‖u‖ < ch18Radius (ch18EllipticY x)) :
    ch18SinhMoment (ch18EllipticY x) 0 u ^ 2 =
      (ch18CoshMoment (ch18EllipticY x) 0 u ^ 2 -
        (((ch18EllipticZ x * Real.sqrt x / 2 : ℝ)) : ℂ) ^ 2) *
        ((ch18EllipticZ x : ℂ)^2 - 4 * ch18CoshMoment (ch18EllipticY x) 0 u ^ 2) := by
  obtain ⟨hZ0, hY0, hsx, hs1x⟩ := ch18_lemma_prelude x hx0 hx1
  set Y := ch18EllipticY x with hYdef
  set Z : ℂ := (ch18EllipticZ x : ℂ) with hZdef
  set A : ℂ := ((ch18EllipticZ x * Real.sqrt x / 2 : ℝ) : ℂ) with hAdef
  by_cases hu0 : u = 0
  · subst hu0
    have hS : ch18SinhMoment Y 0 0 = 0 := by simp [ch18SinhMoment, Complex.sinh_zero]
    have hG : ch18CoshMoment Y 0 0 = A := by
      rw [hYdef]; exact ch18_G_zero x hx0 hx1
    rw [hS, hG]
    ring
  · set ζ : ℂ := Complex.exp (2*u) with hζdef
    set z : ℂ := Complex.exp u with hzdef
    set s : ℂ := (Real.exp (-Y/2) : ℂ) with hsdef
    set bp : ℂ := ch18B Y (ch18P Y) with hbdef
    set bm : ℂ := ch18B Y (-(ch18P Y)) with hbmdef
    set d : ℂ := ch18B Y (-1) with hddef
    set β : ℂ := ch18B Y ζ with hβdef
    set βm : ℂ := ch18B Y (-ζ) with hβmdef
    set γ : ℂ := ch18B Y ((ch18P Y) * ζ) with hγdef
    set γm : ℂ := ch18B Y (-((ch18P Y) * ζ)) with hγmdef
    have hζ0 : ζ ≠ 0 := by rw [hζdef]; exact Complex.exp_ne_zero _
    have hz2 : z^2 = ζ := by
      rw [hzdef, hζdef, sq, ← Complex.exp_add]
      congr 1; ring
    have hs : s^2 = ch18P Y := by
      rw [hsdef, ch18P, ← Complex.ofReal_pow]
      congr 1
      rw [sq, ← Real.exp_add]
      congr 1; ring
    have h0 : ∀ m : ℤ, ζ ≠ ch18Q Y ^ m := by
      intro m hm
      have h := ch18_orbit_ball hY0 hu 1 (Or.inl rfl) 0 m (by
        rw [← hζdef]; simpa using hm)
      exact absurd h.2.2 hu0
    have h1 : ∀ m : ℤ, -ζ ≠ ch18Q Y ^ m := by
      intro m hm
      have h := ch18_orbit_ball hY0 hu (-1) (Or.inr rfl) 0 m (by
        rw [← hζdef]; simpa using hm)
      exact absurd h.1 (by norm_num)
    have h2 : ∀ m : ℤ, -((ch18P Y) * ζ) ≠ ch18Q Y ^ m := by
      intro m hm
      have h := ch18_orbit_ball hY0 hu (-1) (Or.inr rfl) 1 m (by
        rw [← hζdef]; simpa using hm)
      exact absurd h.1 (by norm_num)
    have h3 : ∀ m : ℤ, ((ch18P Y) * ζ) ≠ ch18Q Y ^ m := by
      intro m hm
      have h := ch18_orbit_ball hY0 hu 1 (Or.inl rfl) 1 m (by
        rw [← hζdef]; simpa using hm)
      exact absurd h.2.2 hu0
    have hbp : bp ≠ 0 := by
      rw [hbdef]; exact thetaPair_ne_zero212 (ch18Q Y) (ch18P Y) (ch18_Q_norm_lt_one hY0)
        (ch18_Q_ne_zero Y) (ch18_P_ne_zero Y) (ch18_P_orbit hY0)
    have hbm : bm ≠ 0 := by
      rw [hbmdef]; exact thetaPair_ne_zero212 (ch18Q Y) (-(ch18P Y)) (ch18_Q_norm_lt_one hY0)
        (ch18_Q_ne_zero Y) (neg_ne_zero.mpr (ch18_P_ne_zero Y)) (ch18_neg_P_orbit hY0)
    have hd : d ≠ 0 := by
      rw [hddef]; exact thetaPair_ne_zero212 (ch18Q Y) (-1) (ch18_Q_norm_lt_one hY0)
        (ch18_Q_ne_zero Y) (neg_ne_zero.mpr one_ne_zero) (ch18_neg_one_orbit hY0)
    have hβm : βm ≠ 0 := by
      rw [hβmdef]; exact thetaPair_ne_zero212 (ch18Q Y) (-ζ) (ch18_Q_norm_lt_one hY0)
        (ch18_Q_ne_zero Y) (neg_ne_zero.mpr hζ0) h1
    have hγm : γm ≠ 0 := by
      rw [hγmdef]; exact thetaPair_ne_zero212 (ch18Q Y) (-((ch18P Y) * ζ)) (ch18_Q_norm_lt_one hY0)
        (ch18_Q_ne_zero Y) (neg_ne_zero.mpr (mul_ne_zero (ch18_P_ne_zero Y) hζ0)) h2
    have hA : bm^2 * βm^2 - bp^2 * β^2 = z^2 * d^2 * γm^2 := by
      have h := ch18_theta_quadA hY0 ζ hζ0 h0 h1 h2 h3
      rw [hz2]
      simpa [hbdef, hbmdef, hβdef, hβmdef, hddef, hγmdef] using h
    have hC : bp^2 * γ^2 - bm^2 * γm^2 = -(ch18P Y * d^2 * βm^2 / z^2) := by
      have h := ch18_theta_quadC hY0 ζ hζ0 h0 h1 h2 h3
      rw [hz2]
      simpa [hbdef, hbmdef, hddef, hβmdef, hγdef, hγmdef] using h
    have halg := ch18_ode_algebra z s (ch18E Y) bp bm d β βm γ γm (ch18P Y)
      hs (by rw [hzdef]; exact Complex.exp_ne_zero _) hbp hbm hd hβm hγm hA hC
    dsimp only at halg
    have hc1 : s * (ch18E Y)^2 / bp * d / bm = A := by
      rw [hsdef, hbdef, hddef, hbmdef, hAdef]
      exact ch18_const_c0 x hx0 hx1
    have hc2 : 2 * (ch18E Y)^2 * bm / (bp * d) = Z := by
      rw [hZdef, hbmdef, hbdef, hddef]
      exact ch18_const_Z x hx0 hx1
    rw [hc1, hc2] at halg
    have hGprod : ch18CoshMoment Y 0 u = s * (ch18E Y)^2 / bp * βm / (z * γm) := by
      have h := ch18_coshMoment_product hY0 u hu
      rw [← hζdef] at h
      rw [hsdef, hbdef, hβmdef, hγmdef, hzdef]
      rw [ch18C0] at h
      exact h
    have hPi : ch18Pi Y ζ = (ch18E Y)^2 * bp * β * γ / (d * bm * βm * γm) := rfl
    have hS : ch18SinhMoment Y 0 u = -2 * ch18Pi Y ζ * ch18CoshMoment Y 0 u := by
      have h := ch18_sinhMoment_eq hY0 hu
      rw [← hζdef] at h
      exact h
    rw [hS, hPi, hGprod]
    exact halg

/-- On the ball, the derivative `S` never vanishes away from the origin. -/
theorem ch18_sinhMoment_ne (hY : 0 < Y) {u : ℂ} (hu : ‖u‖ < ch18Radius Y) (hu0 : u ≠ 0) :
    ch18SinhMoment Y 0 u ≠ 0 := by
  set ζ : ℂ := Complex.exp (2*u) with hζdef
  have hζ0 : ζ ≠ 0 := by rw [hζdef]; exact Complex.exp_ne_zero _
  have h0 : ∀ m : ℤ, ζ ≠ ch18Q Y ^ m := by
    intro m hm
    have h := ch18_orbit_ball hY hu 1 (Or.inl rfl) 0 m (by rw [← hζdef]; simpa using hm)
    exact absurd h.2.2 hu0
  have h1 : ∀ m : ℤ, -ζ ≠ ch18Q Y ^ m := by
    intro m hm
    have h := ch18_orbit_ball hY hu (-1) (Or.inr rfl) 0 m (by rw [← hζdef]; simpa using hm)
    exact absurd h.1 (by norm_num)
  have h2 : ∀ m : ℤ, -((ch18P Y) * ζ) ≠ ch18Q Y ^ m := by
    intro m hm
    have h := ch18_orbit_ball hY hu (-1) (Or.inr rfl) 1 m (by rw [← hζdef]; simpa using hm)
    exact absurd h.1 (by norm_num)
  have h3 : ∀ m : ℤ, ((ch18P Y) * ζ) ≠ ch18Q Y ^ m := by
    intro m hm
    have h := ch18_orbit_ball hY hu 1 (Or.inl rfl) 1 m (by rw [← hζdef]; simpa using hm)
    exact absurd h.2.2 hu0
  have hBp : ch18B Y (ch18P Y) ≠ 0 := thetaPair_ne_zero212 (ch18Q Y) (ch18P Y)
    (ch18_Q_norm_lt_one hY) (ch18_Q_ne_zero Y) (ch18_P_ne_zero Y) (ch18_P_orbit hY)
  have hBm : ch18B Y (-(ch18P Y)) ≠ 0 := thetaPair_ne_zero212 (ch18Q Y) (-(ch18P Y))
    (ch18_Q_norm_lt_one hY) (ch18_Q_ne_zero Y) (neg_ne_zero.mpr (ch18_P_ne_zero Y)) (ch18_neg_P_orbit hY)
  have hB1 : ch18B Y (-1) ≠ 0 := thetaPair_ne_zero212 (ch18Q Y) (-1)
    (ch18_Q_norm_lt_one hY) (ch18_Q_ne_zero Y) (neg_ne_zero.mpr one_ne_zero) (ch18_neg_one_orbit hY)
  have hBz : ch18B Y ζ ≠ 0 := thetaPair_ne_zero212 (ch18Q Y) ζ
    (ch18_Q_norm_lt_one hY) (ch18_Q_ne_zero Y) hζ0 h0
  have hBzm : ch18B Y (-ζ) ≠ 0 := thetaPair_ne_zero212 (ch18Q Y) (-ζ)
    (ch18_Q_norm_lt_one hY) (ch18_Q_ne_zero Y) (neg_ne_zero.mpr hζ0) h1
  have hBγ : ch18B Y ((ch18P Y) * ζ) ≠ 0 := thetaPair_ne_zero212 (ch18Q Y) ((ch18P Y) * ζ)
    (ch18_Q_norm_lt_one hY) (ch18_Q_ne_zero Y) (mul_ne_zero (ch18_P_ne_zero Y) hζ0) h3
  have hBγm : ch18B Y (-((ch18P Y) * ζ)) ≠ 0 := thetaPair_ne_zero212 (ch18Q Y) (-((ch18P Y) * ζ))
    (ch18_Q_norm_lt_one hY) (ch18_Q_ne_zero Y)
    (neg_ne_zero.mpr (mul_ne_zero (ch18_P_ne_zero Y) hζ0)) h2
  have hPi : ch18Pi Y ζ ≠ 0 := by
    rw [ch18Pi]
    apply div_ne_zero
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero
        (pow_ne_zero 2 (ch18E_ne_zero hY)) hBp) hBz) hBγ
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hB1 hBm) hBzm) hBγm
  have hG : ch18CoshMoment Y 0 u ≠ 0 := by
    rw [ch18_coshMoment_product hY u hu]
    apply div_ne_zero
    · apply mul_ne_zero
      · rw [ch18C0]
        apply div_ne_zero
        · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
            (pow_ne_zero 2 (ch18E_ne_zero hY))
        · exact hBp
      · exact hBzm
    · exact mul_ne_zero (Complex.exp_ne_zero _) hBγm
  have hS := ch18_sinhMoment_eq hY hu
  rw [← hζdef] at hS
  rw [hS]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hPi) hG

/-- The second-order ODE `C₁ = (Z^2 + 4A^2) G - 8 G^3` on the ball. -/
theorem ch18_ode_second (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) {u : ℂ}
    (hu : ‖u‖ < ch18Radius (ch18EllipticY x)) :
    ch18CoshMoment (ch18EllipticY x) 1 u =
      ((ch18EllipticZ x : ℂ)^2 + 4 * (((ch18EllipticZ x * Real.sqrt x / 2 : ℝ)) : ℂ)^2) *
        ch18CoshMoment (ch18EllipticY x) 0 u - 8 * ch18CoshMoment (ch18EllipticY x) 0 u ^ 3 := by
  obtain ⟨hZ0, hY0, hsx, hs1x⟩ := ch18_lemma_prelude x hx0 hx1
  set Y := ch18EllipticY x with hYdef
  set Z : ℂ := (ch18EllipticZ x : ℂ) with hZdef
  set A : ℂ := ((ch18EllipticZ x * Real.sqrt x / 2 : ℝ) : ℂ) with hAdef
  have hne : ∀ w : ℂ, w ≠ 0 → ‖w‖ < ch18Radius Y →
      ch18CoshMoment Y 1 w = (Z^2 + 4*A^2) * ch18CoshMoment Y 0 w -
        8 * ch18CoshMoment Y 0 w ^ 3 := by
    intro w hw0 hw
    have hball : w ∈ Metric.ball (0:ℂ) (Y/4) := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_lt_of_le hw (min_le_left _ _)
    have hballR : w ∈ Metric.ball (0:ℂ) (ch18Radius Y) := by
      rw [Metric.mem_ball, dist_zero_right]; exact hw
    have hC0 : HasDerivAt (ch18CoshMoment Y 0) (ch18SinhMoment Y 0 w) w :=
      (ch18_moment_hasDerivAt hY0 0 hball).1
    have hS0 : HasDerivAt (ch18SinhMoment Y 0) (ch18CoshMoment Y 1 w) w :=
      (ch18_moment_hasDerivAt hY0 0 hball).2
    have hSne : ch18SinhMoment Y 0 w ≠ 0 := ch18_sinhMoment_ne hY0 hw hw0
    have hH : HasDerivAt (fun v => (ch18CoshMoment Y 0 v ^ 2 - A^2) *
        (Z^2 - 4 * ch18CoshMoment Y 0 v ^ 2))
        (2 * ch18CoshMoment Y 0 w * ch18SinhMoment Y 0 w *
          (Z^2 + 4*A^2 - 8 * ch18CoshMoment Y 0 w ^ 2)) w := by
      have h1 : HasDerivAt (fun v => ch18CoshMoment Y 0 v ^ 2 - A^2)
          (2 * ch18CoshMoment Y 0 w * ch18SinhMoment Y 0 w) w := by
        have h := (hC0.pow 2).sub_const (A^2)
        exact h.congr_deriv (by ring)
      have h2 : HasDerivAt (fun v => Z^2 - 4 * ch18CoshMoment Y 0 v ^ 2)
          (-8 * ch18CoshMoment Y 0 w * ch18SinhMoment Y 0 w) w := by
        have h := (hC0.pow 2).const_mul 4
        have h' := h.const_sub (Z^2)
        exact h'.congr_deriv (by ring)
      exact (h1.mul h2).congr_deriv (by ring)
    have hS2 : HasDerivAt (fun v => ch18SinhMoment Y 0 v ^ 2)
        (2 * ch18SinhMoment Y 0 w * ch18CoshMoment Y 1 w) w := by
      have h := hS0.pow 2
      exact h.congr_deriv (by ring)
    have heq : (fun v => ch18SinhMoment Y 0 v ^ 2) =ᶠ[𝓝 w]
        (fun v => (ch18CoshMoment Y 0 v ^ 2 - A^2) *
          (Z^2 - 4 * ch18CoshMoment Y 0 v ^ 2)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hballR] with v hv
      rw [Metric.mem_ball, dist_zero_right] at hv
      exact ch18_ode_first x hx0 hx1 (by rwa [← hYdef])
    have huniq := hS2.congr_of_eventuallyEq heq.symm
    have hval := hH.unique huniq
    have h2 : (2 * ch18SinhMoment Y 0 w) * ch18CoshMoment Y 1 w =
        (2 * ch18SinhMoment Y 0 w) *
          ((Z^2 + 4*A^2) * ch18CoshMoment Y 0 w - 8 * ch18CoshMoment Y 0 w ^ 3) := by
      rw [← hval]
      ring
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hSne) h2
  by_cases hu0 : u = 0
  · subst hu0
    have hball0 : (0:ℂ) ∈ Metric.ball 0 (Y/4) := by
      rw [Metric.mem_ball, dist_zero_right, norm_zero]
      positivity
    have hcontC : ContinuousAt (fun v => ch18CoshMoment Y 1 v) 0 :=
      (ch18_moment_hasDerivAt hY0 1 hball0).1.continuousAt
    have hcontR : ContinuousAt (fun v => (Z^2 + 4*A^2) * ch18CoshMoment Y 0 v -
        8 * ch18CoshMoment Y 0 v ^ 3) 0 := by
      have h := (ch18_moment_hasDerivAt hY0 0 hball0).1.continuousAt
      exact (h.const_mul _).sub ((h.pow 3).const_mul 8)
    have h1 : Tendsto (fun v => ch18CoshMoment Y 1 v) (𝓝[≠] (0:ℂ))
        (𝓝 (ch18CoshMoment Y 1 0)) :=
      hcontC.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun v => (Z^2 + 4*A^2) * ch18CoshMoment Y 0 v -
        8 * ch18CoshMoment Y 0 v ^ 3) (𝓝[≠] (0:ℂ))
        (𝓝 ((Z^2 + 4*A^2) * ch18CoshMoment Y 0 0 - 8 * ch18CoshMoment Y 0 0 ^ 3)) :=
      hcontR.tendsto.mono_left nhdsWithin_le_nhds
    have hball0' : (0:ℂ) ∈ Metric.ball (0:ℂ) (ch18Radius Y) := by
      rw [Metric.mem_ball, dist_zero_right, norm_zero]
      change (0:ℝ) < min (Y/4) 1
      exact lt_min (by linarith) one_pos
    have hne0 : ∀ᶠ v in 𝓝[≠] (0:ℂ), ch18CoshMoment Y 1 v =
        (Z^2 + 4*A^2) * ch18CoshMoment Y 0 v - 8 * ch18CoshMoment Y 0 v ^ 3 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hball0'),
        self_mem_nhdsWithin] with v hv hv0
      rw [Metric.mem_ball, dist_zero_right] at hv
      exact hne v hv0 hv
    have hne0' : (fun v => (Z^2 + 4*A^2) * ch18CoshMoment Y 0 v -
        8 * ch18CoshMoment Y 0 v ^ 3) =ᶠ[𝓝[≠] (0:ℂ)]
        (fun v => ch18CoshMoment Y 1 v) := by
      filter_upwards [hne0] with v hv
      exact hv.symm
    have h3 : Tendsto (fun v => ch18CoshMoment Y 1 v) (𝓝[≠] (0:ℂ))
        (𝓝 ((Z^2 + 4*A^2) * ch18CoshMoment Y 0 0 - 8 * ch18CoshMoment Y 0 0 ^ 3)) :=
      h2.congr' hne0'
    exact tendsto_nhds_unique h1 h3
  · exact hne u hu0 hu

/-- The polynomial whose value at `G` is `G'^2`. -/
noncomputable def ch18Pol (A Z : ℂ) : Polynomial ℂ :=
  (Polynomial.X^2 - Polynomial.C (A^2)) * (Polynomial.C (Z^2) - 4 * Polynomial.X^2)

/-- The polynomial recursion `R_{j+1} = R_j'' * Q + R_j' * Q'/2`. -/
noncomputable def ch18R (A Z : ℂ) : ℕ → Polynomial ℂ
  | 0 => Polynomial.X
  | j+1 => Polynomial.derivative (Polynomial.derivative (ch18R A Z j)) * ch18Pol A Z +
      Polynomial.derivative (ch18R A Z j) *
        (Polynomial.C (1/2) * Polynomial.derivative (ch18Pol A Z))

/-- The moments are the values at `G 0` of the polynomials `ch18R`. -/
theorem ch18_moment_eval (hY : 0 < Y) (A Z : ℂ)
    (hQ : ∀ w : ℂ, ‖w‖ < ch18Radius Y → ch18SinhMoment Y 0 w ^ 2 =
      (ch18CoshMoment Y 0 w ^ 2 - A^2) * (Z^2 - 4 * ch18CoshMoment Y 0 w ^ 2))
    (hP : ∀ w : ℂ, ‖w‖ < ch18Radius Y → ch18CoshMoment Y 1 w =
      (Z^2 + 4*A^2) * ch18CoshMoment Y 0 w - 8 * ch18CoshMoment Y 0 w ^ 3) :
    ∀ (j : ℕ) (u : ℂ), ‖u‖ < ch18Radius Y →
      ch18CoshMoment Y j u = (ch18R A Z j).eval (ch18CoshMoment Y 0 u) ∧
      ch18SinhMoment Y j u = (ch18R A Z j).derivative.eval (ch18CoshMoment Y 0 u) *
        ch18SinhMoment Y 0 u := by
  intro j
  induction j with
  | zero =>
      intro u hu
      constructor
      · simp [ch18R]
      · simp [ch18R]
  | succ j ih =>
      intro u hu
      have hball : u ∈ Metric.ball (0:ℂ) (Y/4) := by
        rw [Metric.mem_ball, dist_zero_right]
        exact lt_of_lt_of_le hu (min_le_left _ _)
      have hballR : u ∈ Metric.ball (0:ℂ) (ch18Radius Y) := by
        rw [Metric.mem_ball, dist_zero_right]; exact hu
      have hC0 : HasDerivAt (ch18CoshMoment Y 0) (ch18SinhMoment Y 0 u) u :=
        (ch18_moment_hasDerivAt hY 0 hball).1
      have hCj1_all : ∀ v : ℂ, ‖v‖ < ch18Radius Y →
          ch18CoshMoment Y (j+1) v = (ch18R A Z (j+1)).eval (ch18CoshMoment Y 0 v) := by
        intro v hv
        have hballv : v ∈ Metric.ball (0:ℂ) (Y/4) := by
          rw [Metric.mem_ball, dist_zero_right]
          exact lt_of_lt_of_le hv (min_le_left _ _)
        have hballRv : v ∈ Metric.ball (0:ℂ) (ch18Radius Y) := by
          rw [Metric.mem_ball, dist_zero_right]; exact hv
        have hSj : HasDerivAt (ch18SinhMoment Y j) (ch18CoshMoment Y (j+1) v) v :=
          (ch18_moment_hasDerivAt hY j hballv).2
        have hC0v : HasDerivAt (ch18CoshMoment Y 0) (ch18SinhMoment Y 0 v) v :=
          (ch18_moment_hasDerivAt hY 0 hballv).1
        have hS0v : HasDerivAt (ch18SinhMoment Y 0) (ch18CoshMoment Y 1 v) v :=
          (ch18_moment_hasDerivAt hY 0 hballv).2
        have hcomp : HasDerivAt
            (fun w => (ch18R A Z j).derivative.eval (ch18CoshMoment Y 0 w) *
              ch18SinhMoment Y 0 w)
            (((ch18R A Z j).derivative.derivative.eval (ch18CoshMoment Y 0 v) *
              ch18SinhMoment Y 0 v) * ch18SinhMoment Y 0 v +
             (ch18R A Z j).derivative.eval (ch18CoshMoment Y 0 v) * ch18CoshMoment Y 1 v) v := by
          have h1 : HasDerivAt (fun w => (ch18R A Z j).derivative.eval (ch18CoshMoment Y 0 w))
              ((ch18R A Z j).derivative.derivative.eval (ch18CoshMoment Y 0 v) *
                ch18SinhMoment Y 0 v) v :=
            ((ch18R A Z j).derivative.hasDerivAt (ch18CoshMoment Y 0 v)).comp v hC0v
          exact h1.mul hS0v
        have heq : (fun w => (ch18R A Z j).derivative.eval (ch18CoshMoment Y 0 w) *
              ch18SinhMoment Y 0 w) =ᶠ[𝓝 v] ch18SinhMoment Y j := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hballRv] with w hw
          rw [Metric.mem_ball, dist_zero_right] at hw
          exact (ih w hw).2.symm
        have hval := hSj.unique (hcomp.congr_of_eventuallyEq heq.symm)
        have hQeval : ch18SinhMoment Y 0 v * ch18SinhMoment Y 0 v =
            (ch18Pol A Z).eval (ch18CoshMoment Y 0 v) := by
          have hQ' : (ch18Pol A Z).eval (ch18CoshMoment Y 0 v) =
              (ch18CoshMoment Y 0 v ^ 2 - A^2) *
                (Z^2 - 4 * ch18CoshMoment Y 0 v ^ 2) := by
            simp [ch18Pol]
          rw [hQ', ← hQ v hv]
          exact (pow_two _).symm
        have hPeval : ch18CoshMoment Y 1 v =
            (Polynomial.C (1/2) * Polynomial.derivative (ch18Pol A Z)).eval
              (ch18CoshMoment Y 0 v) := by
          have hP' : (Polynomial.C (1/2) * Polynomial.derivative (ch18Pol A Z)).eval
                (ch18CoshMoment Y 0 v) =
              (Z^2 + 4*A^2) * ch18CoshMoment Y 0 v - 8 * ch18CoshMoment Y 0 v ^ 3 := by
            simp [ch18Pol, Polynomial.derivative_pow, Polynomial.derivative_C]
            ring
          rw [hP', ← hP v hv]
        have hR : ch18R A Z (j+1) =
            Polynomial.derivative (Polynomial.derivative (ch18R A Z j)) * ch18Pol A Z +
              Polynomial.derivative (ch18R A Z j) *
                (Polynomial.C (1/2) * Polynomial.derivative (ch18Pol A Z)) := rfl
        rw [hval, hR]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hPeval]
        rw [mul_assoc, hQeval]
      constructor
      · exact hCj1_all u hu
      · have hCj1 : HasDerivAt (ch18CoshMoment Y (j+1)) (ch18SinhMoment Y (j+1) u) u :=
          (ch18_moment_hasDerivAt hY (j+1) hball).1
        have hcomp3 : HasDerivAt (fun w => (ch18R A Z (j+1)).eval (ch18CoshMoment Y 0 w))
            ((ch18R A Z (j+1)).derivative.eval (ch18CoshMoment Y 0 u) *
              ch18SinhMoment Y 0 u) u :=
          ((ch18R A Z (j+1)).hasDerivAt (ch18CoshMoment Y 0 u)).comp u hC0
        have heq3 : (fun w => (ch18R A Z (j+1)).eval (ch18CoshMoment Y 0 w)) =ᶠ[𝓝 u]
            ch18CoshMoment Y (j+1) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hballR] with w hw
          rw [Metric.mem_ball, dist_zero_right] at hw
          exact (hCj1_all w hw).symm
        exact hCj1.unique (hcomp3.congr_of_eventuallyEq heq3.symm)

end RNotes.PartI.Chapter18.Lemma_18_2_1


