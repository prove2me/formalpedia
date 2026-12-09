-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_1_3_1_p02
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-08T22:40:27.148889+00:00
-- url     : https://prove2.me/submissions/6df8f604-6a58-4d97-b92b-b76c9bd21f2f

import Definitions.hex_0a.hex_af.Def_RNotes_P2M_PartI_entry_1_3_1_p02_aux
import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_71.hex_b3.Def_RNotes_Foundation_JacobiWeightedCubeDissection
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_1_3_1_p02`

Title: Weighted bilateral theta sum 2.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.3.1, p. 19, eq. (1.3.2).
-/
namespace RamanujanLostNotebook.PartI

open RNotes

/-- The entry's bilateral series converges absolutely. -/
theorem entry_1_3_1_p02_summable (t : ℂ) (ht : t.re < 0) :
    Summable (fun n : ℤ =>
      (-1 : ℂ) ^ n * ((10 * n + 1 : ℤ) : ℂ) *
        (Complex.exp t) ^ (n * (5 * n + 1) / 2).toNat) := by
  have hq : ‖Complex.exp t‖ < 1 := by
    rw [Complex.norm_exp]
    exact Real.exp_lt_one_iff.mpr ht
  have hs := RNotes.JacobiWeightedCube.summable_weightedThetaTerm
    1 (Or.inl rfl) (Complex.exp t) hq
  apply hs.congr
  intro n
  simp only [RNotes.JacobiWeightedCube.weightedThetaTerm,
    RNotes.JacobiWeightedCube.weightedExponent]
  rw [← Int.cast_negOnePow]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes
theorem solution (t : ℂ) (ht : t.re < 0) :
    HasSum (fun n : ℤ => (-1 : ℂ) ^ n * ((10 * n + 1 : ℤ) : ℂ) * (Complex.exp t) ^ (n * (5 * n + 1) / 2).toNat) ((((1 / ((ch1R (t)) ^ 3)) - (3 * ((ch1R (t)) ^ 2))) * ((Complex.exp ((t / 5))) ^ 3)) * ((eulerF (((Complex.exp (t)) ^ 5))) ^ 3)) := by
  set q : ℂ := Complex.exp t with hqdef
  set r : ℂ := Complex.exp (t/5) with hrdef
  set zeta : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5) with hzetadef
  set R : ℂ := ch1R t with hRdef
  set E5 : ℂ := eulerF (q^5) with hE5def
  have hqnorm : ‖q‖ < 1 := by
    rw [hqdef, Complex.norm_exp]
    exact Real.exp_lt_one_iff.mpr ht
  have hrnorm : ‖r‖ < 1 := by
    rw [hrdef, Complex.norm_exp]
    have hre : (t/5).re = t.re/5 := by simp
    rw [hre]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hζnorm : ‖zeta‖ = 1 := by
    rw [hzetadef, Complex.norm_exp]
    simp
  have hzrnorm : ‖zeta * r‖ < 1 := by
    rw [norm_mul, hζnorm, one_mul]
    exact hrnorm
  have hrne : r ≠ 0 := by
    rw [hrdef]
    exact Complex.exp_ne_zero _
  have hζ5 : zeta^5 = 1 := by
    rw [hzetadef, ← Complex.exp_nat_mul]
    have : ((5:ℕ):ℂ) * (2 * Real.pi * Complex.I / 5) = 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_two_pi_mul_I]
  have hζ0 : zeta ≠ 0 := by
    intro h; rw [h] at hζ5; norm_num at hζ5
  have hζ1 : zeta ≠ 1 := by
    rw [hzetadef]
    have harg : 2 * Real.pi * Complex.I / 5 = 2 * Real.pi * Complex.I * (1:ℕ) / (5:ℕ) := by
      norm_num
    rw [harg]
    intro h
    have hdiv := (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k := 1) (N := 5) (by norm_num)).mp h
    norm_num at hdiv
  have hr5 : r^5 = q := by
    rw [hrdef, hqdef, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hr25 : r^25 = q^5 := by
    rw [show 25 = 5*5 by norm_num, pow_mul, hr5]
  have hzr5 : (zeta*r)^5 = q := by
    rw [mul_pow, hζ5, one_mul, hr5]
  have hzr25 : (zeta*r)^25 = q^5 := by
    rw [show 25 = 5*5 by norm_num, pow_mul, hzr5]
  have hE : E5 = RNotes.eulerFunction (q^5) := by
    rw [hE5def, eulerF_eq_eulerFunction]
  have hR_U : R = r * RNotes.PartI.Chapter01.Entry_1_3_1_Products.U q := by
    rw [hRdef, hqdef, hrdef]
    exact ch1R_eq_exp_mul_U t
  have hUne : RNotes.PartI.Chapter01.Entry_1_3_1_Products.U q ≠ 0 :=
    RNotes.PartI.Chapter01.Entry_1_3_1_Products.U_ne_zero q hqnorm
  have hRne : R ≠ 0 := by
    rw [hR_U]
    exact mul_ne_zero hrne hUne
  have hRshift : ch1R (t + 2 * Real.pi * Complex.I) = zeta * R := by
    rw [hRdef, hzetadef]
    exact ch1R_shift t
  -- The two dissection equations.
  have hdisc_r : eulerF r^3 =
      RNotes.JacobiWeightedCube.weightedTheta 1 q - r*RNotes.JacobiWeightedCube.weightedTheta 3 q + 5*r^3*E5^3 := by
    have h := RNotes.JacobiWeightedCube.eulerFunction_cube_five_dissection r hrnorm
    rw [hr5, hr25] at h
    rw [← hE] at h
    rw [eulerFunction_eq_eulerF] at h
    simpa using h
  have hdisc_zr : eulerF (zeta*r)^3 =
      RNotes.JacobiWeightedCube.weightedTheta 1 q - (zeta*r)*RNotes.JacobiWeightedCube.weightedTheta 3 q + 5*(zeta*r)^3*E5^3 := by
    have h := RNotes.JacobiWeightedCube.eulerFunction_cube_five_dissection (zeta*r) hzrnorm
    rw [hzr5, hzr25] at h
    rw [← hE] at h
    rw [eulerFunction_eq_eulerF] at h
    simpa using h
  -- The two reciprocal equations, in the form with `1/R - 1 - R`.
  have hrecip_r : eulerF r = r * E5 * (1/R - 1 - R) := by
    have h := RNotes.PartI.Chapter01.Entry_1_3_1_Products.reciprocal_identity r hrnorm
    rw [hr25, hr5] at h
    rw [← hE] at h
    rw [eulerFunction_eq_eulerF] at h
    calc
      eulerF r = E5 * (1/RNotes.PartI.Chapter01.Entry_1_3_1_Products.U q - r - r^2*RNotes.PartI.Chapter01.Entry_1_3_1_Products.U q) := h
      _ = r * E5 * (1/R - 1 - R) := by
        rw [hR_U]
        field_simp [hrne, hUne]
  have hrecip_zr : eulerF (zeta*r) = (zeta*r) * E5 * (1/(zeta*R) - 1 - zeta*R) := by
    have h := RNotes.PartI.Chapter01.Entry_1_3_1_Products.reciprocal_identity (zeta*r) hzrnorm
    rw [hzr25, hzr5] at h
    rw [← hE] at h
    rw [eulerFunction_eq_eulerF] at h
    calc
      eulerF (zeta*r) = E5 * (1/RNotes.PartI.Chapter01.Entry_1_3_1_Products.U q - zeta*r - (zeta*r)^2*RNotes.PartI.Chapter01.Entry_1_3_1_Products.U q) := h
      _ = (zeta*r) * E5 * (1/(zeta*R) - 1 - zeta*R) := by
        rw [hR_U]
        field_simp [hrne, hUne, hζ0]
  have hrecip_r3 : eulerF r^3 = r^3 * E5^3 * (1/R - 1 - R)^3 := by
    rw [hrecip_r, mul_pow, mul_pow]
  have hrecip_zr3 : eulerF (zeta*r)^3 = (zeta*r)^3 * E5^3 * (1/(zeta*R) - 1 - zeta*R)^3 := by
    rw [hrecip_zr, mul_pow, mul_pow]
  -- The two linear equations for H1 and H3.
  have hP : RNotes.JacobiWeightedCube.weightedTheta 1 q - r*RNotes.JacobiWeightedCube.weightedTheta 3 q =
      r^3*E5^3*((1/R - 1 - R)^3 - 5) := by
    have h := hdisc_r
    rw [hrecip_r3] at h
    rw [show r^3*E5^3*((1/R - 1 - R)^3 - 5) =
        r^3*E5^3*(1/R - 1 - R)^3 - 5*r^3*E5^3 by ring]
    rw [h]
    ring
  have hQ : RNotes.JacobiWeightedCube.weightedTheta 1 q - (zeta*r)*RNotes.JacobiWeightedCube.weightedTheta 3 q =
      (zeta*r)^3*E5^3*((1/(zeta*R) - 1 - zeta*R)^3 - 5) := by
    have h := hdisc_zr
    rw [hrecip_zr3] at h
    rw [show (zeta*r)^3*E5^3*((1/(zeta*R) - 1 - zeta*R)^3 - 5) =
        (zeta*r)^3*E5^3*(1/(zeta*R) - 1 - zeta*R)^3 - 5*(zeta*r)^3*E5^3 by ring]
    rw [h]
    ring
  have halg := weighted_theta_algebra r zeta R E5
    (RNotes.JacobiWeightedCube.weightedTheta 1 q)
    (RNotes.JacobiWeightedCube.weightedTheta 3 q) hζ5 hζ1 hrne hRne hP hQ
  -- Convert the weighted theta sum into the entry's series.
  have hs : Summable (fun n : ℤ => RNotes.JacobiWeightedCube.weightedThetaTerm 1 q n) :=
    RNotes.JacobiWeightedCube.summable_weightedThetaTerm 1 (Or.inl rfl) q hqnorm
  have hsum : HasSum (fun n : ℤ => RNotes.JacobiWeightedCube.weightedThetaTerm 1 q n)
      (RNotes.JacobiWeightedCube.weightedTheta 1 q) := by
    simpa [RNotes.JacobiWeightedCube.weightedTheta] using hs.hasSum
  have hcongr : HasSum (fun n : ℤ => (-1 : ℂ)^n * ((10*n+1:ℤ):ℂ) * q^((n*(5*n+1)/2).toNat))
      (RNotes.JacobiWeightedCube.weightedTheta 1 q) := by
    apply HasSum.congr_fun hsum
    intro n
    simp only [RNotes.JacobiWeightedCube.weightedThetaTerm,
      RNotes.JacobiWeightedCube.weightedExponent]
    rw [← Int.cast_negOnePow]
  rw [halg.1] at hcongr
  simpa [q, r, R, E5] using hcongr

