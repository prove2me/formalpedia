-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_1_5_1_p01
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T17:12:41.80824+00:00
-- url     : https://prove2.me/submissions/f01fd1c5-1fcd-43d1-9e13-3a2a909f28ec

import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Mathlib
import Definitions.hex_4c.hex_df.Def_RNotes_PartI_Chapter03_Entry_3_2_10
import Definitions.hex_9a.hex_7e.Def_RNotes_PartI_Chapter02_ProductDerivative
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_1_5_1_p01`

Title: Three-argument modular equation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.5.1, p. 24, eq. (1.5.1).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter02.ProductDerivative
  (movingProduct movingProduct_ne_zero differentiableAt_movingProduct)
open RNotes.PartI.Chapter03.RRThetaBridge
  (rrUnitC R_eq_rrUnit rrUnitR_cast R_pos_from_product)
open RNotes.PartI.Chapter02 (R)

private noncomputable def entry151U (r : ℂ) : ℂ :=
  r * ((movingProduct 5 25 r * movingProduct 20 25 r) /
    (movingProduct 10 25 r * movingProduct 15 25 r))

private noncomputable def entry151F (r : ℂ) : ℂ :=
  entry151U r * entry151U (r ^ 4) *
      (entry151U (r ^ 4) + entry151U (r ^ 2) ^ 2) -
    (entry151U (r ^ 4) - entry151U r ^ 2 * entry151U (r ^ 2))

private theorem entry151_U_eq (r : ℂ) :
    entry151U r = r * rrUnitC (r ^ 5) := by
  unfold entry151U rrUnitC movingProduct
  simp only [← pow_mul]

private theorem entry151_ch1R_eq (s : ℂ) :
    ch1R s = entry151U (Complex.exp (s / 5)) := by
  have hpow (n : ℕ) :
      (Complex.exp (s / 5)) ^ (5 * n) = Complex.exp ((n : ℂ) * s) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h1 : (Complex.exp (s / 5)) ^ 5 = Complex.exp s := by
    simpa using hpow 1
  have h2 : (Complex.exp (s / 5)) ^ 10 = Complex.exp (2 * s) := by
    simpa using hpow 2
  have h3 : (Complex.exp (s / 5)) ^ 15 = Complex.exp (3 * s) := by
    simpa using hpow 3
  have h4 : (Complex.exp (s / 5)) ^ 20 = Complex.exp (4 * s) := by
    simpa using hpow 4
  have h5 : (Complex.exp (s / 5)) ^ 25 = Complex.exp (5 * s) := by
    simpa using hpow 5
  unfold ch1R entry151U movingProduct
  rw [← h1, ← h4, ← h2, ← h3, ← h5]
  simp only [qPochInf, RNotes.qPochhammerInfinity,
    RNotes.qPochhammerFactor]
  ring

private theorem entry151_U_diff (r : ℂ) (hr : ‖r‖ < 1) :
    DifferentiableAt ℂ entry151U r := by
  have hp (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
      DifferentiableAt ℂ (movingProduct a b) r :=
    differentiableAt_movingProduct a b ha hb hr
  have hn : DifferentiableAt ℂ
      (fun w => movingProduct 5 25 w * movingProduct 20 25 w) r :=
    (hp 5 25 (by decide) (by decide)).mul
      (hp 20 25 (by decide) (by decide))
  have hd : DifferentiableAt ℂ
      (fun w => movingProduct 10 25 w * movingProduct 15 25 w) r :=
    (hp 10 25 (by decide) (by decide)).mul
      (hp 15 25 (by decide) (by decide))
  have hd0 : movingProduct 10 25 r * movingProduct 15 25 r ≠ 0 :=
    mul_ne_zero
      (movingProduct_ne_zero 10 25 (by decide) (by decide) hr)
      (movingProduct_ne_zero 15 25 (by decide) (by decide) hr)
  unfold entry151U
  exact differentiableAt_id.mul (hn.div hd hd0)

private theorem entry151_F_analytic :
    AnalyticOnNhd ℂ entry151F (Metric.ball (0 : ℂ) 1) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro r hr
  have hn : ‖r‖ < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hr
  have hn2 : ‖r ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg r) hn (by decide)
  have hn4 : ‖r ^ 4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg r) hn (by decide)
  have hu := entry151_U_diff r hn
  have hid : DifferentiableAt ℂ (fun w : ℂ => w) r :=
    differentiableAt_id
  have hpow2 : DifferentiableAt ℂ (fun w : ℂ => w ^ 2) r := by
    fun_prop
  have hpow4 : DifferentiableAt ℂ (fun w : ℂ => w ^ 4) r := by
    fun_prop
  have hv : DifferentiableAt ℂ (fun w => entry151U (w ^ 2)) r :=
    show DifferentiableAt ℂ (entry151U ∘ (fun w : ℂ => w ^ 2)) r from
      (entry151_U_diff (r ^ 2) hn2).comp r hpow2
  have hw : DifferentiableAt ℂ (fun w => entry151U (w ^ 4)) r :=
    show DifferentiableAt ℂ (entry151U ∘ (fun w : ℂ => w ^ 4)) r from
      (entry151_U_diff (r ^ 4) hn4).comp r hpow4
  have hf : DifferentiableAt ℂ entry151F r := by
    unfold entry151F
    exact ((hu.mul hw).mul (hw.add (hv.pow 2))).sub
      (hw.sub ((hu.pow 2).mul hv))
  exact hf.differentiableWithinAt

private theorem entry151_R_cast (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    (R (a ^ 5) : ℂ) = entry151U (a : ℂ) := by
  have h50 : 0 < a ^ 5 := pow_pos ha 5
  have h51 : a ^ 5 < 1 := pow_lt_one₀ ha.le ha1 (by decide)
  have habs : |a ^ 5| < 1 := by
    simpa only [abs_of_pos h50] using h51
  have hroot : (a ^ 5) ^ ((1 : ℝ) / 5) = a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    norm_num
  rw [entry151_U_eq, R_eq_rrUnit _ h50 h51, hroot,
    Complex.ofReal_mul, rrUnitR_cast _ habs, Complex.ofReal_pow]

private theorem entry151_elimination {K : Type*} [Field K]
    (x y z : K) (hy : y ≠ 0) (hxz : 1 + x * z ≠ 0)
    (hxy : y - x ^ 2 = x * y ^ 2 * (y + x ^ 2))
    (hyz : z - y ^ 2 = y * z ^ 2 * (z + y ^ 2)) :
    x * z * (z + y ^ 2) = z - x ^ 2 * y := by
  have hf : y - x ^ 2 - x * y ^ 2 * (y + x ^ 2) = 0 :=
    sub_eq_zero.mpr hxy
  have hg : z - y ^ 2 - y * z ^ 2 * (z + y ^ 2) = 0 :=
    sub_eq_zero.mpr hyz
  have hp :
      y * (1 + x * z) *
          (z - x ^ 2 * y - x * z * (z + y ^ 2)) =
        x ^ 2 * (z - y ^ 2 - y * z ^ 2 * (z + y ^ 2)) +
          z * (y - x ^ 2 - x * y ^ 2 * (y + x ^ 2)) := by
    ring
  rw [hf, hg] at hp
  simp only [mul_zero, add_zero] at hp
  have ht : z - x ^ 2 * y - x * z * (z + y ^ 2) = 0 :=
    (mul_eq_zero.mp hp).resolve_left (mul_ne_zero hy hxz)
  exact (sub_eq_zero.mp ht).symm

private theorem entry151_F_real (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    entry151F (a : ℂ) = 0 := by
  let x : ℝ := R (a ^ 5)
  let y : ℝ := R ((a ^ 5) ^ 2)
  let z : ℝ := R (((a ^ 5) ^ 2) ^ 2)
  have h50 : 0 < a ^ 5 := pow_pos ha _
  have h51 : a ^ 5 < 1 := pow_lt_one₀ ha.le ha1 (by decide)
  have h100 : 0 < (a ^ 5) ^ 2 := pow_pos h50 _
  have h101 : (a ^ 5) ^ 2 < 1 :=
    pow_lt_one₀ h50.le h51 (by decide)
  have h200 : 0 < ((a ^ 5) ^ 2) ^ 2 := pow_pos h100 _
  have h201 : ((a ^ 5) ^ 2) ^ 2 < 1 :=
    pow_lt_one₀ h100.le h101 (by decide)
  have hx : 0 < x := R_pos_from_product (a ^ 5) h50 h51
  have hy : 0 < y := R_pos_from_product ((a ^ 5) ^ 2) h100 h101
  have hz : 0 < z :=
    R_pos_from_product (((a ^ 5) ^ 2) ^ 2) h200 h201
  have hden1 : y + x ^ 2 ≠ 0 := by positivity
  have hden2 : z + y ^ 2 ≠ 0 := by positivity
  have hxy : y - x ^ 2 = x * y ^ 2 * (y + x ^ 2) := by
    have h := RNotes.PartI.Chapter03.Entry_3_2_10.entry_3_2_10_a
      (a ^ 5) h50 h51
    change (y - x ^ 2) / (y + x ^ 2) = x * y ^ 2 at h
    exact (div_eq_iff hden1).mp h
  have hyz : z - y ^ 2 = y * z ^ 2 * (z + y ^ 2) := by
    have h := RNotes.PartI.Chapter03.Entry_3_2_10.entry_3_2_10_a
      ((a ^ 5) ^ 2) h100 h101
    change (z - y ^ 2) / (z + y ^ 2) = y * z ^ 2 at h
    exact (div_eq_iff hden2).mp h
  have hreal : x * z * (z + y ^ 2) = z - x ^ 2 * y :=
    entry151_elimination x y z hy.ne' (by positivity) hxy hyz
  have hu : (x : ℂ) = entry151U (a : ℂ) :=
    entry151_R_cast a ha ha1
  have hv : (y : ℂ) = entry151U ((a : ℂ) ^ 2) := by
    have h := entry151_R_cast (a ^ 2) (pow_pos ha _)
      (pow_lt_one₀ ha.le ha1 (by decide))
    simpa only [Complex.ofReal_pow,
      show (a ^ 2) ^ 5 = (a ^ 5) ^ 2 by ring] using h
  have hw : (z : ℂ) = entry151U ((a : ℂ) ^ 4) := by
    have h := entry151_R_cast (a ^ 4) (pow_pos ha _)
      (pow_lt_one₀ ha.le ha1 (by decide))
    simpa only [Complex.ofReal_pow,
      show (a ^ 4) ^ 5 = ((a ^ 5) ^ 2) ^ 2 by ring] using h
  have hc := congrArg (fun w : ℝ => (w : ℂ)) hreal
  push_cast at hc
  rw [hu, hv, hw] at hc
  exact sub_eq_zero.mpr hc

private theorem entry151_F_zero (r : ℂ) (hr : ‖r‖ < 1) :
    entry151F r = 0 := by
  have hcl : (0 : ℂ) ∈ closure
      ({w : ℂ | entry151F w = (fun _ : ℂ => (0 : ℂ)) w} \ {0}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let a : ℝ := min (ε / 2) (1 / 2)
    have ha : 0 < a := lt_min (by linarith) (by norm_num)
    have ha1 : a < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have haε : a < ε := (min_le_left _ _).trans_lt (by linarith)
    have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    refine ⟨(a : ℂ), ⟨entry151_F_real a ha ha1, ?_⟩, ?_⟩
    · simpa only [Set.mem_singleton_iff] using ha0
    · rw [dist_comm, dist_zero_right, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos ha]
      exact haε
  have hzero : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ))
      (Metric.ball (0 : ℂ) 1) :=
    fun _ _ => analyticAt_const
  have he := entry151_F_analytic.eqOn_of_preconnected_of_mem_closure
    hzero (convex_ball (0 : ℂ) 1).isPreconnected
    (Metric.mem_ball_self (by norm_num)) hcl
  exact he (by simpa only [Metric.mem_ball, dist_zero_right] using hr)

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter02.ProductDerivative
  (movingProduct movingProduct_ne_zero differentiableAt_movingProduct)
open RNotes.PartI.Chapter03.RRThetaBridge
  (rrUnitC R_eq_rrUnit rrUnitR_cast R_pos_from_product)
open RNotes.PartI.Chapter02 (R)
theorem solution (t : ℂ) (ht : t.re < 0) (hden1 : ((ch1R ((4 * t))) + ((ch1R ((2 * t))) ^ 2)) ≠ 0) :
    ((ch1R (t)) * (ch1R ((4 * t)))) = (((ch1R ((4 * t))) - (((ch1R (t)) ^ 2) * (ch1R ((2 * t))))) / ((ch1R ((4 * t))) + ((ch1R ((2 * t))) ^ 2))) := by
  let r : ℂ := Complex.exp (t / 5)
  have hre : (t / (5 : ℂ)).re = t.re / 5 := by
    norm_num [Complex.div_re]
  have hr : ‖r‖ < 1 := by
    dsimp [r]
    rw [Complex.norm_exp, hre, Real.exp_lt_one_iff]
    linarith
  have h2 : Complex.exp ((2 * t) / 5) = r ^ 2 := by
    dsimp [r]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have h4 : Complex.exp ((4 * t) / 5) = r ^ 4 := by
    dsimp [r]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hu : ch1R t = entry151U r := entry151_ch1R_eq t
  have hv : ch1R (2 * t) = entry151U (r ^ 2) := by
    rw [entry151_ch1R_eq, h2]
  have hw : ch1R (4 * t) = entry151U (r ^ 4) := by
    rw [entry151_ch1R_eq, h4]
  have hf := sub_eq_zero.mp (entry151_F_zero r hr)
  rw [hu, hv, hw]
  have hden' :
      entry151U (r ^ 4) + entry151U (r ^ 2) ^ 2 ≠ 0 := by
    simpa only [hw, hv] using hden1
  apply (eq_div_iff hden').2
  exact hf
