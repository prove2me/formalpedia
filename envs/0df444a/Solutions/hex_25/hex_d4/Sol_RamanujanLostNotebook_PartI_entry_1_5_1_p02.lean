-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_1_5_1_p02
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-09T00:12:53.916987+00:00
-- url     : https://prove2.me/submissions/12734733-d3cd-4cc7-9cbf-0de54b724b7c

import Definitions.hex_4c.hex_df.Def_RNotes_PartI_Chapter03_Entry_3_2_10
import Definitions.hex_9a.hex_7e.Def_RNotes_PartI_Chapter02_ProductDerivative
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Mathlib

section

set_option linter.all false
set_option linter.deprecated false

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

noncomputable def entry151U (r : ℂ) : ℂ :=
  r * ((movingProduct 5 25 r * movingProduct 20 25 r) /
    (movingProduct 10 25 r * movingProduct 15 25 r))

noncomputable def entry151F (r : ℂ) : ℂ :=
  entry151U r * entry151U (r ^ 4) *
      (entry151U (r ^ 4) + entry151U (r ^ 2) ^ 2) -
    (entry151U (r ^ 4) - entry151U r ^ 2 * entry151U (r ^ 2))

theorem entry151_U_eq (r : ℂ) :
    entry151U r = r * rrUnitC (r ^ 5) := by
  unfold entry151U rrUnitC movingProduct
  simp only [← pow_mul]

theorem entry151_ch1R_eq (s : ℂ) :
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

theorem entry151_U_diff (r : ℂ) (hr : ‖r‖ < 1) :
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

theorem entry151_F_analytic :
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

theorem entry151_R_cast (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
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

theorem entry151_elimination {K : Type*} [Field K]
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

theorem entry151_F_real (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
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

theorem entry151_F_zero (r : ℂ) (hr : ‖r‖ < 1) :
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
theorem RamanujanLostNotebook.PartI.entry_1_5_1_p01 (t : ℂ) (ht : t.re < 0) (hden1 : ((ch1R ((4 * t))) + ((ch1R ((2 * t))) ^ 2)) ≠ 0) :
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

end


set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_1_5_1_p02`

Title: Signed modular equation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.5.1, p. 25, eq. (1.5.2).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
open Filter Topology
open RNotes.PartI.Chapter02.ProductDerivative
  (movingProduct movingProduct_ne_zero differentiableAt_movingProduct)
open RNotes.PartI.Chapter03.RRThetaBridge
  (rrUnitC rrUnitR rrUnitR_pos R_eq_rrUnit rrUnitR_cast R_pos_from_product)
open RNotes.PartI.Chapter02 (R)
namespace RamanujanLostNotebook.PartI

/-- The denominator-cleared form of the signed degree-two relation.
This is purely algebraic and uses no modular-function identity. -/
private theorem entry151p02_clear_denominator
    (u v w : ℂ) (hden : v - u ≠ 0)
    (hcross : (u * v * w ^ 2) * (v - u) = u * v - w) :
    u * v * w ^ 2 = (u * v - w) / (v - u) := by
  exact (eq_div_iff hden).2 hcross

/-- Rewriting the shifted Rogers function as a signed-nome expression is
a separate analytic step; here the coefficient algebra is packaged without it. -/
private theorem entry151p02_cross_equiv (u v w : ℂ) (hden : v - u ≠ 0) :
    u * v * w ^ 2 = (u * v - w) / (v - u) ↔
      w - u * v = u * v * w ^ 2 * (u - v) := by
  constructor
  · intro h
    have he := (eq_div_iff hden).1 h
    linear_combination he
  · intro h
    apply entry151p02_clear_denominator u v w hden
    linear_combination h

/-- The degree-two polynomial `E(a,b) = (b - a^2) - a*b^2*(b + a^2)`. -/
private noncomputable def entry151p02E (a b : ℂ) : ℂ :=
  (b - a ^ 2) - a * b ^ 2 * (b + a ^ 2)

/-- The `S` function: `A(r) - A(-r)`. -/
private noncomputable def entry151p02S (r : ℂ) : ℂ :=
  entry151U r - entry151U (-r)

/-- The `T` function. -/
private noncomputable def entry151p02T (r : ℂ) : ℂ :=
  entry151U r * (-entry151U (-r)) * (entry151U (r ^ 2)) ^ 2 *
      ((-entry151U (-r)) - entry151U r) -
    (entry151U r * (-entry151U (-r)) - entry151U (r ^ 2))

/-- Step 1a: `E(A(r), A(r^2))` is analytic on the unit disk. -/
private theorem entry151p02_G_analytic :
    AnalyticOnNhd ℂ (fun r : ℂ => entry151p02E (entry151U r) (entry151U (r ^ 2)))
      (Metric.ball 0 1) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro r hr
  have hn : ‖r‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hr
  have hn2 : ‖r ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg r) hn (by norm_num)
  have hA : DifferentiableAt ℂ entry151U r := entry151_U_diff r hn
  have hB : DifferentiableAt ℂ (fun w => entry151U (w ^ 2)) r :=
    show DifferentiableAt ℂ (entry151U ∘ (fun w : ℂ => w ^ 2)) r from
      (entry151_U_diff (r ^ 2) hn2).comp r (differentiableAt_id.pow 2)
  have h1 : DifferentiableAt ℂ (fun w => entry151U w ^ 2) r := hA.pow 2
  have h2 : DifferentiableAt ℂ
      (fun w => entry151U (w ^ 2) - entry151U w ^ 2) r := hB.sub h1
  have h3 : DifferentiableAt ℂ
      (fun w => entry151U w * entry151U (w ^ 2) ^ 2 *
        (entry151U (w ^ 2) + entry151U w ^ 2)) r :=
    (hA.mul (hB.pow 2)).mul (hB.add h1)
  dsimp [entry151p02E]
  exact (h2.sub h3).differentiableWithinAt

/-- Step 1b: `E(A(r), A(r^2)) = 0` for real `r ∈ (0,1)`. -/
private theorem entry151p02_G_real (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    entry151p02E (entry151U (a : ℂ)) (entry151U ((a : ℂ) ^ 2)) = 0 := by
  let x : ℝ := R (a ^ 5)
  let y : ℝ := R ((a ^ 5) ^ 2)
  have h50 : 0 < a ^ 5 := pow_pos ha 5
  have h51 : a ^ 5 < 1 := pow_lt_one₀ ha.le ha1 (by norm_num)
  have h100 : 0 < (a ^ 5) ^ 2 := pow_pos h50 2
  have h101 : (a ^ 5) ^ 2 < 1 := pow_lt_one₀ h50.le h51 (by norm_num)
  have hxpos : 0 < x := R_pos_from_product (a ^ 5) h50 h51
  have hypos : 0 < y := R_pos_from_product ((a ^ 5) ^ 2) h100 h101
  have hxy : y - x ^ 2 = x * y ^ 2 * (y + x ^ 2) := by
    have h := RNotes.PartI.Chapter03.Entry_3_2_10.entry_3_2_10_a (a ^ 5) h50 h51
    change (y - x ^ 2) / (y + x ^ 2) = x * y ^ 2 at h
    exact (div_eq_iff (by positivity)).mp h
  have hu : (x : ℂ) = entry151U (a : ℂ) := entry151_R_cast a ha ha1
  have hv : (y : ℂ) = entry151U ((a : ℂ) ^ 2) := by
    have h := entry151_R_cast (a ^ 2) (pow_pos ha 2)
      (pow_lt_one₀ ha.le ha1 (by norm_num))
    simpa only [Complex.ofReal_pow, show (a ^ 2) ^ 5 = (a ^ 5) ^ 2 by ring] using h
  have hc := congrArg (fun w : ℝ => (w : ℂ)) hxy
  push_cast at hc
  dsimp [entry151p02E]
  rw [← hu, ← hv, hc]
  ring

/-- Step 1: `E(A(r), A(r^2)) = 0` on the unit disk. -/
private theorem entry151p02_G_zero (r : ℂ) (hr : ‖r‖ < 1) :
    entry151p02E (entry151U r) (entry151U (r ^ 2)) = 0 := by
  let G : ℂ → ℂ := fun r => entry151p02E (entry151U r) (entry151U (r ^ 2))
  have hcl : (0 : ℂ) ∈ closure ({w : ℂ | G w = 0} \ {0}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let a : ℝ := min (ε / 2) (1 / 2)
    have ha : 0 < a := lt_min (by linarith) (by norm_num)
    have ha1 : a < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have haε : a < ε := (min_le_left _ _).trans_lt (by linarith)
    have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    refine ⟨(a : ℂ), ⟨?_, ?_⟩, ?_⟩
    · exact entry151p02_G_real a ha ha1
    · simpa only [Set.mem_singleton_iff] using ha0
    · rw [dist_comm, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
      exact haε
  have hzero : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) (Metric.ball 0 1) :=
    fun _ _ => analyticAt_const
  have he := entry151p02_G_analytic.eqOn_of_preconnected_of_mem_closure
    hzero (convex_ball (0 : ℂ) 1).isPreconnected
    (Metric.mem_ball_self (by norm_num)) hcl
  exact he (by simpa only [Metric.mem_ball, dist_zero_right] using hr)

/-- Step 1b: `E(A(-r), A(r^2)) = 0` on the unit disk. -/
private theorem entry151p02_G_neg_zero (r : ℂ) (hr : ‖r‖ < 1) :
    entry151p02E (entry151U (-r)) (entry151U (r ^ 2)) = 0 := by
  have hr' : ‖-r‖ < 1 := by simpa using hr
  have h := entry151p02_G_zero (-r) hr'
  simpa using h

/-- Step 2: the elimination identity. -/
private theorem entry151p02_elim (r : ℂ) :
    entry151p02S r * entry151p02T r =
      (-entry151U (-r)) * entry151p02E (entry151U r) (entry151U (r ^ 2)) +
        entry151U r * entry151p02E (entry151U (-r)) (entry151U (r ^ 2)) := by
  dsimp [entry151p02S, entry151p02T, entry151p02E]
  ring

/-- Step 2b: `S * T = 0` on the unit disk. -/
private theorem entry151p02_ST_zero (r : ℂ) (hr : ‖r‖ < 1) :
    entry151p02S r * entry151p02T r = 0 := by
  rw [entry151p02_elim, entry151p02_G_zero r hr, entry151p02_G_neg_zero r hr]
  ring

/-- Step 3: `S` is analytic on the unit disk. -/
private theorem entry151p02_S_analytic :
    AnalyticOnNhd ℂ entry151p02S (Metric.ball 0 1) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro r hr
  have hn : ‖r‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hr
  have hnr : ‖-r‖ < 1 := by simpa using hn
  have hA : DifferentiableAt ℂ entry151U r := entry151_U_diff r hn
  have hAn : DifferentiableAt ℂ (fun w : ℂ => entry151U (-w)) r :=
    show DifferentiableAt ℂ (entry151U ∘ Neg.neg) r from
      (entry151_U_diff (-r) hnr).comp r differentiableAt_id.neg
  have hf : DifferentiableAt ℂ entry151p02S r := by
    unfold entry151p02S
    exact hA.sub hAn
  exact hf.differentiableWithinAt

/-- Step 3a: `S(1/2) ≠ 0`, so `S` is not identically zero. -/
private theorem entry151p02_S_ne_zero_half :
    entry151p02S ((1/2 : ℂ)) ≠ 0 := by
  have hp1 : 0 < rrUnitR ((1/2:ℝ)^5) := rrUnitR_pos _ (by norm_num)
  have hp2 : 0 < rrUnitR ((-(1/2:ℝ))^5) := rrUnitR_pos _ (by norm_num)
  have h1 : entry151U ((1/2:ℂ)) = (1/2:ℂ) * ((rrUnitR ((1/2:ℝ)^5) : ℝ) : ℂ) := by
    rw [entry151_U_eq]
    have hc : ((1/2:ℂ)^5) = (((1/2:ℝ)^5 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, rrUnitR_cast ((1/2:ℝ)^5) (by norm_num)]
  have h2 : entry151U (-(1/2:ℂ)) =
      (-1/2:ℂ) * ((rrUnitR ((-(1/2:ℝ))^5 : ℝ) : ℂ)) := by
    rw [entry151_U_eq]
    have hc : ((-(1/2:ℂ))^5) = (((-(1/2:ℝ))^5 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, rrUnitR_cast ((-(1/2:ℝ))^5) (by norm_num)]
    ring
  have hS : entry151p02S ((1/2:ℂ)) =
      (1/2:ℂ) * (((rrUnitR ((1/2:ℝ)^5) : ℝ) : ℂ) +
        ((rrUnitR ((-(1/2:ℝ))^5) : ℝ) : ℂ)) := by
    rw [entry151p02S, h1, h2]
    ring
  rw [hS]
  apply mul_ne_zero
  · norm_num
  · have hpos : 0 < rrUnitR ((1/2:ℝ)^5) + rrUnitR ((-(1/2:ℝ))^5) :=
      add_pos hp1 hp2
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'

/-- Step 3b: `T` is analytic on the unit disk. -/
private theorem entry151p02_T_analytic :
    AnalyticOnNhd ℂ entry151p02T (Metric.ball 0 1) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro r hr
  have hn : ‖r‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hr
  have hn2 : ‖r ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg r) hn (by norm_num)
  have hnr : ‖-r‖ < 1 := by simpa using hn
  have hA : DifferentiableAt ℂ entry151U r := entry151_U_diff r hn
  have hAn : DifferentiableAt ℂ (fun w : ℂ => entry151U (-w)) r :=
    show DifferentiableAt ℂ (entry151U ∘ Neg.neg) r from
      (entry151_U_diff (-r) hnr).comp r differentiableAt_id.neg
  have hA2 : DifferentiableAt ℂ (fun w : ℂ => entry151U (w ^ 2)) r :=
    show DifferentiableAt ℂ (entry151U ∘ (fun w : ℂ => w ^ 2)) r from
      (entry151_U_diff (r ^ 2) hn2).comp r (differentiableAt_id.pow 2)
  have h1 : DifferentiableAt ℂ (fun w : ℂ => entry151U w * (-entry151U (-w))) r :=
    hA.mul hAn.neg
  have h2 : DifferentiableAt ℂ
      (fun w : ℂ => entry151U w * (-entry151U (-w)) * (entry151U (w ^ 2)) ^ 2) r :=
    h1.mul (hA2.pow 2)
  have h3 : DifferentiableAt ℂ
      (fun w : ℂ => entry151U w * (-entry151U (-w)) * (entry151U (w ^ 2)) ^ 2 *
        ((-entry151U (-w)) - entry151U w)) r :=
    h2.mul (hAn.neg.sub hA)
  have h4 : DifferentiableAt ℂ
      (fun w : ℂ => entry151U w * (-entry151U (-w)) - entry151U (w ^ 2)) r :=
    h1.sub hA2
  have hf : DifferentiableAt ℂ entry151p02T r := by
    unfold entry151p02T
    exact h3.sub h4
  exact hf.differentiableWithinAt

/-- Step 3c: `T = 0` on the unit disk. -/
private theorem entry151p02_T_zero (r : ℂ) (hr : ‖r‖ < 1) :
    entry151p02T r = 0 := by
  have hmem : ((1/2 : ℂ)) ∈ Metric.ball 0 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    norm_num
  have hScont : ContinuousAt entry151p02S (1/2 : ℂ) :=
    (entry151p02_S_analytic (1/2 : ℂ) hmem).continuousAt
  have hSne : ∀ᶠ z in 𝓝 (1/2 : ℂ), entry151p02S z ≠ 0 :=
    hScont.eventually_ne entry151p02_S_ne_zero_half
  have hfreq : ∀ᶠ z in 𝓝 (1/2 : ℂ), entry151p02T z = 0 := by
    filter_upwards [hSne, Metric.ball_mem_nhds (1/2 : ℂ) (by norm_num : (0:ℝ) < 1/2)]
      with z hzS hzb
    have hzn : ‖z‖ < 1 := by
      have h2 : ‖z - (1/2:ℂ)‖ < 1/2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hzb
      have h3 : ‖(1/2:ℂ)‖ = 1/2 := by norm_num
      have h1 : ‖z‖ ≤ ‖z - (1/2:ℂ)‖ + ‖(1/2:ℂ)‖ := by
        calc ‖z‖ = ‖(z - (1/2:ℂ)) + (1/2:ℂ)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      linarith
    exact (mul_eq_zero.mp (entry151p02_ST_zero z hzn)).resolve_left hzS
  have hEq := entry151p02_T_analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected hmem hfreq
  exact hEq (by simpa [Metric.mem_ball, dist_zero_right] using hr)

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (t : ℂ) (ht : t.re < 0) (hden1 : ((-(ch1R ((t + ((5 * (Real.pi : ℂ)) * Complex.I))))) - (ch1R (t))) ≠ 0) :
    (((ch1R (t)) * (-(ch1R ((t + ((5 * (Real.pi : ℂ)) * Complex.I)))))) * ((ch1R ((2 * t))) ^ 2)) = ((((ch1R (t)) * (-(ch1R ((t + ((5 * (Real.pi : ℂ)) * Complex.I)))))) - (ch1R ((2 * t)))) / ((-(ch1R ((t + ((5 * (Real.pi : ℂ)) * Complex.I))))) - (ch1R (t)))) := by
  let r : ℂ := Complex.exp (t / 5)
  have hre : (t / (5 : ℂ)).re = t.re / 5 := by
    norm_num [Complex.div_re]
  have hr : ‖r‖ < 1 := by
    dsimp [r]
    rw [Complex.norm_exp, hre, Real.exp_lt_one_iff]
    linarith
  have hneg : Complex.exp (((t + (5 * (Real.pi : ℂ)) * Complex.I)) / 5) = -r := by
    dsimp [r]
    rw [show (t + 5 * (Real.pi : ℂ) * Complex.I) / 5 = t / 5 + (Real.pi : ℂ) * Complex.I by ring]
    rw [Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have h2 : Complex.exp ((2 * t) / 5) = r ^ 2 := by
    dsimp [r]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hu : ch1R t = entry151U r := entry151_ch1R_eq t
  have hv : ch1R (t + (5 * (Real.pi : ℂ)) * Complex.I) = entry151U (-r) := by
    rw [entry151_ch1R_eq, hneg]
  have hw : ch1R (2 * t) = entry151U (r ^ 2) := by
    rw [entry151_ch1R_eq, h2]
  have hden' : -entry151U (-r) - entry151U r ≠ 0 := by
    simpa [hu, hv] using hden1
  rw [hu, hv, hw]
  apply entry151p02_clear_denominator
  · exact hden'
  · have hT := entry151p02_T_zero r hr
    dsimp [entry151p02T] at hT
    linear_combination hT

