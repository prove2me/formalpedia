-- Prove2me | solution 1 for MinModulusMission.crossing_set_pair_blocking_bound_without_singletons
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-10-15T21:12:25.915405+00:00
-- url     : https://prove2.me/submissions/d9bd14be-06a5-4862-a492-43a715e87242

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic


/-!
Exact integral certificate for the wider ordered windows, after singleton
positive supports have been excluded. The rational Bernstein coefficients
come from evidence/wide-window-analytic-plan.json. This module proves the
analytic integral bounds; the type and set-pair applications are separate.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MeasureTheory Set
open scoped Interval

namespace WideWindowIntegral

noncomputable def I0 (s : ℝ) : ℝ :=
  2 * ∫ u in (0 : ℝ)..(1 / 2), Real.exp (-((72 / 55 : ℝ) * s * u ^ 4))

noncomputable def I2 (s : ℝ) : ℝ :=
  2 * ∫ u in (0 : ℝ)..(1 / 2), u ^ 2 * Real.exp (-((72 / 55 : ℝ) * s * u ^ 4))

noncomputable def lowerPoly (K u : ℝ) : ℝ := (1 - K * u ^ 4 / 8) ^ 8

theorem poly_le_exp {x : ℝ} (hx : x ≤ 8) :
    (1 - x / 8) ^ 8 ≤ Real.exp (-x) := by
  have h0 : 0 ≤ 1 - x / 8 := by linarith
  have h1 : 1 - x / 8 ≤ Real.exp (-x / 8) := by
    linarith [Real.add_one_le_exp (-x / 8)]
  have h := pow_le_pow_left₀ h0 h1 8
  rw [← Real.exp_nat_mul] at h
  convert h using 1 <;> congr 1 <;> ring

theorem I2_nonneg (s : ℝ) : 0 ≤ I2 s := by
  unfold I2
  have h : 0 ≤ ∫ u in (0 : ℝ)..(1 / 2), u ^ 2 * Real.exp (-((72 / 55 : ℝ) * s * u ^ 4)) :=
    intervalIntegral.integral_nonneg (by norm_num) (fun u _ => by positivity)
  positivity


theorem lowerPoly_integral (K r : ℝ) :
    (∫ u in (0 : ℝ)..r, lowerPoly K u) =
      (1 / 1 : ℝ) * K ^ 0 * r ^ 1 +
      (-1 / 5 : ℝ) * K ^ 1 * r ^ 5 +
      (7 / 144 : ℝ) * K ^ 2 * r ^ 9 +
      (-7 / 832 : ℝ) * K ^ 3 * r ^ 13 +
      (35 / 34816 : ℝ) * K ^ 4 * r ^ 17 +
      (-1 / 12288 : ℝ) * K ^ 5 * r ^ 21 +
      (7 / 1638400 : ℝ) * K ^ 6 * r ^ 25 +
      (-1 / 7602176 : ℝ) * K ^ 7 * r ^ 29 +
      (1 / 553648128 : ℝ) * K ^ 8 * r ^ 33 := by
  have he (u : ℝ) : lowerPoly K u =
      (1 / 1 : ℝ) * K ^ 0 * u ^ 0 +
      (-1 / 1 : ℝ) * K ^ 1 * u ^ 4 +
      (7 / 16 : ℝ) * K ^ 2 * u ^ 8 +
      (-7 / 64 : ℝ) * K ^ 3 * u ^ 12 +
      (35 / 2048 : ℝ) * K ^ 4 * u ^ 16 +
      (-7 / 4096 : ℝ) * K ^ 5 * u ^ 20 +
      (7 / 65536 : ℝ) * K ^ 6 * u ^ 24 +
      (-1 / 262144 : ℝ) * K ^ 7 * u ^ 28 +
      (1 / 16777216 : ℝ) * K ^ 8 * u ^ 32 := by unfold lowerPoly; ring
  simp_rw [he]
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring


theorem lowerPoly_weighted_integral (K r : ℝ) :
    (∫ u in (0 : ℝ)..r, u ^ 2 * lowerPoly K u) =
      (1 / 3 : ℝ) * K ^ 0 * r ^ 3 +
      (-1 / 7 : ℝ) * K ^ 1 * r ^ 7 +
      (7 / 176 : ℝ) * K ^ 2 * r ^ 11 +
      (-7 / 960 : ℝ) * K ^ 3 * r ^ 15 +
      (35 / 38912 : ℝ) * K ^ 4 * r ^ 19 +
      (-7 / 94208 : ℝ) * K ^ 5 * r ^ 23 +
      (7 / 1769472 : ℝ) * K ^ 6 * r ^ 27 +
      (-1 / 8126464 : ℝ) * K ^ 7 * r ^ 31 +
      (1 / 587202560 : ℝ) * K ^ 8 * r ^ 35 := by
  have he (u : ℝ) : u ^ 2 * lowerPoly K u =
      (1 / 1 : ℝ) * K ^ 0 * u ^ 2 +
      (-1 / 1 : ℝ) * K ^ 1 * u ^ 6 +
      (7 / 16 : ℝ) * K ^ 2 * u ^ 10 +
      (-7 / 64 : ℝ) * K ^ 3 * u ^ 14 +
      (35 / 2048 : ℝ) * K ^ 4 * u ^ 18 +
      (-7 / 4096 : ℝ) * K ^ 5 * u ^ 22 +
      (7 / 65536 : ℝ) * K ^ 6 * u ^ 26 +
      (-1 / 262144 : ℝ) * K ^ 7 * u ^ 30 +
      (1 / 16777216 : ℝ) * K ^ 8 * u ^ 34 := by unfold lowerPoly; ring
  simp_rw [he]
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring


noncomputable def smallPoly (s c : ℝ) : ℝ :=
    ((1 / 1 : ℝ) + c * (1 / 12 : ℝ)) * s ^ 0 +
    ((-9 / 550 : ℝ) + c * (-9 / 3080 : ℝ)) * s ^ 1 +
    ((63 / 193600 : ℝ) + c * (567 / 8518400 : ℝ)) * s ^ 2 +
    ((-5103 / 1107392000 : ℝ) + c * (-1701 / 1703680000 : ℝ)) * s ^ 3 +
    ((45927 / 1019482112000 : ℝ) + c * (45927 / 4557684736000 : ℝ)) * s ^ 4 +
    ((-19683 / 65966489600000 : ℝ) + c * (-413343 / 6068917043200000 : ℝ)) * s ^ 5 +
    ((3720087 / 2902525542400000000 : ℝ) + c * (137781 / 464404086784000000 : ℝ)) * s ^ 6 +
    ((-4782969 / 1481449036840960000000 : ℝ) + c * (-4782969 / 6334471743733760000000 : ℝ)) * s ^ 7 +
    ((14348907 / 3955979772860825600000000 : ℝ) + c * (43046721 / 50348833472774144000000000 : ℝ)) * s ^ 8

theorem smallPoly_integral (s c : ℝ) :
    2 * (∫ u in (0 : ℝ)..(1 / 2), lowerPoly ((72 / 55 : ℝ) * s) u * (1 + c * u ^ 2)) =
      smallPoly s c := by
  have he (u : ℝ) : lowerPoly ((72 / 55 : ℝ) * s) u * (1 + c * u ^ 2) =
      lowerPoly ((72 / 55 : ℝ) * s) u + c * (u ^ 2 * lowerPoly ((72 / 55 : ℝ) * s) u) := by ring
  simp_rw [he]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold lowerPoly; fun_prop)
    (by apply Continuous.intervalIntegrable; unfold lowerPoly; fun_prop), intervalIntegral.integral_const_mul,
    lowerPoly_integral, lowerPoly_weighted_integral]
  norm_num [smallPoly]
  ring

theorem smallPoly_lower {s c : ℝ} (_hs0 : 0 ≤ s) (hs62 : s ≤ 62) (hc : 0 ≤ c) :
    smallPoly s c ≤ I0 s + c * I2 s := by
  have hi := intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := 1 / 2)
    (f := fun u => lowerPoly ((72 / 55 : ℝ) * s) u * (1 + c * u ^ 2))
    (g := fun u => Real.exp (-((72 / 55 : ℝ) * s * u ^ 4)) * (1 + c * u ^ 2))
    (by norm_num) (by apply Continuous.intervalIntegrable; unfold lowerPoly; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop) (fun u hu => by
      have hu4 : u ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ hu.1 hu.2 4
      have hsu := mul_le_mul hs62 hu4 (pow_nonneg hu.1 4) (by norm_num : (0 : ℝ) ≤ 62)
      have hx : (72 / 55 : ℝ) * s * u ^ 4 ≤ 8 := by norm_num at hu4; nlinarith
      exact mul_le_mul_of_nonneg_right (poly_le_exp hx) (by positivity))
  have he (u : ℝ) : Real.exp (-((72 / 55 : ℝ) * s * u ^ 4)) * (1 + c * u ^ 2) =
      Real.exp (-((72 / 55 : ℝ) * s * u ^ 4)) +
        c * (u ^ 2 * Real.exp (-((72 / 55 : ℝ) * s * u ^ 4))) := by ring
  simp_rw [he] at hi
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul] at hi
  have hp := smallPoly_integral s c
  unfold I0 I2
  linarith


theorem phi0_small {s : ℝ} (hlo : (8 / 1 : ℝ) ≤ s) (hhi : s ≤ 62) :
    (107 / 100 : ℝ) ≤ I0 s + (3 * s / 8) * I2 s := by
  let x : ℝ := (s - (8 / 1 : ℝ)) / (54 / 1 : ℝ)
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 := by dsimp [x]; apply (div_le_iff₀ (by norm_num)).mpr; linarith
  have hx1' : 0 ≤ 1 - x := by linarith
  have he : smallPoly s (3 * s / 8) - 107 / 100 =
      (25700106938610884988923919 / 2866128149138556302000000000 : ℝ) * x ^ 0 * (1 - x) ^ 9 +
      (18434263255077212615627523 / 46415030755280264000000000 : ℝ) * x ^ 1 * (1 - x) ^ 8 +
      (632944223935394910024487581 / 369822986985620168000000000 : ℝ) * x ^ 2 * (1 - x) ^ 7 +
      (66707034188679804874941567 / 19211583739512736000000000 : ℝ) * x ^ 3 * (1 - x) ^ 6 +
      (7108228030194526017864799521 / 1690619369077120768000000000 : ℝ) * x ^ 4 * (1 - x) ^ 5 +
      (22288279753106631089296577091 / 6762477476308483072000000000 : ℝ) * x ^ 5 * (1 - x) ^ 4 +
      (23066496490533563313982109367 / 13524954952616966144000000000 : ℝ) * x ^ 6 * (1 - x) ^ 3 +
      (215048899435023717662436513831 / 378698738673275052032000000000 : ℝ) * x ^ 7 * (1 - x) ^ 2 +
      (674478762146133043140120853161 / 6059179818772400832512000000000 : ℝ) * x ^ 8 * (1 - x) ^ 1 +
      (239256382903568727507200693619 / 24236719275089603330048000000000 : ℝ) * x ^ 9 * (1 - x) ^ 0 := by dsimp [x]; unfold smallPoly; ring
  have hb : 0 ≤ smallPoly s (3 * s / 8) - 107 / 100 := by rw [he]; positivity
  have hl := smallPoly_lower (s := s) (c := 3 * s / 8) (by linarith) hhi (by positivity)
  linarith


theorem phi1_small {s : ℝ} (hlo : (5 / 4 : ℝ) ≤ s) (hhi : s ≤ 62) :
    (107 / 100 : ℝ) ≤ I0 s + (5 / 8 + s / 2) * I2 s := by
  let x : ℝ := (s - (5 / 4 : ℝ)) / (243 / 4 : ℝ)
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 := by dsimp [x]; apply (div_le_iff₀ (by norm_num)).mpr; linarith
  have hx1' : 0 ≤ 1 - x := by linarith
  have he : smallPoly s (5 / 8 + s / 2) - 107 / 100 =
      (946168408597910992479456613900159 / 96809202483423686608117034322493440 : ℝ) * x ^ 0 * (1 - x) ^ 9 +
      (312508519975209869446587658132202979 / 230498101151008777638373891244032000 : ℝ) * x ^ 1 * (1 - x) ^ 8 +
      (13245292335987619461251372679081963 / 1939286908722429619553626488832000 : ℝ) * x ^ 2 * (1 - x) ^ 7 +
      (2392003102568008925531555009750239 / 145223098003407748008048066560000 : ℝ) * x ^ 3 * (1 - x) ^ 6 +
      (48106109323232643807050577999603 / 1973139918524561793587609600000 : ℝ) * x ^ 4 * (1 - x) ^ 5 +
      (13556521861451342876529000357516087 / 567277726575811515656437760000000 : ℝ) * x ^ 5 * (1 - x) ^ 4 +
      (1390613737874087818249988479273093 / 88637144777470549321318400000000 : ℝ) * x ^ 6 * (1 - x) ^ 3 +
      (1034212023662649246903738460210617 / 155115003360573461312307200000000 : ℝ) * x ^ 7 * (1 - x) ^ 2 +
      (2303746936555427805595112139333 / 1384955387147977333145600000000 : ℝ) * x ^ 8 * (1 - x) ^ 1 +
      (1172111620784600482591359157759 / 6322622419588592173056000000000 : ℝ) * x ^ 9 * (1 - x) ^ 0 := by dsimp [x]; unfold smallPoly; ring
  have hb : 0 ≤ smallPoly s (5 / 8 + s / 2) - 107 / 100 := by rw [he]; positivity
  have hl := smallPoly_lower (s := s) (c := 5 / 8 + s / 2) (by linarith) hhi (by positivity)
  linarith


theorem phi2_small {s : ℝ} (hlo : (0 / 1 : ℝ) ≤ s) (hhi : s ≤ 62) :
    (107 / 100 : ℝ) ≤ I0 s + (7 / 8 + s / 2) * I2 s := by
  let x : ℝ := (s - (0 / 1 : ℝ)) / (62 / 1 : ℝ)
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 := by dsimp [x]; apply (div_le_iff₀ (by norm_num)).mpr; linarith
  have hx1' : 0 ≤ 1 - x := by linarith
  have he : smallPoly s (7 / 8 + s / 2) - 107 / 100 =
      (7 / 2400 : ℝ) * x ^ 0 * (1 - x) ^ 9 +
      (9481 / 6600 : ℝ) * x ^ 1 * (1 - x) ^ 8 +
      (518459761 / 71554560 : ℝ) * x ^ 2 * (1 - x) ^ 7 +
      (1153956962617 / 66443520000 : ℝ) * x ^ 3 * (1 - x) ^ 6 +
      (38592047426618471 / 1510872489984000 : ℝ) * x ^ 4 * (1 - x) ^ 5 +
      (475891840857722637467 / 19112536998297600000 : ℝ) * x ^ 5 * (1 - x) ^ 4 +
      (297510901118681051144663 / 18281557128806400000000 : ℝ) * x ^ 6 * (1 - x) ^ 3 +
      (194600453764372184798766413 / 28238270453484748800000000 : ℝ) * x ^ 7 * (1 - x) ^ 2 +
      (35615135167804612631087204022749 / 20774330807219659997184000000000 : ℝ) * x ^ 8 * (1 - x) ^ 1 +
      (1848029916010266807106866243821 / 9694687710035841332019200000000 : ℝ) * x ^ 9 * (1 - x) ^ 0 := by dsimp [x]; unfold smallPoly; ring
  have hb : 0 ≤ smallPoly s (7 / 8 + s / 2) - 107 / 100 := by rw [he]; positivity
  have hl := smallPoly_lower (s := s) (c := 7 / 8 + s / 2) (by linarith) hhi (by positivity)
  linarith


theorem lowerPoly_le_exp {q u : ℝ} (hq : 0 < q) (hu : 0 ≤ u)
    (huq : u ≤ 3 / (2 * q)) : lowerPoly (q ^ 4) u ≤ Real.exp (-(q ^ 4 * u ^ 4)) := by
  have hqu0 : 0 ≤ q * u := mul_nonneg hq.le hu
  have hqu : q * u ≤ 3 / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * q)).mp huq
    linarith
  have hp := pow_le_pow_left₀ hqu0 hqu 4
  have hx : q ^ 4 * u ^ 4 ≤ 8 := by rw [← mul_pow]; norm_num at hp; linarith
  exact poly_le_exp hx

theorem large_moments {s q : ℝ} (hq : 3 ≤ q) (he : q ^ 4 = (72 / 55 : ℝ) * s) :
    (16 / 9 : ℝ) ≤ q * I0 s ∧ (9 / 16 : ℝ) ≤ q ^ 3 * I2 s := by
  have hq0 : 0 < q := by linarith
  have hqne : q ≠ 0 := ne_of_gt hq0
  have hr0 : 0 ≤ 3 / (2 * q) := by positivity
  have hr : 3 / (2 * q) ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * q)).mpr
    linarith
  have h0 := intervalIntegral.integral_mono_on (μ := volume) hr0
    (f := fun u => lowerPoly (q ^ 4) u)
    (g := fun u => Real.exp (-(q ^ 4 * u ^ 4)))
    (by apply Continuous.intervalIntegrable; unfold lowerPoly; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)
    (fun u hu => lowerPoly_le_exp hq0 hu.1 hu.2)
  have h2 := intervalIntegral.integral_mono_on (μ := volume) hr0
    (f := fun u => u ^ 2 * lowerPoly (q ^ 4) u)
    (g := fun u => u ^ 2 * Real.exp (-(q ^ 4 * u ^ 4)))
    (by apply Continuous.intervalIntegrable; unfold lowerPoly; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)
    (fun u hu => mul_le_mul_of_nonneg_left (lowerPoly_le_exp hq0 hu.1 hu.2) (sq_nonneg u))
  have h0' := intervalIntegral.integral_mono_interval (μ := volume) (f := fun u =>
    Real.exp (-(q ^ 4 * u ^ 4))) (le_refl (0 : ℝ)) hr0 hr
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (by apply Continuous.intervalIntegrable; fun_prop)
  have h2' := intervalIntegral.integral_mono_interval (μ := volume) (f := fun u =>
    u ^ 2 * Real.exp (-(q ^ 4 * u ^ 4))) (le_refl (0 : ℝ)) hr0 hr
    (Filter.Eventually.of_forall fun u => by positivity)
    (by apply Continuous.intervalIntegrable; fun_prop)
  have hp0 : q * (2 * ∫ u in (0 : ℝ)..(3 / (2 * q)), lowerPoly (q ^ 4) u) =
      225905026947304037829729 / 126999708051997039001600 := by
    rw [lowerPoly_integral]
    field_simp
    <;> ring
  have hp2 : q ^ 3 * (2 * ∫ u in (0 : ℝ)..(3 / (2 * q)), u ^ 2 * lowerPoly (q ^ 4) u) =
      851895246352159436870691 / 1503292908704987013447680 := by
    rw [lowerPoly_weighted_integral]
    field_simp
    <;> ring
  constructor
  · have h := mul_le_mul_of_nonneg_left (h0.trans h0') hq0.le
    unfold I0
    rw [← he]
    nlinarith
  · have h := mul_le_mul_of_nonneg_left (h2.trans h2') (pow_nonneg hq0.le 3)
    unfold I2
    rw [← he]
    nlinarith

theorem phi_large_of_root {s q : ℝ} (hq : 3 ≤ q)
    (he : q ^ 4 = (72 / 55 : ℝ) * s) :
    (107 / 100 : ℝ) ≤ I0 s + (3 * s / 8) * I2 s := by
  have hq0 : 0 < q := by linarith
  obtain ⟨h0, h2⟩ := large_moments hq he
  have hs : s = (55 / 72 : ℝ) * q ^ 4 := by linarith
  have hquad : (107 / 100 : ℝ) * q ≤ 16 / 9 + (165 / 1024 : ℝ) * q ^ 2 := by
    nlinarith [sq_nonneg (q - (13696 / 4125 : ℝ))]
  have hm := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (55 / 192 : ℝ) * q ^ 2 by positivity)
  have hm' : (165 / 1024 : ℝ) * q ^ 2 ≤ q * (3 * s / 8) * I2 s := by
    calc
      _ ≤ (55 / 192 : ℝ) * q ^ 2 * (q ^ 3 * I2 s) := by nlinarith [hm]
      _ = _ := by rw [hs]; ring
  apply (mul_le_mul_iff_right₀ hq0).mp
  nlinarith

theorem phi_large {s : ℝ} (hs : 62 ≤ s) :
    (107 / 100 : ℝ) ≤ I0 s + (3 * s / 8) * I2 s := by
  let r := Real.sqrt ((72 / 55 : ℝ) * s)
  let q := Real.sqrt r
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = (72 / 55 : ℝ) * s := Real.sq_sqrt (by linarith)
  have hq2 : q ^ 2 = r := Real.sq_sqrt hr0
  have hr9 : 9 ≤ r := by nlinarith
  have hq : 3 ≤ q := by nlinarith
  apply phi_large_of_root hq
  nlinarith [sq_nonneg (q ^ 2 - r)]

theorem phi0 {s : ℝ} (hs : 8 ≤ s) :
    (107 / 100 : ℝ) ≤ I0 s + (3 * s / 8) * I2 s := by
  by_cases h : s ≤ 62
  · exact phi0_small (by simpa using hs) h
  · exact phi_large (le_of_not_ge h)

theorem phi1 {s : ℝ} (hs : 5 / 4 ≤ s) :
    (107 / 100 : ℝ) ≤ I0 s + (5 / 8 + s / 2) * I2 s := by
  by_cases h : s ≤ 62
  · exact phi1_small hs h
  · have hm := mul_nonneg (show 0 ≤ (5 / 8 : ℝ) + s / 8 by linarith) (I2_nonneg s)
    nlinarith [phi_large (le_of_not_ge h)]

theorem phi2 {s : ℝ} (hs : 0 ≤ s) :
    (107 / 100 : ℝ) ≤ I0 s + (7 / 8 + s / 2) * I2 s := by
  by_cases h : s ≤ 62
  · exact phi2_small (by simpa using hs) h
  · have hm := mul_nonneg (show 0 ≤ (7 / 8 : ℝ) + s / 8 by positivity) (I2_nonneg s)
    nlinarith [phi_large (le_of_not_ge h)]

end WideWindowIntegral


set_option autoImplicit false
set_option maxHeartbeats 2000000
open MeasureTheory Set Finset
open scoped BigOperators Interval

namespace WideWindowNegative

noncomputable def ratio (a : ℕ) : ℝ :=
  4 * (a + 1) * ∫ u in (0 : ℝ)..(1 / 2),
    ∫ z in (3 * u ^ 2 / 4)..(1 / 2), (1 - 4 * z ^ 2) ^ a

theorem kernel_expansion (a : ℕ) (z : ℝ) :
    (1 - 4 * z ^ 2) ^ a =
      ∑ k ∈ range (a + 1), (-4 : ℝ) ^ k * a.choose k * z ^ (2 * k) := by
  have h := add_pow ((-4 : ℝ) * z ^ 2) 1 a
  convert h using 1
  · congr 1
    ring
  · apply sum_congr rfl
    intro k _
    simp only [one_pow, mul_one, mul_pow, ← pow_mul]
    ring

theorem kernel_integral (a : ℕ) (u : ℝ) :
    (∫ z in (3 * u ^ 2 / 4)..(1 / 2), (1 - 4 * z ^ 2) ^ a) =
      ∑ k ∈ range (a + 1), (-4 : ℝ) ^ k * a.choose k *
        (((1 / 2 : ℝ) ^ (2 * k + 1) - (3 * u ^ 2 / 4) ^ (2 * k + 1)) / (2 * k + 1)) := by
  simp_rw [kernel_expansion]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_cast
  · intro k _
    apply Continuous.intervalIntegrable
    fun_prop

theorem integral_tail_monomial (k : ℕ) :
    (∫ u in (0 : ℝ)..(1 / 2), (3 * u ^ 2 / 4) ^ (2 * k + 1)) =
      (3 / 4 : ℝ) ^ (2 * k + 1) *
        ((1 / 2 : ℝ) ^ (4 * k + 3) / (4 * k + 3)) := by
  have he (u : ℝ) : (3 * u ^ 2 / 4) ^ (2 * k + 1) =
      (3 / 4 : ℝ) ^ (2 * k + 1) * u ^ (4 * k + 2) := by
    rw [div_pow, mul_pow, ← pow_mul, show 2 * (2 * k + 1) = 4 * k + 2 by omega]
    simp only [div_pow]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  rw [show 4 * k + 2 + 1 = 4 * k + 3 by omega]
  norm_num
  ring

theorem ratio_exact (a : ℕ) : ratio a =
    4 * (a + 1) * ∑ k ∈ range (a + 1), (-4 : ℝ) ^ k * a.choose k *
      (((1 / 2 : ℝ) ^ (2 * k + 1) / 2 -
        (3 / 4 : ℝ) ^ (2 * k + 1) * ((1 / 2 : ℝ) ^ (4 * k + 3) / (4 * k + 3))) /
        (2 * k + 1)) := by
  unfold ratio
  simp_rw [kernel_integral]
  rw [intervalIntegral.integral_finsetSum]
  · congr 1
    apply sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
      intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop), integral_tail_monomial]
    simp [intervalIntegral.integral_const]
    ring_nf
    simp
  · intro k _
    apply Continuous.intervalIntegrable
    fun_prop

theorem small_ratio {a : ℕ} (ha : 2 ≤ a) (ha16 : a < 16) :
    (107 / 100 : ℝ) ≤ ratio a := by
  rw [ratio_exact]
  interval_cases a <;> norm_num [Finset.sum_range_succ, Nat.choose]

theorem inner_continuous (a : ℕ) :
    Continuous (fun u : ℝ => ∫ z in (3 * u ^ 2 / 4)..(1 / 2), (1 - 4 * z ^ 2) ^ a) := by
  simp_rw [kernel_integral]
  fun_prop

theorem inner_nonneg (a : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 2)) :
    0 ≤ ∫ z in (3 * u ^ 2 / 4)..(1 / 2), (1 - 4 * z ^ 2) ^ a := by
  have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith [hu.1, hu.2]
  apply intervalIntegral.integral_nonneg (by linarith)
  intro z hz
  have hz0 : 0 ≤ z := by nlinarith [sq_nonneg u, hz.1]
  have hz2 : z ^ 2 ≤ 1 / 4 := by nlinarith [hz.2]
  exact pow_nonneg (by linarith) a

theorem inner_tail_lower (a : ℕ) {q u : ℝ} (hq : 2 ≤ q) (ha : q ^ 4 = (a : ℝ))
    (hu : u ∈ Icc (0 : ℝ) (4 / (5 * q))) :
    1 / (3 * q ^ 2) - 3 * u ^ 2 / 4 + (9 / 16 : ℝ) * q ^ 4 * u ^ 6 ≤
      ∫ z in (3 * u ^ 2 / 4)..(1 / 2), (1 - 4 * z ^ 2) ^ a := by
  have hq0 : 0 < q := by linarith
  have hqne : q ≠ 0 := ne_of_gt hq0
  have hq2 : 0 < q ^ 2 := by positivity
  have hqu : u * q ≤ 4 / 5 := by
    have h := (le_div_iff₀ (by positivity : 0 < 5 * q)).mp hu.2
    linarith
  have hqu0 : 0 ≤ u * q := mul_nonneg hu.1 hq0.le
  have hu2 : 3 * u ^ 2 / 4 ≤ 1 / (2 * q ^ 2) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * q ^ 2)).mpr
    have h := pow_le_pow_left₀ hqu0 hqu 2
    nlinarith
  have hr : 1 / (2 * q ^ 2) ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * q ^ 2)).mpr
    nlinarith
  have hp := intervalIntegral.integral_mono_on (μ := volume) hu2
    (f := fun z => 1 - 4 * (a : ℝ) * z ^ 2)
    (g := fun z => (1 - 4 * z ^ 2) ^ a)
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop) (fun z hz => by
      have hz0 : 0 ≤ z := by nlinarith [sq_nonneg u, hz.1]
      have hz1 : z ≤ 1 / 2 := hz.2.trans hr
      have hz2 : z ^ 2 ≤ 1 / 4 := by nlinarith
      have h := one_add_mul_le_pow (a := -4 * z ^ 2) (by linarith) a
      have he : 1 + (-4 * z ^ 2) = 1 - 4 * z ^ 2 := by ring
      rw [he] at h
      nlinarith)
  have hp' := intervalIntegral.integral_mono_interval (μ := volume)
    (f := fun z => (1 - 4 * z ^ 2) ^ a) (le_refl (3 * u ^ 2 / 4)) hu2 hr
    (MeasureTheory.ae_restrict_mem measurableSet_Ioc |>.mono fun z hz => by
      have hz0 : 0 ≤ z := by nlinarith [sq_nonneg u, hz.1.le]
      have hz2 : z ^ 2 ≤ 1 / 4 := by nlinarith [hz.2]
      exact pow_nonneg (by linarith) a)
    (by apply Continuous.intervalIntegrable; fun_prop)
  have he : (∫ z in (3 * u ^ 2 / 4)..(1 / (2 * q ^ 2)), 1 - 4 * (a : ℝ) * z ^ 2) =
      1 / (3 * q ^ 2) - 3 * u ^ 2 / 4 + (9 / 16 : ℝ) * q ^ 4 * u ^ 6 := by
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one,
      intervalIntegral.integral_const_mul, integral_pow]
    rw [← ha]
    norm_num
    field_simp
    <;> ring
  rw [← he]
  exact hp.trans hp'

theorem ratio_tail_of_root (a : ℕ) {q : ℝ} (hq : 2 ≤ q) (ha : q ^ 4 = (a : ℝ)) :
    (6 / 5 : ℝ) ≤ ratio a := by
  have hq0 : 0 < q := by linarith
  have hqne : q ≠ 0 := ne_of_gt hq0
  have hr0 : 0 ≤ 4 / (5 * q) := by positivity
  have hr : 4 / (5 * q) ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 5 * q)).mpr
    linarith
  have h := intervalIntegral.integral_mono_on (μ := volume) hr0
    (f := fun u => 1 / (3 * q ^ 2) - 3 * u ^ 2 / 4 + (9 / 16 : ℝ) * q ^ 4 * u ^ 6)
    (g := fun u => ∫ z in (3 * u ^ 2 / 4)..(1 / 2), (1 - 4 * z ^ 2) ^ a)
    (by apply Continuous.intervalIntegrable; fun_prop)
    ((inner_continuous a).intervalIntegrable ..)
    (fun u hu => inner_tail_lower a hq ha hu)
  have h' := intervalIntegral.integral_mono_interval (μ := volume)
    (f := fun u => ∫ z in (3 * u ^ 2 / 4)..(1 / 2), (1 - 4 * z ^ 2) ^ a)
    (le_refl (0 : ℝ)) hr0 hr
    (MeasureTheory.ae_restrict_mem measurableSet_Ioc |>.mono fun u hu =>
      inner_nonneg a ⟨hu.1.le, hu.2⟩)
    ((inner_continuous a).intervalIntegrable ..)
  have he : q ^ 3 * (∫ u in (0 : ℝ)..(4 / (5 * q)),
      1 / (3 * q ^ 2) - 3 * u ^ 2 / 4 + (9 / 16 : ℝ) * q ^ 4 * u ^ 6) =
      255148 / 1640625 := by
    simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
      [intervalIntegral.integral_add, intervalIntegral.integral_sub,
        intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
        integral_pow, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
    field_simp
    <;> ring
  have hm := mul_le_mul_of_nonneg_left (h.trans h') (show 0 ≤ q ^ 3 by positivity)
  rw [he] at hm
  have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ 4 * ((a : ℝ) + 1) by positivity)
  have hqpow : 2 * q ^ 3 ≤ q ^ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ q ^ 3 by positivity)]
  apply (mul_le_mul_iff_right₀ (show 0 < q ^ 3 by positivity)).mp
  unfold ratio
  nlinarith

theorem ratio_tail {a : ℕ} (ha : 16 ≤ a) : (6 / 5 : ℝ) ≤ ratio a := by
  let r := Real.sqrt (a : ℝ)
  let q := Real.sqrt r
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = (a : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a)
  have hq2 : q ^ 2 = r := Real.sq_sqrt hr0
  have ha' : (16 : ℝ) ≤ a := by exact_mod_cast ha
  have hr4 : 4 ≤ r := by nlinarith
  have hq : 2 ≤ q := by nlinarith
  apply ratio_tail_of_root a hq
  nlinarith [sq_nonneg (q ^ 2 - r)]

theorem ratio_lower {a : ℕ} (ha : 2 ≤ a) : (107 / 100 : ℝ) ≤ ratio a := by
  by_cases h : a < 16
  · exact small_ratio ha h
  · have := ratio_tail (Nat.le_of_not_gt h)
    linarith

end WideWindowNegative



set_option autoImplicit false
set_option maxHeartbeats 2000000
open MeasureTheory Set
open scoped Interval

namespace WideWindowType

noncomputable def rho (b e : ℕ) (z : ℝ) : ℝ :=
  (1 - 2 * z) ^ b * (1 + 2 * z) ^ (b + e)

noncomputable def dpart (b e : ℕ) (z : ℝ) : ℝ :=
  2 * b * (1 - 2 * z) ^ (b - 1) * (1 + 2 * z) ^ (b + e)

noncomputable def upper (e : ℕ) (u : ℝ) : ℝ := 3 * u ^ 2 / (4 * ((e : ℝ) + 1))
noncomputable def lower (e : ℕ) (u : ℝ) : ℝ := 3 * u ^ 2 / (4 * ((e : ℝ) + 2))
noncomputable def sigma (b e : ℕ) : ℝ := (2 * (b : ℝ) + e) / ((e : ℝ) + 1) ^ 2
noncomputable def coeff (b e : ℕ) : ℝ :=
  (e : ℝ) / ((e : ℝ) + 1) + b / (((e : ℝ) + 1) * ((e : ℝ) + 2))

noncomputable def windowTerm (b e : ℕ) (u : ℝ) : ℝ :=
  rho b e (upper e u) + ∫ z in (lower e u)..(upper e u), dpart b e z

noncomputable def windowRatio (b e : ℕ) : ℝ :=
  2 * ∫ u in (0 : ℝ)..(1 / 2), windowTerm b e u

theorem dpart_mul (b e : ℕ) (z : ℝ) :
    dpart b e z * (1 - 2 * z) = 2 * b * rho b e z := by
  cases b with
  | zero => simp [dpart, rho]
  | succ b => simp only [dpart, rho, Nat.add_sub_cancel, pow_succ]; ring

theorem window_bounds (e : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 2)) :
    0 ≤ lower e u ∧ lower e u ≤ upper e u ∧ upper e u ≤ 3 / 16 := by
  have he : 0 ≤ (e : ℝ) := Nat.cast_nonneg e
  have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith [hu.1, hu.2]
  unfold lower upper
  refine ⟨by positivity, ?_, ?_⟩
  · apply div_le_div_of_nonneg_left (by positivity : 0 ≤ 3 * u ^ 2) (by positivity)
    linarith
  · apply (div_le_iff₀ (by positivity : 0 < 4 * ((e : ℝ) + 1))).mpr
    nlinarith

theorem continuous_windowTerm (b e : ℕ) : Continuous (windowTerm b e) := by
  have hd : Continuous (dpart b e) := by unfold dpart; fun_prop
  have hp := intervalIntegral.continuous_primitive (μ := volume)
    (fun x y => hd.intervalIntegrable x y) (0 : ℝ)
  have hw (u : ℝ) : windowTerm b e u = rho b e (upper e u) +
      ((∫ z in (0 : ℝ)..(upper e u), dpart b e z) -
        ∫ z in (0 : ℝ)..(lower e u), dpart b e z) := by
    unfold windowTerm
    congr 1
    symm
    exact intervalIntegral.integral_interval_sub_left (hd.intervalIntegrable ..) (hd.intervalIntegrable ..)
  simp_rw [funext hw]
  apply Continuous.add
  · unfold rho upper
    fun_prop
  · exact (hp.comp (by unfold upper; fun_prop)).sub
      (hp.comp (by unfold lower; fun_prop))

theorem exp_lower_base {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 9 / 64) :
    Real.exp (-((64 / 55 : ℝ) * y)) ≤ 1 - y := by
  have hp : 0 < 1 - y := by linarith
  have hl := Real.one_sub_inv_le_log_of_pos hp
  have he : 1 - (1 - y)⁻¹ = -y / (1 - y) := by
    field_simp
    <;> ring
  rw [he] at hl
  have hm : -((64 / 55 : ℝ) * y) ≤ -y / (1 - y) := by
    apply (le_div_iff₀ hp).mpr
    nlinarith [mul_nonneg hy0 (show 0 ≤ 9 - 64 * y by linarith)]
  have h := Real.exp_le_exp.mpr (hm.trans hl)
  simpa only [Real.exp_log hp] using h

theorem rho_lower (b e : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 3 / 16) :
    Real.exp (-((256 / 55 : ℝ) * b * z ^ 2)) * (1 + 2 * e * z) ≤
      (1 - 2 * z) ^ b * (1 + 2 * z) ^ (b + e) := by
  have hz2 : 4 * z ^ 2 ≤ 9 / 64 := by nlinarith
  have hp := pow_le_pow_left₀ (Real.exp_pos _).le
    (exp_lower_base (by positivity : 0 ≤ 4 * z ^ 2) hz2) b
  rw [← Real.exp_nat_mul] at hp
  have hp' : Real.exp (-((256 / 55 : ℝ) * b * z ^ 2)) ≤ (1 - 4 * z ^ 2) ^ b := by
    convert hp using 1 <;> congr 1 <;> ring
  have he := one_add_mul_le_pow (a := 2 * z) (by linarith) e
  have he' : 1 + 2 * (e : ℝ) * z ≤ (1 + 2 * z) ^ e := by nlinarith
  have h := mul_le_mul hp' he' (by positivity)
    (pow_nonneg (by nlinarith : 0 ≤ 1 - 4 * z ^ 2) b)
  have hf : (1 - 2 * z) ^ b * (1 + 2 * z) ^ (b + e) =
      (1 - 4 * z ^ 2) ^ b * (1 + 2 * z) ^ e := by
    rw [pow_add, ← mul_assoc, ← mul_pow]
    congr 2
    ring
  rw [hf]
  exact h

theorem exponent_bound (b e : ℕ) {u z : ℝ} (hz : 0 ≤ z) (hzU : z ≤ upper e u) :
    (256 / 55 : ℝ) * b * z ^ 2 ≤ (72 / 55 : ℝ) * sigma b e * u ^ 4 := by
  have hb : 0 ≤ (b : ℝ) := Nat.cast_nonneg b
  have he : 0 ≤ (e : ℝ) := Nat.cast_nonneg e
  have hE : 0 < (e : ℝ) + 1 := by positivity
  have hzu : z * (4 * ((e : ℝ) + 1)) ≤ 3 * u ^ 2 := by
    exact (le_div_iff₀ (by positivity)).mp hzU
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ z * (4 * ((e : ℝ) + 1))) hzu 2
  have hm := mul_le_mul_of_nonneg_left hsq hb
  unfold sigma
  rw [show (72 / 55 : ℝ) * ((2 * b + e) / ((e : ℝ) + 1) ^ 2) * u ^ 4 =
      ((72 / 55 : ℝ) * (2 * b + e) * u ^ 4) / ((e : ℝ) + 1) ^ 2 by ring]
  apply (le_div_iff₀ (pow_pos hE 2)).mpr
  nlinarith [mul_nonneg hb (by positivity : 0 ≤ u ^ 4), mul_nonneg he (by positivity : 0 ≤ u ^ 4)]

theorem rho_uniform (b e : ℕ) {u z : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 2))
    (hz : 0 ≤ z) (hzU : z ≤ upper e u) :
    Real.exp (-((72 / 55 : ℝ) * sigma b e * u ^ 4)) * (1 + 2 * e * z) ≤ rho b e z := by
  have h1 := rho_lower b e hz (hzU.trans (window_bounds e hu).2.2)
  have h2 := Real.exp_le_exp.mpr (neg_le_neg (exponent_bound b e hz hzU))
  have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 1 + 2 * (e : ℝ) * z by positivity)
  exact h3.trans h1

theorem rho_uniform_simple (b e : ℕ) {u z : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 2))
    (hz : 0 ≤ z) (hzU : z ≤ upper e u) :
    Real.exp (-((72 / 55 : ℝ) * sigma b e * u ^ 4)) ≤ rho b e z := by
  have h := rho_uniform b e hu hz hzU
  have hm := mul_nonneg (Real.exp_pos (-((72 / 55 : ℝ) * sigma b e * u ^ 4))).le
    (show 0 ≤ 2 * (e : ℝ) * z by positivity)
  nlinarith

theorem dpart_uniform (b e : ℕ) {u z : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 2))
    (hz : 0 ≤ z) (hzU : z ≤ upper e u) :
    2 * b * Real.exp (-((72 / 55 : ℝ) * sigma b e * u ^ 4)) ≤ dpart b e z := by
  have hz8 := hzU.trans (window_bounds e hu).2.2
  have hd : 0 ≤ dpart b e z := by
    unfold dpart
    exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (by linarith) _))
      (pow_nonneg (by positivity) _)
  have h := mul_le_mul_of_nonneg_left (rho_uniform_simple b e hu hz hzU)
    (show 0 ≤ 2 * (b : ℝ) by positivity)
  have he := dpart_mul b e z
  nlinarith [mul_nonneg hd hz]

theorem coefficient_identity (b e : ℕ) (u : ℝ) :
    2 * e * upper e u + 2 * b * (upper e u - lower e u) = (3 / 2 : ℝ) * coeff b e * u ^ 2 := by
  have he : 0 ≤ (e : ℝ) := Nat.cast_nonneg e
  have h1 : (e : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (e : ℝ) + 2 ≠ 0 := by positivity
  unfold upper lower coeff
  field_simp
  <;> ring

theorem windowTerm_lower (b e : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 2)) :
    Real.exp (-((72 / 55 : ℝ) * sigma b e * u ^ 4)) * (1 + (3 / 2 : ℝ) * coeff b e * u ^ 2) ≤
      windowTerm b e u := by
  have hb := window_bounds e hu
  have hp := rho_uniform b e hu (hb.1.trans hb.2.1) (le_refl (upper e u))
  have hi := intervalIntegral.integral_mono_on (μ := volume) hb.2.1
    (f := fun _ => 2 * b * Real.exp (-((72 / 55 : ℝ) * sigma b e * u ^ 4)))
    (g := dpart b e) (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; unfold dpart; fun_prop)
    (fun z hz => dpart_uniform b e hu (hb.1.trans hz.1) hz.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  unfold windowTerm
  calc
    _ = Real.exp (-((72 / 55 : ℝ) * sigma b e * u ^ 4)) * (1 + 2 * e * upper e u) +
        (upper e u - lower e u) * (2 * b * Real.exp (-((72 / 55 : ℝ) * sigma b e * u ^ 4))) := by
      rw [← coefficient_identity]
      ring
    _ ≤ _ := add_le_add hp hi

theorem windowRatio_lower (b e : ℕ) :
    WideWindowIntegral.I0 (sigma b e) + (3 / 2 : ℝ) * coeff b e * WideWindowIntegral.I2 (sigma b e) ≤ windowRatio b e := by
  have h := intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := 1 / 2)
    (f := fun u => Real.exp (-((72 / 55 : ℝ) * sigma b e * u ^ 4)) * (1 + (3 / 2 : ℝ) * coeff b e * u ^ 2))
    (g := windowTerm b e) (by norm_num) (by apply Continuous.intervalIntegrable; fun_prop)
    ((continuous_windowTerm b e).intervalIntegrable ..) (fun u hu => windowTerm_lower b e hu)
  have he (u : ℝ) : Real.exp (-((72 / 55 : ℝ) * sigma b e * u ^ 4)) * (1 + (3 / 2 : ℝ) * coeff b e * u ^ 2) =
      Real.exp (-((72 / 55 : ℝ) * sigma b e * u ^ 4)) +
        ((3 / 2 : ℝ) * coeff b e) * (u ^ 2 * Real.exp (-((72 / 55 : ℝ) * sigma b e * u ^ 4))) := by ring
  simp_rw [he] at h
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul] at h
  unfold windowRatio WideWindowIntegral.I0 WideWindowIntegral.I2
  linarith

theorem coeff_lower (b e : ℕ) (he : 2 ≤ e) :
    (7 / 12 : ℝ) + sigma b e / 3 ≤ coeff b e := by
  have he' : (2 : ℝ) ≤ e := by exact_mod_cast he
  have h1 : (e : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (e : ℝ) + 2 ≠ 0 := by positivity
  have hh : coeff b e - (7 / 12 + sigma b e / 3) =
      (4 * b * ((e : ℝ) - 1) + (e + 2) * (5 * e ^ 2 - 6 * e - 7)) /
        (12 * (e + 1) ^ 2 * (e + 2)) := by
    unfold coeff sigma
    field_simp
    <;> ring
  apply sub_nonneg.mp
  rw [hh]
  have hp : 0 ≤ 5 * (e : ℝ) ^ 2 - 6 * e - 7 := by
    nlinarith [sq_nonneg ((e : ℝ) - 2)]
  have he1 : 0 ≤ (e : ℝ) - 1 := by linarith
  positivity

theorem windowRatio_big_excess (b e : ℕ) (he : 2 ≤ e) :
    (107 / 100 : ℝ) ≤ windowRatio b e := by
  have hs : 0 ≤ sigma b e := by unfold sigma; positivity
  have h := WideWindowIntegral.phi2 hs
  have hc : 7 / 8 + sigma b e / 2 ≤ (3 / 2 : ℝ) * coeff b e := by
    linarith [coeff_lower b e he]
  have hm := mul_le_mul_of_nonneg_right hc (WideWindowIntegral.I2_nonneg (sigma b e))
  linarith [windowRatio_lower b e]

theorem windowRatio_excess_one (b : ℕ) (hb : 2 ≤ b) :
    (107 / 100 : ℝ) ≤ windowRatio b 1 := by
  have hs : 5 / 4 ≤ sigma b 1 := by
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb
    norm_num [sigma]
    linarith
  have hc : (3 / 2 : ℝ) * coeff b 1 = 5 / 8 + sigma b 1 / 2 := by
    norm_num [coeff, sigma]
    ring
  have h := WideWindowIntegral.phi1 hs
  have hl := windowRatio_lower b 1
  rw [hc] at hl
  exact h.trans hl

theorem windowRatio_balanced_large (b : ℕ) (hb : 4 ≤ b) :
    (107 / 100 : ℝ) ≤ windowRatio b 0 := by
  have hs : 8 ≤ sigma b 0 := by
    have : (4 : ℝ) ≤ b := by exact_mod_cast hb
    norm_num [sigma]
    linarith
  have hc : (3 / 2 : ℝ) * coeff b 0 = 3 * sigma b 0 / 8 := by
    norm_num [coeff, sigma]
    ring
  have h := WideWindowIntegral.phi0 hs
  have hl := windowRatio_lower b 0
  rw [hc] at hl
  exact h.trans hl


theorem windowTerm_two_one (u : ℝ) : windowTerm 1 1 u =
      (1 / 1 : ℝ) * u ^ 0 +
      (1 / 1 : ℝ) * u ^ 2 +
      (-1 / 4 : ℝ) * u ^ 4 +
      (-31 / 96 : ℝ) * u ^ 6 := by
  have hd (z : ℝ) : dpart 1 1 z =
      (2 / 1 : ℝ) * z ^ 0 +
      (8 / 1 : ℝ) * z ^ 1 +
      (8 / 1 : ℝ) * z ^ 2 := by norm_num [dpart]; ring
  unfold windowTerm
  simp_rw [hd]
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow]
  norm_num [rho, upper, lower]
  ring

theorem windowRatio_two_one : windowRatio 1 1 = (232133 / 215040 : ℝ) := by
  unfold windowRatio
  simp_rw [windowTerm_two_one]
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow]
  norm_num


theorem windowTerm_two_two (u : ℝ) : windowTerm 2 0 u =
      (1 / 1 : ℝ) * u ^ 0 +
      (3 / 2 : ℝ) * u ^ 2 +
      (-45 / 16 : ℝ) * u ^ 4 +
      (-63 / 32 : ℝ) * u ^ 6 +
      (1377 / 512 : ℝ) * u ^ 8 := by
  have hd (z : ℝ) : dpart 2 0 z =
      (4 / 1 : ℝ) * z ^ 0 +
      (8 / 1 : ℝ) * z ^ 1 +
      (-16 / 1 : ℝ) * z ^ 2 +
      (-32 / 1 : ℝ) * z ^ 3 := by norm_num [dpart]; ring
  unfold windowTerm
  simp_rw [hd]
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow]
  norm_num [rho, upper, lower]
  ring

theorem windowRatio_two_two : windowRatio 2 0 = (142425 / 131072 : ℝ) := by
  unfold windowRatio
  simp_rw [windowTerm_two_two]
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow]
  norm_num


theorem windowTerm_three_three (u : ℝ) : windowTerm 3 0 u =
      (1 / 1 : ℝ) * u ^ 0 +
      (9 / 4 : ℝ) * u ^ 2 +
      (-135 / 32 : ℝ) * u ^ 4 +
      (-189 / 32 : ℝ) * u ^ 6 +
      (4131 / 512 : ℝ) * u ^ 8 +
      (22599 / 5120 : ℝ) * u ^ 10 +
      (-47385 / 8192 : ℝ) * u ^ 12 := by
  have hd (z : ℝ) : dpart 3 0 z =
      (6 / 1 : ℝ) * z ^ 0 +
      (12 / 1 : ℝ) * z ^ 1 +
      (-48 / 1 : ℝ) * z ^ 2 +
      (-96 / 1 : ℝ) * z ^ 3 +
      (96 / 1 : ℝ) * z ^ 4 +
      (192 / 1 : ℝ) * z ^ 5 := by norm_num [dpart]; ring
  unfold windowTerm
  simp_rw [hd]
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow]
  norm_num [rho, upper, lower]
  ring

theorem windowRatio_three_three : windowRatio 3 0 = (2076858053 / 1845493760 : ℝ) := by
  unfold windowRatio
  simp_rw [windowTerm_three_three]
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow]
  norm_num


theorem windowRatio_bound (b e : ℕ) (ha : 2 ≤ b + e) :
    (107 / 100 : ℝ) ≤ windowRatio b e := by
  by_cases he0 : e = 0
  · subst e
    by_cases hb2 : b = 2
    · subst b
      rw [windowRatio_two_two]
      norm_num
    by_cases hb3 : b = 3
    · subst b
      rw [windowRatio_three_three]
      norm_num
    exact windowRatio_balanced_large b (by omega)
  · by_cases he1 : e = 1
    · subst e
      by_cases hb1 : b = 1
      · subst b
        rw [windowRatio_two_one]
        norm_num
      exact windowRatio_excess_one b (by omega)
    · exact windowRatio_big_excess b e (by omega)

end WideWindowType


set_option autoImplicit false
open MeasureTheory Set
open scoped Interval

namespace WindowMass

noncomputable def mass (a b : ℕ) (L U : ℝ) : ℝ :=
  L ^ b * (1 - L) ^ a + ∫ t in L..U, (b : ℝ) * t ^ (b - 1) * (1 - t) ^ a

noncomputable def density (a b : ℕ) (z : ℝ) : ℝ :=
  2 * b * (1 - 2 * z) ^ (b - 1) * (1 + 2 * z) ^ a

theorem scaled_initial (a b : ℕ) (z : ℝ) :
    (2 : ℝ) ^ (a + b) * ((1 / 2 - z) ^ b * (1 - (1 / 2 - z)) ^ a) =
      (1 - 2 * z) ^ b * (1 + 2 * z) ^ a := by
  have h1 : 2 * (1 / 2 - z) = 1 - 2 * z := by ring
  have h2 : 2 * (1 - (1 / 2 - z)) = 1 + 2 * z := by ring
  rw [← h1, ← h2, mul_pow, mul_pow, pow_add]
  ring

theorem scaled_density (a b : ℕ) (z : ℝ) :
    (2 : ℝ) ^ (a + b) * ((b : ℝ) * (1 / 2 - z) ^ (b - 1) * (1 - (1 / 2 - z)) ^ a) =
      density a b z := by
  cases b with
  | zero => simp [density]
  | succ b =>
    have h1 : (1 / 2 : ℝ) - z = (1 - 2 * z) / 2 := by ring
    have h2 : (1 : ℝ) - (1 / 2 - z) = (1 + 2 * z) / 2 := by ring
    rw [h2, h1]
    simp only [density, Nat.add_sub_cancel, div_pow, pow_add, pow_succ, Nat.cast_add,
      Nat.cast_one]
    field_simp
    <;> ring

theorem scaled_mass (a b : ℕ) (L U : ℝ) :
    (2 : ℝ) ^ (a + b) * mass a b (1 / 2 - U) (1 / 2 - L) =
      (1 - 2 * U) ^ b * (1 + 2 * U) ^ a + ∫ z in L..U, density a b z := by
  unfold mass
  rw [mul_add, scaled_initial, ← intervalIntegral.integral_const_mul]
  have h := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ => (2 : ℝ) ^ (a + b) * ((b : ℝ) * t ^ (b - 1) * (1 - t) ^ a))
    (a := L) (b := U) (1 / 2)
  rw [← h]
  simp_rw [scaled_density]


end WindowMass


set_option autoImplicit false
set_option maxHeartbeats 2000000
open MeasureTheory Set
open scoped Interval
namespace WideWindowMass
open WindowMass (mass density scaled_mass)

noncomputable def left (e : ℤ) (u : ℝ) : ℝ :=
  if e < 0 then 0 else 1 / 2 - 3 * u ^ 2 / (4 * (e : ℝ) + 4)

noncomputable def right (e : ℤ) (u : ℝ) : ℝ :=
  1 / 2 - 3 * u ^ 2 / (4 * (e : ℝ) + 8)

noncomputable def averageMass (a b : ℕ) : ℝ :=
  2 * ∫ u in (0 : ℝ)..(1 / 2), mass a b (left ((a : ℤ) - b) u) (right ((a : ℤ) - b) u)

theorem windows_nonneg (e : ℕ) (u : ℝ) :
    left (e : ℤ) u = 1 / 2 - WideWindowType.upper e u ∧
      right (e : ℤ) u = 1 / 2 - WideWindowType.lower e u := by
  simp only [left, right, Int.natCast_nonneg, not_lt.mpr, if_false, Int.cast_natCast,
    WideWindowType.upper, WideWindowType.lower]
  constructor <;> congr 2 <;> ring

theorem scaled_mass_nonneg (b e : ℕ) (u : ℝ) :
    (2 : ℝ) ^ ((b + e) + b) * mass (b + e) b (left (e : ℤ) u) (right (e : ℤ) u) =
      WideWindowType.windowTerm b e u := by
  rw [(windows_nonneg e u).1, (windows_nonneg e u).2, scaled_mass]
  rfl

theorem scaled_mass_negative (a : ℕ) (u : ℝ) :
    (2 : ℝ) ^ (a + (a + 1)) * mass a (a + 1) (left (-1) u) (right (-1) u) =
      2 * ((a : ℝ) + 1) * ∫ z in (3 * u ^ 2 / 4)..(1 / 2), (1 - 4 * z ^ 2) ^ a := by
  have hw : left (-1) u = (1 / 2 : ℝ) - 1 / 2 ∧
      right (-1) u = 1 / 2 - 3 * u ^ 2 / 4 := by norm_num [left, right]
  rw [hw.1, hw.2, scaled_mass]
  norm_num
  have hd (z : ℝ) : density a (a + 1) z = 2 * ((a : ℝ) + 1) * (1 - 4 * z ^ 2) ^ a := by
    simp only [density, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [mul_assoc, ← mul_pow]
    congr 2
    ring
  simp_rw [hd]
  exact intervalIntegral.integral_const_mul ..

theorem averageMass_nonneg (b e : ℕ) :
    (2 : ℝ) ^ ((b + e) + b) * averageMass (b + e) b = WideWindowType.windowRatio b e := by
  have he : (((b + e : ℕ) : ℤ) - b) = e := by omega
  unfold averageMass WideWindowType.windowRatio
  rw [he]
  calc
    _ = 2 * ∫ u in (0 : ℝ)..(1 / 2),
        (2 : ℝ) ^ ((b + e) + b) * mass (b + e) b (left (e : ℤ) u) (right (e : ℤ) u) := by
      rw [intervalIntegral.integral_const_mul]
      ring
    _ = _ := by simp_rw [scaled_mass_nonneg]

theorem averageMass_negative (a : ℕ) :
    (2 : ℝ) ^ (a + (a + 1)) * averageMass a (a + 1) = WideWindowNegative.ratio a := by
  have he : (a : ℤ) - (a + 1 : ℕ) = -1 := by omega
  unfold averageMass WideWindowNegative.ratio
  rw [he]
  calc
    _ = 2 * ∫ u in (0 : ℝ)..(1 / 2),
        (2 : ℝ) ^ (a + (a + 1)) * mass a (a + 1) (left (-1) u) (right (-1) u) := by
      rw [intervalIntegral.integral_const_mul]
      ring
    _ = _ := by
      simp_rw [scaled_mass_negative]
      rw [intervalIntegral.integral_const_mul]
      ring

/-- The normalized lower bound for the window-mass formula of every allowed type. -/
theorem averageMass_bound (a b : ℕ) (ha : 2 ≤ a) (hb : b ≤ a + 1) :
    (107 / 100 : ℝ) ≤ (2 : ℝ) ^ (a + b) * averageMass a b := by
  by_cases h : b ≤ a
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [averageMass_nonneg]
    exact WideWindowType.windowRatio_bound b e ha
  · have he : b = a + 1 := by omega
    subst b
    rw [averageMass_negative]
    exact WideWindowNegative.ratio_lower ha

theorem averageMass_lower (a b : ℕ) (ha : 2 ≤ a) (hb : b ≤ a + 1) :
    (107 / 100 : ℝ) / 2 ^ (a + b) ≤ averageMass a b := by
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ (a + b))).mpr
  simpa only [mul_comm] using averageMass_bound a b ha hb

theorem window_order {e f : ℤ} (he : -1 ≤ e) (hef : e < f) (u : ℝ) :
    right e u ≤ left f u := by
  have hf : 0 ≤ f := by omega
  have he' : (-1 : ℝ) ≤ e := by exact_mod_cast he
  have hef' : (e : ℝ) + 1 ≤ f := by exact_mod_cast (show e + 1 ≤ f by omega)
  have hden : 0 < 4 * (e : ℝ) + 8 := by linarith
  have h := div_le_div_of_nonneg_left (by positivity : 0 ≤ 3 * u ^ 2) hden
    (show 4 * (e : ℝ) + 8 ≤ 4 * (f : ℝ) + 4 by linarith)
  simp only [right, left, not_lt.mpr hf, if_false]
  linarith

theorem window_range {e : ℤ} (he : -1 ≤ e) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 2)) :
    0 ≤ left e u ∧ left e u ≤ right e u ∧ right e u ≤ 1 := by
  have he' : (-1 : ℝ) ≤ e := by exact_mod_cast he
  have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith [hu.1, hu.2]
  have hden : 0 < 4 * (e : ℝ) + 8 := by linarith
  have hR : 3 * u ^ 2 / (4 * (e : ℝ) + 8) ≤ 3 / 16 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hR0 : 0 ≤ 3 * u ^ 2 / (4 * (e : ℝ) + 8) := by positivity
  unfold left right
  split_ifs with h
  · exact ⟨le_refl 0, by linarith, by linarith⟩
  · have he0 : 0 ≤ (e : ℝ) := by exact_mod_cast (le_of_not_gt h)
    have hden' : 0 < 4 * (e : ℝ) + 4 := by positivity
    have hL : 3 * u ^ 2 / (4 * (e : ℝ) + 4) ≤ 3 / 16 := by
      apply (div_le_iff₀ hden').mpr
      nlinarith
    have h := div_le_div_of_nonneg_left (by positivity : 0 ≤ 3 * u ^ 2) hden'
      (show 4 * (e : ℝ) + 4 ≤ 4 * (e : ℝ) + 8 by linarith)
    exact ⟨by linarith, by linarith, by linarith⟩


end WideWindowMass


set_option autoImplicit false
open Finset Set MeasureTheory
open scoped BigOperators

namespace WindowSetPairs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Pair (ι : Type*) := Finset ι × Finset ι

def excess (r : Pair ι) : ℤ := (r.1.card : ℤ) - r.2.card

def Cross (F : Finset (Pair ι)) : Prop :=
  ∀ r ∈ F, ∀ s ∈ F, r ≠ s → excess r ≤ excess s → (r.2 ∩ s.1).Nonempty

def cylinder (r : Pair ι) : Finset (Finset ι) :=
  Finset.univ.filter (fun p => r.1 ⊆ p ∧ Disjoint r.2 p)

theorem mem_cylinder {r : Pair ι} {p : Finset ι} :
    p ∈ cylinder r ↔ r.1 ⊆ p ∧ Disjoint r.2 p := by simp [cylinder]

theorem cylinders_disjoint {r s : Pair ι} (hc : (r.2 ∩ s.1).Nonempty) :
    Disjoint (cylinder r) (cylinder s) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  obtain ⟨i, hi⟩ := hc
  have hr := mem_cylinder.mp hp
  have hs := mem_cylinder.mp hq
  exact Finset.disjoint_left.mp hr.2 (Finset.mem_inter.mp hi).1
    (hs.1 (Finset.mem_inter.mp hi).2)

theorem cylinders_pairwise_disjoint {F : Finset (Pair ι)} (hc : Cross F) :
    ∀ r ∈ F, ∀ s ∈ F, r ≠ s → Disjoint (cylinder r) (cylinder s) := by
  intro r hr s hs hne
  rcases le_total (excess r) (excess s) with h | h
  · exact cylinders_disjoint (hc r hr s hs hne h)
  · exact (cylinders_disjoint (hc s hs r hr hne.symm h)).symm

theorem cylinder_eq_interval (r : Pair ι) :
    cylinder r = Finset.Icc r.1 (Finset.univ \ r.2) := by
  ext p
  simp only [mem_cylinder, Finset.mem_Icc]
  constructor
  · rintro ⟨hp, hd⟩
    refine ⟨hp, ?_⟩
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hn => Finset.disjoint_left.mp hd hn hi⟩
  · rintro ⟨hp, hq⟩
    refine ⟨hp, Finset.disjoint_left.mpr ?_⟩
    intro i hn hi
    exact (Finset.mem_sdiff.mp (hq hi)).2 hn

theorem cylinder_card {r : Pair ι} (hd : Disjoint r.1 r.2) :
    (cylinder r).card = 2 ^ (Fintype.card ι - (r.1.card + r.2.card)) := by
  rw [cylinder_eq_interval, Finset.card_Icc_finset]
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ r.2), Finset.card_univ]
    congr 1
    omega
  · intro i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hn => Finset.disjoint_left.mp hd hi hn⟩

def blocked (F : Finset (Pair ι)) : Finset (Finset ι) :=
  Finset.univ.filter (fun p => ∃ r ∈ F, r.1 ⊆ p ∧ Disjoint r.2 p)

theorem blocked_eq_biUnion (F : Finset (Pair ι)) : blocked F = F.biUnion cylinder := by
  ext p
  simp [blocked, mem_cylinder]

theorem blocked_card {F : Finset (Pair ι)} (hc : Cross F)
    (hd : ∀ r ∈ F, Disjoint r.1 r.2) :
    (blocked F).card = ∑ r ∈ F, 2 ^ (Fintype.card ι - (r.1.card + r.2.card)) := by
  rw [blocked_eq_biUnion, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro r hr
    exact cylinder_card (hd r hr)
  · intro r hr s hs hne
    exact cylinders_pairwise_disjoint hc r hr s hs hne


end WindowSetPairs


set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators

namespace WindowVolume

noncomputable def unit : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure unit := by
  constructor
  norm_num [unit, Measure.restrict_apply_univ, Real.volume_Icc]

noncomputable def cube (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ => unit)

instance (ι : Type*) [Fintype ι] : IsProbabilityMeasure (cube ι) := by
  unfold cube
  infer_instance

theorem unit_Iio {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : unit.real (Iio t) = t := by
  rw [unit, measureReal_restrict_apply measurableSet_Iio]
  have h : Iio t ∩ Icc (0 : ℝ) 1 = Ico 0 t := by
    ext x
    simp only [mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    constructor <;> rintro ⟨h, h'⟩
    · exact ⟨h'.1, h⟩
    · exact ⟨h', h, le_trans (le_of_lt h') h1⟩
  rw [h, Real.volume_real_Ico]
  simp [max_eq_left h0]

theorem unit_Ioi {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : unit.real (Ioi t) = 1 - t := by
  rw [unit, measureReal_restrict_apply measurableSet_Ioi]
  have h : Ioi t ∩ Icc (0 : ℝ) 1 = Ioc t 1 := by
    ext x
    simp only [mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
    constructor <;> rintro ⟨h, h'⟩
    · exact ⟨h, h'.2⟩
    · exact ⟨h, le_trans h0 (le_of_lt h), h'⟩
  rw [h, Real.volume_real_Ioc]
  exact max_eq_left (sub_nonneg.mpr h1)

theorem cube_box {ι : Type*} [Fintype ι] (s : ι → Set ℝ) :
    (cube ι).real (Set.univ.pi s) = ∏ i, unit.real (s i) := by
  simp only [cube, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]

theorem coordinate_slice {n : ℕ} (j : Fin (n + 1))
    {S : Set (Fin (n + 1) → ℝ)} (hS : MeasurableSet S) :
    (cube (Fin (n + 1))).real S =
      ∫ t, (cube (Fin n)).real {y | Fin.insertNth j t y ∈ S} ∂unit := by
  rw [← integral_indicator_one hS]
  unfold cube
  rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => unit) j).symm).integral_comp']
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk]
  rw [integral_prod]
  · apply integral_congr_ae
    filter_upwards [] with t
    have hm : Measurable (fun y : Fin n → ℝ => Fin.insertNth (α := fun _ => ℝ) j t y) := by
      fun_prop
    have hT : MeasurableSet {y : Fin n → ℝ | Fin.insertNth (α := fun _ => ℝ) j t y ∈ S} :=
      hS.preimage hm
    rw [← integral_indicator_one (μ := Measure.pi (fun _ : Fin n => unit)) hT]
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases h : Fin.insertNth (α := fun _ => ℝ) j t y ∈ S <;> simp [h]
  · apply Integrable.indicator
    · exact integrable_const 1
    · exact hS.preimage (by fun_prop)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def box (P N : Finset ι) (t : ℝ) : Set (ι → ℝ) :=
  {x | (∀ i ∈ P, t < x i) ∧ (∀ i ∈ N, x i < t)}

def intervalBox (P N : Finset ι) (t : ℝ) (i : ι) : Set ℝ :=
  if i ∈ P then Ioi t else if i ∈ N then Iio t else Set.univ

noncomputable def factor (P N : Finset ι) (t : ℝ) (i : ι) : ℝ :=
  (if i ∈ P then 1 - t else 1) * (if i ∈ N then t else 1)

theorem measurable_box (P N : Finset ι) (t : ℝ) : MeasurableSet (box P N t) := by
  unfold box
  measurability

theorem box_eq_pi {P N : Finset ι} (hd : Disjoint P N) (t : ℝ) :
    box P N t = Set.univ.pi (intervalBox P N t) := by
  ext x
  simp only [box, mem_setOf_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
  constructor
  · rintro ⟨hp, hn⟩ i
    by_cases hi : i ∈ P
    · simpa [intervalBox, hi] using hp i hi
    · by_cases hj : i ∈ N
      · simpa [intervalBox, hi, hj] using hn i hj
      · simp [intervalBox, hi, hj]
  · intro h
    constructor
    · intro i hi
      simpa [intervalBox, hi] using h i
    · intro i hi
      have hj : i ∉ P := fun hp => Finset.disjoint_left.mp hd hp hi
      simpa [intervalBox, hi, hj] using h i

theorem unit_intervalBox {P N : Finset ι} (hd : Disjoint P N)
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (i : ι) :
    unit.real (intervalBox P N t i) = factor P N t i := by
  by_cases hi : i ∈ P
  · have hj : i ∉ N := fun hn => Finset.disjoint_left.mp hd hi hn
    simp [intervalBox, factor, hi, hj, unit_Ioi h0 h1]
  · by_cases hj : i ∈ N
    · simp [intervalBox, factor, hi, hj, unit_Iio h0 h1]
    · simp [intervalBox, factor, hi, hj]

theorem factor_prod (P N : Finset ι) (t : ℝ) :
    ∏ i, factor P N t i = (1 - t) ^ P.card * t ^ N.card := by
  simp only [factor, Finset.prod_mul_distrib, Finset.prod_ite_mem_eq, Finset.prod_const]

theorem box_measure {P N : Finset ι} (hd : Disjoint P N)
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (cube ι).real (box P N t) = t ^ N.card * (1 - t) ^ P.card := by
  rw [box_eq_pi hd, cube_box]
  simp_rw [unit_intervalBox hd h0 h1]
  rw [factor_prod, mul_comm]

def peak (P N : Finset ι) (L U : ℝ) (j : ι) : Set (ι → ℝ) :=
  {x | x j ∈ Ioc L U ∧ (∀ i ∈ P, x j < x i) ∧ (∀ i ∈ N, i ≠ j → x i < x j)}

theorem measurable_peak (P N : Finset ι) (L U : ℝ) (j : ι) :
    MeasurableSet (peak P N L U j) := by
  unfold peak
  measurability

theorem peak_slice {n : ℕ} {P N : Finset (Fin (n + 1))} (hd : Disjoint P N)
    {j : Fin (n + 1)} (hj : j ∈ N) (L U t : ℝ) :
    {y : Fin n → ℝ | Fin.insertNth j t y ∈ peak P N L U j} =
      if t ∈ Ioc L U then Set.univ.pi (fun k => intervalBox P N t (j.succAbove k)) else ∅ := by
  have hjP : j ∉ P := fun h => Finset.disjoint_left.mp hd h hj
  by_cases ht : t ∈ Ioc L U
  · rw [if_pos ht]
    ext y
    simp only [peak, mem_setOf_eq, Fin.insertNth_apply_same, ht, true_and,
      mem_pi, mem_univ, forall_true_left]
    constructor
    · rintro ⟨hp, hn⟩ k
      by_cases hkP : j.succAbove k ∈ P
      · simpa [intervalBox, hkP] using hp (j.succAbove k) hkP
      · by_cases hkN : j.succAbove k ∈ N
        · simpa [intervalBox, hkP, hkN] using hn (j.succAbove k) hkN (Fin.succAbove_ne j k)
        · simp [intervalBox, hkP, hkN]
    · intro h
      constructor
      · intro i hi
        rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
        · exact (hjP hi).elim
        · simpa [intervalBox, hi] using h k
      · intro i hi hne
        rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
        · exact (hne rfl).elim
        · have hkP : j.succAbove k ∉ P := fun h => Finset.disjoint_left.mp hd h hi
          simpa [intervalBox, hi, hkP] using h k
  · rw [if_neg ht]
    ext y
    simp only [peak, mem_setOf_eq, Fin.insertNth_apply_same, ht, false_and, mem_empty_iff_false]

theorem factor_prod_remove {n : ℕ} {P N : Finset (Fin (n + 1))} (hd : Disjoint P N)
    {j : Fin (n + 1)} (hj : j ∈ N) {t : ℝ} (ht : 0 < t) :
    ∏ k : Fin n, factor P N t (j.succAbove k) = t ^ (N.card - 1) * (1 - t) ^ P.card := by
  have hjP : j ∉ P := fun h => Finset.disjoint_left.mp hd h hj
  have hb : 1 ≤ N.card := Finset.card_pos.mpr ⟨j, hj⟩
  have hp := Fin.prod_univ_succAbove (factor P N t) j
  rw [factor_prod] at hp
  have hf : factor P N t j = t := by simp [factor, hj, hjP]
  rw [hf] at hp
  apply (mul_left_cancel₀ (ne_of_gt ht))
  rw [← hp]
  have he : N.card = (N.card - 1) + 1 := by omega
  nth_rw 1 [he]
  rw [pow_succ]
  ring

theorem peak_measure {n : ℕ} {P N : Finset (Fin (n + 1))} (hd : Disjoint P N)
    {j : Fin (n + 1)} (hj : j ∈ N) {L U : ℝ}
    (hL : 0 ≤ L) (hLU : L ≤ U) (hU : U ≤ 1) :
    (cube (Fin (n + 1))).real (peak P N L U j) =
      ∫ t in L..U, t ^ (N.card - 1) * (1 - t) ^ P.card := by
  rw [coordinate_slice j (measurable_peak P N L U j)]
  have hs (t : ℝ) : (cube (Fin n)).real {y | Fin.insertNth j t y ∈ peak P N L U j} =
      (Ioc L U).indicator (fun t => t ^ (N.card - 1) * (1 - t) ^ P.card) t := by
    rw [peak_slice hd hj]
    by_cases ht : t ∈ Ioc L U
    · rw [if_pos ht, Set.indicator_of_mem ht, cube_box]
      have ht0 : 0 < t := lt_of_le_of_lt hL ht.1
      simp_rw [unit_intervalBox hd (le_of_lt ht0) (le_trans ht.2 hU)]
      exact factor_prod_remove hd hj ht0
    · simp [ht]
  simp_rw [hs]
  rw [integral_indicator measurableSet_Ioc]
  unfold unit
  rw [Measure.restrict_restrict_of_subset (show Ioc L U ⊆ Icc (0 : ℝ) 1 from
    fun t ht => ⟨le_trans hL (le_of_lt ht.1), le_trans ht.2 hU⟩)]
  exact (intervalIntegral.integral_of_le hLU).symm

theorem measure_union_finset {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (F : Finset β) (E : β → Set α)
    (hm : ∀ r ∈ F, MeasurableSet (E r))
    (hd : ∀ r ∈ F, ∀ s ∈ F, r ≠ s → Disjoint (E r) (E s)) :
    μ.real (⋃ r ∈ F, E r) = ∑ r ∈ F, μ.real (E r) := by
  rw [measureReal_def, measure_biUnion_finset hd hm, ENNReal.toReal_sum]
  · rfl
  · intro r hr
    finiteness

def windowEvent (P N : Finset ι) (L U : ℝ) : Set (ι → ℝ) :=
  {x | (∀ i ∈ N, ∀ j ∈ P, x i < x j) ∧
    (∀ i ∈ N, x i ≤ U) ∧ (∀ j ∈ P, L < x j)}

theorem measurable_windowEvent (P N : Finset ι) (L U : ℝ) :
    MeasurableSet (windowEvent P N L U) := by
  unfold windowEvent
  measurability

theorem base_subset_event (P N : Finset ι) {L U : ℝ} (hLU : L ≤ U) :
    box P N L ⊆ windowEvent P N L U := by
  rintro x ⟨hp, hn⟩
  exact ⟨fun i hi j hj => lt_trans (hn i hi) (hp j hj),
    fun i hi => le_trans (le_of_lt (hn i hi)) hLU, hp⟩

theorem peak_subset_event (P N : Finset ι) (L U : ℝ) (j : ι) :
    peak P N L U j ⊆ windowEvent P N L U := by
  rintro x ⟨hL, hp, hn⟩
  have hmax (i : ι) (hi : i ∈ N) : x i ≤ x j := by
    by_cases h : i = j
    · subst i; rfl
    · exact le_of_lt (hn i hi h)
  exact ⟨fun i hi k hk => lt_of_le_of_lt (hmax i hi) (hp k hk),
    fun i hi => le_trans (hmax i hi) hL.2, fun k hk => lt_trans hL.1 (hp k hk)⟩

theorem peaks_disjoint (P N : Finset ι) (L U : ℝ)
    {j k : ι} (hj : j ∈ N) (hk : k ∈ N) (hne : j ≠ k) :
    Disjoint (peak P N L U j) (peak P N L U k) := by
  rw [Set.disjoint_left]
  intro x hx hy
  exact lt_asymm (hx.2.2 k hk hne.symm) (hy.2.2 j hj hne)

theorem base_disjoint_peak (P N : Finset ι) (L U : ℝ) {j : ι} (hj : j ∈ N) :
    Disjoint (box P N L) (peak P N L U j) := by
  rw [Set.disjoint_left]
  intro x hx hy
  exact lt_asymm (hx.2 j hj) hy.1.1

theorem mass_le_windowEvent {n : ℕ} {P N : Finset (Fin (n + 1))}
    (hd : Disjoint P N) {L U : ℝ} (hL : 0 ≤ L) (hLU : L ≤ U) (hU : U ≤ 1) :
    WindowMass.mass P.card N.card L U ≤
      (cube (Fin (n + 1))).real (windowEvent P N L U) := by
  let B := ⋃ j ∈ N, peak P N L U j
  have hBm : MeasurableSet B := by
    dsimp [B]
    exact MeasurableSet.iUnion (fun j => MeasurableSet.iUnion (fun _hj => measurable_peak P N L U j))
  have hbd : Disjoint (box P N L) B := by
    simp only [B, Set.disjoint_iUnion_right]
    exact fun j hj => base_disjoint_peak P N L U hj
  have hBsub : box P N L ∪ B ⊆ windowEvent P N L U := by
    apply Set.union_subset (base_subset_event P N hLU)
    intro x hx
    obtain ⟨j, hj, hx⟩ := Set.mem_iUnion₂.mp hx
    exact peak_subset_event P N L U j hx
  have hmeas : (cube (Fin (n + 1))).real (box P N L ∪ B) =
      WindowMass.mass P.card N.card L U := by
    rw [measureReal_union hbd hBm (measure_ne_top _ _) (measure_ne_top _ _),
      box_measure hd hL (le_trans hLU hU)]
    rw [show B = ⋃ j ∈ N, peak P N L U j from rfl,
      measure_union_finset N _ (fun j hj => measurable_peak P N L U j)
        (fun j hj k hk hne => peaks_disjoint P N L U hj hk hne)]
    have he : ∑ j ∈ N, (cube (Fin (n + 1))).real (peak P N L U j) =
        (N.card : ℝ) * ∫ t in L..U, t ^ (N.card - 1) * (1 - t) ^ P.card := by
      calc
        _ = ∑ _j ∈ N, ∫ t in L..U, t ^ (N.card - 1) * (1 - t) ^ P.card := by
          apply Finset.sum_congr rfl
          intro j hj
          exact peak_measure hd hj hL hLU hU
        _ = _ := by simp
    rw [he]
    unfold WindowMass.mass
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    ring
  rw [← hmeas]
  exact measureReal_mono hBsub


end WindowVolume


set_option autoImplicit false
set_option maxHeartbeats 2000000
open MeasureTheory Set WindowSetPairs WindowVolume
open WindowMass (mass)
open WideWindowMass
open scoped BigOperators

namespace WideWindowBlocking

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def event (r : Pair ι) (u : ℝ) : Set (ι → ℝ) :=
  {x | (∀ i ∈ r.2, ∀ j ∈ r.1, x i < x j) ∧
    (∀ i ∈ r.2, x i ≤ WideWindowMass.right (excess r) u) ∧
    (∀ j ∈ r.1, WideWindowMass.left (excess r) u < x j)}

theorem event_disjoint_of_le {r s : Pair ι} {u : ℝ}
    (hr : -1 ≤ excess r) (hle : excess r ≤ excess s)
    (hcross : (r.2 ∩ s.1).Nonempty)
    (hback : excess s ≤ excess r → (s.2 ∩ r.1).Nonempty) :
    Disjoint (event r u) (event s u) := by
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨i, hi⟩ := hcross
  have hiN := (Finset.mem_inter.mp hi).1
  have hiP := (Finset.mem_inter.mp hi).2
  by_cases he : excess r < excess s
  · have hw := WideWindowMass.window_order hr he u
    have h1 := hx.2.1 i hiN
    have h2 := hy.2.2 i hiP
    linarith
  · obtain ⟨j, hj⟩ := hback (le_of_not_gt he)
    have hjN := (Finset.mem_inter.mp hj).1
    have hjP := (Finset.mem_inter.mp hj).2
    exact (lt_asymm (hx.1 i hiN j hjP) (hy.1 j hjN i hiP))

theorem events_pairwise_disjoint {F : Finset (Pair ι)} (hc : Cross F)
    (hF : ∀ r ∈ F, -1 ≤ excess r) (u : ℝ) :
    ∀ r ∈ F, ∀ s ∈ F, r ≠ s → Disjoint (event r u) (event s u) := by
  intro r hr s hs hne
  rcases le_total (excess r) (excess s) with h | h
  · exact event_disjoint_of_le (hF r hr) h (hc r hr s hs hne h)
      (fun h' => hc s hs r hr hne.symm h')
  · exact (event_disjoint_of_le (hF s hs) h (hc s hs r hr hne.symm h)
      (fun h' => hc r hr s hs hne h')).symm


theorem continuous_mass (a b : ℕ) (e : ℤ) :
    Continuous (fun u => mass a b (left e u) (right e u)) := by
  have hd : Continuous (fun t : ℝ => (b : ℝ) * t ^ (b - 1) * (1 - t) ^ a) := by fun_prop
  have hp := intervalIntegral.continuous_primitive (μ := volume)
    (fun x y => hd.intervalIntegrable x y) (0 : ℝ)
  have hL : Continuous (left e) := by unfold left; split_ifs <;> fun_prop
  have hU : Continuous (right e) := by unfold right; fun_prop
  have he (u : ℝ) : mass a b (left e u) (right e u) =
      (left e u) ^ b * (1 - left e u) ^ a +
      ((∫ t in (0 : ℝ)..right e u, (b : ℝ) * t ^ (b - 1) * (1 - t) ^ a) -
        ∫ t in (0 : ℝ)..left e u, (b : ℝ) * t ^ (b - 1) * (1 - t) ^ a) := by
    unfold mass
    congr 1
    symm
    exact intervalIntegral.integral_interval_sub_left (hd.intervalIntegrable ..) (hd.intervalIntegrable ..)
  simp_rw [funext he]
  exact ((hL.pow b).mul ((continuous_const.sub hL).pow a)).add
    ((hp.comp hU).sub (hp.comp hL))

theorem mass_sum_le_one {n : ℕ} {F : Finset (Pair (Fin (n + 1)))}
    (hd : ∀ r ∈ F, Disjoint r.1 r.2) (he : ∀ r ∈ F, -1 ≤ excess r)
    (hc : Cross F) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 2)) :
    ∑ r ∈ F, mass r.1.card r.2.card (left (excess r) u) (right (excess r) u) ≤ 1 := by
  have hm (r : Pair (Fin (n + 1))) : MeasurableSet (event r u) :=
    measurable_windowEvent r.1 r.2 _ _
  calc
    _ ≤ ∑ r ∈ F, (cube (Fin (n + 1))).real (event r u) := by
      apply Finset.sum_le_sum
      intro r hr
      have hw := window_range (he r hr) hu
      exact mass_le_windowEvent (hd r hr) hw.1 hw.2.1 hw.2.2
    _ = (cube (Fin (n + 1))).real (⋃ r ∈ F, event r u) :=
      (measure_union_finset F _ (fun r _ => hm r) (events_pairwise_disjoint hc he u)).symm
    _ ≤ (cube (Fin (n + 1))).real Set.univ := measureReal_mono (Set.subset_univ _)
    _ = 1 := by simp

theorem averageMass_sum_le_one {n : ℕ} {F : Finset (Pair (Fin (n + 1)))}
    (hd : ∀ r ∈ F, Disjoint r.1 r.2) (he : ∀ r ∈ F, -1 ≤ excess r) (hc : Cross F) :
    ∑ r ∈ F, averageMass r.1.card r.2.card ≤ 1 := by
  have hi (r : Pair (Fin (n + 1))) : IntervalIntegrable
      (fun u => mass r.1.card r.2.card (left (excess r) u) (right (excess r) u)) volume 0 (1 / 2) :=
    (continuous_mass _ _ _).intervalIntegrable ..
  have hs : (∑ r ∈ F, averageMass r.1.card r.2.card) =
      2 * ∫ u in (0 : ℝ)..(1 / 2), ∑ r ∈ F,
        mass r.1.card r.2.card (left (excess r) u) (right (excess r) u) := by
    have hh := intervalIntegral.integral_finsetSum (s := F) (fun r _ => hi r)
    simpa only [averageMass, excess, ← Finset.mul_sum] using
      congrArg (fun z : ℝ => 2 * z) hh.symm
  rw [hs]
  have hc' : Continuous (fun u : ℝ => ∑ r ∈ F,
      mass r.1.card r.2.card (left (excess r) u) (right (excess r) u)) :=
    continuous_finsetSum _ (fun r _ => continuous_mass _ _ _)
  have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (hc'.intervalIntegrable ..) (intervalIntegrable_const (c := (1 : ℝ)))
    (fun u hu => mass_sum_le_one hd he hc hu)
  norm_num at h
  linarith

theorem weighted_bound {n : ℕ} {F : Finset (Pair (Fin (n + 1)))}
    (hF : ∀ r ∈ F, Disjoint r.1 r.2 ∧ 2 ≤ r.1.card ∧ r.2.card ≤ r.1.card + 1)
    (hc : Cross F) :
    ∑ r ∈ F, (107 / 100 : ℝ) / 2 ^ (r.1.card + r.2.card) ≤ 1 := by
  calc
    _ ≤ ∑ r ∈ F, averageMass r.1.card r.2.card := by
      apply Finset.sum_le_sum
      intro r hr
      exact averageMass_lower _ _ ((hF r hr).2.1) (hF r hr).2.2
    _ ≤ 1 := averageMass_sum_le_one (fun r hr => (hF r hr).1)
      (fun r hr => by have h := (hF r hr).2.2; unfold excess; omega) hc

theorem dyadic_count {t : ℕ} {F : Finset (Pair (Fin t))}
    (hd : ∀ r ∈ F, Disjoint r.1 r.2) (hc : Cross F) :
    (2 : ℝ) ^ t * (∑ r ∈ F, (107 / 100 : ℝ) / 2 ^ (r.1.card + r.2.card)) =
      (107 / 100 : ℝ) * (blocked F).card := by
  rw [blocked_card hc hd, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hs : r.1.card + r.2.card ≤ t := by
    rw [← Finset.card_union_of_disjoint (hd r hr)]
    simpa using Finset.card_le_univ (r.1 ∪ r.2)
  simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have ht : t = (t - (r.1.card + r.2.card)) + (r.1.card + r.2.card) := by omega
  nth_rw 1 [ht]
  rw [pow_add]
  field_simp

theorem bound (t : ℕ) (F : Finset (Pair (Fin t)))
    (hF : ∀ r ∈ F, Disjoint r.1 r.2 ∧ 2 ≤ r.1.card ∧ r.2.card ≤ r.1.card + 1)
    (hc : Cross F) : 107 * (blocked F).card ≤ 100 * 2 ^ t := by
  cases t with
  | zero =>
    have hE : F = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < r.1.card by have := (hF r hr).2.1; omega)
      exact Fin.elim0 i
    subst F
    simp [blocked]
  | succ n =>
    have h := mul_le_mul_of_nonneg_left (weighted_bound hF hc)
      (by positivity : 0 ≤ (2 : ℝ) ^ (n + 1))
    rw [dyadic_count (fun r hr => (hF r hr).1) hc, mul_one] at h
    have h' : (107 : ℝ) * (blocked F).card ≤ 100 * 2 ^ (n + 1) := by linarith
    exact_mod_cast h'


end WideWindowBlocking

theorem solution (t : ℕ)
    (F : Finset (Finset (Fin t) × Finset (Fin t)))
    (hF : ∀ r ∈ F, Disjoint r.1 r.2 ∧ 2 ≤ r.1.card ∧ r.2.card ≤ r.1.card + 1)
    (hcross : ∀ r ∈ F, ∀ r' ∈ F, r ≠ r' →
      (r.1.card : ℤ) - r.2.card ≤ (r'.1.card : ℤ) - r'.2.card → (r.2 ∩ r'.1).Nonempty) :
    107 * ((Finset.univ : Finset (Finset (Fin t))).filter
      (fun p => ∃ r ∈ F, r.1 ⊆ p ∧ Disjoint r.2 p)).card ≤ 100 * 2 ^ t := by
  exact WideWindowBlocking.bound t F hF hcross

#print axioms solution
