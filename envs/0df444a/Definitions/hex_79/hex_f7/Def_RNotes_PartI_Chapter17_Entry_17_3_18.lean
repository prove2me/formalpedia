-- Prove2me | Definitions.hex_79.hex_f7.Def_RNotes_PartI_Chapter17_Entry_17_3_18
-- name    : RNotes_PartI_Chapter17_Entry_17_3_18
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T22:13:00.987669+00:00
-- url     : https://prove2.me/theorems/79f7d575-1b2d-5fdc-8f0b-f2523ba449d4
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Entry_17_3_18
-- statement:
--   Support module `RNotes.PartI.Chapter17.Entry_17_3_18` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 48 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Entry_17_3_18 of the rnote repository at 163a232e.

import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_89.hex_78.Def_RNotes_PartI_Chapter05_ClassInvariantBridge

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 17.3.18

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 17.3.18.
The statement is the proposition `RNotes.PartI.Chapter17.e17318` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter17.Entry_17_3_18

open RNotes RNotes.PartI.Chapter17
open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter05.ClassInvariantBridge
open Filter Topology

private noncomputable def Z31 (q : ℝ) : ℝ :=
  thetaThree q * thetaThree (q ^ 31)

private noncomputable def X31 (q : ℝ) : ℝ :=
  thetaTwo q * thetaTwo (q ^ 31)

private noncomputable def Y31 (q : ℝ) : ℝ :=
  thetaFour q * thetaFour (q ^ 31)

private noncomputable def U31 (q : ℝ) : ℝ := Real.sqrt (Z31 q)
private noncomputable def V31 (q : ℝ) : ℝ := Real.sqrt (X31 q)
private noncomputable def W31 (q : ℝ) : ℝ := Real.sqrt (Y31 q)

private noncomputable def T31 (q : ℝ) : ℝ := Z31 (q ^ 2) + X31 (q ^ 2)
private noncomputable def P31 (q : ℝ) : ℝ := Z31 q + Y31 q
private noncomputable def C31 (q : ℝ) : ℝ := T31 q + Y31 (q ^ 2)
private noncomputable def D31 (q : ℝ) : ℝ := Z31 (q ^ 2) + X31 (q ^ 2) - Y31 (q ^ 2)
private noncomputable def L31 (q : ℝ) : ℝ := P31 q + X31 q - C31 q
private noncomputable def R31 (q : ℝ) : ℝ := V31 q * (U31 q + W31 q)
private noncomputable def J31 (q : ℝ) : ℝ :=
  W31 (q ^ 2) * (U31 (q ^ 2) + V31 (q ^ 2))

private noncomputable def M31 (q : ℝ) : ℝ :=
  Z31 q + X31 q + Y31 q -
    U31 q * V31 q - U31 q * W31 q - V31 q * W31 q

private noncomputable def B31 (q : ℝ) : ℝ :=
  4 * C31 q - 2 * X31 q - P31 q - 2 * M31 (q ^ 2)

private lemma powlt31 (q : ℝ) (h0 : 0 < q) (h1 : q < 1)
    (k : ℕ) (hk : 0 < k) : q ^ k < 1 :=
  pow_lt_one₀ h0.le h1 hk.ne'

private lemma pos31 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < Z31 q ∧ 0 < X31 q ∧ 0 < Y31 q := by
  obtain ⟨ha, hb, hc⟩ := theta_constants_pos q h0 h1
  obtain ⟨ha', hb', hc'⟩ := theta_constants_pos (q ^ 31)
    (pow_pos h0 _) (powlt31 q h0 h1 31 (by norm_num))
  exact ⟨mul_pos hb hb', mul_pos ha ha', mul_pos hc hc'⟩

private lemma roots31 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < U31 q ∧ 0 < V31 q ∧ 0 < W31 q := by
  obtain ⟨hz, hx, hy⟩ := pos31 q h0 h1
  exact ⟨Real.sqrt_pos.2 hz, Real.sqrt_pos.2 hx, Real.sqrt_pos.2 hy⟩

private lemma squares31 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    U31 q ^ 2 = Z31 q ∧ V31 q ^ 2 = X31 q ∧ W31 q ^ 2 = Y31 q := by
  obtain ⟨hz, hx, hy⟩ := pos31 q h0 h1
  exact ⟨Real.sq_sqrt hz.le, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le⟩

private lemma positive_square_eq31 {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a ^ 2 = b ^ 2) : a = b := by
  have hf : (a-b)*(a+b)=0 := by nlinarith only [h]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (add_pos ha hb).ne')

private lemma theta34_product31 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    thetaThree q * thetaFour q = thetaFour (q ^ 2) ^ 2 := by
  obtain ⟨h3, h4, _⟩ := theta_duplication q h0 h1
  have hp := theta_constants_pos q h0 h1
  have hp2 := theta_constants_pos (q ^ 2) (pow_pos h0 _)
    (powlt31 q h0 h1 2 (by norm_num))
  have hquart := theta_quartic (q ^ 2) (pow_pos h0 _)
    (powlt31 q h0 h1 2 (by norm_num))
  apply positive_square_eq31 (mul_pos hp.2.1 hp.2.2) (pow_pos hp2.2.2 _)
  rw [mul_pow, h3, h4]
  nlinarith only [hquart]

private lemma theta34_difference31 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    thetaThree q - thetaFour q =
      2 * thetaTwo (q ^ 2) ^ 2 / (thetaThree q + thetaFour q) := by
  obtain ⟨h3, h4, _⟩ := theta_duplication q h0 h1
  have hp := theta_constants_pos q h0 h1
  apply (eq_div_iff (add_pos hp.2.1 hp.2.2).ne').2
  nlinarith only [h3, h4]

private lemma dup31 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    Z31 q ^ 2 + Y31 q ^ 2 =
      2 * (Z31 (q ^ 2) ^ 2 + X31 (q ^ 2) ^ 2) ∧
    X31 q ^ 2 = 4 * Z31 (q ^ 2) * X31 (q ^ 2) ∧
    Z31 q * Y31 q = Y31 (q ^ 2) ^ 2 ∧
    U31 q * W31 q = Y31 (q ^ 2) ∧
    X31 q = 2 * U31 (q ^ 2) * V31 (q ^ 2) := by
  have h70 : 0 < q ^ 31 := pow_pos h0 _
  have h71 : q ^ 31 < 1 := powlt31 q h0 h1 31 (by norm_num)
  have h20 : 0 < q ^ 2 := pow_pos h0 _
  have h21 : q ^ 2 < 1 := powlt31 q h0 h1 2 (by norm_num)
  obtain ⟨h3, h4, h2⟩ := theta_duplication q h0 h1
  obtain ⟨h331, h431, h231⟩ := theta_duplication (q ^ 31) h70 h71
  have hpow : (q ^ 31) ^ 2 = (q ^ 2) ^ 31 := by ring
  rw [hpow] at h331 h431 h231
  have hs : Z31 q ^ 2 + Y31 q ^ 2 =
      2 * (Z31 (q ^ 2) ^ 2 + X31 (q ^ 2) ^ 2) := by
    simp only [Z31, Y31, X31, mul_pow, h3, h4, h331, h431]
    ring
  have hx : X31 q ^ 2 = 4 * Z31 (q ^ 2) * X31 (q ^ 2) := by
    simp only [X31, Z31, mul_pow, h2, h231]
    ring
  have hzy : Z31 q * Y31 q = Y31 (q ^ 2) ^ 2 := by
    have ha := theta34_product31 q h0 h1
    have hb := theta34_product31 (q ^ 31) h70 h71
    rw [hpow] at hb
    unfold Z31 Y31
    calc
      _ = (thetaThree q * thetaFour q) *
          (thetaThree (q ^ 31) * thetaFour (q ^ 31)) := by ring
      _ = _ := by rw [ha, hb]; ring
  obtain ⟨hz, hx0, hy⟩ := pos31 q h0 h1
  obtain ⟨hz2, hx2, hy2⟩ := pos31 (q ^ 2) h20 h21
  obtain ⟨hu, hv, hw⟩ := roots31 q h0 h1
  obtain ⟨hu2, hv2, hw2⟩ := roots31 (q ^ 2) h20 h21
  obtain ⟨hus, hvs, hws⟩ := squares31 q h0 h1
  obtain ⟨hus2, hvs2, hws2⟩ := squares31 (q ^ 2) h20 h21
  refine ⟨hs, hx, hzy, ?_, ?_⟩
  · apply positive_square_eq31 (mul_pos hu hw) hy2
    rw [mul_pow, hus, hws, hzy]
  · apply positive_square_eq31 hx0 (mul_pos (mul_pos (by norm_num) hu2) hv2)
    rw [hx]
    simp only [mul_pow, hus2, hvs2]
    ring

private lemma T_pos31 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < T31 q := by
  obtain ⟨hz, hx, _⟩ := pos31 (q ^ 2) (pow_pos h0 _)
    (powlt31 q h0 h1 2 (by norm_num))
  exact add_pos hz hx

private lemma P_pos31 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < P31 q := by
  obtain ⟨hz, _, hy⟩ := pos31 q h0 h1
  exact add_pos hz hy

private lemma C_pos31 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < C31 q := by
  have hy := (pos31 (q ^ 2) (pow_pos h0 _)
    (powlt31 q h0 h1 2 (by norm_num))).2.2
  exact add_pos (T_pos31 q h0 h1) hy

private lemma sum_sq31 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    Z31 q ^ 2 + X31 q ^ 2 + Y31 q ^ 2 = 2 * T31 q ^ 2 := by
  obtain ⟨hs, hx, _, _, _⟩ := dup31 q h0 h1
  unfold T31
  linear_combination hs + hx

private lemma P_sq31 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    P31 q ^ 2 = 2 * (Z31 (q ^ 2) ^ 2 + X31 (q ^ 2) ^ 2 + Y31 (q ^ 2) ^ 2) := by
  obtain ⟨hs, _, hzy, _, _⟩ := dup31 q h0 h1
  unfold P31
  linear_combination hs + 2 * hzy

private lemma P_twice31 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    P31 q = 2 * T31 (q ^ 2) := by
  have h20 := pow_pos h0 2
  have h21 := powlt31 q h0 h1 2 (by norm_num)
  apply positive_square_eq31 (P_pos31 q h0 h1)
    (mul_pos (by norm_num) (T_pos31 (q ^ 2) h20 h21))
  rw [P_sq31 q h0 h1, sum_sq31 (q ^ 2) h20 h21]
  ring

private lemma PC_sq31 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    P31 q ^ 2 - C31 q ^ 2 = D31 q ^ 2 - X31 q ^ 2 := by
  have hp := P_sq31 q h0 h1
  have hx := (dup31 q h0 h1).2.1
  unfold C31 D31 T31
  linear_combination hp + hx

private lemma defect_eq_M31 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    L31 q - R31 q = M31 q - T31 q := by
  have huw := (dup31 q h0 h1).2.2.2.1
  unfold L31 R31 M31 C31 P31
  rw [huw]
  ring

private lemma recurrence31 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    (L31 q - R31 q) * (L31 q + R31 q) =
      (L31 (q ^ 2) - R31 (q ^ 2)) * B31 q := by
  obtain ⟨hs, hx, hzy, huw, hX⟩ := dup31 q h0 h1
  obtain ⟨hu, hv, hw⟩ := squares31 q h0 h1
  have h20 := pow_pos h0 2
  have h21 := powlt31 q h0 h1 2 (by norm_num)
  obtain ⟨hu2, hv2, hw2⟩ := squares31 (q ^ 2) h20 h21
  have hp : P31 q ^ 2 = 2 * (T31 q ^ 2 + Y31 (q ^ 2) ^ 2) - X31 q ^ 2 := by
    have hh := P_sq31 q h0 h1
    unfold T31
    linear_combination hh + hx
  have hR : R31 q ^ 2 = X31 q * (P31 q + 2 * Y31 (q ^ 2)) := by
    have he : (U31 q + W31 q) ^ 2 = P31 q + 2 * Y31 (q ^ 2) := by
      unfold P31
      linear_combination hu + hw + 2 * huw
    unfold R31
    rw [mul_pow, hv, he]
  have hJ : J31 q ^ 2 = Y31 (q ^ 2) * (T31 q + X31 q) := by
    unfold J31 T31
    rw [hX, ← hu2, ← hv2, ← hw2]
    ring
  have hm : M31 (q ^ 2) = C31 q - X31 q / 2 - J31 q := by
    unfold M31 C31 T31 J31
    rw [hX]
    ring
  have he : L31 (q ^ 2) - R31 (q ^ 2) = M31 (q ^ 2) - P31 q / 2 := by
    rw [defect_eq_M31 (q ^ 2) h20 h21, P_twice31 q h0 h1]
    ring
  rw [he]
  calc
    _ = L31 q ^ 2 - R31 q ^ 2 := by ring
    _ = _ := by
      rw [hR]
      unfold L31 B31
      rw [hm]
      unfold C31
      linear_combination (1/2 : ℝ) * hp + 2 * hJ

private lemma L_pos31 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < L31 q := by
  have h20 := pow_pos h0 2
  have h21 := powlt31 q h0 h1 2 (by norm_num)
  obtain ⟨hu2, hv2, _⟩ := squares31 (q ^ 2) h20 h21
  have hy2 := (pos31 (q ^ 2) h20 h21).2.2
  have hx := (pos31 q h0 h1).2.1
  have hX := (dup31 q h0 h1).2.2.2.2
  have hp := P_pos31 q h0 h1
  have hCX : 0 < C31 q - X31 q := by
    have he : T31 q - X31 q = (U31 (q ^ 2) - V31 (q ^ 2)) ^ 2 := by
      unfold T31
      rw [hX, ← hu2, ← hv2]
      ring
    unfold C31
    linarith only [he, sq_nonneg (U31 (q ^ 2) - V31 (q ^ 2)), hy2]
  have hpc := PC_sq31 q h0 h1
  have hsq : 0 < P31 q ^ 2 - (C31 q - X31 q) ^ 2 := by
    have he : P31 q ^ 2 - (C31 q - X31 q) ^ 2 =
        D31 q ^ 2 + 2 * X31 q * (C31 q - X31 q) := by
      linear_combination hpc
    rw [he]
    positivity
  have hh : C31 q - X31 q < P31 q := by
    by_contra! hbad
    have hn := mul_nonneg (sub_nonneg.mpr hbad) (add_nonneg hCX.le hp.le)
    nlinarith only [hsq, hn]
  unfold L31
  linarith only [hh]

private lemma R_pos31 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < R31 q := by
  obtain ⟨hu, hv, hw⟩ := roots31 q h0 h1
  exact mul_pos hv (add_pos hu hw)

/-! The leading coefficient of thetaTwo at zero, via its product formula.
The two local product facts are the corresponding private arguments of
ThetaConstants, repeated here to avoid accessing private declarations. -/

private noncomputable def N31 (q : ℝ) : ℝ :=
  thetaTwo q / q ^ ((1 : ℝ) / 4)

private lemma euler_limit31 {f : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun m => realQPoch (f m) (f m)) atTop (𝓝 1) := by
  let E := RNotes.PartIII.Chapter06.Entry_6_4_3_Period.eulerDisk643
  have hE (x : ℝ) : realQPoch x x = (E (x : ℂ)).re := by
    unfold realQPoch qPochhammerInfinity
    dsimp only [E, RNotes.PartIII.Chapter06.Entry_6_4_3_Period.eulerDisk643]
    congr 1
    apply tprod_congr
    intro n
    simp only [qPochhammerFactor, pow_succ']
  have hc : ContinuousAt E 0 :=
    (RNotes.PartIII.Chapter06.Entry_6_4_3_Period.eulerDisk_differentiableOn643.differentiableAt
      (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)).continuousAt
  have hfc : Tendsto (fun m => (f m : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp hf
  have hlim := (Complex.continuous_re.tendsto (E 0)).comp (hc.tendsto.comp hfc)
  simpa only [Function.comp_def, ← hE, E,
    RNotes.PartIII.Chapter06.Entry_6_4_3_Period.eulerDisk_zero643,
    Complex.one_re] using hlim

private lemma neg_euler31 (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    realQPoch (-x) x = realQPoch (x ^ 2) (x ^ 2) / realQPoch x x := by
  have hx : |x| < 1 := by simpa [abs_of_pos h0] using h1
  have hx2 : |x ^ 2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg x) hx (by norm_num)
  have h : realQPoch x x * realQPoch (-x) x =
      realQPoch (x ^ 2) (x ^ 2) := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_mul, ofReal_realQPoch _ _ hx,
      ofReal_realQPoch _ _ hx2, Complex.ofReal_neg, Complex.ofReal_pow]
    exact qPochhammerInfinity_mul_neg (x : ℂ) (x : ℂ) (by simpa using hx)
  apply (eq_div_iff (realQPoch_pos x x hx hx).ne').2
  simpa only [mul_comm] using h

private lemma N_limit31 {f : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 0))
    (h0 : ∀ n, 0 < f n) (h1 : ∀ n, f n < 1) :
    Tendsto (fun n => N31 (f n)) atTop (𝓝 2) := by
  have hf2 : Tendsto (fun n => f n ^ 2) atTop (𝓝 0) := by
    simpa using hf.pow 2
  have hf4 : Tendsto (fun n => (f n ^ 2) ^ 2) atTop (𝓝 0) := by
    simpa using hf2.pow 2
  have hE2 := euler_limit31 hf2
  have hE4 := euler_limit31 hf4
  have hW : Tendsto (fun n => realQPoch (-(f n ^ 2)) (f n ^ 2))
      atTop (𝓝 1) := by
    have ht : Tendsto (fun n =>
        realQPoch ((f n ^ 2) ^ 2) ((f n ^ 2) ^ 2) /
          realQPoch (f n ^ 2) (f n ^ 2)) atTop (𝓝 (1 : ℝ)) := by
      first | exact hE4.div hE2 (one_ne_zero : (1 : ℝ) ≠ 0) | (have hsimpa_aux := hE4.div hE2 (one_ne_zero : (1 : ℝ) ≠ 0); simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hE4.div hE2 (one_ne_zero : (1 : ℝ) ≠ 0); simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hE4.div hE2 (one_ne_zero : (1 : ℝ) ≠ 0)
    exact ht.congr (fun n => (neg_euler31 (f n ^ 2) (pow_pos (h0 n) _)
      (powlt31 (f n) (h0 n) (h1 n) 2 (by norm_num))).symm)
  have hform (n : ℕ) : N31 (f n) =
      2 * realQPoch (f n ^ 2) (f n ^ 2) *
        realQPoch (-(f n ^ 2)) (f n ^ 2) ^ 2 := by
    unfold N31
    rw [thetaTwo_product (f n) (h0 n) (h1 n)]
    apply (div_eq_iff (Real.rpow_pos_of_pos (h0 n) _).ne').2
    ring
  have ht : Tendsto (fun n => 2 * realQPoch (f n ^ 2) (f n ^ 2) *
        realQPoch (-(f n ^ 2)) (f n ^ 2) ^ 2) atTop (𝓝 2) := by
    simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul hE2).mul (hW.pow 2)
  exact ht.congr (fun n => (hform n).symm)

private lemma thetaTwo_power31 (q : ℝ) (hq : 0 < q) (k : ℕ) :
    thetaTwo (q ^ k) = q ^ ((k : ℝ) / 4) * N31 (q ^ k) := by
  have hr : (q ^ k) ^ ((1 : ℝ) / 4) = q ^ ((k : ℝ) / 4) := by
    rw [← Real.rpow_natCast_mul hq.le k]
    congr 1
    ring
  unfold N31
  rw [← hr]
  have hp : 0 < (q ^ k) ^ ((1 : ℝ) / 4) :=
    Real.rpow_pos_of_pos (pow_pos hq _) _
  field_simp [hp.ne']

private lemma X_norm31 (q : ℝ) (hq : 0 < q) :
    X31 q = q ^ 8 * (N31 q * N31 (q ^ 31)) := by
  have h1 : thetaTwo q = q ^ ((1 : ℝ) / 4) * N31 q := by
    simpa using thetaTwo_power31 q hq 1
  have h31 : thetaTwo (q ^ 31) = q ^ ((31 : ℝ) / 4) * N31 (q ^ 31) := by
    simpa using thetaTwo_power31 q hq 31
  have hr : q ^ ((1 : ℝ) / 4) * q ^ ((31 : ℝ) / 4) = q ^ (8 : ℕ) := by
    rw [← Real.rpow_add hq,
      show (1 : ℝ) / 4 + 31 / 4 = ((8 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  unfold X31
  calc
    _ = (q ^ ((1 : ℝ) / 4) * q ^ ((31 : ℝ) / 4)) *
        (N31 q * N31 (q ^ 31)) := by rw [h1, h31]; ring
    _ = _ := by rw [hr]

private lemma R_norm31 (q : ℝ) (h0 : 0 < q) :
    R31 q / q ^ 4 =
      Real.sqrt (N31 q * N31 (q ^ 31)) * (U31 q + W31 q) := by
  unfold R31 V31
  rw [X_norm31 q h0, Real.sqrt_mul (pow_nonneg h0.le 8),
    show q ^ 8 = (q ^ 4) ^ 2 by ring, Real.sqrt_sq (pow_nonneg h0.le 4)]
  field_simp [h0.ne'] <;> ring

private lemma D_norm31 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    D31 q / q ^ 2 =
      2 * N31 (q ^ 4) ^ 2 * thetaThree (q ^ 62) /
        (thetaThree (q ^ 2) + thetaFour (q ^ 2)) +
      2 * thetaFour (q ^ 2) * q ^ 60 * N31 (q ^ 124) ^ 2 /
        (thetaThree (q ^ 62) + thetaFour (q ^ 62)) +
      q ^ 14 * (N31 (q ^ 2) * N31 (q ^ 62)) := by
  have h20 : 0 < q ^ 2 := pow_pos h0 _
  have h21 : q ^ 2 < 1 := powlt31 q h0 h1 2 (by norm_num)
  have h30 : 0 < q ^ 62 := pow_pos h0 _
  have h31 : q ^ 62 < 1 := powlt31 q h0 h1 62 (by norm_num)
  have hp4 : (q ^ 2) ^ 2 = q ^ 4 := by ring
  have hp30 : (q ^ 2) ^ 31 = q ^ 62 := by ring
  have hp60 : (q ^ 62) ^ 2 = q ^ 124 := by ring
  have hp8 : (q ^ 2) ^ 8 = q ^ 16 := by ring
  have hd2 := theta34_difference31 (q ^ 2) h20 h21
  have hd30 := theta34_difference31 (q ^ 62) h30 h31
  rw [hp4] at hd2
  rw [hp60] at hd30
  have ht4 : thetaTwo (q ^ 4) = q * N31 (q ^ 4) := by
    have h := thetaTwo_power31 q h0 4
    rw [show ((4 : ℕ) : ℝ) / 4 = 1 by norm_num, Real.rpow_one] at h
    exact h
  have ht60 : thetaTwo (q ^ 124) = q ^ 31 * N31 (q ^ 124) := by
    have h := thetaTwo_power31 q h0 124
    rw [show ((124 : ℕ) : ℝ) / 4 = ((31 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at h
    exact h
  have hx : X31 (q ^ 2) = q ^ 16 * (N31 (q ^ 2) * N31 (q ^ 62)) := by
    have h := X_norm31 (q ^ 2) h20
    rw [hp8, hp30] at h
    exact h
  have hz : Z31 (q ^ 2) - Y31 (q ^ 2) =
      (thetaThree (q ^ 2) - thetaFour (q ^ 2)) * thetaThree (q ^ 62) +
        thetaFour (q ^ 2) * (thetaThree (q ^ 62) - thetaFour (q ^ 62)) := by
    unfold Z31 Y31
    rw [hp30]
    ring
  have hp2 := theta_constants_pos (q ^ 2) h20 h21
  have hp30' := theta_constants_pos (q ^ 62) h30 h31
  unfold D31
  calc
    _ = ((Z31 (q ^ 2) - Y31 (q ^ 2)) + X31 (q ^ 2)) / q ^ 2 := by ring
    _ = _ := by
      rw [hz, hd2, hd30, ht4, ht60, hx]
      field_simp [h0.ne', (add_pos hp2.2.1 hp2.2.2).ne',
        (add_pos hp30'.2.1 hp30'.2.2).ne'] <;> ring

private lemma L_norm31 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    L31 q / q ^ 4 =
      ((D31 q / q ^ 2) ^ 2 - q ^ 12 * (N31 q * N31 (q ^ 31)) ^ 2) /
        (P31 q + C31 q) + q ^ 4 * (N31 q * N31 (q ^ 31)) := by
  have hn := (add_pos (P_pos31 q h0 h1) (C_pos31 q h0 h1)).ne'
  have hpc := PC_sq31 q h0 h1
  have hd : P31 q - C31 q = (D31 q ^ 2 - X31 q ^ 2) / (P31 q + C31 q) := by
    apply (eq_div_iff hn).2
    linear_combination hpc
  unfold L31
  rw [show P31 q + X31 q - C31 q = P31 q - C31 q + X31 q by ring,
    hd, X_norm31 q h0]
  field_simp [h0.ne', hn] <;> ring

private lemma defect_zero31 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    L31 q - R31 q = 0 := by
  let u : ℕ → ℝ := fun n => q ^ (2 ^ n : ℕ)
  have hu0 (n : ℕ) : 0 < u n := pow_pos h0 _
  have hu1 (n : ℕ) : u n < 1 :=
    powlt31 q h0 h1 _ (by positivity)
  have hu : Tendsto u atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2))
  have hstep (n : ℕ) : u (n + 1) = u n ^ 2 := by
    change q ^ (2 ^ (n + 1) : ℕ) = (q ^ (2 ^ n : ℕ)) ^ 2
    rw [pow_succ, pow_mul]
  have hcomm (n k : ℕ) : (q ^ k) ^ (2 ^ n : ℕ) = u n ^ k := by
    change (q ^ k) ^ (2 ^ n : ℕ) = (q ^ (2 ^ n : ℕ)) ^ k
    simp only [← pow_mul, Nat.mul_comm]
  have hT (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n => thetaThree (u n ^ k)) atTop (𝓝 1) ∧
      Tendsto (fun n => thetaFour (u n ^ k)) atTop (𝓝 1) ∧
      Tendsto (fun n => thetaTwo (u n ^ k)) atTop (𝓝 0) := by
    obtain ⟨h3, h4, h2⟩ := theta_dyadic_limits (q ^ k) (pow_pos h0 _)
      (powlt31 q h0 h1 k hk)
    exact ⟨h3.congr (fun n => congrArg thetaThree (hcomm n k)),
      h4.congr (fun n => congrArg thetaFour (hcomm n k)),
      h2.congr (fun n => congrArg thetaTwo (hcomm n k))⟩
  have hN (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n => N31 (u n ^ k)) atTop (𝓝 2) := by
    apply N_limit31
    · simpa [zero_pow hk.ne'] using hu.pow k
    · intro n
      exact pow_pos (hu0 n) _
    · intro n
      exact powlt31 (u n) (hu0 n) (hu1 n) k hk
  have hZ (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n => Z31 (u n ^ k)) atTop (𝓝 1) := by
    have h := (hT k hk).1.mul (hT (k * 31) (by omega)).1
    simpa only [Z31, ← pow_mul, mul_one] using h
  have hY (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n => Y31 (u n ^ k)) atTop (𝓝 1) := by
    have h := (hT k hk).2.1.mul (hT (k * 31) (by omega)).2.1
    simpa only [Y31, ← pow_mul, mul_one] using h
  have hX (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n => X31 (u n ^ k)) atTop (𝓝 0) := by
    have h := (hT k hk).2.2.mul (hT (k * 31) (by omega)).2.2
    simpa only [X31, ← pow_mul, mul_zero] using h
  have hU (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n => U31 (u n ^ k)) atTop (𝓝 1) := by
    simpa [U31, Function.comp_def] using
      (Real.continuous_sqrt.tendsto (1 : ℝ)).comp (hZ k hk)
  have hV (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n => V31 (u n ^ k)) atTop (𝓝 0) := by
    simpa [V31, Function.comp_def] using
      (Real.continuous_sqrt.tendsto (0 : ℝ)).comp (hX k hk)
  have hW (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n => W31 (u n ^ k)) atTop (𝓝 1) := by
    simpa [W31, Function.comp_def] using
      (Real.continuous_sqrt.tendsto (1 : ℝ)).comp (hY k hk)
  have hZ0 : Tendsto (fun n => Z31 (u n)) atTop (𝓝 1) := by
    simpa only [pow_one] using hZ 1 (by norm_num)
  have hY0 : Tendsto (fun n => Y31 (u n)) atTop (𝓝 1) := by
    simpa only [pow_one] using hY 1 (by norm_num)
  have hX0 : Tendsto (fun n => X31 (u n)) atTop (𝓝 0) := by
    simpa only [pow_one] using hX 1 (by norm_num)
  have hU0 : Tendsto (fun n => U31 (u n)) atTop (𝓝 1) := by
    simpa only [pow_one] using hU 1 (by norm_num)
  have hW0 : Tendsto (fun n => W31 (u n)) atTop (𝓝 1) := by
    simpa only [pow_one] using hW 1 (by norm_num)
  have hN0 : Tendsto (fun n => N31 (u n)) atTop (𝓝 2) := by
    simpa only [pow_one] using hN 1 (by norm_num)
  have hNN : Tendsto (fun n => N31 (u n) * N31 (u n ^ 31)) atTop (𝓝 4) := by
    have ht := hN0.mul (hN 31 (by norm_num))
    norm_num at ht
    exact ht
  have hNNroot : Tendsto
      (fun n => Real.sqrt (N31 (u n) * N31 (u n ^ 31))) atTop (𝓝 2) := by
    have ht := (Real.continuous_sqrt.tendsto (4 : ℝ)).comp hNN
    have hs : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    simpa only [Function.comp_def, hs] using ht
  have hRn : Tendsto (fun n => R31 (u n) / u n ^ 4) atTop (𝓝 4) := by
    have ht := hNNroot.mul (hU0.add hW0)
    norm_num at ht
    exact ht.congr (fun n => (R_norm31 (u n) (hu0 n)).symm)
  have hDen2 : Tendsto (fun n =>
      thetaThree (u n ^ 2) + thetaFour (u n ^ 2)) atTop (𝓝 2) := by
    have ht := (hT 2 (by norm_num)).1.add (hT 2 (by norm_num)).2.1
    norm_num at ht
    exact ht
  have hDen30 : Tendsto (fun n =>
      thetaThree (u n ^ 62) + thetaFour (u n ^ 62)) atTop (𝓝 2) := by
    have ht := (hT 62 (by norm_num)).1.add (hT 62 (by norm_num)).2.1
    norm_num at ht
    exact ht
  have h28 : Tendsto (fun n => u n ^ 60) atTop (𝓝 0) := by simpa using hu.pow 60
  have h6 : Tendsto (fun n => u n ^ 14) atTop (𝓝 0) := by simpa using hu.pow 14
  have hD1 : Tendsto (fun n =>
      2 * N31 (u n ^ 4) ^ 2 * thetaThree (u n ^ 62) /
        (thetaThree (u n ^ 2) + thetaFour (u n ^ 2))) atTop (𝓝 4) := by
    have ht := (((tendsto_const_nhds (x := (2 : ℝ))).mul
      ((hN 4 (by norm_num)).pow 2)).mul (hT 62 (by norm_num)).1).div
      hDen2 (by norm_num : (2 : ℝ) ≠ 0)
    norm_num at ht
    exact ht
  have hD2 : Tendsto (fun n =>
      2 * thetaFour (u n ^ 2) * u n ^ 60 * N31 (u n ^ 124) ^ 2 /
        (thetaThree (u n ^ 62) + thetaFour (u n ^ 62))) atTop (𝓝 0) := by
    have ht := ((((tendsto_const_nhds (x := (2 : ℝ))).mul
      (hT 2 (by norm_num)).2.1).mul h28).mul ((hN 124 (by norm_num)).pow 2)).div
      hDen30 (by norm_num : (2 : ℝ) ≠ 0)
    norm_num at ht
    exact ht
  have hD3 : Tendsto (fun n =>
      u n ^ 14 * (N31 (u n ^ 2) * N31 (u n ^ 62))) atTop (𝓝 0) := by
    simpa using h6.mul ((hN 2 (by norm_num)).mul (hN 62 (by norm_num)))
  have hDn : Tendsto (fun n => D31 (u n) / u n ^ 2) atTop (𝓝 4) := by
    have ht := (hD1.add hD2).add hD3
    norm_num at ht
    exact ht.congr (fun n => (D_norm31 (u n) (hu0 n) (hu1 n)).symm)
  have hP : Tendsto (fun n => P31 (u n)) atTop (𝓝 2) := by
    have ht := hZ0.add hY0
    norm_num at ht
    simpa only [P31] using ht
  have hC : Tendsto (fun n => C31 (u n)) atTop (𝓝 2) := by
    have ht := ((hZ 2 (by norm_num)).add (hX 2 (by norm_num))).add (hY 2 (by norm_num))
    norm_num at ht
    simpa only [C31, T31] using ht
  have hPC : Tendsto (fun n => P31 (u n) + C31 (u n)) atTop (𝓝 4) := by
    have ht := hP.add hC
    norm_num at ht
    exact ht
  have h12 : Tendsto (fun n => u n ^ 12) atTop (𝓝 0) := by simpa using hu.pow 12
  have h4 : Tendsto (fun n => u n ^ 4) atTop (𝓝 0) := by simpa using hu.pow 4
  have hLsmall : Tendsto (fun n => u n ^ 12 * (N31 (u n) * N31 (u n ^ 31)) ^ 2)
      atTop (𝓝 0) := by simpa using h12.mul (hNN.pow 2)
  have hLadd : Tendsto (fun n => u n ^ 4 * (N31 (u n) * N31 (u n ^ 31)))
      atTop (𝓝 0) := by simpa using h4.mul hNN
  have hLn : Tendsto (fun n => L31 (u n) / u n ^ 4) atTop (𝓝 4) := by
    have ht := (((hDn.pow 2).sub hLsmall).div hPC (by norm_num : (4 : ℝ) ≠ 0)).add hLadd
    norm_num at ht
    exact ht.congr (fun n => (L_norm31 (u n) (hu0 n) (hu1 n)).symm)
  have hM2 : Tendsto (fun n => M31 (u n ^ 2)) atTop (𝓝 1) := by
    have ha := hU 2 (by norm_num)
    have hb := hV 2 (by norm_num)
    have hc := hW 2 (by norm_num)
    have ht := (((((hZ 2 (by norm_num)).add (hX 2 (by norm_num))).add
      (hY 2 (by norm_num))).sub (ha.mul hb)).sub (ha.mul hc)).sub (hb.mul hc)
    norm_num at ht
    simpa only [M31] using ht
  let E : ℕ → ℝ := fun n => (L31 (u n) - R31 (u n)) / u n ^ 4
  let α : ℕ → ℝ := fun n => (L31 (u n) + R31 (u n)) / u n ^ 4
  let β : ℕ → ℝ := fun n => B31 (u n)
  have hE : Tendsto E atTop (𝓝 0) := by
    have ht := hLn.sub hRn
    norm_num at ht
    simpa [E, sub_div] using ht
  have hα : Tendsto α atTop (𝓝 8) := by
    have ht := hLn.add hRn
    norm_num at ht
    simpa [α, add_div] using ht
  have hβ : Tendsto β atTop (𝓝 4) := by
    have ht := ((((tendsto_const_nhds (x := (4 : ℝ))).mul hC).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hX0)).sub hP).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hM2)
    norm_num at ht
    simpa only [β, B31] using ht
  have hαpos (n : ℕ) : 0 < α n := by
    exact div_pos (add_pos (L_pos31 (u n) (hu0 n) (hu1 n))
      (R_pos31 (u n) (hu0 n) (hu1 n))) (pow_pos (hu0 n) _)
  have hEq (n : ℕ) : E n * α n = E (n+1) * β n := by
    dsimp only [E, α, β]
    rw [hstep n]
    calc
      _ = ((L31 (u n) - R31 (u n)) * (L31 (u n) + R31 (u n))) / u n ^ 8 := by
        field_simp [(hu0 n).ne'] <;> ring
      _ = ((L31 (u n ^ 2) - R31 (u n ^ 2)) * B31 (u n)) / u n ^ 8 := by
        rw [recurrence31 (u n) (hu0 n) (hu1 n)]
      _ = _ := by field_simp [(hu0 n).ne'] <;> ring
  have hαlarge : ∀ᶠ n in atTop, (6 : ℝ) < α n :=
    hα.eventually (Ioi_mem_nhds (by norm_num : (6 : ℝ) < 8))
  have hβabs : Tendsto (fun n => |β n|) atTop (𝓝 4) := by
    simpa using hβ.abs
  have hβsmall : ∀ᶠ n in atTop, |β n| < (6 : ℝ) :=
    hβabs.eventually (Iio_mem_nhds (by norm_num : (4 : ℝ) < 6))
  have hEv : ∀ᶠ n in atTop, |β n| ≤ α n := by
    filter_upwards [hαlarge, hβsmall] with n hn hm
    exact (hm.trans hn).le
  obtain ⟨N, hNstage⟩ := eventually_atTop.1 hEv
  have hmono (n : ℕ) (hn : N ≤ n) : |E n| ≤ |E (n+1)| := by
    have he := congrArg abs (hEq n)
    simp only [abs_mul, abs_of_pos (hαpos n)] at he
    have hc := mul_le_mul_of_nonneg_left (hNstage n hn) (abs_nonneg (E (n+1)))
    have hm : |E n| * α n ≤ |E (n+1)| * α n := by
      linarith only [he, hc]
    by_contra! hbad
    exact (not_lt_of_ge hm) (mul_lt_mul_of_pos_right hbad (hαpos n))
  have htail (k : ℕ) : |E N| ≤ |E (N+k)| := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh := hmono (N+k) (by omega : N ≤ N+k)
      simpa only [Nat.add_succ, Nat.add_zero] using (ih.trans hh)
  have habs : Tendsto (fun n => |E n|) atTop (𝓝 0) := by simpa using hE.abs
  have htailEv : ∀ᶠ n in atTop, |E N| ≤ |E n| := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have he : N + (n-N) = n := by omega
    simpa only [he] using htail (n-N)
  have hEN : E N = 0 :=
    abs_eq_zero.mp (le_antisymm (ge_of_tendsto habs htailEv) (abs_nonneg _))
  have hback (n : ℕ) : E n = 0 → E 0 = 0 := by
    induction n with
    | zero => exact id
    | succ n ih =>
      intro hn
      have hz : E n * α n = 0 := by
        have hh := hEq n
        rw [show E (n+1) = 0 from hn, zero_mul] at hh
        exact hh
      exact ih ((mul_eq_zero.mp hz).resolve_right (hαpos n).ne')
  have hzero := hback N hEN
  have huq : u 0 = q := by simp [u]
  change (L31 (u 0) - R31 (u 0)) / u 0 ^ 4 = 0 at hzero
  rw [huq] at hzero
  simpa using (div_eq_iff (pow_ne_zero 4 h0.ne')).1 hzero

private lemma nome_sqrt31 (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    ellipticNome (Real.sqrt a) = nome a := by
  have hK (x : ℝ) (hx : 0 ≤ x) : completeEllipticK (Real.sqrt x) = K x := by
    unfold completeEllipticK K
    rw [Real.sq_sqrt hx]
  have hc : RNotes.PartI.Chapter05.ClassInvariantDefs.compl (Real.sqrt a) =
      Real.sqrt (1 - a) := by
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
    rw [Real.sq_sqrt ha.le]
  unfold ellipticNome ratioNome nome
  rw [hc, hK a ha.le, hK (1-a) (by linarith)]
  congr 1 <;> ring

private lemma uniform31 (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    0 < nome a ∧ nome a < 1 ∧
      a = thetaModulus (nome a) ^ 2 ∧
      1-a = thetaComplement (nome a) ^ 2 := by
  have hk0 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hk1 : Real.sqrt a < 1 := by
    simpa using Real.sqrt_lt_sqrt ha.le ha1
  have hu := elliptic_nome_uniformization (Real.sqrt a) hk0 hk1
  dsimp only at hu
  rw [nome_sqrt31 a ha ha1] at hu
  obtain ⟨hq0, hq1, hk, hc, _⟩ := hu
  refine ⟨hq0, hq1, ?_, ?_⟩
  · rw [← hk, Real.sq_sqrt ha.le]
  · rw [← hc]
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
    rw [Real.sq_sqrt ha.le, Real.sq_sqrt (show 0 ≤ 1-a by linarith)]

private lemma eighth_fourth31 (t : ℝ) (ht : 0 < t) :
    ((t ^ (4 : ℕ)) ^ ((1 : ℝ) / 8)) ^ (2 : ℕ) = t := by
  rw [← Real.rpow_natCast_mul ht.le 4]
  rw [← Real.rpow_mul_natCast ht.le _ 2]
  rw [show ((4 : ℕ) : ℝ) * (1/8) * ((2 : ℕ) : ℝ) = 1 by norm_num,
    Real.rpow_one]

/-- Entry 17.3.18: `e17318` holds for all parameters. -/
theorem entry_17_3_18 (a b : ℝ) : RNotes.PartI.Chapter17.e17318 a b := by
  unfold e17318
  rintro ⟨ha, ha1, hb, hb1, hdeg⟩
  let q := nome a
  change nome b = q ^ 31 at hdeg
  obtain ⟨hq0, hq1, haM, haC⟩ := uniform31 a ha ha1
  obtain ⟨_, _, hbM, hbC⟩ := uniform31 b hb hb1
  change 0 < q at hq0
  change q < 1 at hq1
  change a = thetaModulus q ^ 2 at haM
  change 1-a = thetaComplement q ^ 2 at haC
  rw [hdeg] at hbM hbC
  have hp := theta_constants_pos q hq0 hq1
  have hp31 := theta_constants_pos (q ^ 31) (pow_pos hq0 _)
    (powlt31 q hq0 hq1 31 (by norm_num))
  obtain ⟨hz, hx, hy⟩ := pos31 q hq0 hq1
  obtain ⟨hu, hv, hw⟩ := roots31 q hq0 hq1
  obtain ⟨hus, hvs, hws⟩ := squares31 q hq0 hq1
  have hab : a*b = (X31 q / Z31 q) ^ 4 := by
    rw [haM, hbM]
    unfold thetaModulus X31 Z31
    field_simp [hp.2.1.ne', hp31.2.1.ne'] <;> ring
  have hcomp : (1-a)*(1-b) = (Y31 q / Z31 q) ^ 4 := by
    rw [haC, hbC]
    unfold thetaComplement Y31 Z31
    field_simp [hp.2.1.ne', hp31.2.1.ne'] <;> ring
  have hA2 : A a b ^ 2 = X31 q / Z31 q := by
    unfold A
    rw [hab]
    exact eighth_fourth31 _ (div_pos hx hz)
  have hB2 : B a b ^ 2 = Y31 q / Z31 q := by
    unfold B
    rw [hcomp]
    exact eighth_fourth31 _ (div_pos hy hz)
  have hA0 : 0 < A a b := Real.rpow_pos_of_pos (mul_pos ha hb) _
  have hB0 : 0 < B a b :=
    Real.rpow_pos_of_pos (mul_pos (sub_pos.mpr ha1) (sub_pos.mpr hb1)) _
  have hC : C a b = A a b * B a b := by
    unfold C A B rp
    rw [show a*b*(1-a)*(1-b) = (a*b)*((1-a)*(1-b)) by ring]
    exact Real.mul_rpow (mul_nonneg ha.le hb.le)
      (mul_nonneg (sub_nonneg.mpr ha1.le) (sub_nonneg.mpr hb1.le))
  have hUA : U31 q * A a b = V31 q := by
    apply positive_square_eq31 (mul_pos hu hA0) hv
    rw [mul_pow, hus, hA2, hvs]
    field_simp [hz.ne'] <;> ring
  have hUB : U31 q * B a b = W31 q := by
    apply positive_square_eq31 (mul_pos hu hB0) hw
    rw [mul_pow, hus, hB2, hws]
    field_simp [hz.ne'] <;> ring
  have hqa : rp (a*b) (1/4) = X31 q / Z31 q := by
    rw [hab]
    change ((X31 q / Z31 q) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = X31 q / Z31 q
    simpa only [one_div, Nat.cast_ofNat] using
      (Real.pow_rpow_inv_natCast (n := 4) (div_pos hx hz).le (by decide))
  have hqb : rp ((1-a)*(1-b)) (1/4) = Y31 q / Z31 q := by
    rw [hcomp]
    change ((Y31 q / Z31 q) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = Y31 q / Z31 q
    simpa only [one_div, Nat.cast_ofNat] using
      (Real.pow_rpow_inv_natCast (n := 4) (div_pos hy hz).le (by decide))
  have hZX : Z31 q * (X31 q / Z31 q) = X31 q := by
    field_simp [hz.ne'] <;> ring
  have hZY : Z31 q * (Y31 q / Z31 q) = Y31 q := by
    field_simp [hz.ne'] <;> ring
  have hM : Z31 q * (1+rp (a*b) (1/4)+rp ((1-a)*(1-b)) (1/4)-
      A a b-B a b-C a b) = M31 q := by
    rw [hqa, hqb, hC]
    calc
      _ = Z31 q + Z31 q * (X31 q / Z31 q) + Z31 q * (Y31 q / Z31 q) -
          Z31 q * A a b - Z31 q * B a b - Z31 q * (A a b * B a b) := by ring
      _ = Z31 q + X31 q + Y31 q -
          U31 q * (U31 q * A a b) - U31 q * (U31 q * B a b) -
          (U31 q * A a b) * (U31 q * B a b) := by
        rw [hZX, hZY, ← hus]
        ring
      _ = _ := by rw [hUA, hUB]; unfold M31; ring
  have hsa : Real.sqrt (a*b) = (X31 q / Z31 q) ^ 2 := by
    rw [hab, show (X31 q / Z31 q)^4 = ((X31 q / Z31 q)^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
  have hsb : Real.sqrt ((1-a)*(1-b)) = (Y31 q / Z31 q) ^ 2 := by
    rw [hcomp, show (Y31 q / Z31 q)^4 = ((Y31 q / Z31 q)^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
  have hrad : 0 < (1+Real.sqrt (a*b)+Real.sqrt ((1-a)*(1-b)))/2 := by positivity
  have hS0 : 0 < S a b := Real.sqrt_pos.2 hrad
  have hSsq : S a b ^ 2 = (1+(X31 q / Z31 q)^2+(Y31 q / Z31 q)^2)/2 := by
    unfold S
    rw [Real.sq_sqrt hrad.le, hsa, hsb]
  have hSrel : 2 * Z31 q ^ 2 * S a b ^ 2 =
      Z31 q ^ 2 + X31 q ^ 2 + Y31 q ^ 2 := by
    rw [hSsq]
    field_simp [hz.ne'] <;> ring
  have hST : Z31 q * S a b = T31 q := by
    apply positive_square_eq31 (mul_pos hz hS0) (T_pos31 q hq0 hq1)
    have hh := sum_sq31 q hq0 hq1
    rw [mul_pow]
    linear_combination (1/2 : ℝ) * hSrel + (1/2 : ℝ) * hh
  have hMT : M31 q = T31 q := by
    have hh := defect_zero31 q hq0 hq1
    rw [defect_eq_M31 q hq0 hq1] at hh
    exact sub_eq_zero.mp hh
  apply mul_left_cancel₀ hz.ne'
  rw [hST, hM, hMT]

end RNotes.PartI.Chapter17.Entry_17_3_18


