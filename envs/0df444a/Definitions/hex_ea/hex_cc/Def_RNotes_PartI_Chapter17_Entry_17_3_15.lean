-- Prove2me | Definitions.hex_ea.hex_cc.Def_RNotes_PartI_Chapter17_Entry_17_3_15
-- name    : RNotes_PartI_Chapter17_Entry_17_3_15
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T22:10:36.901763+00:00
-- url     : https://prove2.me/theorems/eaccbffd-d87f-55a7-b464-ee74ac19efca
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Entry_17_3_15
-- statement:
--   Support module `RNotes.PartI.Chapter17.Entry_17_3_15` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 44 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Entry_17_3_15 of the rnote repository at 163a232e.

import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_89.hex_78.Def_RNotes_PartI_Chapter05_ClassInvariantBridge

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 17.3.15

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 17.3.15.
The statement is the proposition `RNotes.PartI.Chapter17.e17315` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter17.Entry_17_3_15

open RNotes RNotes.PartI.Chapter17
open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter05.ClassInvariantBridge
open Filter Topology

private noncomputable def Z15 (q : ℝ) : ℝ :=
  thetaThree (q ^ 3) * thetaThree (q ^ 5)

private noncomputable def X15 (q : ℝ) : ℝ :=
  thetaTwo (q ^ 3) * thetaTwo (q ^ 5)

private noncomputable def Y15 (q : ℝ) : ℝ :=
  thetaFour (q ^ 3) * thetaFour (q ^ 5)

private noncomputable def U15 (q : ℝ) : ℝ := Real.sqrt (Z15 q)
private noncomputable def V15 (q : ℝ) : ℝ := Real.sqrt (X15 q)
private noncomputable def W15 (q : ℝ) : ℝ := Real.sqrt (Y15 q)

private noncomputable def M15 (q : ℝ) : ℝ :=
  U15 q * V15 q + U15 q * W15 q - V15 q * W15 q

private noncomputable def F15 (q : ℝ) : ℝ :=
  Z15 q ^ 2 + X15 q ^ 2 + Y15 q ^ 2 - 2 * M15 q ^ 2

private noncomputable def D15 (q : ℝ) : ℝ :=
  Z15 (q ^ 2) + X15 (q ^ 2) - Y15 (q ^ 2)

private noncomputable def R15 (q : ℝ) : ℝ :=
  V15 q * (U15 q - W15 q)

private noncomputable def L15 (q : ℝ) : ℝ :=
  Z15 (q ^ 2) + X15 (q ^ 2) + Y15 (q ^ 2) + R15 q

private noncomputable def P15 (q : ℝ) : ℝ :=
  Z15 q + Y15 q + 2 * M15 (q ^ 2)

private noncomputable def Q15 (q : ℝ) : ℝ :=
  P15 q - 2 * X15 q

private lemma powlt15 (q : ℝ) (h0 : 0 < q) (h1 : q < 1)
    (k : ℕ) (hk : 0 < k) : q ^ k < 1 :=
  pow_lt_one₀ h0.le h1 hk.ne'

private lemma pos15 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < Z15 q ∧ 0 < X15 q ∧ 0 < Y15 q := by
  obtain ⟨ha, hb, hc⟩ := theta_constants_pos (q ^ 3)
    (pow_pos h0 _) (powlt15 q h0 h1 3 (by norm_num))
  obtain ⟨ha', hb', hc'⟩ := theta_constants_pos (q ^ 5)
    (pow_pos h0 _) (powlt15 q h0 h1 5 (by norm_num))
  exact ⟨mul_pos hb hb', mul_pos ha ha', mul_pos hc hc'⟩

private lemma roots15 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < U15 q ∧ 0 < V15 q ∧ 0 < W15 q := by
  obtain ⟨hz, hx, hy⟩ := pos15 q h0 h1
  exact ⟨Real.sqrt_pos.2 hz, Real.sqrt_pos.2 hx, Real.sqrt_pos.2 hy⟩

private lemma squares15 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    U15 q ^ 2 = Z15 q ∧ V15 q ^ 2 = X15 q ∧ W15 q ^ 2 = Y15 q := by
  obtain ⟨hz, hx, hy⟩ := pos15 q h0 h1
  exact ⟨Real.sq_sqrt hz.le, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le⟩

private lemma positive_square_eq15 {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a ^ 2 = b ^ 2) : a = b := by
  have hf : (a-b)*(a+b)=0 := by nlinarith only [h]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (add_pos ha hb).ne')

private lemma theta34_product15 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    thetaThree q * thetaFour q = thetaFour (q ^ 2) ^ 2 := by
  obtain ⟨h3, h4, _⟩ := theta_duplication q h0 h1
  have hp := theta_constants_pos q h0 h1
  have hp2 := theta_constants_pos (q ^ 2) (pow_pos h0 _)
    (powlt15 q h0 h1 2 (by norm_num))
  have hquart := theta_quartic (q ^ 2) (pow_pos h0 _)
    (powlt15 q h0 h1 2 (by norm_num))
  apply positive_square_eq15 (mul_pos hp.2.1 hp.2.2) (pow_pos hp2.2.2 _)
  rw [mul_pow, h3, h4]
  nlinarith only [hquart]

private lemma theta34_difference15 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    thetaThree q - thetaFour q =
      2 * thetaTwo (q ^ 2) ^ 2 / (thetaThree q + thetaFour q) := by
  obtain ⟨h3, h4, _⟩ := theta_duplication q h0 h1
  have hp := theta_constants_pos q h0 h1
  apply (eq_div_iff (add_pos hp.2.1 hp.2.2).ne').2
  nlinarith only [h3, h4]

private lemma Y_lt_Z15 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    Y15 q < Z15 q := by
  have h30 : 0 < q ^ 3 := pow_pos h0 _
  have h31 : q ^ 3 < 1 := powlt15 q h0 h1 3 (by norm_num)
  have h50 : 0 < q ^ 5 := pow_pos h0 _
  have h51 : q ^ 5 < 1 := powlt15 q h0 h1 5 (by norm_num)
  have hp := theta_constants_pos (q ^ 3) h30 h31
  have hp' := theta_constants_pos (q ^ 5) h50 h51
  have ht (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
      thetaFour s < thetaThree s := by
    have h := theta34_difference15 s hs0 hs1
    have hh := theta_constants_pos s hs0 hs1
    have hh2 := theta_constants_pos (s ^ 2) (pow_pos hs0 _)
      (powlt15 s hs0 hs1 2 (by norm_num))
    have hpos : 0 < 2 * thetaTwo (s ^ 2) ^ 2 /
        (thetaThree s + thetaFour s) :=
      div_pos (mul_pos (by norm_num) (pow_pos hh2.1 _))
        (add_pos hh.2.1 hh.2.2)
    linarith only [h, hpos]
  unfold Y15 Z15
  exact (mul_lt_mul_of_pos_right (ht (q ^ 3) h30 h31) hp'.2.2).trans
    (mul_lt_mul_of_pos_left (ht (q ^ 5) h50 h51) hp.2.1)

private lemma W_lt_U15 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    W15 q < U15 q := by
  unfold W15 U15
  exact Real.sqrt_lt_sqrt (pos15 q h0 h1).2.2.le (Y_lt_Z15 q h0 h1)

private lemma dup15 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    Z15 q ^ 2 + Y15 q ^ 2 =
      2 * (Z15 (q ^ 2) ^ 2 + X15 (q ^ 2) ^ 2) ∧
    X15 q ^ 2 = 4 * Z15 (q ^ 2) * X15 (q ^ 2) ∧
    Z15 q * Y15 q = Y15 (q ^ 2) ^ 2 ∧
    U15 q * W15 q = Y15 (q ^ 2) ∧
    X15 q = 2 * U15 (q ^ 2) * V15 (q ^ 2) := by
  have h30 : 0 < q ^ 3 := pow_pos h0 _
  have h31 : q ^ 3 < 1 := powlt15 q h0 h1 3 (by norm_num)
  have h50 : 0 < q ^ 5 := pow_pos h0 _
  have h51 : q ^ 5 < 1 := powlt15 q h0 h1 5 (by norm_num)
  have h20 : 0 < q ^ 2 := pow_pos h0 _
  have h21 : q ^ 2 < 1 := powlt15 q h0 h1 2 (by norm_num)
  obtain ⟨h33, h43, h23⟩ := theta_duplication (q ^ 3) h30 h31
  obtain ⟨h35, h45, h25⟩ := theta_duplication (q ^ 5) h50 h51
  have hp3 : (q ^ 3) ^ 2 = (q ^ 2) ^ 3 := by ring
  have hp5 : (q ^ 5) ^ 2 = (q ^ 2) ^ 5 := by ring
  rw [hp3] at h33 h43 h23
  rw [hp5] at h35 h45 h25
  have hs : Z15 q ^ 2 + Y15 q ^ 2 =
      2 * (Z15 (q ^ 2) ^ 2 + X15 (q ^ 2) ^ 2) := by
    simp only [Z15, Y15, X15, mul_pow, h33, h43, h35, h45]
    ring
  have hx : X15 q ^ 2 = 4 * Z15 (q ^ 2) * X15 (q ^ 2) := by
    simp only [X15, Z15, mul_pow, h23, h25]
    ring
  have hzy : Z15 q * Y15 q = Y15 (q ^ 2) ^ 2 := by
    have ha := theta34_product15 (q ^ 3) h30 h31
    have hb := theta34_product15 (q ^ 5) h50 h51
    rw [hp3] at ha
    rw [hp5] at hb
    unfold Z15 Y15
    calc
      _ = (thetaThree (q ^ 3) * thetaFour (q ^ 3)) *
          (thetaThree (q ^ 5) * thetaFour (q ^ 5)) := by ring
      _ = _ := by rw [ha, hb]; ring
  obtain ⟨hz, hx0, hy⟩ := pos15 q h0 h1
  obtain ⟨hz2, hx2, hy2⟩ := pos15 (q ^ 2) h20 h21
  obtain ⟨hu, hv, hw⟩ := roots15 q h0 h1
  obtain ⟨hu2, hv2, hw2⟩ := roots15 (q ^ 2) h20 h21
  obtain ⟨hus, hvs, hws⟩ := squares15 q h0 h1
  obtain ⟨hus2, hvs2, hws2⟩ := squares15 (q ^ 2) h20 h21
  refine ⟨hs, hx, hzy, ?_, ?_⟩
  · apply positive_square_eq15 (mul_pos hu hw) hy2
    rw [mul_pow, hus, hws, hzy]
  · apply positive_square_eq15 hx0 (mul_pos (mul_pos (by norm_num) hu2) hv2)
    rw [hx]
    simp only [mul_pow, hus2, hvs2]
    ring

private lemma F_factor15 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    F15 q = 2 * (D15 q - R15 q) * L15 q := by
  obtain ⟨hs, hx, _, huw, _⟩ := dup15 q h0 h1
  have hm : M15 q = Y15 (q ^ 2) + R15 q := by
    unfold M15 R15
    rw [huw]
    ring
  unfold F15
  rw [hm]
  calc
    _ = (Z15 q ^ 2 + Y15 q ^ 2) + X15 q ^ 2 -
        2 * (Y15 (q ^ 2) + R15 q) ^ 2 := by ring
    _ = 2 * (Z15 (q ^ 2) ^ 2 + X15 (q ^ 2) ^ 2) +
        4 * Z15 (q ^ 2) * X15 (q ^ 2) -
        2 * (Y15 (q ^ 2) + R15 q) ^ 2 := by rw [hs, hx]
    _ = _ := by unfold D15 L15; ring

private lemma recurrence15 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    (D15 q - R15 q) * (D15 q + R15 q) * P15 q =
      2 * L15 (q ^ 2) * (D15 (q ^ 2) - R15 (q ^ 2)) * Q15 q := by
  obtain ⟨hs, hx, hzy, huw, hX⟩ := dup15 q h0 h1
  obtain ⟨hu, hv, hw⟩ := squares15 q h0 h1
  have h20 := pow_pos h0 2
  have h21 := powlt15 q h0 h1 2 (by norm_num)
  obtain ⟨hu2, hv2, hw2⟩ := squares15 (q ^ 2) h20 h21
  have hR : R15 q ^ 2 = X15 q *
      (Z15 q + Y15 q - 2 * Y15 (q ^ 2)) := by
    have he : (U15 q - W15 q) ^ 2 =
        Z15 q + Y15 q - 2 * Y15 (q ^ 2) := by
      nlinarith only [hu, hw, huw]
    unfold R15
    rw [mul_pow, hv, he]
  have hD : D15 q ^ 2 - R15 q ^ 2 =
      F15 (q ^ 2) - X15 q *
        (Z15 q + Y15 q - 2 * M15 (q ^ 2)) := by
    rw [hR, hX]
    unfold D15 F15 M15
    rw [← hu2, ← hv2, ← hw2]
    ring
  have hP : (Z15 q + Y15 q - 2 * M15 (q ^ 2)) * P15 q =
      2 * F15 (q ^ 2) := by
    unfold P15 F15
    calc
      _ = (Z15 q ^ 2 + Y15 q ^ 2) + 2 * (Z15 q * Y15 q) -
          4 * M15 (q ^ 2) ^ 2 := by ring
      _ = _ := by rw [hs, hzy]; ring
  calc
    _ = (D15 q ^ 2 - R15 q ^ 2) * P15 q := by ring
    _ = (F15 (q ^ 2) - X15 q *
        (Z15 q + Y15 q - 2 * M15 (q ^ 2))) * P15 q := by rw [hD]
    _ = F15 (q ^ 2) * P15 q -
        X15 q * ((Z15 q + Y15 q - 2 * M15 (q ^ 2)) * P15 q) := by ring
    _ = F15 (q ^ 2) * Q15 q := by rw [hP]; unfold Q15; ring
    _ = _ := by rw [F_factor15 (q ^ 2) h20 h21]; ring

private lemma D_pos15 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < D15 q := by
  have h20 := pow_pos h0 2
  have h21 := powlt15 q h0 h1 2 (by norm_num)
  have hh := Y_lt_Z15 (q ^ 2) h20 h21
  have hp := (pos15 (q ^ 2) h20 h21).2.1
  unfold D15
  linarith only [hh, hp]

private lemma R_pos15 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < R15 q := by
  obtain ⟨hu, hv, hw⟩ := roots15 q h0 h1
  exact mul_pos hv (sub_pos.mpr (W_lt_U15 q h0 h1))

private lemma M_pos15 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < M15 q := by
  obtain ⟨hu, hv, hw⟩ := roots15 q h0 h1
  have he : M15 q = U15 q * W15 q + R15 q := by
    unfold M15 R15
    ring
  rw [he]
  exact add_pos (mul_pos hu hw) (R_pos15 q h0 h1)

private lemma P_pos15 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < P15 q := by
  obtain ⟨hz, hx, hy⟩ := pos15 q h0 h1
  unfold P15
  exact add_pos (add_pos hz hy) (mul_pos (by norm_num)
    (M_pos15 (q ^ 2) (pow_pos h0 _) (powlt15 q h0 h1 2 (by norm_num))))

/-! The leading coefficient of thetaTwo at zero, via its product formula.
The two local product facts are the corresponding private arguments of
ThetaConstants, repeated here to avoid accessing private declarations. -/

private noncomputable def N15 (q : ℝ) : ℝ :=
  thetaTwo q / q ^ ((1 : ℝ) / 4)

private lemma euler_limit15 {f : ℕ → ℝ}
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

private lemma neg_euler15 (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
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

private lemma N_limit15 {f : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 0))
    (h0 : ∀ n, 0 < f n) (h1 : ∀ n, f n < 1) :
    Tendsto (fun n => N15 (f n)) atTop (𝓝 2) := by
  have hf2 : Tendsto (fun n => f n ^ 2) atTop (𝓝 0) := by
    simpa using hf.pow 2
  have hf4 : Tendsto (fun n => (f n ^ 2) ^ 2) atTop (𝓝 0) := by
    simpa using hf2.pow 2
  have hE2 := euler_limit15 hf2
  have hE4 := euler_limit15 hf4
  have hW : Tendsto (fun n => realQPoch (-(f n ^ 2)) (f n ^ 2))
      atTop (𝓝 1) := by
    have ht : Tendsto (fun n =>
        realQPoch ((f n ^ 2) ^ 2) ((f n ^ 2) ^ 2) /
          realQPoch (f n ^ 2) (f n ^ 2)) atTop (𝓝 (1 : ℝ)) := by
      first | exact hE4.div hE2 (one_ne_zero : (1 : ℝ) ≠ 0) | (have hsimpa_aux := hE4.div hE2 (one_ne_zero : (1 : ℝ) ≠ 0); simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hE4.div hE2 (one_ne_zero : (1 : ℝ) ≠ 0); simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hE4.div hE2 (one_ne_zero : (1 : ℝ) ≠ 0)
    exact ht.congr (fun n => (neg_euler15 (f n ^ 2) (pow_pos (h0 n) _)
      (powlt15 (f n) (h0 n) (h1 n) 2 (by norm_num))).symm)
  have hform (n : ℕ) : N15 (f n) =
      2 * realQPoch (f n ^ 2) (f n ^ 2) *
        realQPoch (-(f n ^ 2)) (f n ^ 2) ^ 2 := by
    unfold N15
    rw [thetaTwo_product (f n) (h0 n) (h1 n)]
    apply (div_eq_iff (Real.rpow_pos_of_pos (h0 n) _).ne').2
    ring
  have ht : Tendsto (fun n => 2 * realQPoch (f n ^ 2) (f n ^ 2) *
        realQPoch (-(f n ^ 2)) (f n ^ 2) ^ 2) atTop (𝓝 2) := by
    simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul hE2).mul (hW.pow 2)
  exact ht.congr (fun n => (hform n).symm)

private lemma thetaTwo_power15 (q : ℝ) (hq : 0 < q) (k : ℕ) :
    thetaTwo (q ^ k) = q ^ ((k : ℝ) / 4) * N15 (q ^ k) := by
  have hr : (q ^ k) ^ ((1 : ℝ) / 4) = q ^ ((k : ℝ) / 4) := by
    rw [← Real.rpow_natCast_mul hq.le k]
    congr 1
    ring
  unfold N15
  rw [← hr]
  have hp : 0 < (q ^ k) ^ ((1 : ℝ) / 4) :=
    Real.rpow_pos_of_pos (pow_pos hq _) _
  field_simp [hp.ne']

private lemma X_norm15 (q : ℝ) (hq : 0 < q) :
    X15 q = q ^ 2 * (N15 (q ^ 3) * N15 (q ^ 5)) := by
  have h3 := thetaTwo_power15 q hq 3
  have h5 := thetaTwo_power15 q hq 5
  have hr : q ^ ((3 : ℝ) / 4) * q ^ ((5 : ℝ) / 4) = q ^ (2 : ℕ) := by
    rw [← Real.rpow_add hq,
      show (3 : ℝ) / 4 + 5 / 4 = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  unfold X15
  calc
    _ = (q ^ ((3 : ℝ) / 4) * q ^ ((5 : ℝ) / 4)) *
        (N15 (q ^ 3) * N15 (q ^ 5)) := by rw [h3, h5]; norm_num <;> ring
    _ = _ := by rw [hr]

private noncomputable def Bdiff15 (q : ℝ) : ℝ :=
  (Z15 q - Y15 q) / q ^ 3

private lemma Bdiff_formula15 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    Bdiff15 q =
      2 * N15 (q ^ 6) ^ 2 * thetaThree (q ^ 5) /
        (thetaThree (q ^ 3) + thetaFour (q ^ 3)) +
      2 * thetaFour (q ^ 3) * q ^ 2 * N15 (q ^ 10) ^ 2 /
        (thetaThree (q ^ 5) + thetaFour (q ^ 5)) := by
  have h30 : 0 < q ^ 3 := pow_pos h0 _
  have h31 : q ^ 3 < 1 := powlt15 q h0 h1 3 (by norm_num)
  have h50 : 0 < q ^ 5 := pow_pos h0 _
  have h51 : q ^ 5 < 1 := powlt15 q h0 h1 5 (by norm_num)
  have hd3 := theta34_difference15 (q ^ 3) h30 h31
  have hd5 := theta34_difference15 (q ^ 5) h50 h51
  rw [show (q ^ 3) ^ 2 = q ^ 6 by ring] at hd3
  rw [show (q ^ 5) ^ 2 = q ^ 10 by ring] at hd5
  have ht6 : thetaTwo (q ^ 6) ^ 2 = q ^ 3 * N15 (q ^ 6) ^ 2 := by
    rw [thetaTwo_power15 q h0 6, mul_pow, ← Real.rpow_mul_natCast h0.le _ 2,
      show ((6 : ℕ) : ℝ) / 4 * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have ht10 : thetaTwo (q ^ 10) ^ 2 = q ^ 5 * N15 (q ^ 10) ^ 2 := by
    rw [thetaTwo_power15 q h0 10, mul_pow, ← Real.rpow_mul_natCast h0.le _ 2,
      show ((10 : ℕ) : ℝ) / 4 * ((2 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hp3 := theta_constants_pos (q ^ 3) h30 h31
  have hp5 := theta_constants_pos (q ^ 5) h50 h51
  unfold Bdiff15 Z15 Y15
  calc
    _ = ((thetaThree (q ^ 3) - thetaFour (q ^ 3)) * thetaThree (q ^ 5) +
        thetaFour (q ^ 3) * (thetaThree (q ^ 5) - thetaFour (q ^ 5))) / q ^ 3 := by ring
    _ = _ := by
      rw [hd3, hd5, ht6, ht10]
      field_simp [h0.ne', (add_pos hp3.2.1 hp3.2.2).ne',
        (add_pos hp5.2.1 hp5.2.2).ne'] <;> ring

private lemma R_norm15 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    R15 q / q ^ 4 =
      Real.sqrt (N15 (q ^ 3) * N15 (q ^ 5)) * Bdiff15 q /
        (U15 q + W15 q) := by
  obtain ⟨hu, hv, hw⟩ := roots15 q h0 h1
  obtain ⟨hus, hvs, hws⟩ := squares15 q h0 h1
  have hdiff : U15 q - W15 q =
      (Z15 q - Y15 q) / (U15 q + W15 q) := by
    apply (eq_div_iff (add_pos hu hw).ne').2
    nlinarith only [hus, hws]
  unfold R15 V15
  rw [X_norm15 q h0, Real.sqrt_mul (sq_nonneg q),
    Real.sqrt_sq h0.le, hdiff]
  unfold Bdiff15
  field_simp [h0.ne', (add_pos hu hw).ne'] <;> ring

private lemma D_norm15 (q : ℝ) (h0 : 0 < q) :
    D15 q / q ^ 4 =
      q ^ 2 * Bdiff15 (q ^ 2) + N15 (q ^ 6) * N15 (q ^ 10) := by
  have hx := X_norm15 (q ^ 2) (pow_pos h0 2)
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring,
    show (q ^ 2) ^ 3 = q ^ 6 by ring,
    show (q ^ 2) ^ 5 = q ^ 10 by ring] at hx
  unfold D15 Bdiff15
  rw [hx]
  field_simp [h0.ne'] <;> ring

private lemma defect_zero15 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    D15 q - R15 q = 0 := by
  let u : ℕ → ℝ := fun n => q ^ (2 ^ n : ℕ)
  have hu0 (n : ℕ) : 0 < u n := pow_pos h0 _
  have hu1 (n : ℕ) : u n < 1 :=
    powlt15 q h0 h1 _ (by positivity)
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
      (powlt15 q h0 h1 k hk)
    exact ⟨h3.congr (fun n => congrArg thetaThree (hcomm n k)),
      h4.congr (fun n => congrArg thetaFour (hcomm n k)),
      h2.congr (fun n => congrArg thetaTwo (hcomm n k))⟩
  have hN (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n => N15 (u n ^ k)) atTop (𝓝 2) := by
    apply N_limit15
    · simpa [zero_pow hk.ne'] using hu.pow k
    · intro n
      exact pow_pos (hu0 n) _
    · intro n
      exact powlt15 (u n) (hu0 n) (hu1 n) k hk
  have hZ (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n => Z15 (u n ^ k)) atTop (𝓝 1) := by
    have h := (hT (k * 3) (by omega)).1.mul (hT (k * 5) (by omega)).1
    simpa only [Z15, ← pow_mul, mul_one] using h
  have hY (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n => Y15 (u n ^ k)) atTop (𝓝 1) := by
    have h := (hT (k * 3) (by omega)).2.1.mul (hT (k * 5) (by omega)).2.1
    simpa only [Y15, ← pow_mul, mul_one] using h
  have hX (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n => X15 (u n ^ k)) atTop (𝓝 0) := by
    have h := (hT (k * 3) (by omega)).2.2.mul (hT (k * 5) (by omega)).2.2
    simpa only [X15, ← pow_mul, mul_zero] using h
  have hU (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n => U15 (u n ^ k)) atTop (𝓝 1) := by
    simpa [U15, Function.comp_def] using
      (Real.continuous_sqrt.tendsto (1 : ℝ)).comp (hZ k hk)
  have hV (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n => V15 (u n ^ k)) atTop (𝓝 0) := by
    simpa [V15, Function.comp_def] using
      (Real.continuous_sqrt.tendsto (0 : ℝ)).comp (hX k hk)
  have hW (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n => W15 (u n ^ k)) atTop (𝓝 1) := by
    simpa [W15, Function.comp_def] using
      (Real.continuous_sqrt.tendsto (1 : ℝ)).comp (hY k hk)
  have hZ0 : Tendsto (fun n => Z15 (u n)) atTop (𝓝 1) := by
    simpa only [pow_one] using hZ 1 (by norm_num)
  have hY0 : Tendsto (fun n => Y15 (u n)) atTop (𝓝 1) := by
    simpa only [pow_one] using hY 1 (by norm_num)
  have hX0 : Tendsto (fun n => X15 (u n)) atTop (𝓝 0) := by
    simpa only [pow_one] using hX 1 (by norm_num)
  have hU0 : Tendsto (fun n => U15 (u n)) atTop (𝓝 1) := by
    simpa only [pow_one] using hU 1 (by norm_num)
  have hW0 : Tendsto (fun n => W15 (u n)) atTop (𝓝 1) := by
    simpa only [pow_one] using hW 1 (by norm_num)
  have hNN : Tendsto (fun n => N15 (u n ^ 3) * N15 (u n ^ 5)) atTop (𝓝 4) := by
    have ht := (hN 3 (by norm_num)).mul (hN 5 (by norm_num))
    norm_num at ht
    exact ht
  have hNNroot : Tendsto
      (fun n => Real.sqrt (N15 (u n ^ 3) * N15 (u n ^ 5))) atTop (𝓝 2) := by
    have ht := (Real.continuous_sqrt.tendsto (4 : ℝ)).comp hNN
    have hs : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    simpa only [Function.comp_def, hs] using ht
  have hDen (k : ℕ) (hk : 0 < k) : Tendsto (fun n =>
      thetaThree (u n ^ k) + thetaFour (u n ^ k)) atTop (𝓝 2) := by
    have ht := (hT k hk).1.add (hT k hk).2.1
    norm_num at ht
    exact ht
  have hBd (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n => Bdiff15 (u n ^ k)) atTop (𝓝 4) := by
    have hq2 : Tendsto (fun n => u n ^ (k*2)) atTop (𝓝 0) := by
      simpa only [zero_pow (show k*2 ≠ 0 by omega)] using hu.pow (k*2)
    have ha := (((tendsto_const_nhds (x := (2 : ℝ))).mul
      ((hN (k*6) (by omega)).pow 2)).mul (hT (k*5) (by omega)).1).div
      (hDen (k*3) (by omega)) (by norm_num : (2 : ℝ) ≠ 0)
    have hb := ((((tendsto_const_nhds (x := (2 : ℝ))).mul
      (hT (k*3) (by omega)).2.1).mul hq2).mul ((hN (k*10) (by omega)).pow 2)).div
      (hDen (k*5) (by omega)) (by norm_num : (2 : ℝ) ≠ 0)
    have ht := ha.add hb
    norm_num at ht
    refine ht.congr (fun n => ?_)
    have he := Bdiff_formula15 (u n ^ k) (pow_pos (hu0 n) _)
      (powlt15 (u n) (hu0 n) (hu1 n) k hk)
    simp only [← pow_mul] at he
    exact he.symm
  have hBd0 : Tendsto (fun n => Bdiff15 (u n)) atTop (𝓝 4) := by
    simpa only [pow_one] using hBd 1 (by norm_num)
  have hRn : Tendsto (fun n => R15 (u n) / u n ^ 4) atTop (𝓝 4) := by
    have ht := (hNNroot.mul hBd0).div (hU0.add hW0)
      (by norm_num : (1 : ℝ) + 1 ≠ 0)
    norm_num at ht
    exact ht.congr (fun n => (R_norm15 (u n) (hu0 n) (hu1 n)).symm)
  have hDn : Tendsto (fun n => D15 (u n) / u n ^ 4) atTop (𝓝 4) := by
    have hq2 : Tendsto (fun n => u n ^ 2) atTop (𝓝 0) := by simpa using hu.pow 2
    have ht := (hq2.mul (hBd 2 (by norm_num))).add
      ((hN 6 (by norm_num)).mul (hN 10 (by norm_num)))
    norm_num at ht
    exact ht.congr (fun n => (D_norm15 (u n) (hu0 n)).symm)

  have hM2 : Tendsto (fun n => M15 (u n ^ 2)) atTop (𝓝 1) := by
    have ha := hU 2 (by norm_num)
    have hb := hV 2 (by norm_num)
    have hc := hW 2 (by norm_num)
    simpa [M15] using ((ha.mul hb).add (ha.mul hc)).sub (hb.mul hc)
  have hP : Tendsto (fun n => P15 (u n)) atTop (𝓝 4) := by
    have ht := (hZ0.add hY0).add ((tendsto_const_nhds (x := (2 : ℝ))).mul hM2)
    norm_num at ht
    simpa only [P15] using ht
  have hQ : Tendsto (fun n => Q15 (u n)) atTop (𝓝 4) := by
    simpa [Q15] using hP.sub ((tendsto_const_nhds (x := (2 : ℝ))).mul hX0)
  have hR2 : Tendsto (fun n => R15 (u n ^ 2)) atTop (𝓝 0) := by
    simpa [R15] using (hV 2 (by norm_num)).mul
      ((hU 2 (by norm_num)).sub (hW 2 (by norm_num)))
  have hL2 : Tendsto (fun n => L15 (u n ^ 2)) atTop (𝓝 2) := by
    have ht := (((hZ 4 (by norm_num)).add (hX 4 (by norm_num))).add
      (hY 4 (by norm_num))).add hR2
    have he (n : ℕ) : (u n ^ 2) ^ 2 = u n ^ 4 := by ring
    norm_num at ht
    simpa [L15, he] using ht
  let E : ℕ → ℝ := fun n => (D15 (u n) - R15 (u n)) / u n ^ 4
  let α : ℕ → ℝ := fun n => (D15 (u n) + R15 (u n)) / u n ^ 4 * P15 (u n)
  let β : ℕ → ℝ := fun n => 2 * L15 (u n ^ 2) * Q15 (u n)
  have hE : Tendsto E atTop (𝓝 0) := by
    have ht := hDn.sub hRn
    norm_num at ht
    simpa [E, sub_div] using ht
  have hα : Tendsto α atTop (𝓝 32) := by
    have ht := (hDn.add hRn).mul hP
    norm_num at ht
    simpa [α, add_div] using ht
  have hβ : Tendsto β atTop (𝓝 16) := by
    have ht := ((tendsto_const_nhds (x := (2 : ℝ))).mul hL2).mul hQ
    norm_num at ht
    exact ht
  have hαpos (n : ℕ) : 0 < α n := by
    exact mul_pos
      (div_pos (add_pos (D_pos15 (u n) (hu0 n) (hu1 n))
        (R_pos15 (u n) (hu0 n) (hu1 n))) (pow_pos (hu0 n) _))
      (P_pos15 (u n) (hu0 n) (hu1 n))
  have hEq (n : ℕ) : E n * α n = E (n+1) * β n := by
    dsimp only [E, α, β]
    rw [hstep n]
    calc
      _ = ((D15 (u n) - R15 (u n)) * (D15 (u n) + R15 (u n)) *
          P15 (u n)) / u n ^ 8 := by
        field_simp [(hu0 n).ne'] <;> ring
      _ = (2 * L15 (u n ^ 2) * (D15 (u n ^ 2) - R15 (u n ^ 2)) *
          Q15 (u n)) / u n ^ 8 := by
        rw [recurrence15 (u n) (hu0 n) (hu1 n)]
      _ = _ := by field_simp [(hu0 n).ne'] <;> ring
  have hαlarge : ∀ᶠ n in atTop, (24 : ℝ) < α n :=
    hα.eventually (Ioi_mem_nhds (by norm_num : (24 : ℝ) < 32))
  have hβabs : Tendsto (fun n => |β n|) atTop (𝓝 16) := by
    simpa using hβ.abs
  have hβsmall : ∀ᶠ n in atTop, |β n| < (24 : ℝ) :=
    hβabs.eventually (Iio_mem_nhds (by norm_num : (16 : ℝ) < 24))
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
  change (D15 (u 0) - R15 (u 0)) / u 0 ^ 4 = 0 at hzero
  rw [huq] at hzero
  simpa using (div_eq_iff (pow_ne_zero 4 h0.ne')).1 hzero

private lemma nome_sqrt15 (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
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

private lemma uniform15 (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    0 < nome a ∧ nome a < 1 ∧
      a = thetaModulus (nome a) ^ 2 ∧
      1-a = thetaComplement (nome a) ^ 2 := by
  have hk0 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hk1 : Real.sqrt a < 1 := by
    simpa using Real.sqrt_lt_sqrt ha.le ha1
  have hu := elliptic_nome_uniformization (Real.sqrt a) hk0 hk1
  dsimp only at hu
  rw [nome_sqrt15 a ha ha1] at hu
  obtain ⟨hq0, hq1, hk, hc, _⟩ := hu
  refine ⟨hq0, hq1, ?_, ?_⟩
  · rw [← hk, Real.sq_sqrt ha.le]
  · rw [← hc]
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
    rw [Real.sq_sqrt ha.le, Real.sq_sqrt (show 0 ≤ 1-a by linarith)]

private lemma eighth_fourth15 (t : ℝ) (ht : 0 < t) :
    ((t ^ (4 : ℕ)) ^ ((1 : ℝ) / 8)) ^ (2 : ℕ) = t := by
  rw [← Real.rpow_natCast_mul ht.le 4]
  rw [← Real.rpow_mul_natCast ht.le _ 2]
  rw [show ((4 : ℕ) : ℝ) * (1/8) * ((2 : ℕ) : ℝ) = 1 by norm_num,
    Real.rpow_one]

/-- Entry 17.3.15: `e17315` holds for all parameters. -/
theorem entry_17_3_15 (a b : ℝ) : RNotes.PartI.Chapter17.e17315 a b := by
  unfold e17315
  rintro ⟨g, hga, hgb⟩
  rcases hga with ⟨hg, hg1, ha, ha1, hna⟩
  rcases hgb with ⟨_, _, hb, hb1, hnb⟩
  let q := nome g
  change nome a = q ^ 3 at hna
  change nome b = q ^ 5 at hnb
  obtain ⟨hq0, hq1, _, _⟩ := uniform15 g hg hg1
  obtain ⟨_, _, haM, haC⟩ := uniform15 a ha ha1
  obtain ⟨_, _, hbM, hbC⟩ := uniform15 b hb hb1
  change 0 < q at hq0
  change q < 1 at hq1
  rw [hna] at haM haC
  rw [hnb] at hbM hbC
  have hp := theta_constants_pos (q ^ 3) (pow_pos hq0 _)
    (powlt15 q hq0 hq1 3 (by norm_num))
  have hp15 := theta_constants_pos (q ^ 5) (pow_pos hq0 _)
    (powlt15 q hq0 hq1 5 (by norm_num))

  obtain ⟨hz, hx, hy⟩ := pos15 q hq0 hq1
  obtain ⟨hu, hv, hw⟩ := roots15 q hq0 hq1
  obtain ⟨hus, hvs, hws⟩ := squares15 q hq0 hq1
  have hab : a*b = (X15 q / Z15 q) ^ 4 := by
    rw [haM, hbM]
    unfold thetaModulus X15 Z15
    field_simp [hp.2.1.ne', hp15.2.1.ne'] <;> ring
  have hcomp : (1-a)*(1-b) = (Y15 q / Z15 q) ^ 4 := by
    rw [haC, hbC]
    unfold thetaComplement Y15 Z15
    field_simp [hp.2.1.ne', hp15.2.1.ne'] <;> ring
  have hA2 : A a b ^ 2 = X15 q / Z15 q := by
    unfold A rp
    rw [hab]
    exact eighth_fourth15 _ (div_pos hx hz)
  have hB2 : B a b ^ 2 = Y15 q / Z15 q := by
    unfold B rp
    rw [hcomp]
    exact eighth_fourth15 _ (div_pos hy hz)
  have hA0 : 0 < A a b := Real.rpow_pos_of_pos (mul_pos ha hb) _
  have hB0 : 0 < B a b :=
    Real.rpow_pos_of_pos (mul_pos (sub_pos.mpr ha1) (sub_pos.mpr hb1)) _
  have hC : C a b = A a b * B a b := by
    unfold C A B rp
    rw [show a*b*(1-a)*(1-b) = (a*b)*((1-a)*(1-b)) by ring]
    exact Real.mul_rpow (mul_nonneg ha.le hb.le)
      (mul_nonneg (sub_nonneg.mpr ha1.le) (sub_nonneg.mpr hb1.le))
  have hUA : U15 q * A a b = V15 q := by
    apply positive_square_eq15 (mul_pos hu hA0) hv
    rw [mul_pow, hus, hA2, hvs]
    field_simp [hz.ne'] <;> ring
  have hUB : U15 q * B a b = W15 q := by
    apply positive_square_eq15 (mul_pos hu hB0) hw
    rw [mul_pow, hus, hB2, hws]
    field_simp [hz.ne'] <;> ring
  have hM : Z15 q * (A a b + B a b - C a b) = M15 q := by
    rw [hC, ← hus]
    calc
      _ = U15 q * (U15 q * A a b) + U15 q * (U15 q * B a b) -
          (U15 q * A a b) * (U15 q * B a b) := by ring
      _ = _ := by rw [hUA, hUB]; unfold M15; ring
  have hF : F15 q = 0 := by
    rw [F_factor15 q hq0 hq1, defect_zero15 q hq0 hq1]
    ring
  have hF' : Z15 q ^ 2 + X15 q ^ 2 + Y15 q ^ 2 = 2 * M15 q ^ 2 := by
    unfold F15 at hF
    linarith only [hF]
  have hsa : Real.sqrt (a*b) = (X15 q / Z15 q) ^ 2 := by
    rw [hab, show (X15 q / Z15 q)^4 = ((X15 q / Z15 q)^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
  have hsb : Real.sqrt ((1-a)*(1-b)) = (Y15 q / Z15 q) ^ 2 := by
    rw [hcomp, show (Y15 q / Z15 q)^4 = ((Y15 q / Z15 q)^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
  have hrad : 0 < (1+Real.sqrt (a*b)+Real.sqrt ((1-a)*(1-b)))/2 := by positivity
  have hS0 : 0 < S a b := Real.sqrt_pos.2 hrad
  have hSsq : S a b ^ 2 =
      (1+(X15 q / Z15 q)^2+(Y15 q / Z15 q)^2)/2 := by
    unfold S
    rw [Real.sq_sqrt hrad.le, hsa, hsb]
  have hSrel : 2 * Z15 q ^ 2 * S a b ^ 2 =
      Z15 q ^ 2 + X15 q ^ 2 + Y15 q ^ 2 := by
    rw [hSsq]
    field_simp [hz.ne'] <;> ring
  have hTrel : 2 * Z15 q ^ 2 * (A a b + B a b - C a b)^2 =
      Z15 q ^ 2 + X15 q ^ 2 + Y15 q ^ 2 := by
    calc
      _ = 2 * (Z15 q * (A a b + B a b - C a b))^2 := by ring
      _ = _ := by rw [hM, ← hF']
  have hzero : (2 * Z15 q ^ 2) *
      (S a b ^ 2 - (A a b + B a b - C a b)^2) = 0 := by
    linear_combination hSrel - hTrel
  have hsq := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left
    (ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 2) (pow_pos hz 2))))
  have hT0 : 0 < A a b + B a b - C a b := by
    by_contra! hh
    have hm := mul_nonpos_of_nonneg_of_nonpos hz.le hh
    rw [hM] at hm
    exact (not_le_of_gt (M_pos15 q hq0 hq1)) hm
  exact positive_square_eq15 hS0 hT0 hsq

end RNotes.PartI.Chapter17.Entry_17_3_15


