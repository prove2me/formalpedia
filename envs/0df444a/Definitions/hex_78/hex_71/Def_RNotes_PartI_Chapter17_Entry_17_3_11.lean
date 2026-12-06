-- Prove2me | Definitions.hex_78.hex_71.Def_RNotes_PartI_Chapter17_Entry_17_3_11
-- name    : RNotes_PartI_Chapter17_Entry_17_3_11
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T22:09:37.003471+00:00
-- url     : https://prove2.me/theorems/78714d6e-07c3-56ae-ba61-a6e5c421a8d1
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Entry_17_3_11
-- statement:
--   Support module `RNotes.PartI.Chapter17.Entry_17_3_11` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 25 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Entry_17_3_11 of the rnote repository at 163a232e.

import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_89.hex_78.Def_RNotes_PartI_Chapter05_ClassInvariantBridge

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 17.3.11

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 17.3.11.
The statement is the proposition `RNotes.PartI.Chapter17.e17311` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter17.Entry_17_3_11

open RNotes RNotes.PartI.Chapter17
open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter05.ClassInvariantBridge
open Filter Topology

private noncomputable def z7 (q : ℝ) : ℝ :=
  thetaThree q * thetaThree (q ^ 7)

private noncomputable def x7 (q : ℝ) : ℝ :=
  thetaTwo q * thetaTwo (q ^ 7)

private noncomputable def y7 (q : ℝ) : ℝ :=
  thetaFour q * thetaFour (q ^ 7)

private noncomputable def F7 (q : ℝ) : ℝ :=
  (z7 q - y7 q) ^ 2 + x7 q ^ 2 - 2 * x7 q * (z7 q + y7 q)

private noncomputable def H7 (q : ℝ) : ℝ :=
  (z7 q - y7 q) ^ 2 + x7 q ^ 2 + 2 * x7 q * (z7 q + y7 q)

private noncomputable def J7 (q : ℝ) : ℝ :=
  (z7 q - x7 q) ^ 2 + y7 q ^ 2 + 2 * y7 q * (z7 q + x7 q)

private lemma seven_pow_lt (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (n : ℕ) (hn : 0 < n) : q ^ n < 1 :=
  pow_lt_one₀ hq0.le hq1 hn.ne'

private lemma seven_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < z7 q ∧ 0 < x7 q ∧ 0 < y7 q := by
  obtain ⟨ha, hb, hc⟩ := theta_constants_pos q hq0 hq1
  obtain ⟨ha7, hb7, hc7⟩ := theta_constants_pos (q ^ 7)
    (pow_pos hq0 _) (seven_pow_lt q hq0 hq1 7 (by norm_num))
  exact ⟨mul_pos hb hb7, mul_pos ha ha7, mul_pos hc hc7⟩

private lemma seven_H_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < H7 q := by
  obtain ⟨hz, hx, hy⟩ := seven_pos q hq0 hq1
  unfold H7
  exact add_pos_of_nonneg_of_pos
    (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_pos (mul_pos (by norm_num) hx) (add_pos hz hy))

private lemma seven_J_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < J7 q := by
  obtain ⟨hz, hx, hy⟩ := seven_pos q hq0 hq1
  unfold J7
  exact add_pos_of_nonneg_of_pos
    (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_pos (mul_pos (by norm_num) hy) (add_pos hz hx))

private lemma three_four_mul (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    thetaThree q * thetaFour q = thetaFour (q ^ 2) ^ 2 := by
  obtain ⟨h3, h4, _⟩ := theta_duplication q hq0 hq1
  have hquart := theta_quartic (q ^ 2) (pow_pos hq0 _)
    (seven_pow_lt q hq0 hq1 2 (by norm_num))
  have hp := theta_constants_pos q hq0 hq1
  have hp2 := theta_constants_pos (q ^ 2) (pow_pos hq0 _)
    (seven_pow_lt q hq0 hq1 2 (by norm_num))
  have he : (thetaThree q * thetaFour q) ^ 2 =
      (thetaFour (q ^ 2) ^ 2) ^ 2 := by
    rw [mul_pow, h3, h4]
    nlinarith only [hquart]
  have hf : (thetaThree q * thetaFour q - thetaFour (q ^ 2) ^ 2) *
      (thetaThree q * thetaFour q + thetaFour (q ^ 2) ^ 2) = 0 := by
    nlinarith only [he]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right
    (ne_of_gt (add_pos (mul_pos hp.2.1 hp.2.2) (pow_pos hp2.2.2 _))))

private lemma seven_dup (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (z7 q - y7 q) ^ 2 =
      2 * (z7 (q ^ 2) ^ 2 + x7 (q ^ 2) ^ 2 - y7 (q ^ 2) ^ 2) ∧
    (z7 q + y7 q) ^ 2 =
      2 * (z7 (q ^ 2) ^ 2 + x7 (q ^ 2) ^ 2 + y7 (q ^ 2) ^ 2) ∧
    x7 q ^ 2 = 4 * z7 (q ^ 2) * x7 (q ^ 2) := by
  have h70 : 0 < q ^ 7 := pow_pos hq0 _
  have h71 : q ^ 7 < 1 := seven_pow_lt q hq0 hq1 7 (by norm_num)
  obtain ⟨h3, h4, h2⟩ := theta_duplication q hq0 hq1
  obtain ⟨h37, h47, h27⟩ := theta_duplication (q ^ 7) h70 h71
  have hpow : (q ^ 7) ^ 2 = (q ^ 2) ^ 7 := by ring
  rw [hpow] at h37 h47 h27
  have hs : z7 q ^ 2 + y7 q ^ 2 =
      2 * (z7 (q ^ 2) ^ 2 + x7 (q ^ 2) ^ 2) := by
    unfold z7 y7 x7
    rw [mul_pow, mul_pow, h3, h4, h37, h47]
    ring
  have hprod : z7 q * y7 q = y7 (q ^ 2) ^ 2 := by
    have h := three_four_mul q hq0 hq1
    have h7 := three_four_mul (q ^ 7) h70 h71
    rw [hpow] at h7
    unfold z7 y7
    calc
      _ = (thetaThree q * thetaFour q) *
          (thetaThree (q ^ 7) * thetaFour (q ^ 7)) := by ring
      _ = _ := by rw [h, h7]; ring
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = z7 q ^ 2 + y7 q ^ 2 - 2 * (z7 q * y7 q) := by ring
      _ = _ := by rw [hs, hprod]; ring
  · calc
      _ = z7 q ^ 2 + y7 q ^ 2 + 2 * (z7 q * y7 q) := by ring
      _ = _ := by rw [hs, hprod]; ring
  · unfold x7 z7
    rw [mul_pow, h2, h27]
    ring

private lemma seven_recurrence (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    F7 q * H7 q = 4 * F7 (q ^ 2) * J7 (q ^ 2) := by
  obtain ⟨hd, hs, hx⟩ := seven_dup q hq0 hq1
  calc
    _ = ((z7 q - y7 q) ^ 2 + x7 q ^ 2) ^ 2 -
        4 * x7 q ^ 2 * (z7 q + y7 q) ^ 2 := by
      unfold F7 H7
      ring
    _ = (2 * (z7 (q ^ 2) ^ 2 + x7 (q ^ 2) ^ 2 - y7 (q ^ 2) ^ 2) +
          4 * z7 (q ^ 2) * x7 (q ^ 2)) ^ 2 -
          4 * (4 * z7 (q ^ 2) * x7 (q ^ 2)) *
            (2 * (z7 (q ^ 2) ^ 2 + x7 (q ^ 2) ^ 2 + y7 (q ^ 2) ^ 2)) := by
      rw [hd, hs, hx]
    _ = _ := by unfold F7 J7; ring

private noncomputable def N7 (q : ℝ) : ℝ :=
  thetaTwo q / q ^ ((1 : ℝ) / 4)

-- The following two product lemmas reproduce the local Euler-product
-- arguments used in ThetaConstants, without using its private declarations.
private lemma seven_euler_limit {f : ℕ → ℝ}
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

private lemma seven_neg_euler (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    realQPoch (-x) x = realQPoch (x ^ 2) (x ^ 2) / realQPoch x x := by
  have hx : |x| < 1 := by simpa [abs_of_pos hx0] using hx1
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

private lemma seven_N_limit {f : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 0))
    (h0 : ∀ n, 0 < f n) (h1 : ∀ n, f n < 1) :
    Tendsto (fun n => N7 (f n)) atTop (𝓝 2) := by
  have hf2 : Tendsto (fun n => f n ^ 2) atTop (𝓝 0) := by
    simpa using hf.pow 2
  have hf4 : Tendsto (fun n => (f n ^ 2) ^ 2) atTop (𝓝 0) := by
    simpa using hf2.pow 2
  have hE2 := seven_euler_limit hf2
  have hE4 := seven_euler_limit hf4
  have hW : Tendsto (fun n => realQPoch (-(f n ^ 2)) (f n ^ 2))
      atTop (𝓝 1) := by
    have ht : Tendsto (fun n =>
        realQPoch ((f n ^ 2) ^ 2) ((f n ^ 2) ^ 2) /
          realQPoch (f n ^ 2) (f n ^ 2)) atTop (𝓝 (1 : ℝ)) := by
      first | exact hE4.div hE2 (one_ne_zero : (1 : ℝ) ≠ 0) | (have hsimpa_aux := hE4.div hE2 (one_ne_zero : (1 : ℝ) ≠ 0); simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hE4.div hE2 (one_ne_zero : (1 : ℝ) ≠ 0); simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hE4.div hE2 (one_ne_zero : (1 : ℝ) ≠ 0)
    exact ht.congr (fun n => (seven_neg_euler (f n ^ 2) (pow_pos (h0 n) _)
      (seven_pow_lt (f n) (h0 n) (h1 n) 2 (by norm_num))).symm)
  have hform (n : ℕ) : N7 (f n) =
      2 * realQPoch (f n ^ 2) (f n ^ 2) *
        realQPoch (-(f n ^ 2)) (f n ^ 2) ^ 2 := by
    unfold N7
    rw [thetaTwo_product (f n) (h0 n) (h1 n)]
    apply (div_eq_iff (Real.rpow_pos_of_pos (h0 n) _).ne').2
    ring
  have ht : Tendsto (fun n => 2 * realQPoch (f n ^ 2) (f n ^ 2) *
        realQPoch (-(f n ^ 2)) (f n ^ 2) ^ 2) atTop (𝓝 2) := by
    simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul hE2).mul (hW.pow 2)
  exact ht.congr (fun n => (hform n).symm)

private lemma seven_two_pow (q : ℝ) (hq : 0 < q) (k : ℕ) :
    thetaTwo (q ^ k) = q ^ ((k : ℝ) / 4) * N7 (q ^ k) := by
  have hr : (q ^ k) ^ ((1 : ℝ) / 4) = q ^ ((k : ℝ) / 4) := by
    rw [← Real.rpow_natCast_mul hq.le k]
    congr 1
    ring
  unfold N7
  rw [← hr]
  have hp : 0 < (q ^ k) ^ ((1 : ℝ) / 4) :=
    Real.rpow_pos_of_pos (pow_pos hq _) _
  field_simp [hp.ne']

private lemma seven_x_norm (q : ℝ) (hq : 0 < q) :
    x7 q = q ^ 2 * (N7 q * N7 (q ^ 7)) := by
  have h1 : thetaTwo q = q ^ ((1 : ℝ) / 4) * N7 q := by
    simpa using seven_two_pow q hq 1
  have h7 : thetaTwo (q ^ 7) = q ^ ((7 : ℝ) / 4) * N7 (q ^ 7) := by
    simpa using seven_two_pow q hq 7
  have hr : q ^ ((1 : ℝ) / 4) * q ^ ((7 : ℝ) / 4) = q ^ (2 : ℕ) := by
    rw [← Real.rpow_add hq]
    rw [show (1 : ℝ) / 4 + 7 / 4 = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  unfold x7
  calc
    _ = (q ^ ((1 : ℝ) / 4) * q ^ ((7 : ℝ) / 4)) *
        (N7 q * N7 (q ^ 7)) := by rw [h1, h7]; ring
    _ = _ := by rw [hr]

private lemma seven_D_norm (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (z7 q - y7 q) ^ 2 / q ^ 2 =
      2 * (2 * N7 (q ^ 4) ^ 2 * thetaThree (q ^ 14) ^ 2 +
        2 * thetaFour (q ^ 2) ^ 2 * q ^ 12 * N7 (q ^ 28) ^ 2 +
        q ^ 6 * (N7 (q ^ 2) * N7 (q ^ 14)) ^ 2) := by
  obtain ⟨hd, _, _⟩ := seven_dup q hq0 hq1
  obtain ⟨h32, h42, _⟩ := theta_duplication (q ^ 2) (pow_pos hq0 _)
    (seven_pow_lt q hq0 hq1 2 (by norm_num))
  obtain ⟨h314, h414, _⟩ := theta_duplication (q ^ 14) (pow_pos hq0 _)
    (seven_pow_lt q hq0 hq1 14 (by norm_num))
  have hp4 : (q ^ 2) ^ 2 = q ^ 4 := by ring
  have hp14 : (q ^ 2) ^ 7 = q ^ 14 := by ring
  have hp28 : (q ^ 14) ^ 2 = q ^ 28 := by ring
  rw [hp4] at h32 h42
  rw [hp28] at h314 h414
  have hd2 : thetaThree (q ^ 2) ^ 2 - thetaFour (q ^ 2) ^ 2 =
      2 * thetaTwo (q ^ 4) ^ 2 := by rw [h32, h42]; ring
  have hd14 : thetaThree (q ^ 14) ^ 2 - thetaFour (q ^ 14) ^ 2 =
      2 * thetaTwo (q ^ 28) ^ 2 := by rw [h314, h414]; ring
  have ht4 : thetaTwo (q ^ 4) = q * N7 (q ^ 4) := by
    have h := seven_two_pow q hq0 4
    rw [show ((4 : ℕ) : ℝ) / 4 = 1 by norm_num, Real.rpow_one] at h
    exact h
  have ht28 : thetaTwo (q ^ 28) = q ^ 7 * N7 (q ^ 28) := by
    have h := seven_two_pow q hq0 28
    rw [show ((28 : ℕ) : ℝ) / 4 = ((7 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at h
    exact h
  have hUW : z7 (q ^ 2) ^ 2 - y7 (q ^ 2) ^ 2 =
      2 * (q * N7 (q ^ 4)) ^ 2 * thetaThree (q ^ 14) ^ 2 +
      thetaFour (q ^ 2) ^ 2 * (2 * (q ^ 7 * N7 (q ^ 28)) ^ 2) := by
    calc
      _ = (thetaThree (q ^ 2) ^ 2 - thetaFour (q ^ 2) ^ 2) *
          thetaThree (q ^ 14) ^ 2 +
          thetaFour (q ^ 2) ^ 2 *
            (thetaThree (q ^ 14) ^ 2 - thetaFour (q ^ 14) ^ 2) := by
        unfold z7 y7
        rw [hp14]
        ring
      _ = _ := by rw [hd2, hd14, ht4, ht28]
  have hx : x7 (q ^ 2) = q ^ 4 * (N7 (q ^ 2) * N7 (q ^ 14)) := by
    have h := seven_x_norm (q ^ 2) (pow_pos hq0 _)
    rw [hp4, hp14] at h
    exact h
  calc
    _ = 2 * ((z7 (q ^ 2) ^ 2 - y7 (q ^ 2) ^ 2) + x7 (q ^ 2) ^ 2) /
        q ^ 2 := by rw [hd]; ring
    _ = _ := by
      rw [hUW, hx]
      field_simp [hq0.ne'] <;> ring

private lemma seven_defect_zero (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    F7 q = 0 := by
  let u : ℕ → ℝ := fun n => q ^ (2 ^ n : ℕ)
  have hu0 (n : ℕ) : 0 < u n := pow_pos hq0 _
  have hu1 (n : ℕ) : u n < 1 :=
    seven_pow_lt q hq0 hq1 _ (by positivity)
  have hu : Tendsto u atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp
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
    obtain ⟨h3, h4, h2⟩ := theta_dyadic_limits (q ^ k) (pow_pos hq0 _)
      (seven_pow_lt q hq0 hq1 k hk)
    exact ⟨h3.congr (fun n => congrArg thetaThree (hcomm n k)),
      h4.congr (fun n => congrArg thetaFour (hcomm n k)),
      h2.congr (fun n => congrArg thetaTwo (hcomm n k))⟩
  have hN (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n => N7 (u n ^ k)) atTop (𝓝 2) := by
    apply seven_N_limit
    · simpa [zero_pow hk.ne'] using hu.pow k
    · intro n
      exact pow_pos (hu0 n) _
    · intro n
      exact seven_pow_lt (u n) (hu0 n) (hu1 n) k hk
  have hZ (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n => z7 (u n ^ k)) atTop (𝓝 1) := by
    have h := (hT k hk).1.mul (hT (k * 7) (by omega)).1
    simpa only [z7, ← pow_mul, mul_one] using h
  have hY (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n => y7 (u n ^ k)) atTop (𝓝 1) := by
    have h := (hT k hk).2.1.mul (hT (k * 7) (by omega)).2.1
    simpa only [y7, ← pow_mul, mul_one] using h
  have hX (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n => x7 (u n ^ k)) atTop (𝓝 0) := by
    have h := (hT k hk).2.2.mul (hT (k * 7) (by omega)).2.2
    simpa only [x7, ← pow_mul, mul_zero] using h
  have hZ0 : Tendsto (fun n => z7 (u n)) atTop (𝓝 1) := by
    simpa only [pow_one] using hZ 1 (by norm_num)
  have hY0 : Tendsto (fun n => y7 (u n)) atTop (𝓝 1) := by
    simpa only [pow_one] using hY 1 (by norm_num)
  have hX0 : Tendsto (fun n => x7 (u n)) atTop (𝓝 0) := by
    simpa only [pow_one] using hX 1 (by norm_num)
  have hXN : Tendsto (fun n => x7 (u n) / u n ^ 2) atTop (𝓝 4) := by
    have ht : Tendsto (fun n => N7 (u n) * N7 (u n ^ 7)) atTop (𝓝 4) := by
      have h := (hN 1 (by norm_num)).mul (hN 7 (by norm_num))
      norm_num [pow_one] at h
      exact h
    apply ht.congr
    intro n
    rw [seven_x_norm (u n) (hu0 n)]
    field_simp [(hu0 n).ne'] <;> ring
  have h12 : Tendsto (fun n => u n ^ 12) atTop (𝓝 0) := by simpa using hu.pow 12
  have h6 : Tendsto (fun n => u n ^ 6) atTop (𝓝 0) := by simpa using hu.pow 6
  have hD1 : Tendsto (fun n => 2 * N7 (u n ^ 4) ^ 2 *
      thetaThree (u n ^ 14) ^ 2) atTop (𝓝 8) := by
    have h := ((tendsto_const_nhds (x := (2 : ℝ))).mul
      ((hN 4 (by norm_num)).pow 2)).mul ((hT 14 (by norm_num)).1.pow 2)
    norm_num at h
    exact h
  have hD2 : Tendsto (fun n => 2 * thetaFour (u n ^ 2) ^ 2 *
      u n ^ 12 * N7 (u n ^ 28) ^ 2) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := (2 : ℝ))).mul
      ((hT 2 (by norm_num)).2.1.pow 2)).mul h12).mul
        ((hN 28 (by norm_num)).pow 2)
  have hD3 : Tendsto (fun n => u n ^ 6 *
      (N7 (u n ^ 2) * N7 (u n ^ 14)) ^ 2) atTop (𝓝 0) := by
    simpa using h6.mul (((hN 2 (by norm_num)).mul (hN 14 (by norm_num))).pow 2)
  have hD : Tendsto (fun n => (z7 (u n) - y7 (u n)) ^ 2 / u n ^ 2)
      atTop (𝓝 16) := by
    have ht := (tendsto_const_nhds (x := (2 : ℝ))).mul ((hD1.add hD2).add hD3)
    norm_num at ht
    exact ht.congr (fun n => (seven_D_norm (u n) (hu0 n) (hu1 n)).symm)
  let E : ℕ → ℝ := fun n => F7 (u n) / u n ^ 2
  let H : ℕ → ℝ := fun n => H7 (u n) / u n ^ 2
  have hE : Tendsto E atTop (𝓝 0) := by
    have ht := (hD.add (hXN.mul hX0)).sub
      (((tendsto_const_nhds (x := (2 : ℝ))).mul hXN).mul (hZ0.add hY0))
    norm_num at ht
    apply ht.congr
    intro n
    dsimp only [E, F7]
    field_simp [(hu0 n).ne'] <;> ring
  have hH : Tendsto H atTop (𝓝 32) := by
    have ht := hE.add
      (((tendsto_const_nhds (x := (4 : ℝ))).mul hXN).mul (hZ0.add hY0))
    norm_num at ht
    apply ht.congr
    intro n
    dsimp only [H, E, F7, H7]
    field_simp [(hu0 n).ne'] <;> ring
  have hJ : Tendsto (fun n => J7 (u n ^ 2)) atTop (𝓝 4) := by
    have hz := hZ 2 (by norm_num)
    have hx := hX 2 (by norm_num)
    have hy := hY 2 (by norm_num)
    have ht := (((hz.sub hx).pow 2).add (hy.pow 2)).add
      (((tendsto_const_nhds (x := (2 : ℝ))).mul hy).mul (hz.add hx))
    norm_num at ht
    exact ht
  have hJ4 : Tendsto (fun n => 4 * J7 (u n ^ 2)) atTop (𝓝 16) := by
    have ht := (tendsto_const_nhds (x := (4 : ℝ))).mul hJ
    norm_num at ht
    exact ht
  have hEq (n : ℕ) : E n * H n = 4 * E (n + 1) * J7 (u n ^ 2) := by
    change F7 (u n) / u n ^ 2 * (H7 (u n) / u n ^ 2) =
      4 * (F7 (u (n + 1)) / u (n + 1) ^ 2) * J7 (u n ^ 2)
    rw [hstep n]
    calc
      _ = (F7 (u n) * H7 (u n)) / u n ^ 4 := by
        field_simp [(hu0 n).ne'] <;> ring
      _ = (4 * F7 (u n ^ 2) * J7 (u n ^ 2)) / u n ^ 4 := by
        rw [seven_recurrence (u n) (hu0 n) (hu1 n)]
      _ = _ := by field_simp [(hu0 n).ne'] <;> ring
  have hHpos (n : ℕ) : 0 < H n :=
    div_pos (seven_H_pos (u n) (hu0 n) (hu1 n)) (pow_pos (hu0 n) _)
  have hJpos (n : ℕ) : 0 < J7 (u n ^ 2) :=
    seven_J_pos _ (pow_pos (hu0 n) _)
      (seven_pow_lt (u n) (hu0 n) (hu1 n) 2 (by norm_num))
  have hLarge : ∀ᶠ n in atTop, (24 : ℝ) < H n :=
    hH.eventually (Ioi_mem_nhds (by norm_num : (24 : ℝ) < 32))
  have hSmall : ∀ᶠ n in atTop, 4 * J7 (u n ^ 2) < (24 : ℝ) :=
    hJ4.eventually (Iio_mem_nhds (by norm_num : (16 : ℝ) < 24))
  have hEv : ∀ᶠ n in atTop, 4 * J7 (u n ^ 2) ≤ H n := by
    filter_upwards [hLarge, hSmall] with n hn hm
    exact (hm.trans hn).le
  obtain ⟨N, hNstage⟩ := eventually_atTop.1 hEv
  have hmono (n : ℕ) (hn : N ≤ n) : |E n| ≤ |E (n + 1)| := by
    have he := congrArg abs (hEq n)
    simp only [abs_mul, abs_of_pos (hHpos n), abs_of_pos (hJpos n),
      abs_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num)] at he
    have hc := mul_le_mul_of_nonneg_left (hNstage n hn) (abs_nonneg (E (n + 1)))
    have hm : |E n| * H n ≤ |E (n + 1)| * H n := by
      nlinarith only [he, hc]
    by_contra! hbad
    exact (not_lt_of_ge hm) (mul_lt_mul_of_pos_right hbad (hHpos n))
  have htail (k : ℕ) : |E N| ≤ |E (N + k)| := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hnk : N ≤ N + k := by omega
      simpa only [Nat.add_succ] using (ih.trans (hmono (N + k) hnk))
  have habs : Tendsto (fun n => |E n|) atTop (𝓝 0) := by
    simpa using hE.abs
  have htailEv : ∀ᶠ n in atTop, |E N| ≤ |E n| := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have he : N + (n - N) = n := by omega
    simpa only [he] using htail (n - N)
  have hEN : E N = 0 :=
    abs_eq_zero.mp (le_antisymm (ge_of_tendsto habs htailEv) (abs_nonneg _))
  have hback (n : ℕ) : E n = 0 → E 0 = 0 := by
    induction n with
    | zero => exact id
    | succ n ih =>
      intro hn
      have hz : E n * H n = 0 := by
        have hh := hEq n
        rw [show E (n + 1) = 0 from hn] at hh
        simpa using hh
      exact ih ((mul_eq_zero.mp hz).resolve_right (hHpos n).ne')
  have hzero := hback N hEN
  have huq : u 0 = q := by simp [u]
  change F7 (u 0) / u 0 ^ 2 = 0 at hzero
  rw [huq] at hzero
  simpa using (div_eq_iff (pow_ne_zero 2 hq0.ne')).1 hzero

private lemma seven_nome_sqrt (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    ellipticNome (Real.sqrt a) = nome a := by
  have hK (x : ℝ) (hx : 0 ≤ x) : completeEllipticK (Real.sqrt x) = K x := by
    unfold completeEllipticK K
    rw [Real.sq_sqrt hx]
  have hc : RNotes.PartI.Chapter05.ClassInvariantDefs.compl (Real.sqrt a) = Real.sqrt (1 - a) := by
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
    rw [Real.sq_sqrt ha.le]
  unfold ellipticNome ratioNome nome
  rw [hc, hK a ha.le, hK (1 - a) (by linarith)]
  congr 1 <;> ring

private lemma seven_uniform (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    0 < nome a ∧ nome a < 1 ∧
      a = thetaModulus (nome a) ^ 2 ∧
      1 - a = thetaComplement (nome a) ^ 2 := by
  have hk0 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hk1 : Real.sqrt a < 1 := by
    simpa using Real.sqrt_lt_sqrt ha.le ha1
  have hu := elliptic_nome_uniformization (Real.sqrt a) hk0 hk1
  dsimp only at hu
  rw [seven_nome_sqrt a ha ha1] at hu
  obtain ⟨hq0, hq1, hk, hc, _⟩ := hu
  refine ⟨hq0, hq1, ?_, ?_⟩
  · rw [← hk, Real.sq_sqrt ha.le]
  · rw [← hc, RNotes.PartI.Chapter05.ClassInvariantDefs.compl,
      Real.sq_sqrt ha.le,
      Real.sq_sqrt (show 0 ≤ 1 - a by linarith)]

private lemma seven_eighth_fourth (t : ℝ) (ht : 0 < t) :
    ((t ^ (4 : ℕ)) ^ ((1 : ℝ) / 8)) ^ (2 : ℕ) = t := by
  rw [← Real.rpow_natCast_mul ht.le 4]
  rw [← Real.rpow_mul_natCast ht.le _ 2]
  rw [show ((4 : ℕ) : ℝ) * (1 / 8) * ((2 : ℕ) : ℝ) = 1 by norm_num,
    Real.rpow_one]

/-- Entry 17.3.11: `e17311` holds for all parameters. -/
theorem entry_17_3_11 (a b : ℝ) : RNotes.PartI.Chapter17.e17311 a b := by
  unfold e17311
  rintro ⟨ha, ha1, hb, hb1, hdeg⟩
  let q := nome a
  change nome b = q ^ 7 at hdeg
  obtain ⟨hq0, hq1, haM, haC⟩ := seven_uniform a ha ha1
  obtain ⟨_, _, hbM, hbC⟩ := seven_uniform b hb hb1
  change 0 < q at hq0
  change q < 1 at hq1
  change a = thetaModulus q ^ 2 at haM
  change 1 - a = thetaComplement q ^ 2 at haC
  rw [hdeg] at hbM hbC
  have hp := theta_constants_pos q hq0 hq1
  have hp7 := theta_constants_pos (q ^ 7) (pow_pos hq0 _)
    (seven_pow_lt q hq0 hq1 7 (by norm_num))
  obtain ⟨hz, hx, hy⟩ := seven_pos q hq0 hq1
  have hab : a * b = (x7 q / z7 q) ^ 4 := by
    rw [haM, hbM]
    unfold thetaModulus x7 z7
    field_simp [hp.2.1.ne', hp7.2.1.ne'] <;> ring
  have hcomp : (1 - a) * (1 - b) = (y7 q / z7 q) ^ 4 := by
    rw [haC, hbC]
    unfold thetaComplement y7 z7
    field_simp [hp.2.1.ne', hp7.2.1.ne'] <;> ring
  have hA2 : A a b ^ 2 = x7 q / z7 q := by
    unfold A rp
    rw [hab]
    exact seven_eighth_fourth _ (div_pos hx hz)
  have hB2 : B a b ^ 2 = y7 q / z7 q := by
    unfold B rp
    rw [hcomp]
    exact seven_eighth_fourth _ (div_pos hy hz)
  have hZA : z7 q * A a b ^ 2 = x7 q := by
    rw [hA2]
    field_simp [hz.ne'] <;> ring
  have hZB : z7 q * B a b ^ 2 = y7 q := by
    rw [hB2]
    field_simp [hz.ne'] <;> ring
  have hA0 : 0 < A a b := Real.rpow_pos_of_pos (mul_pos ha hb) _
  have hB0 : 0 < B a b :=
    Real.rpow_pos_of_pos (mul_pos (sub_pos.mpr ha1) (sub_pos.mpr hb1)) _
  have hA1 : A a b < 1 := by
    have ht : a * b < 1 := by
      nlinarith only [ha1, mul_pos ha (sub_pos.mpr hb1)]
    unfold A rp
    simpa using Real.rpow_lt_rpow (mul_nonneg ha.le hb.le) ht
      (by norm_num : (0 : ℝ) < 1 / 8)
  have hB1 : B a b < 1 := by
    have ht : (1 - a) * (1 - b) < 1 := by
      nlinarith only [ha, mul_pos (sub_pos.mpr ha1) hb]
    unfold B rp
    simpa using Real.rpow_lt_rpow
      (mul_nonneg (sub_nonneg.mpr ha1.le) (sub_nonneg.mpr hb1.le)) ht
      (by norm_num : (0 : ℝ) < 1 / 8)
  have hf : z7 q ^ 2 *
      ((1 - (A a b + B a b) ^ 2) * (1 - (A a b - B a b) ^ 2)) = 0 := by
    calc
      _ = (z7 q - z7 q * A a b ^ 2 - z7 q * B a b ^ 2) ^ 2 -
          4 * (z7 q * A a b ^ 2) * (z7 q * B a b ^ 2) := by ring
      _ = F7 q := by rw [hZA, hZB]; unfold F7; ring
      _ = 0 := seven_defect_zero q hq0 hq1
  have hf' := (mul_eq_zero.mp hf).resolve_left (pow_ne_zero 2 hz.ne')
  have hdiff : 0 < 1 - (A a b - B a b) ^ 2 := by
    have h := mul_pos (show 0 < 1 - (A a b - B a b) by linarith)
      (show 0 < 1 + (A a b - B a b) by linarith)
    nlinarith only [h]
  have hsumSq : (A a b + B a b) ^ 2 = 1 := by
    have h := (mul_eq_zero.mp hf').resolve_right hdiff.ne'
    linarith
  have hfac : (A a b + B a b - 1) * (A a b + B a b + 1) = 0 := by
    nlinarith only [hsumSq]
  have hsum : A a b + B a b - 1 = 0 :=
    (mul_eq_zero.mp hfac).resolve_right (ne_of_gt (by linarith))
  linarith

end RNotes.PartI.Chapter17.Entry_17_3_11


