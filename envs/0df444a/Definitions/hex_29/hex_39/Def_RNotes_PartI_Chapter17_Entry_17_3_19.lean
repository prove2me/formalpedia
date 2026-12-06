-- Prove2me | Definitions.hex_29.hex_39.Def_RNotes_PartI_Chapter17_Entry_17_3_19
-- name    : RNotes_PartI_Chapter17_Entry_17_3_19
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T22:13:28.790226+00:00
-- url     : https://prove2.me/theorems/2939702c-c768-51d0-94e2-4c1c32a3efa2
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Entry_17_3_19
-- statement:
--   Support module `RNotes.PartI.Chapter17.Entry_17_3_19` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 66 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Entry_17_3_19 of the rnote repository at 163a232e.

import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_89.hex_78.Def_RNotes_PartI_Chapter05_ClassInvariantBridge
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 17.3.19

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 17.3.19.
The statement is the proposition `RNotes.PartI.Chapter17.e17319` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter17.Entry_17_3_19

open RNotes RNotes.PartI.Chapter17
open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter05.ClassInvariantBridge
open Filter Topology

private noncomputable def Z47 (q : ℝ) : ℝ :=
  thetaThree q * thetaThree (q ^ 47)

private noncomputable def X47 (q : ℝ) : ℝ :=
  thetaTwo q * thetaTwo (q ^ 47)

private noncomputable def Y47 (q : ℝ) : ℝ :=
  thetaFour q * thetaFour (q ^ 47)

private noncomputable def U47 (q : ℝ) : ℝ := Real.sqrt (Z47 q)
private noncomputable def V47 (q : ℝ) : ℝ := Real.sqrt (X47 q)
private noncomputable def W47 (q : ℝ) : ℝ := Real.sqrt (Y47 q)

private noncomputable def k47 (q : ℝ) : ℝ :=
  (U47 q * V47 q * W47 q / 2) ^ ((1 : ℝ) / 3)

private noncomputable def T47 (q : ℝ) : ℝ := Z47 (q ^ 2) + X47 (q ^ 2)
private noncomputable def P47 (q : ℝ) : ℝ := Z47 q + Y47 q
private noncomputable def D47 (q : ℝ) : ℝ := Z47 (q ^ 2) + X47 (q ^ 2) - Y47 (q ^ 2)

private noncomputable def s47 (q : ℝ) : ℝ :=
  U47 (q ^ 2) + V47 (q ^ 2) + W47 (q ^ 2)

private noncomputable def F47 (q : ℝ) : ℝ :=
  U47 (q ^ 2) ^ 2 + V47 (q ^ 2) ^ 2 + W47 (q ^ 2) ^ 2 -
    2 * U47 (q ^ 2) * V47 (q ^ 2) - 2 * U47 (q ^ 2) * W47 (q ^ 2) -
    2 * V47 (q ^ 2) * W47 (q ^ 2) - 2 * k47 (q ^ 2) * s47 q -
    8 * k47 (q ^ 2) ^ 2

private noncomputable def Ksum47 (q : ℝ) : ℝ :=
  U47 (q ^ 2) ^ 2 + V47 (q ^ 2) ^ 2 + W47 (q ^ 2) ^ 2 +
    2 * k47 (q ^ 2) * s47 q

private noncomputable def A47 (q : ℝ) : ℝ :=
  U47 (q ^ 2) ^ 2 + V47 (q ^ 2) ^ 2 -
    U47 (q ^ 2) * V47 (q ^ 2) - 2 * k47 (q ^ 2) ^ 2

private noncomputable def B47 (q : ℝ) : ℝ := A47 q + W47 (q ^ 2) * k47 (q ^ 2)

private noncomputable def J47 (q : ℝ) : ℝ :=
  s47 q ^ 2 - 2 * U47 (q ^ 2) * V47 (q ^ 2) -
    2 * k47 (q ^ 2) * (U47 (q ^ 2) + V47 (q ^ 2) + 2 * W47 (q ^ 2))

private noncomputable def H47 (q : ℝ) : ℝ := A47 q - P47 q / 2
private noncomputable def R47 (q : ℝ) : ℝ := k47 q * (U47 q + W47 q)

private noncomputable def G47 (q : ℝ) : ℝ :=
  T47 q - (P47 q + X47 q) / 2 - k47 q * (U47 q + V47 q + W47 q)

private noncomputable def alpha47 (q : ℝ) : ℝ :=
  (H47 q + R47 q) * s47 q * (s47 q - 2 * k47 (q ^ 2))

private noncomputable def beta47 (q : ℝ) : ℝ :=
  (P47 q + Ksum47 q) * J47 q -
    2 * B47 q * s47 q * (s47 q - 2 * k47 (q ^ 2))

private lemma powlt47 (q : ℝ) (h0 : 0 < q) (h1 : q < 1)
    (k : ℕ) (hk : 0 < k) : q ^ k < 1 :=
  pow_lt_one₀ h0.le h1 hk.ne'

private lemma pos47 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < Z47 q ∧ 0 < X47 q ∧ 0 < Y47 q := by
  obtain ⟨ha, hb, hc⟩ := theta_constants_pos q h0 h1
  obtain ⟨ha', hb', hc'⟩ := theta_constants_pos (q ^ 47)
    (pow_pos h0 _) (powlt47 q h0 h1 47 (by norm_num))
  exact ⟨mul_pos hb hb', mul_pos ha ha', mul_pos hc hc'⟩

private lemma roots47 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < U47 q ∧ 0 < V47 q ∧ 0 < W47 q := by
  obtain ⟨hz, hx, hy⟩ := pos47 q h0 h1
  exact ⟨Real.sqrt_pos.2 hz, Real.sqrt_pos.2 hx, Real.sqrt_pos.2 hy⟩

private lemma squares47 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    U47 q ^ 2 = Z47 q ∧ V47 q ^ 2 = X47 q ∧ W47 q ^ 2 = Y47 q := by
  obtain ⟨hz, hx, hy⟩ := pos47 q h0 h1
  exact ⟨Real.sq_sqrt hz.le, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le⟩

private lemma positive_square_eq47 {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a ^ 2 = b ^ 2) : a = b := by
  have hf : (a-b)*(a+b)=0 := by nlinarith only [h]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (add_pos ha hb).ne')

private lemma theta34_product47 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    thetaThree q * thetaFour q = thetaFour (q ^ 2) ^ 2 := by
  obtain ⟨h3, h4, _⟩ := theta_duplication q h0 h1
  have hp := theta_constants_pos q h0 h1
  have hp2 := theta_constants_pos (q ^ 2) (pow_pos h0 _)
    (powlt47 q h0 h1 2 (by norm_num))
  have hquart := theta_quartic (q ^ 2) (pow_pos h0 _)
    (powlt47 q h0 h1 2 (by norm_num))
  apply positive_square_eq47 (mul_pos hp.2.1 hp.2.2) (pow_pos hp2.2.2 _)
  rw [mul_pow, h3, h4]
  nlinarith only [hquart]

private lemma theta34_difference47 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    thetaThree q - thetaFour q =
      2 * thetaTwo (q ^ 2) ^ 2 / (thetaThree q + thetaFour q) := by
  obtain ⟨h3, h4, _⟩ := theta_duplication q h0 h1
  have hp := theta_constants_pos q h0 h1
  apply (eq_div_iff (add_pos hp.2.1 hp.2.2).ne').2
  nlinarith only [h3, h4]

private lemma Y_lt_Z47 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    Y47 q < Z47 q := by
  have hp := theta_constants_pos q h0 h1
  have h70 : 0 < q ^ 47 := pow_pos h0 _
  have h71 : q ^ 47 < 1 := powlt47 q h0 h1 47 (by norm_num)
  have hp' := theta_constants_pos (q ^ 47) h70 h71
  have ht (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
      thetaFour s < thetaThree s := by
    have h := theta34_difference47 s hs0 hs1
    have hh := theta_constants_pos s hs0 hs1
    have hh2 := theta_constants_pos (s ^ 2) (pow_pos hs0 _)
      (powlt47 s hs0 hs1 2 (by norm_num))
    have hpos : 0 < 2 * thetaTwo (s ^ 2) ^ 2 /
        (thetaThree s + thetaFour s) :=
      div_pos (mul_pos (by norm_num) (pow_pos hh2.1 _))
        (add_pos hh.2.1 hh.2.2)
    linarith only [h, hpos]
  unfold Y47 Z47
  exact (mul_lt_mul_of_pos_right (ht q h0 h1) hp'.2.2).trans
    (mul_lt_mul_of_pos_left (ht (q ^ 47) h70 h71) hp.2.1)

private lemma dup47 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    Z47 q ^ 2 + Y47 q ^ 2 =
      2 * (Z47 (q ^ 2) ^ 2 + X47 (q ^ 2) ^ 2) ∧
    X47 q ^ 2 = 4 * Z47 (q ^ 2) * X47 (q ^ 2) ∧
    Z47 q * Y47 q = Y47 (q ^ 2) ^ 2 ∧
    U47 q * W47 q = Y47 (q ^ 2) ∧
    X47 q = 2 * U47 (q ^ 2) * V47 (q ^ 2) := by
  have h70 : 0 < q ^ 47 := pow_pos h0 _
  have h71 : q ^ 47 < 1 := powlt47 q h0 h1 47 (by norm_num)
  have h20 : 0 < q ^ 2 := pow_pos h0 _
  have h21 : q ^ 2 < 1 := powlt47 q h0 h1 2 (by norm_num)
  obtain ⟨h3, h4, h2⟩ := theta_duplication q h0 h1
  obtain ⟨h347, h447, h247⟩ := theta_duplication (q ^ 47) h70 h71
  have hpow : (q ^ 47) ^ 2 = (q ^ 2) ^ 47 := by ring
  rw [hpow] at h347 h447 h247
  have hs : Z47 q ^ 2 + Y47 q ^ 2 =
      2 * (Z47 (q ^ 2) ^ 2 + X47 (q ^ 2) ^ 2) := by
    simp only [Z47, Y47, X47, mul_pow, h3, h4, h347, h447]
    ring
  have hx : X47 q ^ 2 = 4 * Z47 (q ^ 2) * X47 (q ^ 2) := by
    simp only [X47, Z47, mul_pow, h2, h247]
    ring
  have hzy : Z47 q * Y47 q = Y47 (q ^ 2) ^ 2 := by
    have ha := theta34_product47 q h0 h1
    have hb := theta34_product47 (q ^ 47) h70 h71
    rw [hpow] at hb
    unfold Z47 Y47
    calc
      _ = (thetaThree q * thetaFour q) *
          (thetaThree (q ^ 47) * thetaFour (q ^ 47)) := by ring
      _ = _ := by rw [ha, hb]; ring
  obtain ⟨hz, hx0, hy⟩ := pos47 q h0 h1
  obtain ⟨hz2, hx2, hy2⟩ := pos47 (q ^ 2) h20 h21
  obtain ⟨hu, hv, hw⟩ := roots47 q h0 h1
  obtain ⟨hu2, hv2, hw2⟩ := roots47 (q ^ 2) h20 h21
  obtain ⟨hus, hvs, hws⟩ := squares47 q h0 h1
  obtain ⟨hus2, hvs2, hws2⟩ := squares47 (q ^ 2) h20 h21
  refine ⟨hs, hx, hzy, ?_, ?_⟩
  · apply positive_square_eq47 (mul_pos hu hw) hy2
    rw [mul_pow, hus, hws, hzy]
  · apply positive_square_eq47 hx0 (mul_pos (mul_pos (by norm_num) hu2) hv2)
    rw [hx]
    simp only [mul_pow, hus2, hvs2]
    ring

private lemma positive_cube_eq47 {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : x ^ 3 = y ^ 3) : x = y := by
  have hf : (x-y)*(x^2+x*y+y^2)=0 := by linear_combination h
  have hp : 0 < x^2+x*y+y^2 := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hp.ne')

private lemma cube_root47 (x : ℝ) (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = x := by
  simpa only [one_div, Nat.cast_ofNat] using
    (Real.rpow_inv_natCast_pow (n := 3) hx (by decide))

private lemma k_pos47 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < k47 q := by
  obtain ⟨hu, hv, hw⟩ := roots47 q h0 h1
  exact Real.rpow_pos_of_pos (by positivity : 0 < U47 q * V47 q * W47 q / 2) _

private lemma k_cube47 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    k47 q ^ 3 = U47 q * V47 q * W47 q / 2 := by
  obtain ⟨hu, hv, hw⟩ := roots47 q h0 h1
  exact cube_root47 _ (by positivity)

private lemma T_pos47 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < T47 q := by
  obtain ⟨hz, hx, _⟩ := pos47 (q ^ 2) (pow_pos h0 _)
    (powlt47 q h0 h1 2 (by norm_num))
  exact add_pos hz hx

private lemma P_pos47 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < P47 q := by
  obtain ⟨hz, _, hy⟩ := pos47 q h0 h1
  exact add_pos hz hy

private lemma sum_sq47 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    Z47 q ^ 2 + X47 q ^ 2 + Y47 q ^ 2 = 2 * T47 q ^ 2 := by
  obtain ⟨hs, hx, _, _, _⟩ := dup47 q h0 h1
  unfold T47
  linear_combination hs + hx

private lemma P_sq47 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    P47 q ^ 2 = 2 * (Z47 (q ^ 2) ^ 2 + X47 (q ^ 2) ^ 2 + Y47 (q ^ 2) ^ 2) := by
  obtain ⟨hs, _, hzy, _, _⟩ := dup47 q h0 h1
  unfold P47
  linear_combination hs + 2 * hzy

private lemma P_twice47 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    P47 q = 2 * T47 (q ^ 2) := by
  have h20 := pow_pos h0 2
  have h21 := powlt47 q h0 h1 2 (by norm_num)
  apply positive_square_eq47 (P_pos47 q h0 h1)
    (mul_pos (by norm_num) (T_pos47 (q ^ 2) h20 h21))
  rw [P_sq47 q h0 h1, sum_sq47 (q ^ 2) h20 h21]
  ring

private lemma k_dup47 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    k47 q ^ 2 = W47 (q ^ 2) * k47 (q ^ 2) ∧
    k47 q * V47 q = 2 * k47 (q ^ 2) ^ 2 := by
  have h20 := pow_pos h0 2
  have h21 := powlt47 q h0 h1 2 (by norm_num)
  obtain ⟨hu, hv, hw⟩ := roots47 q h0 h1
  obtain ⟨hu2, hv2, hw2⟩ := roots47 (q ^ 2) h20 h21
  obtain ⟨_, hvs, _⟩ := squares47 q h0 h1
  obtain ⟨_, _, hws2⟩ := squares47 (q ^ 2) h20 h21
  obtain ⟨_, _, _, huw, hX⟩ := dup47 q h0 h1
  have hk := k_pos47 q h0 h1
  have hk2 := k_pos47 (q ^ 2) h20 h21
  have hc := k_cube47 (q ^ 2) h20 h21
  have he : k47 q ^ 2 = W47 (q ^ 2) * k47 (q ^ 2) := by
    apply positive_cube_eq47 (pow_pos hk _) (mul_pos hw2 hk2)
    calc
      _ = (k47 q ^ 3) ^ 2 := by ring
      _ = (U47 q * W47 q) ^ 2 * V47 q ^ 2 / 4 := by
        rw [k_cube47 q h0 h1]
        ring
      _ = (W47 (q ^ 2) ^ 2) ^ 2 * (2 * U47 (q ^ 2) * V47 (q ^ 2)) / 4 := by
        rw [huw, hvs, hX, ← hws2]
      _ = _ := by rw [mul_pow, hc]; ring
  refine ⟨he, ?_⟩
  apply positive_square_eq47 (mul_pos hk hv) (mul_pos (by norm_num) (pow_pos hk2 _))
  rw [mul_pow, he, hvs, hX]
  linear_combination (-4 * k47 (q ^ 2)) * hc

private lemma H_eq47 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    H47 q = T47 q - P47 q / 2 - X47 q / 2 - 2 * k47 (q ^ 2) ^ 2 := by
  have h20 := pow_pos h0 2
  have h21 := powlt47 q h0 h1 2 (by norm_num)
  obtain ⟨hu, hv, _⟩ := squares47 (q ^ 2) h20 h21
  have hX := (dup47 q h0 h1).2.2.2.2
  unfold H47 A47 T47
  rw [hu, hv, hX]
  ring

private lemma G_eq47 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    G47 q = H47 q - R47 q := by
  rw [H_eq47 q h0 h1]
  unfold G47 R47
  have hk := (k_dup47 q h0 h1).2
  linear_combination -hk

private lemma G_next47 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    G47 (q ^ 2) = (P47 q - Ksum47 q) / 2 := by
  have h20 := pow_pos h0 2
  have h21 := powlt47 q h0 h1 2 (by norm_num)
  obtain ⟨hu, hv, hw⟩ := squares47 (q ^ 2) h20 h21
  unfold G47 Ksum47 s47
  rw [P_twice47 q h0 h1, hu, hv, hw]
  unfold P47
  ring

/-- The two exact homogeneous polynomial identities behind the recurrence. -/
private lemma polynomial47 (a b c r p : ℝ)
    (hc : r ^ 3 = a*b*c/2)
    (hp : p ^ 2 = 2*(a^4+b^4+c^4)) :
    let s := a+b+c
    let f := a^2+b^2+c^2-2*a*b-2*a*c-2*b*c-2*r*s-8*r^2
    let K := a^2+b^2+c^2+2*r*s
    let A := a^2+b^2-a*b-2*r^2
    let B := A+c*r
    let J := s^2-2*a*b-2*r*(a+b+2*c)
    p^2-K^2=s*(s-2*r)*f ∧
      2*((A-p/2)^2-c*r*(p+2*c^2))=f*J-2*(p-K)*B := by
  dsimp only
  constructor
  · linear_combination hp - 16*(a+b+c)*hc
  · linear_combination (1/2 : ℝ)*hp + 2*(-4*a-4*b-12*c+4*r)*hc

private lemma polynomial_data47 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    P47 q ^ 2 - Ksum47 q ^ 2 =
      s47 q * (s47 q - 2 * k47 (q ^ 2)) * F47 q ∧
    2 * (H47 q ^ 2 - R47 q ^ 2) =
      F47 q * J47 q - 2 * (P47 q - Ksum47 q) * B47 q := by
  have h20 := pow_pos h0 2
  have h21 := powlt47 q h0 h1 2 (by norm_num)
  obtain ⟨hu, _, hw⟩ := squares47 q h0 h1
  obtain ⟨hu2, hv2, hw2⟩ := squares47 (q ^ 2) h20 h21
  have huw := (dup47 q h0 h1).2.2.2.1
  have hp := P_sq47 q h0 h1
  rw [← hu2, ← hv2, ← hw2] at hp
  have hp' : P47 q ^ 2 =
      2 * (U47 (q ^ 2)^4 + V47 (q ^ 2)^4 + W47 (q ^ 2)^4) := by
    linear_combination hp
  have hc := k_cube47 (q ^ 2) h20 h21
  have hh := polynomial47 (U47 (q ^ 2)) (V47 (q ^ 2)) (W47 (q ^ 2))
    (k47 (q ^ 2)) (P47 q) hc hp'
  have hR : R47 q ^ 2 =
      W47 (q ^ 2) * k47 (q ^ 2) * (P47 q + 2 * W47 (q ^ 2)^2) := by
    have he : (U47 q + W47 q)^2 = P47 q + 2 * W47 (q ^ 2)^2 := by
      unfold P47
      linear_combination hu + hw + 2*huw - 2*hw2
    unfold R47
    rw [mul_pow, (k_dup47 q h0 h1).1, he]
  dsimp only at hh
  refine ⟨hh.1, ?_⟩
  rw [hR]
  exact hh.2

private lemma recurrence47 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    G47 q * alpha47 q = G47 (q ^ 2) * beta47 q := by
  obtain ⟨h1p, h2p⟩ := polynomial_data47 q h0 h1
  unfold alpha47 beta47
  rw [G_eq47 q h0 h1, G_next47 q h0 h1]
  linear_combination (s47 q * (s47 q - 2*k47 (q^2))/2)*h2p -
    (J47 q/2)*h1p

private lemma twice_root_lt_sum47 (a b c r : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hr : 0 < r)
    (h : r^3=a*b*c/2) : 2*r<a+b+c := by
  have he : 0 < (a+b+c)^3-4*a*b*c := by
    calc
      _ = a^3+b^3+c^3+3*(a^2*b+a^2*c+b^2*a+b^2*c+c^2*a+c^2*b)+2*a*b*c := by ring
      _ > 0 := by positivity
  have hh : (2*r)^3 < (a+b+c)^3 := by nlinarith only [he,h]
  by_contra! hn
  exact (not_le_of_gt hh) (pow_le_pow_left₀ (by positivity : 0 ≤ a+b+c) hn 3)

private lemma step_zero47 (q : ℝ) (h0 : 0 < q) (h1 : q < 1)
    (hG : G47 (q^2)=0) : G47 q=0 := by
  have h20 := pow_pos h0 2
  have h21 := powlt47 q h0 h1 2 (by norm_num)
  obtain ⟨ha,hb,hc⟩ := roots47 (q^2) h20 h21
  obtain ⟨hu,hv,hw⟩ := roots47 q h0 h1
  have hr := k_pos47 (q^2) h20 h21
  have hkc := k_cube47 (q^2) h20 h21
  have hs : 0 < s47 q := by unfold s47; positivity
  have hd : 0 < s47 q-2*k47 (q^2) :=
    sub_pos.mpr (twice_root_lt_sum47 _ _ _ _ ha hb hc hr hkc)
  have hp : P47 q=Ksum47 q := by
    linarith only [G_next47 q h0 h1,hG]
  have hf : F47 q=0 := by
    have he := (polynomial_data47 q h0 h1).1
    rw [hp,sub_self] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (mul_pos hs hd).ne'
  have hH : H47 q =
      W47 (q^2)*(U47 (q^2)+V47 (q^2)-W47 (q^2))+2*k47 (q^2)^2 := by
    unfold H47
    rw [hp]
    simp only [A47,Ksum47,F47,s47] at hf ⊢
    linear_combination (1/2:ℝ)*hf
  have hYZ := Y_lt_Z47 (q^2) h20 h21
  have hca : W47 (q^2) < U47 (q^2) := by
    unfold W47 U47
    exact Real.sqrt_lt_sqrt ((pos47 (q^2) h20 h21).2.2.le) hYZ
  have hHpos : 0 < H47 q := by
    rw [hH]
    have hpos : 0 < U47 (q^2)+V47 (q^2)-W47 (q^2) := by linarith only [hca,hb]
    positivity
  have hRpos : 0 < R47 q := by
    have hk := k_pos47 q h0 h1
    unfold R47
    positivity
  have hα : 0 < alpha47 q := mul_pos (mul_pos (add_pos hHpos hRpos) hs) hd
  have he := recurrence47 q h0 h1
  rw [hG,zero_mul] at he
  exact (mul_eq_zero.mp he).resolve_right hα.ne'

/-! The leading coefficient of thetaTwo at zero, via its product formula.
The two local product facts are the corresponding private arguments of
ThetaConstants, repeated here to avoid accessing private declarations. -/

private noncomputable def N47 (q : ℝ) : ℝ :=
  thetaTwo q / q ^ ((1 : ℝ) / 4)

private lemma euler_limit47 {f : ℕ → ℝ}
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

private lemma neg_euler47 (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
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

private lemma N_limit47 {f : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 0))
    (h0 : ∀ n, 0 < f n) (h1 : ∀ n, f n < 1) :
    Tendsto (fun n => N47 (f n)) atTop (𝓝 2) := by
  have hf2 : Tendsto (fun n => f n ^ 2) atTop (𝓝 0) := by
    simpa using hf.pow 2
  have hf4 : Tendsto (fun n => (f n ^ 2) ^ 2) atTop (𝓝 0) := by
    simpa using hf2.pow 2
  have hE2 := euler_limit47 hf2
  have hE4 := euler_limit47 hf4
  have hW : Tendsto (fun n => realQPoch (-(f n ^ 2)) (f n ^ 2))
      atTop (𝓝 1) := by
    have ht : Tendsto (fun n =>
        realQPoch ((f n ^ 2) ^ 2) ((f n ^ 2) ^ 2) /
          realQPoch (f n ^ 2) (f n ^ 2)) atTop (𝓝 (1 : ℝ)) := by
      first | exact hE4.div hE2 (one_ne_zero : (1 : ℝ) ≠ 0) | (have hsimpa_aux := hE4.div hE2 (one_ne_zero : (1 : ℝ) ≠ 0); simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hE4.div hE2 (one_ne_zero : (1 : ℝ) ≠ 0); simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hE4.div hE2 (one_ne_zero : (1 : ℝ) ≠ 0)
    exact ht.congr (fun n => (neg_euler47 (f n ^ 2) (pow_pos (h0 n) _)
      (powlt47 (f n) (h0 n) (h1 n) 2 (by norm_num))).symm)
  have hform (n : ℕ) : N47 (f n) =
      2 * realQPoch (f n ^ 2) (f n ^ 2) *
        realQPoch (-(f n ^ 2)) (f n ^ 2) ^ 2 := by
    unfold N47
    rw [thetaTwo_product (f n) (h0 n) (h1 n)]
    apply (div_eq_iff (Real.rpow_pos_of_pos (h0 n) _).ne').2
    ring
  have ht : Tendsto (fun n => 2 * realQPoch (f n ^ 2) (f n ^ 2) *
        realQPoch (-(f n ^ 2)) (f n ^ 2) ^ 2) atTop (𝓝 2) := by
    simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul hE2).mul (hW.pow 2)
  exact ht.congr (fun n => (hform n).symm)

private lemma thetaTwo_power47 (q : ℝ) (hq : 0 < q) (k : ℕ) :
    thetaTwo (q ^ k) = q ^ ((k : ℝ) / 4) * N47 (q ^ k) := by
  have hr : (q ^ k) ^ ((1 : ℝ) / 4) = q ^ ((k : ℝ) / 4) := by
    rw [← Real.rpow_natCast_mul hq.le k]
    congr 1
    ring
  unfold N47
  rw [← hr]
  have hp : 0 < (q ^ k) ^ ((1 : ℝ) / 4) :=
    Real.rpow_pos_of_pos (pow_pos hq _) _
  field_simp [hp.ne']

private lemma X_norm47 (q : ℝ) (hq : 0 < q) :
    X47 q = q ^ 12 * (N47 q * N47 (q ^ 47)) := by
  have h1 : thetaTwo q = q ^ ((1 : ℝ) / 4) * N47 q := by
    simpa using thetaTwo_power47 q hq 1
  have h47 : thetaTwo (q ^ 47) = q ^ ((47 : ℝ) / 4) * N47 (q ^ 47) := by
    simpa using thetaTwo_power47 q hq 47
  have hr : q ^ ((1 : ℝ) / 4) * q ^ ((47 : ℝ) / 4) = q ^ (12 : ℕ) := by
    rw [← Real.rpow_add hq,
      show (1 : ℝ) / 4 + 47 / 4 = ((12 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  unfold X47
  calc
    _ = (q ^ ((1 : ℝ) / 4) * q ^ ((47 : ℝ) / 4)) *
        (N47 q * N47 (q ^ 47)) := by rw [h1, h47]; ring
    _ = _ := by rw [hr]

private lemma D_norm47 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    D47 q / q ^ 2 =
      2 * N47 (q ^ 4) ^ 2 * thetaThree (q ^ 94) /
        (thetaThree (q ^ 2) + thetaFour (q ^ 2)) +
      2 * thetaFour (q ^ 2) * q ^ 92 * N47 (q ^ 188) ^ 2 /
        (thetaThree (q ^ 94) + thetaFour (q ^ 94)) +
      q ^ 22 * (N47 (q ^ 2) * N47 (q ^ 94)) := by
  have h20 : 0 < q ^ 2 := pow_pos h0 _
  have h21 : q ^ 2 < 1 := powlt47 q h0 h1 2 (by norm_num)
  have h30 : 0 < q ^ 94 := pow_pos h0 _
  have h31 : q ^ 94 < 1 := powlt47 q h0 h1 94 (by norm_num)
  have hp4 : (q ^ 2) ^ 2 = q ^ 4 := by ring
  have hp30 : (q ^ 2) ^ 47 = q ^ 94 := by ring
  have hp60 : (q ^ 94) ^ 2 = q ^ 188 := by ring
  have hp8 : (q ^ 2) ^ 12 = q ^ 24 := by ring
  have hd2 := theta34_difference47 (q ^ 2) h20 h21
  have hd30 := theta34_difference47 (q ^ 94) h30 h31
  rw [hp4] at hd2
  rw [hp60] at hd30
  have ht4 : thetaTwo (q ^ 4) = q * N47 (q ^ 4) := by
    have h := thetaTwo_power47 q h0 4
    rw [show ((4 : ℕ) : ℝ) / 4 = 1 by norm_num, Real.rpow_one] at h
    exact h
  have ht60 : thetaTwo (q ^ 188) = q ^ 47 * N47 (q ^ 188) := by
    have h := thetaTwo_power47 q h0 188
    rw [show ((188 : ℕ) : ℝ) / 4 = ((47 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at h
    exact h
  have hx : X47 (q ^ 2) = q ^ 24 * (N47 (q ^ 2) * N47 (q ^ 94)) := by
    have h := X_norm47 (q ^ 2) h20
    rw [hp8, hp30] at h
    exact h
  have hz : Z47 (q ^ 2) - Y47 (q ^ 2) =
      (thetaThree (q ^ 2) - thetaFour (q ^ 2)) * thetaThree (q ^ 94) +
        thetaFour (q ^ 2) * (thetaThree (q ^ 94) - thetaFour (q ^ 94)) := by
    unfold Z47 Y47
    rw [hp30]
    ring
  have hp2 := theta_constants_pos (q ^ 2) h20 h21
  have hp30' := theta_constants_pos (q ^ 94) h30 h31
  unfold D47
  calc
    _ = ((Z47 (q ^ 2) - Y47 (q ^ 2)) + X47 (q ^ 2)) / q ^ 2 := by ring
    _ = _ := by
      rw [hz, hd2, hd30, ht4, ht60, hx]
      field_simp [h0.ne', (add_pos hp2.2.1 hp2.2.2).ne',
        (add_pos hp30'.2.1 hp30'.2.2).ne'] <;> ring

private lemma N_pos47 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < N47 q :=
  div_pos (theta_constants_pos q h0 h1).1 (Real.rpow_pos_of_pos h0 _)

private noncomputable def kN47 (q : ℝ) : ℝ := k47 q / q^2

private lemma k_eq47 (q : ℝ) (h0 : 0 < q) :
    k47 q = q^2*kN47 q := by
  unfold kN47
  field_simp [h0.ne'] <;> ring

private lemma kN_form47 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    kN47 q =
      (U47 q * W47 q * Real.sqrt (N47 q * N47 (q^47)) / 2)^((1:ℝ)/3) := by
  have h470 := pow_pos h0 47
  have h471 := powlt47 q h0 h1 47 (by norm_num)
  obtain ⟨hu,hv,hw⟩ := roots47 q h0 h1
  have hn := N_pos47 q h0 h1
  have hn' := N_pos47 (q^47) h470 h471
  have hV : V47 q = q^6 * Real.sqrt (N47 q * N47 (q^47)) := by
    unfold V47
    rw [X_norm47 q h0, Real.sqrt_mul (pow_nonneg h0.le 12),
      show q^12=(q^6)^2 by ring, Real.sqrt_sq (pow_nonneg h0.le 6)]
  have hbase : 0 < U47 q * W47 q * Real.sqrt (N47 q * N47 (q^47)) / 2 := by
    have hroot := Real.sqrt_pos.2 (mul_pos hn hn')
    positivity
  unfold kN47
  apply positive_cube_eq47 (div_pos (k_pos47 q h0 h1) (pow_pos h0 _))
    (Real.rpow_pos_of_pos hbase _)
  rw [div_pow,k_cube47 q h0 h1,cube_root47 _ hbase.le,hV]
  field_simp [h0.ne'] <;> ring

private lemma P_T_sq47 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    P47 q ^ 2 = 2 * (T47 q ^ 2 + Y47 (q^2)^2) - X47 q ^ 2 := by
  have h := P_sq47 q h0 h1
  have hx := (dup47 q h0 h1).2.1
  unfold T47
  linear_combination h + hx

private lemma H_norm47 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    H47 q / q^2 =
      ((D47 q / q^2)*(T47 q+Y47 (q^2))/2 +
        q^22*(N47 q*N47 (q^47))^2/4)/(T47 q+P47 q/2) -
      q^10*(N47 q*N47 (q^47))/2 - 2*q^6*kN47 (q^2)^2 := by
  have hden : 0 < T47 q+P47 q/2 := by
    have ht := T_pos47 q h0 h1
    have hp := P_pos47 q h0 h1
    positivity
  have hTP : T47 q-P47 q/2 =
      (D47 q*(T47 q+Y47 (q^2))/2+X47 q^2/4)/(T47 q+P47 q/2) := by
    apply (eq_div_iff hden.ne').2
    have h := P_T_sq47 q h0 h1
    simp only [D47,T47] at h ⊢
    linear_combination (-1/4:ℝ)*h
  have hK : k47 (q^2)=q^4*kN47 (q^2) := by
    simpa only [← pow_mul, show (2:ℕ)*2=4 by decide] using k_eq47 (q^2) (pow_pos h0 2)
  rw [H_eq47 q h0 h1, hTP, X_norm47 q h0, hK]
  field_simp [h0.ne',hden.ne'] <;> ring

private lemma defect_zero47 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    G47 q = 0 := by
  let u : ℕ → ℝ := fun n => q ^ (2 ^ n : ℕ)
  have hu0 (n : ℕ) : 0 < u n := pow_pos h0 _
  have hu1 (n : ℕ) : u n < 1 :=
    powlt47 q h0 h1 _ (by positivity)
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
      (powlt47 q h0 h1 k hk)
    exact ⟨h3.congr (fun n => congrArg thetaThree (hcomm n k)),
      h4.congr (fun n => congrArg thetaFour (hcomm n k)),
      h2.congr (fun n => congrArg thetaTwo (hcomm n k))⟩
  have hN (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n => N47 (u n ^ k)) atTop (𝓝 2) := by
    apply N_limit47
    · simpa [zero_pow hk.ne'] using hu.pow k
    · intro n
      exact pow_pos (hu0 n) _
    · intro n
      exact powlt47 (u n) (hu0 n) (hu1 n) k hk
  have hZ (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n => Z47 (u n ^ k)) atTop (𝓝 1) := by
    have h := (hT k hk).1.mul (hT (k * 47) (by omega)).1
    simpa only [Z47, ← pow_mul, mul_one] using h
  have hY (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n => Y47 (u n ^ k)) atTop (𝓝 1) := by
    have h := (hT k hk).2.1.mul (hT (k * 47) (by omega)).2.1
    simpa only [Y47, ← pow_mul, mul_one] using h
  have hX (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n => X47 (u n ^ k)) atTop (𝓝 0) := by
    have h := (hT k hk).2.2.mul (hT (k * 47) (by omega)).2.2
    simpa only [X47, ← pow_mul, mul_zero] using h
  have hU (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n => U47 (u n ^ k)) atTop (𝓝 1) := by
    simpa [U47, Function.comp_def] using
      (Real.continuous_sqrt.tendsto (1 : ℝ)).comp (hZ k hk)
  have hV (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n => V47 (u n ^ k)) atTop (𝓝 0) := by
    simpa [V47, Function.comp_def] using
      (Real.continuous_sqrt.tendsto (0 : ℝ)).comp (hX k hk)
  have hW (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n => W47 (u n ^ k)) atTop (𝓝 1) := by
    simpa [W47, Function.comp_def] using
      (Real.continuous_sqrt.tendsto (1 : ℝ)).comp (hY k hk)
  have hZ0 : Tendsto (fun n => Z47 (u n)) atTop (𝓝 1) := by
    simpa only [pow_one] using hZ 1 (by norm_num)
  have hY0 : Tendsto (fun n => Y47 (u n)) atTop (𝓝 1) := by
    simpa only [pow_one] using hY 1 (by norm_num)
  have hX0 : Tendsto (fun n => X47 (u n)) atTop (𝓝 0) := by
    simpa only [pow_one] using hX 1 (by norm_num)
  have hU0 : Tendsto (fun n => U47 (u n)) atTop (𝓝 1) := by
    simpa only [pow_one] using hU 1 (by norm_num)
  have hW0 : Tendsto (fun n => W47 (u n)) atTop (𝓝 1) := by
    simpa only [pow_one] using hW 1 (by norm_num)
  have hN0 : Tendsto (fun n => N47 (u n)) atTop (𝓝 2) := by
    simpa only [pow_one] using hN 1 (by norm_num)
  have hNN : Tendsto (fun n => N47 (u n) * N47 (u n ^ 47)) atTop (𝓝 4) := by
    have ht := hN0.mul (hN 47 (by norm_num))
    norm_num at ht
    exact ht
  have hNNroot : Tendsto
      (fun n => Real.sqrt (N47 (u n) * N47 (u n ^ 47))) atTop (𝓝 2) := by
    have ht := (Real.continuous_sqrt.tendsto (4 : ℝ)).comp hNN
    have hs : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    simpa only [Function.comp_def, hs] using ht
  have hDen2 : Tendsto (fun n =>
      thetaThree (u n ^ 2) + thetaFour (u n ^ 2)) atTop (𝓝 2) := by
    have ht := (hT 2 (by norm_num)).1.add (hT 2 (by norm_num)).2.1
    norm_num at ht
    exact ht
  have hDen30 : Tendsto (fun n =>
      thetaThree (u n ^ 94) + thetaFour (u n ^ 94)) atTop (𝓝 2) := by
    have ht := (hT 94 (by norm_num)).1.add (hT 94 (by norm_num)).2.1
    norm_num at ht
    exact ht
  have h28 : Tendsto (fun n => u n ^ 92) atTop (𝓝 0) := by simpa using hu.pow 92
  have h6 : Tendsto (fun n => u n ^ 22) atTop (𝓝 0) := by simpa using hu.pow 22
  have hD1 : Tendsto (fun n =>
      2 * N47 (u n ^ 4) ^ 2 * thetaThree (u n ^ 94) /
        (thetaThree (u n ^ 2) + thetaFour (u n ^ 2))) atTop (𝓝 4) := by
    have ht := (((tendsto_const_nhds (x := (2 : ℝ))).mul
      ((hN 4 (by norm_num)).pow 2)).mul (hT 94 (by norm_num)).1).div
      hDen2 (by norm_num : (2 : ℝ) ≠ 0)
    norm_num at ht
    exact ht
  have hD2 : Tendsto (fun n =>
      2 * thetaFour (u n ^ 2) * u n ^ 92 * N47 (u n ^ 188) ^ 2 /
        (thetaThree (u n ^ 94) + thetaFour (u n ^ 94))) atTop (𝓝 0) := by
    have ht := ((((tendsto_const_nhds (x := (2 : ℝ))).mul
      (hT 2 (by norm_num)).2.1).mul h28).mul ((hN 188 (by norm_num)).pow 2)).div
      hDen30 (by norm_num : (2 : ℝ) ≠ 0)
    norm_num at ht
    exact ht
  have hD3 : Tendsto (fun n =>
      u n ^ 22 * (N47 (u n ^ 2) * N47 (u n ^ 94))) atTop (𝓝 0) := by
    simpa using h6.mul ((hN 2 (by norm_num)).mul (hN 94 (by norm_num)))
  have hDn : Tendsto (fun n => D47 (u n) / u n ^ 2) atTop (𝓝 4) := by
    have ht := (hD1.add hD2).add hD3
    norm_num at ht
    exact ht.congr (fun n => (D_norm47 (u n) (hu0 n) (hu1 n)).symm)
  have hkN (j : ℕ) (hj : 0 < j) :
      Tendsto (fun n => kN47 (u n ^ j)) atTop (𝓝 1) := by
    have hNNj : Tendsto (fun n => N47 (u n^j)*N47 ((u n^j)^47)) atTop (𝓝 4) := by
      have ht := (hN j hj).mul (hN (j*47) (by omega))
      norm_num at ht
      simpa only [← pow_mul] using ht
    have hroot : Tendsto (fun n => Real.sqrt (N47 (u n^j)*N47 ((u n^j)^47)))
        atTop (𝓝 2) := by
      have ht := (Real.continuous_sqrt.tendsto (4:ℝ)).comp hNNj
      have he : Real.sqrt (4:ℝ)=2 := by
        rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]
      simpa only [Function.comp_def,he] using ht
    have hbase : Tendsto (fun n => U47 (u n^j)*W47 (u n^j)*
        Real.sqrt (N47 (u n^j)*N47 ((u n^j)^47))/2) atTop (𝓝 1) := by
      have ht := (((hU j hj).mul (hW j hj)).mul hroot).div (tendsto_const_nhds (x := (2:ℝ))) (by norm_num : (2:ℝ) ≠ 0)
      norm_num at ht
      exact ht
    have hlim := ((Real.continuous_rpow_const (by norm_num : (0:ℝ)≤1/3)).tendsto
      (1:ℝ)).comp hbase
    have ht : Tendsto (fun n => (U47 (u n^j)*W47 (u n^j)*
        Real.sqrt (N47 (u n^j)*N47 ((u n^j)^47))/2)^((1:ℝ)/3)) atTop (𝓝 1) := by
      simpa only [Function.comp_def,Real.one_rpow] using hlim
    exact ht.congr (fun n => (kN_form47 (u n^j) (pow_pos (hu0 n) _)
      (powlt47 (u n) (hu0 n) (hu1 n) j hj)).symm)
  have hk0 : Tendsto (fun n => kN47 (u n)) atTop (𝓝 1) := by
    simpa only [pow_one] using hkN 1 (by norm_num)
  have hk2 := hkN 2 (by norm_num)
  have h4 : Tendsto (fun n => u n ^ 4) atTop (𝓝 0) := by simpa using hu.pow 4
  have hr2 : Tendsto (fun n => k47 (u n ^ 2)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n => u n^4*kN47 (u n^2)) atTop (𝓝 0) := by
      simpa using h4.mul hk2
    apply ht.congr
    intro n
    calc
      u n^4*kN47 (u n^2) = (u n^2)^2*kN47 (u n^2) := by ring
      _ = k47 (u n^2) := (k_eq47 (u n^2) (pow_pos (hu0 n) 2)).symm
  have hRn : Tendsto (fun n => R47 (u n)/u n^2) atTop (𝓝 2) := by
    have ht := hk0.mul (hU0.add hW0)
    norm_num at ht
    apply ht.congr
    intro n
    unfold kN47 R47
    ring
  have hT2 : Tendsto (fun n => T47 (u n)) atTop (𝓝 1) := by
    simpa only [T47,add_zero] using (hZ 2 (by norm_num)).add (hX 2 (by norm_num))
  have hP : Tendsto (fun n => P47 (u n)) atTop (𝓝 2) := by
    have ht := hZ0.add hY0
    norm_num at ht
    simpa only [P47] using ht
  have hTy : Tendsto (fun n => T47 (u n)+Y47 (u n^2)) atTop (𝓝 2) := by
    have ht := hT2.add (hY 2 (by norm_num))
    norm_num at ht
    exact ht
  have hden : Tendsto (fun n => T47 (u n)+P47 (u n)/2) atTop (𝓝 2) := by
    have ht := hT2.add (hP.div (tendsto_const_nhds (x := (2:ℝ))) (by norm_num : (2:ℝ) ≠ 0))
    norm_num at ht
    exact ht
  have h22 : Tendsto (fun n => u n^22) atTop (𝓝 0) := by simpa using hu.pow 22
  have h10 : Tendsto (fun n => u n^10) atTop (𝓝 0) := by simpa using hu.pow 10
  have h6' : Tendsto (fun n => u n^6) atTop (𝓝 0) := by simpa using hu.pow 6
  have hnum1 : Tendsto (fun n => (D47 (u n)/u n^2)*(T47 (u n)+Y47 (u n^2))/2)
      atTop (𝓝 4) := by
    have ht := (hDn.mul hTy).div (tendsto_const_nhds (x := (2:ℝ))) (by norm_num : (2:ℝ) ≠ 0)
    norm_num at ht
    exact ht
  have hnum2 : Tendsto (fun n => u n^22*(N47 (u n)*N47 (u n^47))^2/4)
      atTop (𝓝 0) := by
    first | exact (h22.mul (hNN.pow 2)).div (tendsto_const_nhds (x := (4:ℝ))) (by norm_num : (4:ℝ) ≠ 0)
          | (have hsimpa_aux := (h22.mul (hNN.pow 2)).div (tendsto_const_nhds (x := (4:ℝ))) (by norm_num : (4:ℝ) ≠ 0); simp at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := (h22.mul (hNN.pow 2)).div (tendsto_const_nhds (x := (4:ℝ))) (by norm_num : (4:ℝ) ≠ 0); simp at hsimpa_aux ⊢; exact hsimpa_aux)
          | simpa using (h22.mul (hNN.pow 2)).div (tendsto_const_nhds (x := (4:ℝ))) (by norm_num : (4:ℝ) ≠ 0)
  have hsub1 : Tendsto (fun n => u n^10*(N47 (u n)*N47 (u n^47))/2)
      atTop (𝓝 0) := by
    first | exact (h10.mul hNN).div (tendsto_const_nhds (x := (2:ℝ))) (by norm_num : (2:ℝ) ≠ 0)
          | (have hsimpa_aux := (h10.mul hNN).div (tendsto_const_nhds (x := (2:ℝ))) (by norm_num : (2:ℝ) ≠ 0); simp at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := (h10.mul hNN).div (tendsto_const_nhds (x := (2:ℝ))) (by norm_num : (2:ℝ) ≠ 0); simp at hsimpa_aux ⊢; exact hsimpa_aux)
          | simpa using (h10.mul hNN).div (tendsto_const_nhds (x := (2:ℝ))) (by norm_num : (2:ℝ) ≠ 0)
  have hsub2 : Tendsto (fun n => 2*u n^6*kN47 (u n^2)^2) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (2:ℝ))).mul h6').mul (hk2.pow 2)
  have hHn : Tendsto (fun n => H47 (u n)/u n^2) atTop (𝓝 2) := by
    have ht := ((((hnum1.add hnum2).div hden (by norm_num : (2:ℝ)≠0)).sub hsub1).sub hsub2)
    norm_num at ht
    exact ht.congr (fun n => (H_norm47 (u n) (hu0 n) (hu1 n)).symm)
  have ha2 := hU 2 (by norm_num)
  have hb2 := hV 2 (by norm_num)
  have hc2 := hW 2 (by norm_num)
  have hs : Tendsto (fun n => s47 (u n)) atTop (𝓝 2) := by
    have ht := (ha2.add hb2).add hc2
    norm_num at ht
    simpa only [s47] using ht
  have hs' : Tendsto (fun n => s47 (u n)-2*k47 (u n^2)) atTop (𝓝 2) := by
    have ht := hs.sub ((tendsto_const_nhds (x := (2:ℝ))).mul hr2)
    norm_num at ht
    exact ht
  have hKsum : Tendsto (fun n => Ksum47 (u n)) atTop (𝓝 2) := by
    have ht := ((((ha2.pow 2).add (hb2.pow 2)).add (hc2.pow 2)).add
      (((tendsto_const_nhds (x := (2:ℝ))).mul hr2).mul hs))
    norm_num at ht
    simpa only [Ksum47] using ht
  have hA : Tendsto (fun n => A47 (u n)) atTop (𝓝 1) := by
    have ht := (((ha2.pow 2).add (hb2.pow 2)).sub (ha2.mul hb2)).sub
      ((tendsto_const_nhds (x := (2:ℝ))).mul (hr2.pow 2))
    norm_num at ht
    simpa only [A47] using ht
  have hB : Tendsto (fun n => B47 (u n)) atTop (𝓝 1) := by
    have ht := hA.add (hc2.mul hr2)
    norm_num at ht
    simpa only [B47] using ht
  have hJ : Tendsto (fun n => J47 (u n)) atTop (𝓝 4) := by
    have ht := ((hs.pow 2).sub (((tendsto_const_nhds (x := (2:ℝ))).mul ha2).mul hb2)).sub
      (((tendsto_const_nhds (x := (2:ℝ))).mul hr2).mul
        ((ha2.add hb2).add ((tendsto_const_nhds (x := (2:ℝ))).mul hc2)))
    norm_num at ht
    simpa only [J47] using ht
  let E : ℕ → ℝ := fun n => G47 (u n)/u n^2
  let α : ℕ → ℝ := fun n => ((H47 (u n)+R47 (u n))/u n^2) *
    s47 (u n)*(s47 (u n)-2*k47 (u n^2))
  let β : ℕ → ℝ := fun n => beta47 (u n)
  have hE : Tendsto E atTop (𝓝 0) := by
    have ht := hHn.sub hRn
    norm_num at ht
    have he (n : ℕ) : G47 (u n)/u n^2 = H47 (u n)/u n^2-R47 (u n)/u n^2 := by
      rw [G_eq47 (u n) (hu0 n) (hu1 n),sub_div]
    simpa only [E,he] using ht
  have hα : Tendsto α atTop (𝓝 16) := by
    have ht := (((hHn.add hRn).mul hs).mul hs')
    norm_num at ht
    simpa only [α,add_div] using ht
  have hβ : Tendsto β atTop (𝓝 8) := by
    have ht := ((hP.add hKsum).mul hJ).sub
      ((((tendsto_const_nhds (x := (2:ℝ))).mul hB).mul hs).mul hs')
    norm_num at ht
    simpa only [β,beta47] using ht
  have hEq (n : ℕ) : E n * α n = E (n+1) * β n := by
    dsimp only [E,α,β]
    rw [hstep n]
    calc
      _ = G47 (u n)*alpha47 (u n)/u n^4 := by
        unfold alpha47
        field_simp [(hu0 n).ne'] <;> ring
      _ = _ := by
        rw [recurrence47 (u n) (hu0 n) (hu1 n)]
        field_simp [(hu0 n).ne'] <;> ring
  have hαlarge : ∀ᶠ n in atTop, (12:ℝ)<α n :=
    hα.eventually (Ioi_mem_nhds (by norm_num : (12:ℝ)<16))
  have hβabs : Tendsto (fun n => |β n|) atTop (𝓝 8) := by simpa using hβ.abs
  have hβsmall : ∀ᶠ n in atTop, |β n|<(12:ℝ) :=
    hβabs.eventually (Iio_mem_nhds (by norm_num : (8:ℝ)<12))
  have hEv : ∀ᶠ n in atTop, 0<α n ∧ |β n|≤α n := by
    filter_upwards [hαlarge,hβsmall] with n hn hm
    exact ⟨by linarith only [hn],(hm.trans hn).le⟩
  obtain ⟨N,hstage⟩ := eventually_atTop.1 hEv
  have hmono (n : ℕ) (hn : N≤n) : |E n|≤|E (n+1)| := by
    obtain ⟨ha,hb⟩ := hstage n hn
    have he := congrArg abs (hEq n)
    simp only [abs_mul,abs_of_pos ha] at he
    have hc := mul_le_mul_of_nonneg_left hb (abs_nonneg (E (n+1)))
    have hm : abs (E n) * α n ≤ abs (E (n+1)) * α n :=
      he.trans_le hc
    by_contra! hbad
    exact (not_lt_of_ge hm) (mul_lt_mul_of_pos_right hbad ha)
  have htail (j : ℕ) : |E N|≤|E (N+j)| := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hh := hmono (N+j) (by omega : N≤N+j)
      simpa only [Nat.add_succ,Nat.add_zero] using ih.trans hh
  have habs : Tendsto (fun n => |E n|) atTop (𝓝 0) := by simpa using hE.abs
  have htailEv : ∀ᶠ n in atTop, |E N|≤|E n| := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have he : N+(n-N)=n := by omega
    simpa only [he] using htail (n-N)
  have hEN : E N=0 :=
    abs_eq_zero.mp (le_antisymm (ge_of_tendsto habs htailEv) (abs_nonneg _))
  have hGN : G47 (u N)=0 := by
    change G47 (u N)/u N^2=0 at hEN
    simpa using (div_eq_iff (pow_ne_zero 2 (hu0 N).ne')).1 hEN
  have hback (n : ℕ) : G47 (u n)=0 → G47 (u 0)=0 := by
    induction n with
    | zero => exact id
    | succ n ih =>
      intro hn
      rw [show u (n+1)=u n^2 from hstep n] at hn
      exact ih (step_zero47 (u n) (hu0 n) (hu1 n) hn)
  have hz := hback N hGN
  have huq : u 0=q := by simp [u]
  simpa only [huq] using hz

private lemma nome_sqrt47 (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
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

private lemma uniform47 (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    0 < nome a ∧ nome a < 1 ∧
      a = thetaModulus (nome a) ^ 2 ∧
      1-a = thetaComplement (nome a) ^ 2 := by
  have hk0 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hk1 : Real.sqrt a < 1 := by
    simpa using Real.sqrt_lt_sqrt ha.le ha1
  have hu := elliptic_nome_uniformization (Real.sqrt a) hk0 hk1
  dsimp only at hu
  rw [nome_sqrt47 a ha ha1] at hu
  obtain ⟨hq0, hq1, hk, hc, _⟩ := hu
  refine ⟨hq0, hq1, ?_, ?_⟩
  · rw [← hk, Real.sq_sqrt ha.le]
  · rw [← hc]
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
    rw [Real.sq_sqrt ha.le, Real.sq_sqrt (show 0 ≤ 1-a by linarith)]

private lemma eighth_fourth47 (t : ℝ) (ht : 0 < t) :
    ((t ^ (4 : ℕ)) ^ ((1 : ℝ) / 8)) ^ (2 : ℕ) = t := by
  rw [← Real.rpow_natCast_mul ht.le 4]
  rw [← Real.rpow_mul_natCast ht.le _ 2]
  rw [show ((4 : ℕ) : ℝ) * (1/8) * ((2 : ℕ) : ℝ) = 1 by norm_num,
    Real.rpow_one]

/-- Entry 17.3.19: `e17319` holds for all parameters. -/
theorem entry_17_3_19 (a b : ℝ) : RNotes.PartI.Chapter17.e17319 a b := by
  unfold e17319
  rintro ⟨ha, ha1, hb, hb1, hdeg⟩
  let q := nome a
  change nome b = q ^ 47 at hdeg
  obtain ⟨hq0, hq1, haM, haC⟩ := uniform47 a ha ha1
  obtain ⟨_, _, hbM, hbC⟩ := uniform47 b hb hb1
  change 0 < q at hq0
  change q < 1 at hq1
  change a = thetaModulus q ^ 2 at haM
  change 1-a = thetaComplement q ^ 2 at haC
  rw [hdeg] at hbM hbC
  have hp := theta_constants_pos q hq0 hq1
  have hp47 := theta_constants_pos (q ^ 47) (pow_pos hq0 _)
    (powlt47 q hq0 hq1 47 (by norm_num))
  obtain ⟨hz, hx, hy⟩ := pos47 q hq0 hq1
  obtain ⟨hu, hv, hw⟩ := roots47 q hq0 hq1
  obtain ⟨hus, hvs, hws⟩ := squares47 q hq0 hq1
  have hab : a*b = (X47 q / Z47 q) ^ 4 := by
    rw [haM, hbM]
    unfold thetaModulus X47 Z47
    field_simp [hp.2.1.ne', hp47.2.1.ne'] <;> ring
  have hcomp : (1-a)*(1-b) = (Y47 q / Z47 q) ^ 4 := by
    rw [haC, hbC]
    unfold thetaComplement Y47 Z47
    field_simp [hp.2.1.ne', hp47.2.1.ne'] <;> ring
  have hA2 : A a b ^ 2 = X47 q / Z47 q := by
    unfold A
    rw [hab]
    exact eighth_fourth47 _ (div_pos hx hz)
  have hB2 : B a b ^ 2 = Y47 q / Z47 q := by
    unfold B
    rw [hcomp]
    exact eighth_fourth47 _ (div_pos hy hz)
  have hA0 : 0 < A a b := Real.rpow_pos_of_pos (mul_pos ha hb) _
  have hB0 : 0 < B a b :=
    Real.rpow_pos_of_pos (mul_pos (sub_pos.mpr ha1) (sub_pos.mpr hb1)) _
  have hC : C a b = A a b * B a b := by
    unfold C A B rp
    rw [show a*b*(1-a)*(1-b) = (a*b)*((1-a)*(1-b)) by ring]
    exact Real.mul_rpow (mul_nonneg ha.le hb.le)
      (mul_nonneg (sub_nonneg.mpr ha1.le) (sub_nonneg.mpr hb1.le))
  have hUA : U47 q * A a b = V47 q := by
    apply positive_square_eq47 (mul_pos hu hA0) hv
    rw [mul_pow, hus, hA2, hvs]
    field_simp [hz.ne'] <;> ring
  have hUB : U47 q * B a b = W47 q := by
    apply positive_square_eq47 (mul_pos hu hB0) hw
    rw [mul_pow, hus, hB2, hws]
    field_simp [hz.ne'] <;> ring
  have hqa : rp (a*b) (1/4)=X47 q/Z47 q := by
    rw [hab]
    change ((X47 q/Z47 q)^(4:ℕ))^((1:ℝ)/4)=X47 q/Z47 q
    simpa only [one_div,Nat.cast_ofNat] using
      (Real.pow_rpow_inv_natCast (n := 4) (div_pos hx hz).le (by decide))
  have hqb : rp ((1-a)*(1-b)) (1/4)=Y47 q/Z47 q := by
    rw [hcomp]
    change ((Y47 q/Z47 q)^(4:ℕ))^((1:ℝ)/4)=Y47 q/Z47 q
    simpa only [one_div,Nat.cast_ofNat] using
      (Real.pow_rpow_inv_natCast (n := 4) (div_pos hy hz).le (by decide))
  let p := a*b*(1-a)*(1-b)
  let e := rp (p/256) (1/24)
  have hp0 : 0 < p := by
    dsimp only [p]
    exact mul_pos (mul_pos (mul_pos ha hb) (sub_pos.mpr ha1)) (sub_pos.mpr hb1)
  have he0 : 0 < e := Real.rpow_pos_of_pos (by positivity : 0 < p/256) _
  have h256 : (256:ℝ)^((1:ℝ)/8)=2 := by
    rw [show (256:ℝ)=(2:ℝ)^8 by norm_num]
    simpa only [one_div,Nat.cast_ofNat] using
      (Real.pow_rpow_inv_natCast (n := 8) (by norm_num : (0:ℝ)≤2) (by decide))
  have hecube : e^3=C a b/2 := by
    change ((p/256)^((1:ℝ)/24))^(3:ℕ)=C a b/2
    calc
      _ = (p/256)^((1:ℝ)/8) := by
        have he : (1:ℝ)/24*((3:ℕ):ℝ)=1/8 := by norm_num
        simpa only [he] using
          (Real.rpow_mul_natCast (by positivity : 0 ≤ p/256) ((1:ℝ)/24) 3).symm
      _ = p^((1:ℝ)/8)/(256:ℝ)^((1:ℝ)/8) :=
        Real.div_rpow hp0.le (by norm_num) _
      _ = _ := by rw [h256] <;> rfl
  have hUk : U47 q*e=k47 q := by
    apply positive_cube_eq47 (mul_pos hu he0) (k_pos47 q hq0 hq1)
    rw [mul_pow,hecube,hC,k_cube47 q hq0 hq1,← hUA,← hUB]
    ring
  have hTerm : Z47 q*e*(1+A a b+B a b) =
      k47 q*(U47 q+V47 q+W47 q) := by
    calc
      _ = (U47 q*e)*(U47 q+U47 q*A a b+U47 q*B a b) := by rw [← hus]; ring
      _ = _ := by rw [hUk,hUA,hUB]
  have hsa : Real.sqrt (a*b)=(X47 q/Z47 q)^2 := by
    rw [hab,show (X47 q/Z47 q)^4=((X47 q/Z47 q)^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
  have hsb : Real.sqrt ((1-a)*(1-b))=(Y47 q/Z47 q)^2 := by
    rw [hcomp,show (Y47 q/Z47 q)^4=((Y47 q/Z47 q)^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
  have hrad : 0 < (1+Real.sqrt (a*b)+Real.sqrt ((1-a)*(1-b)))/2 := by positivity
  have hS0 : 0 < S a b := Real.sqrt_pos.2 hrad
  have hSsq : S a b ^ 2=(1+(X47 q/Z47 q)^2+(Y47 q/Z47 q)^2)/2 := by
    unfold S
    rw [Real.sq_sqrt hrad.le,hsa,hsb]
  have hSrel : 2*Z47 q^2*S a b^2=Z47 q^2+X47 q^2+Y47 q^2 := by
    rw [hSsq]
    field_simp [hz.ne'] <;> ring
  have hST : Z47 q*S a b=T47 q := by
    apply positive_square_eq47 (mul_pos hz hS0) (T_pos47 q hq0 hq1)
    have hh := sum_sq47 q hq0 hq1
    rw [mul_pow]
    linear_combination (1/2:ℝ)*hSrel+(1/2:ℝ)*hh
  have hG := defect_zero47 q hq0 hq1
  unfold G47 at hG
  change S a b=(1/2)*(1+rp (a*b) (1/4)+rp ((1-a)*(1-b)) (1/4))+
    e*(1+A a b+B a b)
  apply mul_left_cancel₀ hz.ne'
  rw [hST,hqa,hqb]
  calc
    T47 q=(P47 q+X47 q)/2+k47 q*(U47 q+V47 q+W47 q) := by
      linarith only [hG]
    _ = _ := by
      rw [← hTerm]
      unfold P47
      field_simp [hz.ne'] <;> ring

end RNotes.PartI.Chapter17.Entry_17_3_19


