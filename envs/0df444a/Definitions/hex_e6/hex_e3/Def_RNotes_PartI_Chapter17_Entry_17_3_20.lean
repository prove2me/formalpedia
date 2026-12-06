-- Prove2me | Definitions.hex_e6.hex_e3.Def_RNotes_PartI_Chapter17_Entry_17_3_20
-- name    : RNotes_PartI_Chapter17_Entry_17_3_20
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T22:14:11.837277+00:00
-- url     : https://prove2.me/theorems/e6e3ddc1-efa3-50ce-93d2-ee92c80c6518
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Entry_17_3_20
-- statement:
--   Support module `RNotes.PartI.Chapter17.Entry_17_3_20` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 64 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Entry_17_3_20 of the rnote repository at 163a232e.

import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_89.hex_78.Def_RNotes_PartI_Chapter05_ClassInvariantBridge
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 17.3.20

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 17.3.20.
The statement is the proposition `RNotes.PartI.Chapter17.e17320` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter17.Entry_17_3_20

open RNotes RNotes.PartI.Chapter17

open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter05.ClassInvariantBridge
open Filter Topology

private noncomputable def Z71 (q : ℝ) : ℝ :=
  thetaThree q * thetaThree (q ^ 71)

private noncomputable def X71 (q : ℝ) : ℝ :=
  thetaTwo q * thetaTwo (q ^ 71)

private noncomputable def Y71 (q : ℝ) : ℝ :=
  thetaFour q * thetaFour (q ^ 71)

private noncomputable def U71 (q : ℝ) : ℝ := Real.sqrt (Z71 q)
private noncomputable def V71 (q : ℝ) : ℝ := Real.sqrt (X71 q)
private noncomputable def W71 (q : ℝ) : ℝ := Real.sqrt (Y71 q)

private noncomputable def T71 (q : ℝ) : ℝ := Z71 (q ^ 2) + X71 (q ^ 2)
private noncomputable def P71 (q : ℝ) : ℝ := Z71 q + Y71 q
private noncomputable def C71 (q : ℝ) : ℝ := T71 q + Y71 (q ^ 2)
private noncomputable def D71 (q : ℝ) : ℝ := Z71 (q ^ 2) + X71 (q ^ 2) - Y71 (q ^ 2)
private noncomputable def Lbase71 (q : ℝ) : ℝ := P71 q + X71 q - C71 q
private noncomputable def k71 (q : ℝ) : ℝ :=
  (U71 q * V71 q * W71 q / 2) ^ ((1 : ℝ) / 3)

private noncomputable def L71 (q : ℝ) : ℝ :=
  Lbase71 q + 4 * k71 (q ^ 2) ^ 2

private noncomputable def R71 (q : ℝ) : ℝ :=
  (U71 q - W71 q) * (V71 q + 2 * k71 q)

private noncomputable def M71 (q : ℝ) : ℝ :=
  Z71 q + X71 q + Y71 q - U71 q * V71 q - U71 q * W71 q +
    V71 q * W71 q + 2 * k71 q * (V71 q + W71 q - U71 q)

private noncomputable def B71 (q : ℝ) : ℝ :=
  2 * (L71 (q ^ 2) - R71 (q ^ 2)) +
    4 * (U71 (q ^ 2) - V71 (q ^ 2)) * (W71 (q ^ 2) + 2 * k71 (q ^ 2))

private lemma powlt71 (q : ℝ) (h0 : 0 < q) (h1 : q < 1)
    (k : ℕ) (hk : 0 < k) : q ^ k < 1 :=
  pow_lt_one₀ h0.le h1 hk.ne'

private lemma pos71 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < Z71 q ∧ 0 < X71 q ∧ 0 < Y71 q := by
  obtain ⟨ha, hb, hc⟩ := theta_constants_pos q h0 h1
  obtain ⟨ha', hb', hc'⟩ := theta_constants_pos (q ^ 71)
    (pow_pos h0 _) (powlt71 q h0 h1 71 (by norm_num))
  exact ⟨mul_pos hb hb', mul_pos ha ha', mul_pos hc hc'⟩

private lemma roots71 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < U71 q ∧ 0 < V71 q ∧ 0 < W71 q := by
  obtain ⟨hz, hx, hy⟩ := pos71 q h0 h1
  exact ⟨Real.sqrt_pos.2 hz, Real.sqrt_pos.2 hx, Real.sqrt_pos.2 hy⟩

private lemma squares71 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    U71 q ^ 2 = Z71 q ∧ V71 q ^ 2 = X71 q ∧ W71 q ^ 2 = Y71 q := by
  obtain ⟨hz, hx, hy⟩ := pos71 q h0 h1
  exact ⟨Real.sq_sqrt hz.le, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le⟩

private lemma positive_square_eq71 {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a ^ 2 = b ^ 2) : a = b := by
  have hf : (a-b)*(a+b)=0 := by nlinarith only [h]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (add_pos ha hb).ne')

private lemma theta34_product71 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    thetaThree q * thetaFour q = thetaFour (q ^ 2) ^ 2 := by
  obtain ⟨h3, h4, _⟩ := theta_duplication q h0 h1
  have hp := theta_constants_pos q h0 h1
  have hp2 := theta_constants_pos (q ^ 2) (pow_pos h0 _)
    (powlt71 q h0 h1 2 (by norm_num))
  have hquart := theta_quartic (q ^ 2) (pow_pos h0 _)
    (powlt71 q h0 h1 2 (by norm_num))
  apply positive_square_eq71 (mul_pos hp.2.1 hp.2.2) (pow_pos hp2.2.2 _)
  rw [mul_pow, h3, h4]
  nlinarith only [hquart]

private lemma theta34_difference71 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    thetaThree q - thetaFour q =
      2 * thetaTwo (q ^ 2) ^ 2 / (thetaThree q + thetaFour q) := by
  obtain ⟨h3, h4, _⟩ := theta_duplication q h0 h1
  have hp := theta_constants_pos q h0 h1
  apply (eq_div_iff (add_pos hp.2.1 hp.2.2).ne').2
  nlinarith only [h3, h4]

private lemma dup71 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    Z71 q ^ 2 + Y71 q ^ 2 =
      2 * (Z71 (q ^ 2) ^ 2 + X71 (q ^ 2) ^ 2) ∧
    X71 q ^ 2 = 4 * Z71 (q ^ 2) * X71 (q ^ 2) ∧
    Z71 q * Y71 q = Y71 (q ^ 2) ^ 2 ∧
    U71 q * W71 q = Y71 (q ^ 2) ∧
    X71 q = 2 * U71 (q ^ 2) * V71 (q ^ 2) := by
  have h70 : 0 < q ^ 71 := pow_pos h0 _
  have h71 : q ^ 71 < 1 := powlt71 q h0 h1 71 (by norm_num)
  have h20 : 0 < q ^ 2 := pow_pos h0 _
  have h21 : q ^ 2 < 1 := powlt71 q h0 h1 2 (by norm_num)
  obtain ⟨h3, h4, h2⟩ := theta_duplication q h0 h1
  obtain ⟨h371, h471, h271⟩ := theta_duplication (q ^ 71) h70 h71
  have hpow : (q ^ 71) ^ 2 = (q ^ 2) ^ 71 := by ring
  rw [hpow] at h371 h471 h271
  have hs : Z71 q ^ 2 + Y71 q ^ 2 =
      2 * (Z71 (q ^ 2) ^ 2 + X71 (q ^ 2) ^ 2) := by
    simp only [Z71, Y71, X71, mul_pow, h3, h4, h371, h471]
    ring
  have hx : X71 q ^ 2 = 4 * Z71 (q ^ 2) * X71 (q ^ 2) := by
    simp only [X71, Z71, mul_pow, h2, h271]
    ring
  have hzy : Z71 q * Y71 q = Y71 (q ^ 2) ^ 2 := by
    have ha := theta34_product71 q h0 h1
    have hb := theta34_product71 (q ^ 71) h70 h71
    rw [hpow] at hb
    unfold Z71 Y71
    calc
      _ = (thetaThree q * thetaFour q) *
          (thetaThree (q ^ 71) * thetaFour (q ^ 71)) := by ring
      _ = _ := by rw [ha, hb]; ring
  obtain ⟨hz, hx0, hy⟩ := pos71 q h0 h1
  obtain ⟨hz2, hx2, hy2⟩ := pos71 (q ^ 2) h20 h21
  obtain ⟨hu, hv, hw⟩ := roots71 q h0 h1
  obtain ⟨hu2, hv2, hw2⟩ := roots71 (q ^ 2) h20 h21
  obtain ⟨hus, hvs, hws⟩ := squares71 q h0 h1
  obtain ⟨hus2, hvs2, hws2⟩ := squares71 (q ^ 2) h20 h21
  refine ⟨hs, hx, hzy, ?_, ?_⟩
  · apply positive_square_eq71 (mul_pos hu hw) hy2
    rw [mul_pow, hus, hws, hzy]
  · apply positive_square_eq71 hx0 (mul_pos (mul_pos (by norm_num) hu2) hv2)
    rw [hx]
    simp only [mul_pow, hus2, hvs2]
    ring

private lemma T_pos71 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < T71 q := by
  obtain ⟨hz, hx, _⟩ := pos71 (q ^ 2) (pow_pos h0 _)
    (powlt71 q h0 h1 2 (by norm_num))
  exact add_pos hz hx

private lemma P_pos71 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < P71 q := by
  obtain ⟨hz, _, hy⟩ := pos71 q h0 h1
  exact add_pos hz hy

private lemma C_pos71 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < C71 q := by
  have hy := (pos71 (q ^ 2) (pow_pos h0 _)
    (powlt71 q h0 h1 2 (by norm_num))).2.2
  exact add_pos (T_pos71 q h0 h1) hy

private lemma sum_sq71 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    Z71 q ^ 2 + X71 q ^ 2 + Y71 q ^ 2 = 2 * T71 q ^ 2 := by
  obtain ⟨hs, hx, _, _, _⟩ := dup71 q h0 h1
  unfold T71
  linear_combination hs + hx

private lemma P_sq71 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    P71 q ^ 2 = 2 * (Z71 (q ^ 2) ^ 2 + X71 (q ^ 2) ^ 2 + Y71 (q ^ 2) ^ 2) := by
  obtain ⟨hs, _, hzy, _, _⟩ := dup71 q h0 h1
  unfold P71
  linear_combination hs + 2 * hzy

private lemma P_twice71 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    P71 q = 2 * T71 (q ^ 2) := by
  have h20 := pow_pos h0 2
  have h21 := powlt71 q h0 h1 2 (by norm_num)
  apply positive_square_eq71 (P_pos71 q h0 h1)
    (mul_pos (by norm_num) (T_pos71 (q ^ 2) h20 h21))
  rw [P_sq71 q h0 h1, sum_sq71 (q ^ 2) h20 h21]
  ring

private lemma PC_sq71 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    P71 q ^ 2 - C71 q ^ 2 = D71 q ^ 2 - X71 q ^ 2 := by
  have hp := P_sq71 q h0 h1
  have hx := (dup71 q h0 h1).2.1
  unfold C71 D71 T71
  linear_combination hp + hx

private lemma Y_lt_Z71 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    Y71 q < Z71 q := by
  have hp := theta_constants_pos q h0 h1
  have h70 : 0 < q ^ 71 := pow_pos h0 _
  have h71 : q ^ 71 < 1 := powlt71 q h0 h1 71 (by norm_num)
  have hp' := theta_constants_pos (q ^ 71) h70 h71
  have ht (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
      thetaFour s < thetaThree s := by
    have h := theta34_difference71 s hs0 hs1
    have hh := theta_constants_pos s hs0 hs1
    have hh2 := theta_constants_pos (s ^ 2) (pow_pos hs0 _)
      (powlt71 s hs0 hs1 2 (by norm_num))
    have hpos : 0 < 2 * thetaTwo (s ^ 2) ^ 2 /
        (thetaThree s + thetaFour s) :=
      div_pos (mul_pos (by norm_num) (pow_pos hh2.1 _))
        (add_pos hh.2.1 hh.2.2)
    linarith only [h, hpos]
  unfold Y71 Z71
  exact (mul_lt_mul_of_pos_right (ht q h0 h1) hp'.2.2).trans
    (mul_lt_mul_of_pos_left (ht (q ^ 71) h70 h71) hp.2.1)

private lemma positive_cube_eq71 {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : x ^ 3 = y ^ 3) : x = y := by
  have hf : (x-y)*(x^2+x*y+y^2)=0 := by linear_combination h
  have hp : 0 < x^2+x*y+y^2 := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hp.ne')

private lemma cube_root71 (x : ℝ) (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = x := by
  simpa only [one_div, Nat.cast_ofNat] using
    (Real.rpow_inv_natCast_pow (n := 3) hx (by decide))

private lemma k_pos71 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < k71 q := by
  obtain ⟨hu, hv, hw⟩ := roots71 q h0 h1
  exact Real.rpow_pos_of_pos (by positivity : 0 < U71 q * V71 q * W71 q / 2) _

private lemma k_cube71 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    k71 q ^ 3 = U71 q * V71 q * W71 q / 2 := by
  obtain ⟨hu, hv, hw⟩ := roots71 q h0 h1
  exact cube_root71 _ (by positivity)

private lemma k_dup71 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    k71 q ^ 2 = W71 (q ^ 2) * k71 (q ^ 2) ∧
    k71 q * V71 q = 2 * k71 (q ^ 2) ^ 2 := by
  have h20 := pow_pos h0 2
  have h21 := powlt71 q h0 h1 2 (by norm_num)
  obtain ⟨hu, hv, hw⟩ := roots71 q h0 h1
  obtain ⟨hu2, hv2, hw2⟩ := roots71 (q ^ 2) h20 h21
  obtain ⟨_, hvs, _⟩ := squares71 q h0 h1
  obtain ⟨_, _, hws2⟩ := squares71 (q ^ 2) h20 h21
  obtain ⟨_, _, _, huw, hX⟩ := dup71 q h0 h1
  have hk := k_pos71 q h0 h1
  have hk2 := k_pos71 (q ^ 2) h20 h21
  have hc := k_cube71 (q ^ 2) h20 h21
  have he : k71 q ^ 2 = W71 (q ^ 2) * k71 (q ^ 2) := by
    apply positive_cube_eq71 (pow_pos hk _) (mul_pos hw2 hk2)
    calc
      _ = (k71 q ^ 3) ^ 2 := by ring
      _ = (U71 q * W71 q) ^ 2 * V71 q ^ 2 / 4 := by
        rw [k_cube71 q h0 h1]
        ring
      _ = (W71 (q ^ 2) ^ 2) ^ 2 * (2 * U71 (q ^ 2) * V71 (q ^ 2)) / 4 := by
        rw [huw, hvs, hX, ← hws2]
      _ = _ := by rw [mul_pow, hc]; ring
  refine ⟨he, ?_⟩
  apply positive_square_eq71 (mul_pos hk hv) (mul_pos (by norm_num) (pow_pos hk2 _))
  rw [mul_pow, he, hvs, hX]
  linear_combination (-4 * k71 (q ^ 2)) * hc

private lemma Lbase_pos71 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < Lbase71 q := by
  have h20 := pow_pos h0 2
  have h21 := powlt71 q h0 h1 2 (by norm_num)
  obtain ⟨hu2, hv2, _⟩ := squares71 (q ^ 2) h20 h21
  have hy2 := (pos71 (q ^ 2) h20 h21).2.2
  have hx := (pos71 q h0 h1).2.1
  have hX := (dup71 q h0 h1).2.2.2.2
  have hp := P_pos71 q h0 h1
  have hCX : 0 < C71 q - X71 q := by
    have he : T71 q - X71 q = (U71 (q ^ 2) - V71 (q ^ 2)) ^ 2 := by
      unfold T71
      rw [hX, ← hu2, ← hv2]
      ring
    unfold C71
    linarith only [he, sq_nonneg (U71 (q ^ 2) - V71 (q ^ 2)), hy2]
  have hpc := PC_sq71 q h0 h1
  have hsq : 0 < P71 q ^ 2 - (C71 q - X71 q) ^ 2 := by
    have he : P71 q ^ 2 - (C71 q - X71 q) ^ 2 =
        D71 q ^ 2 + 2 * X71 q * (C71 q - X71 q) := by
      linear_combination hpc
    rw [he]
    positivity
  have hh : C71 q - X71 q < P71 q := by
    by_contra! hbad
    have hn := mul_nonneg (sub_nonneg.mpr hbad) (add_nonneg hCX.le hp.le)
    nlinarith only [hsq, hn]
  unfold Lbase71
  linarith only [hh]

private lemma L_pos71 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < L71 q := by
  unfold L71
  exact add_pos_of_pos_of_nonneg (Lbase_pos71 q h0 h1) (by positivity)

private lemma R_pos71 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < R71 q := by
  obtain ⟨hu,hv,hw⟩ := roots71 q h0 h1
  have hwu : W71 q < U71 q := by
    unfold W71 U71
    exact Real.sqrt_lt_sqrt (pos71 q h0 h1).2.2.le (Y_lt_Z71 q h0 h1)
  have hk := k_pos71 q h0 h1
  unfold R71
  exact mul_pos (sub_pos.mpr hwu) (by positivity)

private lemma defect_eq_M71 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    L71 q - R71 q = M71 q - T71 q := by
  have huw := (dup71 q h0 h1).2.2.2.1
  have hkv := (k_dup71 q h0 h1).2
  unfold L71 Lbase71 R71 M71 C71 P71
  linear_combination huw - 2*hkv

/-- The degree-71 polynomial factorization. It is independent of the nome. -/
private lemma polynomial71 (a b c r p : ℝ)
    (hc : r^3 = a*b*c/2)
    (hp : p^2 = 2*(a^4+b^4+c^4)) :
    let H := (a-b)^2+c^2-4*r^2
    let J := 2*a*b+4*c*r+8*r^2
    let D := (a-b)*(c+2*r)
    let kk := 2*(a^2+b^2+c^2-a*b-a*c+b*c+2*r*(b+c-a))
    (p-H)^2-(p-2*c^2)*J = (p-kk)*((p-kk)/2-2*D) := by
  dsimp only
  linear_combination (1/2:ℝ)*hp + 16*r*hc

private lemma recurrence71 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    (L71 q - R71 q) * (L71 q + R71 q) =
      (L71 (q^2) - R71 (q^2)) * B71 q := by
  have h20 := pow_pos h0 2
  have h21 := powlt71 q h0 h1 2 (by norm_num)
  obtain ⟨hu,hv,hw⟩ := squares71 q h0 h1
  obtain ⟨hu2,hv2,hw2⟩ := squares71 (q^2) h20 h21
  obtain ⟨_,_,_,huw,hX⟩ := dup71 q h0 h1
  obtain ⟨hk,hkv⟩ := k_dup71 q h0 h1
  let a := U71 (q^2)
  let b := V71 (q^2)
  let c := W71 (q^2)
  let r := k71 (q^2)
  let p := P71 q
  let kk := 2*(a^2+b^2+c^2-a*b-a*c+b*c+2*r*(b+c-a))
  have hc : r^3 = a*b*c/2 := k_cube71 (q^2) h20 h21
  have hp : p^2 = 2*(a^4+b^4+c^4) := by
    dsimp only [p,a,b,c]
    have hh := P_sq71 q h0 h1
    rw [← hu2,← hv2,← hw2] at hh
    linear_combination hh
  have hL : L71 q = p-((a-b)^2+c^2-4*r^2) := by
    dsimp only [p,a,b,c,r]
    unfold L71 Lbase71 C71 T71
    linear_combination hX + hu2 + hv2 + hw2
  have hd : (U71 q-W71 q)^2 = p-2*c^2 := by
    dsimp only [p,c]
    unfold P71
    linear_combination hu + hw - 2*huw + 2*hw2
  have hvk : (V71 q+2*k71 q)^2 = 2*a*b+4*c*r+8*r^2 := by
    dsimp only [a,b,c,r]
    linear_combination hv + hX + 4*hk + 4*hkv
  have hR : R71 q^2 = (p-2*c^2)*(2*a*b+4*c*r+8*r^2) := by
    unfold R71
    rw [mul_pow,hd,hvk]
  have hGnext : L71 (q^2)-R71 (q^2)=kk/2-p/2 := by
    rw [defect_eq_M71 (q^2) h20 h21]
    dsimp only [kk,p,a,b,c,r]
    unfold M71
    linear_combination -hu2 - hv2 - hw2 + (1/2:ℝ)*(P_twice71 q h0 h1)
  have he := polynomial71 a b c r p hc hp
  dsimp only at he
  calc
    _ = L71 q^2-R71 q^2 := by ring
    _ = (p-kk)*((p-kk)/2-2*(a-b)*(c+2*r)) := by
      rw [hL,hR]
      simpa only [kk, mul_assoc] using he
    _ = _ := by
      unfold B71
      rw [hGnext]
      change _ = (kk/2-p/2)*(2*(kk/2-p/2)+4*(a-b)*(c+2*r))
      ring

private noncomputable def N71 (q : ℝ) : ℝ :=
  thetaTwo q / q ^ ((1 : ℝ) / 4)

private lemma euler_limit71 {f : ℕ → ℝ}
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

private lemma neg_euler71 (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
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

private lemma N_limit71 {f : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 0))
    (h0 : ∀ n, 0 < f n) (h1 : ∀ n, f n < 1) :
    Tendsto (fun n => N71 (f n)) atTop (𝓝 2) := by
  have hf2 : Tendsto (fun n => f n ^ 2) atTop (𝓝 0) := by
    simpa using hf.pow 2
  have hf4 : Tendsto (fun n => (f n ^ 2) ^ 2) atTop (𝓝 0) := by
    simpa using hf2.pow 2
  have hE2 := euler_limit71 hf2
  have hE4 := euler_limit71 hf4
  have hW : Tendsto (fun n => realQPoch (-(f n ^ 2)) (f n ^ 2))
      atTop (𝓝 1) := by
    have ht : Tendsto (fun n =>
        realQPoch ((f n ^ 2) ^ 2) ((f n ^ 2) ^ 2) /
          realQPoch (f n ^ 2) (f n ^ 2)) atTop (𝓝 (1 : ℝ)) := by
      first | exact hE4.div hE2 (one_ne_zero : (1 : ℝ) ≠ 0) | (have hsimpa_aux := hE4.div hE2 (one_ne_zero : (1 : ℝ) ≠ 0); simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hE4.div hE2 (one_ne_zero : (1 : ℝ) ≠ 0); simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hE4.div hE2 (one_ne_zero : (1 : ℝ) ≠ 0)
    exact ht.congr (fun n => (neg_euler71 (f n ^ 2) (pow_pos (h0 n) _)
      (powlt71 (f n) (h0 n) (h1 n) 2 (by norm_num))).symm)
  have hform (n : ℕ) : N71 (f n) =
      2 * realQPoch (f n ^ 2) (f n ^ 2) *
        realQPoch (-(f n ^ 2)) (f n ^ 2) ^ 2 := by
    unfold N71
    rw [thetaTwo_product (f n) (h0 n) (h1 n)]
    apply (div_eq_iff (Real.rpow_pos_of_pos (h0 n) _).ne').2
    ring
  have ht : Tendsto (fun n => 2 * realQPoch (f n ^ 2) (f n ^ 2) *
        realQPoch (-(f n ^ 2)) (f n ^ 2) ^ 2) atTop (𝓝 2) := by
    simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul hE2).mul (hW.pow 2)
  exact ht.congr (fun n => (hform n).symm)

private lemma thetaTwo_power71 (q : ℝ) (hq : 0 < q) (k : ℕ) :
    thetaTwo (q ^ k) = q ^ ((k : ℝ) / 4) * N71 (q ^ k) := by
  have hr : (q ^ k) ^ ((1 : ℝ) / 4) = q ^ ((k : ℝ) / 4) := by
    rw [← Real.rpow_natCast_mul hq.le k]
    congr 1
    ring
  unfold N71
  rw [← hr]
  have hp : 0 < (q ^ k) ^ ((1 : ℝ) / 4) :=
    Real.rpow_pos_of_pos (pow_pos hq _) _
  field_simp [hp.ne']

private lemma X_norm71 (q : ℝ) (hq : 0 < q) :
    X71 q = q ^ 18 * (N71 q * N71 (q ^ 71)) := by
  have h1 : thetaTwo q = q ^ ((1 : ℝ) / 4) * N71 q := by
    simpa using thetaTwo_power71 q hq 1
  have h71 : thetaTwo (q ^ 71) = q ^ ((71 : ℝ) / 4) * N71 (q ^ 71) := by
    simpa using thetaTwo_power71 q hq 71
  have hr : q ^ ((1 : ℝ) / 4) * q ^ ((71 : ℝ) / 4) = q ^ (18 : ℕ) := by
    rw [← Real.rpow_add hq,
      show (1 : ℝ) / 4 + 71 / 4 = ((18 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  unfold X71
  calc
    _ = (q ^ ((1 : ℝ) / 4) * q ^ ((71 : ℝ) / 4)) *
        (N71 q * N71 (q ^ 71)) := by rw [h1, h71]; ring
    _ = _ := by rw [hr]

private lemma D_norm71 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    D71 q / q ^ 2 =
      2 * N71 (q ^ 4) ^ 2 * thetaThree (q ^ 142) /
        (thetaThree (q ^ 2) + thetaFour (q ^ 2)) +
      2 * thetaFour (q ^ 2) * q ^ 140 * N71 (q ^ 284) ^ 2 /
        (thetaThree (q ^ 142) + thetaFour (q ^ 142)) +
      q ^ 34 * (N71 (q ^ 2) * N71 (q ^ 142)) := by
  have h20 : 0 < q ^ 2 := pow_pos h0 _
  have h21 : q ^ 2 < 1 := powlt71 q h0 h1 2 (by norm_num)
  have h30 : 0 < q ^ 142 := pow_pos h0 _
  have h71 : q ^ 142 < 1 := powlt71 q h0 h1 142 (by norm_num)
  have hp4 : (q ^ 2) ^ 2 = q ^ 4 := by ring
  have hp30 : (q ^ 2) ^ 71 = q ^ 142 := by ring
  have hp60 : (q ^ 142) ^ 2 = q ^ 284 := by ring
  have hp8 : (q ^ 2) ^ 18 = q ^ 36 := by ring
  have hd2 := theta34_difference71 (q ^ 2) h20 h21
  have hd30 := theta34_difference71 (q ^ 142) h30 h71
  rw [hp4] at hd2
  rw [hp60] at hd30
  have ht4 : thetaTwo (q ^ 4) = q * N71 (q ^ 4) := by
    have h := thetaTwo_power71 q h0 4
    rw [show ((4 : ℕ) : ℝ) / 4 = 1 by norm_num, Real.rpow_one] at h
    exact h
  have ht60 : thetaTwo (q ^ 284) = q ^ 71 * N71 (q ^ 284) := by
    have h := thetaTwo_power71 q h0 284
    rw [show ((284 : ℕ) : ℝ) / 4 = ((71 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at h
    exact h
  have hx : X71 (q ^ 2) = q ^ 36 * (N71 (q ^ 2) * N71 (q ^ 142)) := by
    have h := X_norm71 (q ^ 2) h20
    rw [hp8, hp30] at h
    exact h
  have hz : Z71 (q ^ 2) - Y71 (q ^ 2) =
      (thetaThree (q ^ 2) - thetaFour (q ^ 2)) * thetaThree (q ^ 142) +
        thetaFour (q ^ 2) * (thetaThree (q ^ 142) - thetaFour (q ^ 142)) := by
    unfold Z71 Y71
    rw [hp30]
    ring
  have hp2 := theta_constants_pos (q ^ 2) h20 h21
  have hp30' := theta_constants_pos (q ^ 142) h30 h71
  unfold D71
  calc
    _ = ((Z71 (q ^ 2) - Y71 (q ^ 2)) + X71 (q ^ 2)) / q ^ 2 := by ring
    _ = _ := by
      rw [hz, hd2, hd30, ht4, ht60, hx]
      field_simp [h0.ne', (add_pos hp2.2.1 hp2.2.2).ne',
        (add_pos hp30'.2.1 hp30'.2.2).ne'] <;> ring

private lemma Lbase_norm71 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    Lbase71 q / q ^ 4 =
      ((D71 q / q ^ 2) ^ 2 - q ^ 32 * (N71 q * N71 (q ^ 71)) ^ 2) /
        (P71 q + C71 q) + q ^ 14 * (N71 q * N71 (q ^ 71)) := by
  have hn := (add_pos (P_pos71 q h0 h1) (C_pos71 q h0 h1)).ne'
  have hpc := PC_sq71 q h0 h1
  have hd : P71 q - C71 q = (D71 q ^ 2 - X71 q ^ 2) / (P71 q + C71 q) := by
    apply (eq_div_iff hn).2
    linear_combination hpc
  unfold Lbase71
  rw [show P71 q + X71 q - C71 q = P71 q - C71 q + X71 q by ring,
    hd, X_norm71 q h0]
  field_simp [h0.ne', hn] <;> ring

private lemma N_pos71 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < N71 q :=
  div_pos (theta_constants_pos q h0 h1).1 (Real.rpow_pos_of_pos h0 _)

private noncomputable def kN71 (q : ℝ) : ℝ := k71 q / q^3

private lemma k_eq71 (q : ℝ) (h0 : 0 < q) :
    k71 q = q^3*kN71 q := by
  unfold kN71
  field_simp [h0.ne'] <;> ring

private lemma kN_form71 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    kN71 q =
      (U71 q * W71 q * Real.sqrt (N71 q * N71 (q^71)) / 2)^((1:ℝ)/3) := by
  have h710 := pow_pos h0 71
  have h711 := powlt71 q h0 h1 71 (by norm_num)
  obtain ⟨hu,hv,hw⟩ := roots71 q h0 h1
  have hn := N_pos71 q h0 h1
  have hn' := N_pos71 (q^71) h710 h711
  have hV : V71 q = q^9 * Real.sqrt (N71 q * N71 (q^71)) := by
    unfold V71
    rw [X_norm71 q h0, Real.sqrt_mul (pow_nonneg h0.le 18),
      show q^18=(q^9)^2 by ring, Real.sqrt_sq (pow_nonneg h0.le 9)]
  have hbase : 0 < U71 q * W71 q * Real.sqrt (N71 q * N71 (q^71)) / 2 := by
    have hroot := Real.sqrt_pos.2 (mul_pos hn hn')
    positivity
  unfold kN71
  apply positive_cube_eq71 (div_pos (k_pos71 q h0 h1) (pow_pos h0 _))
    (Real.rpow_pos_of_pos hbase _)
  rw [div_pow,k_cube71 q h0 h1,cube_root71 _ hbase.le,hV]
  field_simp [h0.ne'] <;> ring

private lemma thetaTwo_sq_power71 (q : ℝ) (hq : 0 < q) (j : ℕ) :
    thetaTwo (q^(2*j))^2 = q^j * N71 (q^(2*j))^2 := by
  rw [thetaTwo_power71 q hq (2*j), mul_pow, ← Real.rpow_mul_natCast hq.le _ 2]
  have he : (((2*j : ℕ) : ℝ)/4)*((2:ℕ):ℝ)=(j:ℝ) := by
    push_cast
    ring
  rw [he, Real.rpow_natCast]

private lemma rootD_norm71 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    (U71 q-W71 q)/q =
      (2*N71 (q^2)^2*thetaThree (q^71)/(thetaThree q+thetaFour q) +
        2*thetaFour q*q^70*N71 (q^142)^2/
          (thetaThree (q^71)+thetaFour (q^71)))/(U71 q+W71 q) := by
  have h710 := pow_pos h0 71
  have h711 := powlt71 q h0 h1 71 (by norm_num)
  have hp := theta_constants_pos q h0 h1
  have hp' := theta_constants_pos (q^71) h710 h711
  obtain ⟨hu,_,hw⟩ := roots71 q h0 h1
  obtain ⟨hus,_,hws⟩ := squares71 q h0 h1
  have hd := theta34_difference71 q h0 h1
  have hd' := theta34_difference71 (q^71) h710 h711
  rw [show (q^71)^2=q^142 by ring] at hd'
  have hs : thetaTwo (q^2)^2=q*N71 (q^2)^2 := by
    simpa using thetaTwo_sq_power71 q h0 1
  have hs' : thetaTwo (q^142)^2=q^71*N71 (q^142)^2 := by
    simpa using thetaTwo_sq_power71 q h0 71
  have hZ : Z71 q-Y71 q =
      (thetaThree q-thetaFour q)*thetaThree (q^71) +
        thetaFour q*(thetaThree (q^71)-thetaFour (q^71)) := by
    unfold Z71 Y71
    ring
  have hUD : (U71 q-W71 q)*(U71 q+W71 q)=Z71 q-Y71 q := by
    linear_combination hus-hws
  apply (eq_div_iff (add_pos hu hw).ne').2
  calc
    _ = (Z71 q-Y71 q)/q := by
      rw [div_mul_eq_mul_div,hUD]
    _ = _ := by
      rw [hZ,hd,hd',hs,hs']
      field_simp [h0.ne',(add_pos hp.2.1 hp.2.2).ne',
        (add_pos hp'.2.1 hp'.2.2).ne'] <;> ring

private lemma R_norm71 (q : ℝ) (h0 : 0 < q) :
    R71 q/q^4 =
      ((U71 q-W71 q)/q) *
        (q^6*Real.sqrt (N71 q*N71 (q^71))+2*kN71 q) := by
  have hV : V71 q=q^9*Real.sqrt (N71 q*N71 (q^71)) := by
    unfold V71
    rw [X_norm71 q h0,Real.sqrt_mul (pow_nonneg h0.le 18),
      show q^18=(q^9)^2 by ring,Real.sqrt_sq (pow_nonneg h0.le 9)]
  unfold R71
  rw [hV,k_eq71 q h0]
  field_simp [h0.ne'] <;> ring

private lemma L_norm71 (q : ℝ) (h0 : 0 < q) :
    L71 q/q^4=Lbase71 q/q^4+4*q^8*kN71 (q^2)^2 := by
  unfold L71
  rw [k_eq71 (q^2) (pow_pos h0 2)]
  field_simp [h0.ne'] <;> ring

private lemma defect_zero71 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    L71 q - R71 q = 0 := by
  let u : ℕ → ℝ := fun n => q ^ (2 ^ n : ℕ)
  have hu0 (n : ℕ) : 0 < u n := pow_pos h0 _
  have hu1 (n : ℕ) : u n < 1 :=
    powlt71 q h0 h1 _ (by positivity)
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
      (powlt71 q h0 h1 k hk)
    exact ⟨h3.congr (fun n => congrArg thetaThree (hcomm n k)),
      h4.congr (fun n => congrArg thetaFour (hcomm n k)),
      h2.congr (fun n => congrArg thetaTwo (hcomm n k))⟩
  have hN (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n => N71 (u n ^ k)) atTop (𝓝 2) := by
    apply N_limit71
    · simpa [zero_pow hk.ne'] using hu.pow k
    · intro n
      exact pow_pos (hu0 n) _
    · intro n
      exact powlt71 (u n) (hu0 n) (hu1 n) k hk
  have hZ (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n => Z71 (u n ^ k)) atTop (𝓝 1) := by
    have h := (hT k hk).1.mul (hT (k * 71) (by omega)).1
    simpa only [Z71, ← pow_mul, mul_one] using h
  have hY (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n => Y71 (u n ^ k)) atTop (𝓝 1) := by
    have h := (hT k hk).2.1.mul (hT (k * 71) (by omega)).2.1
    simpa only [Y71, ← pow_mul, mul_one] using h
  have hX (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n => X71 (u n ^ k)) atTop (𝓝 0) := by
    have h := (hT k hk).2.2.mul (hT (k * 71) (by omega)).2.2
    simpa only [X71, ← pow_mul, mul_zero] using h
  have hU (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n => U71 (u n ^ k)) atTop (𝓝 1) := by
    simpa [U71, Function.comp_def] using
      (Real.continuous_sqrt.tendsto (1 : ℝ)).comp (hZ k hk)
  have hV (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n => V71 (u n ^ k)) atTop (𝓝 0) := by
    simpa [V71, Function.comp_def] using
      (Real.continuous_sqrt.tendsto (0 : ℝ)).comp (hX k hk)
  have hW (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n => W71 (u n ^ k)) atTop (𝓝 1) := by
    simpa [W71, Function.comp_def] using
      (Real.continuous_sqrt.tendsto (1 : ℝ)).comp (hY k hk)
  have hZ0 : Tendsto (fun n => Z71 (u n)) atTop (𝓝 1) := by
    simpa only [pow_one] using hZ 1 (by norm_num)
  have hY0 : Tendsto (fun n => Y71 (u n)) atTop (𝓝 1) := by
    simpa only [pow_one] using hY 1 (by norm_num)
  have hX0 : Tendsto (fun n => X71 (u n)) atTop (𝓝 0) := by
    simpa only [pow_one] using hX 1 (by norm_num)
  have hU0 : Tendsto (fun n => U71 (u n)) atTop (𝓝 1) := by
    simpa only [pow_one] using hU 1 (by norm_num)
  have hW0 : Tendsto (fun n => W71 (u n)) atTop (𝓝 1) := by
    simpa only [pow_one] using hW 1 (by norm_num)
  have hN0 : Tendsto (fun n => N71 (u n)) atTop (𝓝 2) := by
    simpa only [pow_one] using hN 1 (by norm_num)
  have hNN : Tendsto (fun n => N71 (u n) * N71 (u n ^ 71)) atTop (𝓝 4) := by
    have ht := hN0.mul (hN 71 (by norm_num))
    norm_num at ht
    exact ht
  have hNNroot : Tendsto
      (fun n => Real.sqrt (N71 (u n) * N71 (u n ^ 71))) atTop (𝓝 2) := by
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
      thetaThree (u n ^ 142) + thetaFour (u n ^ 142)) atTop (𝓝 2) := by
    have ht := (hT 142 (by norm_num)).1.add (hT 142 (by norm_num)).2.1
    norm_num at ht
    exact ht
  have h28 : Tendsto (fun n => u n ^ 140) atTop (𝓝 0) := by simpa using hu.pow 140
  have h6 : Tendsto (fun n => u n ^ 34) atTop (𝓝 0) := by simpa using hu.pow 34
  have hD1 : Tendsto (fun n =>
      2 * N71 (u n ^ 4) ^ 2 * thetaThree (u n ^ 142) /
        (thetaThree (u n ^ 2) + thetaFour (u n ^ 2))) atTop (𝓝 4) := by
    have ht := (((tendsto_const_nhds (x := (2 : ℝ))).mul
      ((hN 4 (by norm_num)).pow 2)).mul (hT 142 (by norm_num)).1).div
      hDen2 (by norm_num : (2 : ℝ) ≠ 0)
    norm_num at ht
    exact ht
  have hD2 : Tendsto (fun n =>
      2 * thetaFour (u n ^ 2) * u n ^ 140 * N71 (u n ^ 284) ^ 2 /
        (thetaThree (u n ^ 142) + thetaFour (u n ^ 142))) atTop (𝓝 0) := by
    have ht := ((((tendsto_const_nhds (x := (2 : ℝ))).mul
      (hT 2 (by norm_num)).2.1).mul h28).mul ((hN 284 (by norm_num)).pow 2)).div
      hDen30 (by norm_num : (2 : ℝ) ≠ 0)
    norm_num at ht
    exact ht
  have hD3 : Tendsto (fun n =>
      u n ^ 34 * (N71 (u n ^ 2) * N71 (u n ^ 142))) atTop (𝓝 0) := by
    simpa using h6.mul ((hN 2 (by norm_num)).mul (hN 142 (by norm_num)))
  have hDn : Tendsto (fun n => D71 (u n) / u n ^ 2) atTop (𝓝 4) := by
    have ht := (hD1.add hD2).add hD3
    norm_num at ht
    exact ht.congr (fun n => (D_norm71 (u n) (hu0 n) (hu1 n)).symm)
  have hP : Tendsto (fun n => P71 (u n)) atTop (𝓝 2) := by
    have ht := hZ0.add hY0
    norm_num at ht
    simpa only [P71] using ht
  have hC : Tendsto (fun n => C71 (u n)) atTop (𝓝 2) := by
    have ht := ((hZ 2 (by norm_num)).add (hX 2 (by norm_num))).add (hY 2 (by norm_num))
    norm_num at ht
    simpa only [C71, T71] using ht
  have hPC : Tendsto (fun n => P71 (u n) + C71 (u n)) atTop (𝓝 4) := by
    have ht := hP.add hC
    norm_num at ht
    exact ht
  have h12 : Tendsto (fun n => u n ^ 32) atTop (𝓝 0) := by simpa using hu.pow 32
  have h4 : Tendsto (fun n => u n ^ 14) atTop (𝓝 0) := by simpa using hu.pow 14
  have hLsmall : Tendsto (fun n => u n ^ 32 * (N71 (u n) * N71 (u n ^ 71)) ^ 2)
      atTop (𝓝 0) := by simpa using h12.mul (hNN.pow 2)
  have hLadd : Tendsto (fun n => u n ^ 14 * (N71 (u n) * N71 (u n ^ 71)))
      atTop (𝓝 0) := by simpa using h4.mul hNN
  have hLbase : Tendsto (fun n => Lbase71 (u n) / u n ^ 4) atTop (𝓝 4) := by
    have ht := (((hDn.pow 2).sub hLsmall).div hPC (by norm_num : (4 : ℝ) ≠ 0)).add hLadd
    norm_num at ht
    exact ht.congr (fun n => (Lbase_norm71 (u n) (hu0 n) (hu1 n)).symm)
  have hkN (j : ℕ) (hj : 0 < j) :
      Tendsto (fun n => kN71 (u n ^ j)) atTop (𝓝 1) := by
    have hNNj : Tendsto (fun n => N71 (u n^j)*N71 ((u n^j)^71)) atTop (𝓝 4) := by
      have ht := (hN j hj).mul (hN (j*71) (by omega))
      norm_num at ht
      simpa only [← pow_mul] using ht
    have hroot : Tendsto (fun n => Real.sqrt (N71 (u n^j)*N71 ((u n^j)^71)))
        atTop (𝓝 2) := by
      have ht := (Real.continuous_sqrt.tendsto (4:ℝ)).comp hNNj
      have he : Real.sqrt (4:ℝ)=2 := by
        rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]
      simpa only [Function.comp_def,he] using ht
    have hbase : Tendsto (fun n => U71 (u n^j)*W71 (u n^j)*
        Real.sqrt (N71 (u n^j)*N71 ((u n^j)^71))/2) atTop (𝓝 1) := by
      have ht := (((hU j hj).mul (hW j hj)).mul hroot).div (tendsto_const_nhds (x := (2:ℝ))) (by norm_num : (2:ℝ) ≠ 0)
      norm_num at ht
      exact ht
    have hlim := ((Real.continuous_rpow_const (by norm_num : (0:ℝ)≤1/3)).tendsto
      (1:ℝ)).comp hbase
    have ht : Tendsto (fun n => (U71 (u n^j)*W71 (u n^j)*
        Real.sqrt (N71 (u n^j)*N71 ((u n^j)^71))/2)^((1:ℝ)/3)) atTop (𝓝 1) := by
      simpa only [Function.comp_def,Real.one_rpow] using hlim
    exact ht.congr (fun n => (kN_form71 (u n^j) (pow_pos (hu0 n) _)
      (powlt71 (u n) (hu0 n) (hu1 n) j hj)).symm)
  have hk0 : Tendsto (fun n => kN71 (u n)) atTop (𝓝 1) := by
    simpa only [pow_one] using hkN 1 (by norm_num)
  have hk2 := hkN 2 (by norm_num)
  have h8 : Tendsto (fun n => u n^8) atTop (𝓝 0) := by simpa using hu.pow 8
  have hLn : Tendsto (fun n => L71 (u n)/u n^4) atTop (𝓝 4) := by
    have ht := hLbase.add (((tendsto_const_nhds (x := (4:ℝ))).mul h8).mul (hk2.pow 2))
    norm_num at ht
    exact ht.congr (fun n => (L_norm71 (u n) (hu0 n)).symm)
  have hDen1 : Tendsto (fun n => thetaThree (u n)+thetaFour (u n)) atTop (𝓝 2) := by
    have hh := (hT 1 (by norm_num)).1.add (hT 1 (by norm_num)).2.1
    norm_num at hh
    simpa only [pow_one] using hh
  have hDen71 : Tendsto (fun n => thetaThree (u n^71)+thetaFour (u n^71)) atTop (𝓝 2) := by
    have ht := (hT 71 (by norm_num)).1.add (hT 71 (by norm_num)).2.1
    norm_num at ht
    exact ht
  have h70 : Tendsto (fun n => u n^70) atTop (𝓝 0) := by simpa using hu.pow 70
  have hda : Tendsto (fun n => 2*N71 (u n^2)^2*thetaThree (u n^71)/
      (thetaThree (u n)+thetaFour (u n))) atTop (𝓝 4) := by
    have ht := (((tendsto_const_nhds (x := (2:ℝ))).mul
      ((hN 2 (by norm_num)).pow 2)).mul (hT 71 (by norm_num)).1).div hDen1
      (by norm_num : (2:ℝ) ≠ 0)
    norm_num at ht
    exact ht
  have hdb : Tendsto (fun n => 2*thetaFour (u n)*u n^70*N71 (u n^142)^2/
      (thetaThree (u n^71)+thetaFour (u n^71))) atTop (𝓝 0) := by
    have hFour : Tendsto (fun n => thetaFour (u n)) atTop (𝓝 1) := by
      simpa only [pow_one] using (hT 1 (by norm_num)).2.1
    have ht := ((((tendsto_const_nhds (x := (2:ℝ))).mul hFour).mul h70).mul
      ((hN 142 (by norm_num)).pow 2)).div hDen71 (by norm_num : (2:ℝ) ≠ 0)
    norm_num at ht
    exact ht
  have hrootD : Tendsto (fun n => (U71 (u n)-W71 (u n))/u n) atTop (𝓝 2) := by
    have ht := (hda.add hdb).div (hU0.add hW0) (by norm_num : (1:ℝ)+1 ≠ 0)
    norm_num at ht
    exact ht.congr (fun n => (rootD_norm71 (u n) (hu0 n) (hu1 n)).symm)
  have h6raw : Tendsto (fun n => u n^6) atTop (𝓝 0) := by simpa using hu.pow 6
  have hRn : Tendsto (fun n => R71 (u n)/u n^4) atTop (𝓝 4) := by
    have ht := hrootD.mul ((h6raw.mul hNNroot).add
      ((tendsto_const_nhds (x := (2:ℝ))).mul hk0))
    norm_num at ht
    exact ht.congr (fun n => (R_norm71 (u n) (hu0 n)).symm)
  have hk2raw : Tendsto (fun n => k71 (u n^2)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n => u n^6*kN71 (u n^2)) atTop (𝓝 0) := by
      simpa using h6raw.mul hk2
    apply ht.congr
    intro n
    calc
      _ = (u n^2)^3*kN71 (u n^2) := by ring
      _ = _ := (k_eq71 (u n^2) (pow_pos (hu0 n) 2)).symm
  have hM2 : Tendsto (fun n => M71 (u n^2)) atTop (𝓝 1) := by
    have ha := hU 2 (by norm_num)
    have hb := hV 2 (by norm_num)
    have hc := hW 2 (by norm_num)
    have ht := ((((((hZ 2 (by norm_num)).add (hX 2 (by norm_num))).add
      (hY 2 (by norm_num))).sub (ha.mul hb)).sub (ha.mul hc)).add (hb.mul hc)).add
        (((tendsto_const_nhds (x := (2:ℝ))).mul hk2raw).mul ((hb.add hc).sub ha))
    norm_num at ht
    simpa only [M71] using ht
  have hG2 : Tendsto (fun n => L71 (u n^2)-R71 (u n^2)) atTop (𝓝 0) := by
    have ht := hM2.sub (hP.div (tendsto_const_nhds (x := (2:ℝ))) (by norm_num : (2:ℝ) ≠ 0))
    norm_num at ht
    apply ht.congr
    intro n
    rw [defect_eq_M71 (u n^2) (pow_pos (hu0 n) 2) (powlt71 (u n) (hu0 n) (hu1 n) 2 (by norm_num)),
      P_twice71 (u n) (hu0 n) (hu1 n)] <;> ring
  let E : ℕ → ℝ := fun n => (L71 (u n) - R71 (u n)) / u n ^ 4
  let α : ℕ → ℝ := fun n => (L71 (u n) + R71 (u n)) / u n ^ 4
  let β : ℕ → ℝ := fun n => B71 (u n)
  have hE : Tendsto E atTop (𝓝 0) := by
    have ht := hLn.sub hRn
    norm_num at ht
    simpa [E, sub_div] using ht
  have hα : Tendsto α atTop (𝓝 8) := by
    have ht := hLn.add hRn
    norm_num at ht
    simpa [α, add_div] using ht
  have hβ : Tendsto β atTop (𝓝 4) := by
    have ht := ((tendsto_const_nhds (x := (2:ℝ))).mul hG2).add
      (((tendsto_const_nhds (x := (4:ℝ))).mul
        ((hU 2 (by norm_num)).sub (hV 2 (by norm_num)))).mul
        ((hW 2 (by norm_num)).add ((tendsto_const_nhds (x := (2:ℝ))).mul hk2raw)))
    norm_num at ht
    simpa only [β,B71] using ht
  have hαpos (n : ℕ) : 0 < α n := by
    exact div_pos (add_pos (L_pos71 (u n) (hu0 n) (hu1 n))
      (R_pos71 (u n) (hu0 n) (hu1 n))) (pow_pos (hu0 n) _)
  have hEq (n : ℕ) : E n * α n = E (n+1) * β n := by
    dsimp only [E, α, β]
    rw [hstep n]
    calc
      _ = ((L71 (u n) - R71 (u n)) * (L71 (u n) + R71 (u n))) / u n ^ 8 := by
        field_simp [(hu0 n).ne'] <;> ring
      _ = ((L71 (u n ^ 2) - R71 (u n ^ 2)) * B71 (u n)) / u n ^ 8 := by
        rw [recurrence71 (u n) (hu0 n) (hu1 n)]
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
  change (L71 (u 0) - R71 (u 0)) / u 0 ^ 4 = 0 at hzero
  rw [huq] at hzero
  simpa using (div_eq_iff (pow_ne_zero 4 h0.ne')).1 hzero

private lemma nome_sqrt71 (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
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

private lemma uniform71 (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    0 < nome a ∧ nome a < 1 ∧
      a = thetaModulus (nome a) ^ 2 ∧
      1-a = thetaComplement (nome a) ^ 2 := by
  have hk0 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hk1 : Real.sqrt a < 1 := by
    simpa using Real.sqrt_lt_sqrt ha.le ha1
  have hu := elliptic_nome_uniformization (Real.sqrt a) hk0 hk1
  dsimp only at hu
  rw [nome_sqrt71 a ha ha1] at hu
  obtain ⟨hq0, hq1, hk, hc, _⟩ := hu
  refine ⟨hq0, hq1, ?_, ?_⟩
  · rw [← hk, Real.sq_sqrt ha.le]
  · rw [← hc]
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
    rw [Real.sq_sqrt ha.le, Real.sq_sqrt (show 0 ≤ 1-a by linarith)]

private lemma eighth_fourth71 (t : ℝ) (ht : 0 < t) :
    ((t ^ (4 : ℕ)) ^ ((1 : ℝ) / 8)) ^ (2 : ℕ) = t := by
  rw [← Real.rpow_natCast_mul ht.le 4]
  rw [← Real.rpow_mul_natCast ht.le _ 2]
  rw [show ((4 : ℕ) : ℝ) * (1/8) * ((2 : ℕ) : ℝ) = 1 by norm_num,
    Real.rpow_one]

/-- Entry 17.3.20: `e17320` holds for all parameters. -/
theorem entry_17_3_20 (a b : ℝ) : RNotes.PartI.Chapter17.e17320 a b := by
  unfold e17320
  rintro ⟨ha, ha1, hb, hb1, hdeg⟩
  let q := nome a
  change nome b = q ^ 71 at hdeg
  obtain ⟨hq0, hq1, haM, haC⟩ := uniform71 a ha ha1
  obtain ⟨_, _, hbM, hbC⟩ := uniform71 b hb hb1
  change 0 < q at hq0
  change q < 1 at hq1
  change a = thetaModulus q ^ 2 at haM
  change 1-a = thetaComplement q ^ 2 at haC
  rw [hdeg] at hbM hbC
  have hp := theta_constants_pos q hq0 hq1
  have hp71 := theta_constants_pos (q ^ 71) (pow_pos hq0 _)
    (powlt71 q hq0 hq1 71 (by norm_num))
  obtain ⟨hz, hx, hy⟩ := pos71 q hq0 hq1
  obtain ⟨hu, hv, hw⟩ := roots71 q hq0 hq1
  obtain ⟨hus, hvs, hws⟩ := squares71 q hq0 hq1
  have hab : a*b = (X71 q / Z71 q) ^ 4 := by
    rw [haM, hbM]
    unfold thetaModulus X71 Z71
    field_simp [hp.2.1.ne', hp71.2.1.ne'] <;> ring
  have hcomp : (1-a)*(1-b) = (Y71 q / Z71 q) ^ 4 := by
    rw [haC, hbC]
    unfold thetaComplement Y71 Z71
    field_simp [hp.2.1.ne', hp71.2.1.ne'] <;> ring
  have hA2 : A a b ^ 2 = X71 q / Z71 q := by
    unfold A
    rw [hab]
    exact eighth_fourth71 _ (div_pos hx hz)
  have hB2 : B a b ^ 2 = Y71 q / Z71 q := by
    unfold B
    rw [hcomp]
    exact eighth_fourth71 _ (div_pos hy hz)
  have hA0 : 0 < A a b := Real.rpow_pos_of_pos (mul_pos ha hb) _
  have hB0 : 0 < B a b :=
    Real.rpow_pos_of_pos (mul_pos (sub_pos.mpr ha1) (sub_pos.mpr hb1)) _
  have hC : C a b = A a b * B a b := by
    unfold C A B rp
    rw [show a*b*(1-a)*(1-b) = (a*b)*((1-a)*(1-b)) by ring]
    exact Real.mul_rpow (mul_nonneg ha.le hb.le)
      (mul_nonneg (sub_nonneg.mpr ha1.le) (sub_nonneg.mpr hb1.le))
  have hUA : U71 q * A a b = V71 q := by
    apply positive_square_eq71 (mul_pos hu hA0) hv
    rw [mul_pow, hus, hA2, hvs]
    field_simp [hz.ne'] <;> ring
  have hUB : U71 q * B a b = W71 q := by
    apply positive_square_eq71 (mul_pos hu hB0) hw
    rw [mul_pow, hus, hB2, hws]
    field_simp [hz.ne'] <;> ring
  have hqa : rp (a*b) (1/4)=X71 q/Z71 q := by
    rw [hab]
    change ((X71 q/Z71 q)^(4:ℕ))^((1:ℝ)/4)=X71 q/Z71 q
    simpa only [one_div,Nat.cast_ofNat] using
      (Real.pow_rpow_inv_natCast (n := 4) (div_pos hx hz).le (by decide))
  have hqb : rp ((1-a)*(1-b)) (1/4)=Y71 q/Z71 q := by
    rw [hcomp]
    change ((Y71 q/Z71 q)^(4:ℕ))^((1:ℝ)/4)=Y71 q/Z71 q
    simpa only [one_div,Nat.cast_ofNat] using
      (Real.pow_rpow_inv_natCast (n := 4) (div_pos hy hz).le (by decide))
  let p := a*b*(1-a)*(1-b)
  let e := rp 2 (2/3)*rp p (1/24)
  have hp0 : 0 < p := by
    dsimp only [p]
    exact mul_pos (mul_pos (mul_pos ha hb) (sub_pos.mpr ha1)) (sub_pos.mpr hb1)
  have he0 : 0 < e := by
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _)
      (Real.rpow_pos_of_pos hp0 _)
  have hecube : e^3=4*C a b := by
    change ((2:ℝ)^((2:ℝ)/3)*p^((1:ℝ)/24))^3=4*p^((1:ℝ)/8)
    rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2) ((2:ℝ)/3) 3,
      ← Real.rpow_mul_natCast hp0.le ((1:ℝ)/24) 3,
      show (2:ℝ)/3*((3:ℕ):ℝ)=((2:ℕ):ℝ) by norm_num,
      show (1:ℝ)/24*((3:ℕ):ℝ)=1/8 by norm_num, Real.rpow_natCast]
    norm_num
  have hUe : U71 q*e=2*k71 q := by
    apply positive_cube_eq71 (mul_pos hu he0) (mul_pos (by norm_num) (k_pos71 q hq0 hq1))
    rw [mul_pow,hecube,hC,mul_pow,k_cube71 q hq0 hq1,← hUA,← hUB]
    ring
  have hsa : Real.sqrt (a*b)=(X71 q/Z71 q)^2 := by
    rw [hab,show (X71 q/Z71 q)^4=((X71 q/Z71 q)^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
  have hsb : Real.sqrt ((1-a)*(1-b))=(Y71 q/Z71 q)^2 := by
    rw [hcomp,show (Y71 q/Z71 q)^4=((Y71 q/Z71 q)^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
  have hrad : 0 < (1+Real.sqrt (a*b)+Real.sqrt ((1-a)*(1-b)))/2 := by positivity
  have hS0 : 0 < S a b := Real.sqrt_pos.2 hrad
  have hSsq : S a b ^ 2=(1+(X71 q/Z71 q)^2+(Y71 q/Z71 q)^2)/2 := by
    unfold S
    rw [Real.sq_sqrt hrad.le,hsa,hsb]
  have hSrel : 2*Z71 q^2*S a b^2=Z71 q^2+X71 q^2+Y71 q^2 := by
    rw [hSsq]
    field_simp [hz.ne'] <;> ring
  have hST : Z71 q*S a b=T71 q := by
    apply positive_square_eq71 (mul_pos hz hS0) (T_pos71 q hq0 hq1)
    have hh := sum_sq71 q hq0 hq1
    rw [mul_pow]
    linear_combination (1/2:ℝ)*hSrel+(1/2:ℝ)*hh
  have hMT : M71 q = T71 q := by
    have hh := defect_zero71 q hq0 hq1
    rw [defect_eq_M71 q hq0 hq1] at hh
    exact sub_eq_zero.mp hh
  have hZX : Z71 q*(X71 q/Z71 q)=X71 q := by
    field_simp [hz.ne'] <;> ring
  have hZY : Z71 q*(Y71 q/Z71 q)=Y71 q := by
    field_simp [hz.ne'] <;> ring
  have hM : Z71 q*(1+rp (a*b) (1/4)+rp ((1-a)*(1-b)) (1/4)-
      A a b-B a b+C a b+e*(A a b+B a b-1))=M71 q := by
    rw [hqa,hqb,hC]
    calc
      _ = Z71 q+Z71 q*(X71 q/Z71 q)+Z71 q*(Y71 q/Z71 q)-
          Z71 q*A a b-Z71 q*B a b+Z71 q*(A a b*B a b)+
          Z71 q*e*(A a b+B a b-1) := by ring
      _ = Z71 q+X71 q+Y71 q-U71 q*(U71 q*A a b)-
          U71 q*(U71 q*B a b)+(U71 q*A a b)*(U71 q*B a b)+
          (U71 q*e)*(U71 q*A a b+U71 q*B a b-U71 q) := by
        rw [hZX,hZY,← hus]
        ring
      _ = _ := by rw [hUA,hUB,hUe]; unfold M71; ring
  change S a b=1+rp (a*b) (1/4)+rp ((1-a)*(1-b)) (1/4)-
      A a b-B a b+C a b+e*(A a b+B a b-1)
  apply mul_left_cancel₀ hz.ne'
  rw [hST,hM,hMT]

end RNotes.PartI.Chapter17.Entry_17_3_20


