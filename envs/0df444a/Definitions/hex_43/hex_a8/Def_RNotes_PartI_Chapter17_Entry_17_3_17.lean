-- Prove2me | Definitions.hex_43.hex_a8.Def_RNotes_PartI_Chapter17_Entry_17_3_17
-- name    : RNotes_PartI_Chapter17_Entry_17_3_17
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:08:01.194004+00:00
-- url     : https://prove2.me/theorems/43a84074-5dea-5951-a845-995025a2e737
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Entry_17_3_17
-- statement:
--   Support module `RNotes.PartI.Chapter17.Entry_17_3_17` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 18 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Entry_17_3_17 of the rnote repository at 70aab5fc.

import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_11.hex_09.Def_RNotes_PartI_Chapter17_Degree23EulerProducts
import Definitions.hex_89.hex_78.Def_RNotes_PartI_Chapter05_ClassInvariantBridge

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 17.3.17

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 17.3.17.
The statement is the proposition `RNotes.PartI.Chapter17.e17317` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter17.Entry_17_3_17

open RNotes RNotes.PartI.Chapter17

open RNotes.PartI.Chapter02 (qPochR qPochR_pos qPochR_self_even_odd qPochR_neg_mul_self)
open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ClassInvariantBridge
open RNotes.PartI.Chapter05.ThetaConstants

private noncomputable abbrev E (q : ℝ) : ℝ := qPochR q q

private lemma pow_lt23 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (n : ℕ) (hn : n ≠ 0) : q^n < 1 :=
  pow_lt_one₀ hq0.le hq1 hn

private noncomputable def U (q : ℝ) := qPochR (-q) (q^2)
private noncomputable def V (q : ℝ) := qPochR q (q^2)
private noncomputable def W (q : ℝ) := qPochR (-(q^2)) (q^2)

private lemma UVW_pos (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < U q ∧ 0 < V q ∧ 0 < W q := by
  have hq : |q| < 1 := by simpa [abs_of_pos h0] using h1
  have h2 := RNotes.PartI.Chapter02.Euler251Products.pow_abs_lt q h0 h1 2 (by decide)
  exact ⟨qPochR_pos _ _ (by simpa only [abs_neg] using hq) h2,
    qPochR_pos _ _ hq h2,
    qPochR_pos _ _ (by simpa only [abs_neg] using h2) h2⟩

private lemma euler_atoms23 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    E (-q) = U q * E (q^2) ∧
    E q = V q * E (q^2) ∧
    E (q^4) = W q * E (q^2) ∧
    U q * V q * W q = 1 := by
  have hq : |q| < 1 := by simpa [abs_of_pos hq0] using hq1
  have hq2 : |q^2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg q) hq (by decide)
  have hn := qPochR_self_even_odd (-q) (by simpa only [abs_neg] using hq)
  rw [neg_sq] at hn
  have hp := qPochR_self_even_odd q hq
  have hw := qPochR_neg_mul_self (q^2) hq2
  rw [show (q^2)^2=q^4 by ring] at hw
  have hn' : E (-q)=U q*E (q^2) := hn
  have hp' : E q=V q*E (q^2) := hp
  have hw' : E (q^4)=W q*E (q^2) := hw.symm
  refine ⟨hn',hp',hw',?_⟩
  have h := Degree23EulerProducts.euler_three_real q hq0 hq1
  change E (-q)*E q*E (q^4)=E (q^2)^3 at h
  rw [hn',hp',hw'] at h
  have he : E (q^2) ≠ 0 := (qPochR_pos _ _ hq2 hq2).ne'
  apply mul_right_cancel₀ (pow_ne_zero 3 he)
  linear_combination h

private lemma pair_atoms23 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    let x := U q*U (q^23)
    let y := V q*V (q^23)
    let w := W q*W (q^23)
    x-y=2*q+2*q^3*w ∧ x*y*w=1 := by
  have h230 : 0 < q^23 := pow_pos hq0 _
  have h231 := pow_lt23 q hq0 hq1 23 (by decide)
  obtain ⟨hn,hp,hw,hm⟩ := euler_atoms23 q hq0 hq1
  obtain ⟨hn23,hp23,hw23,hm23⟩ := euler_atoms23 (q^23) h230 h231
  have h := Degree23EulerProducts.euler23_real q hq0 hq1
  change E (-q)*E (-(q^23))-E q*E (q^23)=
    2*q*E (q^2)*E (q^46)+2*q^3*E (q^4)*E (q^92) at h
  rw [show q^46=(q^23)^2 by ring,show q^92=(q^23)^4 by ring,
    hn,hp,hw,hn23,hp23,hw23] at h
  have hq2 : |q^2| < 1 :=
    RNotes.PartI.Chapter02.Euler251Products.pow_abs_lt q hq0 hq1 2 (by decide)
  have hq46 : |(q^23)^2| < 1 :=
    RNotes.PartI.Chapter02.Euler251Products.pow_abs_lt (q^23) h230 h231 2 (by decide)
  have he : E (q^2)*E ((q^23)^2) ≠ 0 :=
    mul_ne_zero (qPochR_pos _ _ hq2 hq2).ne' (qPochR_pos _ _ hq46 hq46).ne'
  dsimp only
  constructor
  · apply mul_right_cancel₀ he
    linear_combination h
  · calc
      _ = (U q*V q*W q)*(U (q^23)*V (q^23)*W (q^23)) := by ring
      _ = 1 := by rw [hm,hm23]; ring

private lemma realPoch_eq (a q : ℝ) (hq : |q| < 1) :
    realQPoch a q = qPochR a q := by
  have h := congrArg Complex.re (RNotes.PartI.Chapter02.Euler251Products.poch_cast a q hq)
  simpa [realQPoch] using h.symm

private lemma theta_ratio_two (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    thetaTwo q / thetaThree q =
      2*q^((1:ℝ)/4)*(W q/U q)^2 := by
  have h2 := RNotes.PartI.Chapter02.Euler251Products.pow_abs_lt q h0 h1 2 (by decide)
  have h := UVW_pos q h0 h1
  rw [thetaTwo_product q h0 h1,thetaThree_product q h0 h1]
  simp only [realPoch_eq _ _ h2,U,W]
  have he := RNotes.PartI.Chapter02.Euler251Products.E_ne q h0 h1 2 (by decide)
  change qPochR (q^2) (q^2) ≠ 0 at he
  have hu : qPochR (-q) (q^2) ≠ 0 := h.1.ne'
  field_simp [he,hu] <;> ring

private lemma theta_ratio_four (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    thetaFour q / thetaThree q = (V q/U q)^2 := by
  have h2 := RNotes.PartI.Chapter02.Euler251Products.pow_abs_lt q h0 h1 2 (by decide)
  have h := UVW_pos q h0 h1
  rw [thetaFour_product q h0 h1,thetaThree_product q h0 h1]
  simp only [realPoch_eq _ _ h2,U,V]
  have he := RNotes.PartI.Chapter02.Euler251Products.E_ne q h0 h1 2 (by decide)
  change qPochR (q^2) (q^2) ≠ 0 at he
  have hu : qPochR (-q) (q^2) ≠ 0 := h.1.ne'
  field_simp [he,hu] <;> ring

private lemma K_sqrt (a : ℝ) (ha : 0 ≤ a) :
    completeEllipticK (Real.sqrt a)=K a := by
  simp only [completeEllipticK,K,Real.sq_sqrt ha]

private lemma nome_eq (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    ellipticNome (Real.sqrt a)=nome a := by
  have hc : RNotes.PartI.Chapter05.ClassInvariantDefs.compl (Real.sqrt a)=Real.sqrt (1-a) := by
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
    rw [Real.sq_sqrt ha]
  rw [ellipticNome,hc,K_sqrt a ha,K_sqrt (1-a) (sub_nonneg.mpr ha1)]
  unfold ratioNome nome
  congr 1
  ring

private lemma param_theta (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    let q := nome a
    0 < q ∧ q < 1 ∧
      a = (thetaTwo q/thetaThree q)^4 ∧
      1-a = (thetaFour q/thetaThree q)^4 := by
  dsimp only
  have hk0 := Real.sqrt_pos.mpr ha
  have hk1 : Real.sqrt a < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt ha.le ha1
  have h := elliptic_nome_uniformization (Real.sqrt a) hk0 hk1
  dsimp only at h
  rw [nome_eq a ha.le ha1.le] at h
  refine ⟨h.1,h.2.1,?_,?_⟩
  · calc
      a = (Real.sqrt a)^2 := (Real.sq_sqrt ha.le).symm
      _ = _ := by rw [h.2.2.1]; unfold thetaModulus; ring
  · have hc := h.2.2.2.1
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl at hc
    rw [Real.sq_sqrt ha.le] at hc
    calc
      1-a = (Real.sqrt (1-a))^2 :=
        (Real.sq_sqrt (sub_nonneg.mpr ha1.le)).symm
      _ = _ := by rw [hc]; unfold thetaComplement; ring

private lemma root4_23 (t : ℝ) (ht : 0 ≤ t) :
    rp (t^4) (1/4)=t := by
  unfold rp
  first | exact (Real.pow_rpow_inv_natCast (n := 4) ht (by decide)) | (have hsimpa_aux := (Real.pow_rpow_inv_natCast (n := 4) ht (by decide)); simp only [one_div, Nat.cast_ofNat] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (Real.pow_rpow_inv_natCast (n := 4) ht (by decide)); simp only [one_div, Nat.cast_ofNat] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa only [one_div, Nat.cast_ofNat] using (Real.pow_rpow_inv_natCast (n := 4) ht (by decide))

private lemma quartic23 (x y z d : ℝ)
    (h : x=y+z+d) (hc : 4*x*y*z=d^3) :
    2*(x^4+y^4+z^4)=(x^2+y^2+z^2+d^2)^2 := by
  rw [h] at hc ⊢
  linear_combination (2*d)*hc

private lemma positive_cube_eq23 {c k : ℝ}
    (hc : 0 < c) (hk : 0 < k) (h : c^3=k^3) : c=k := by
  have hf : (c-k)*(c^2+c*k+k^2)=0 := by
    linear_combination h
  have hp : 0 < c^2+c*k+k^2 := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hp.ne')

/-- Entry 17.3.17: `e17317` holds for all parameters. -/
theorem entry_17_3_17 (a b : ℝ) : RNotes.PartI.Chapter17.e17317 a b := by
  unfold e17317
  rintro ⟨ha,ha1,hb,hb1,hn⟩
  let q := nome a
  obtain ⟨hq0,hq1,haa,hac⟩ := param_theta a ha ha1
  obtain ⟨_,_,hbb,hbc⟩ := param_theta b hb hb1
  rw [hn] at hbb hbc
  change 0 < q at hq0
  change q < 1 at hq1
  change a=(thetaTwo q/thetaThree q)^4 at haa
  change 1-a=(thetaFour q/thetaThree q)^4 at hac
  change b=(thetaTwo (q^23)/thetaThree (q^23))^4 at hbb
  change 1-b=(thetaFour (q^23)/thetaThree (q^23))^4 at hbc
  have h230 : 0 < q^23 := pow_pos hq0 _
  have h231 := pow_lt23 q hq0 hq1 23 (by decide)
  have hu := UVW_pos q hq0 hq1
  have hv := UVW_pos (q^23) h230 h231
  let x := U q*U (q^23)
  let y := V q*V (q^23)
  let w := W q*W (q^23)
  let z := 2*q^3*w
  let d := 2*q
  have hx : 0 < x := mul_pos hu.1 hv.1
  have hy : 0 < y := mul_pos hu.2.1 hv.2.1
  have hw : 0 < w := mul_pos hu.2.2 hv.2.2
  have hz : 0 < z := mul_pos (mul_pos (by norm_num) (pow_pos hq0 _)) hw
  have hd : 0 < d := mul_pos (by norm_num) hq0
  obtain ⟨hdiff,hprod⟩ := pair_atoms23 q hq0 hq1
  change x-y=2*q+2*q^3*w at hdiff
  change x*y*w=1 at hprod
  have hsum : x=y+z+d := by
    dsimp only [z,d]
    linarith only [hdiff]
  have hxyz : x*y*z=2*q^3 := by
    calc
      _ = (2*q^3)*(x*y*w) := by dsimp only [z]; ring
      _ = _ := by rw [hprod,mul_one]
  have hcubic : 4*x*y*z=d^3 := by
    dsimp only [d]
    linear_combination 4*hxyz
  have hquart := quartic23 x y z d hsum hcubic
  have hroot : q^((1:ℝ)/4)*(q^23)^((1:ℝ)/4)=q^6 := by
    have hpow : (q^23)^((1:ℝ)/4)=q^((23:ℝ)/4) := by
      rw [← Real.rpow_natCast q 23,← Real.rpow_mul hq0.le]
      congr 1 <;> norm_num
    rw [hpow,← Real.rpow_add hq0,
      show (1:ℝ)/4+23/4=((6:ℕ):ℝ) by norm_num,
      Real.rpow_natCast]
  have ht : (thetaTwo q/thetaThree q)*
      (thetaTwo (q^23)/thetaThree (q^23))=(z/x)^2 := by
    rw [theta_ratio_two q hq0 hq1,theta_ratio_two (q^23) h230 h231]
    calc
      _ = 4*(q^((1:ℝ)/4)*(q^23)^((1:ℝ)/4))*
          (W q/U q)^2*(W (q^23)/U (q^23))^2 := by ring
      _ = _ := by
        rw [hroot]
        dsimp only [z,w,x]
        field_simp [hu.1.ne',hv.1.ne'] <;> ring
  have hf : (thetaFour q/thetaThree q)*
      (thetaFour (q^23)/thetaThree (q^23))=(y/x)^2 := by
    rw [theta_ratio_four q hq0 hq1,theta_ratio_four (q^23) h230 h231]
    dsimp only [x,y]
    field_simp [hu.1.ne',hv.1.ne'] <;> ring
  let s := (z/x)^2
  let t := (y/x)^2
  have hs0 : 0 ≤ s := sq_nonneg _
  have ht0 : 0 ≤ t := sq_nonneg _
  have hab : a*b=s^4 := by
    rw [haa,hbb,← mul_pow,ht]
  have hcomp : (1-a)*(1-b)=t^4 := by
    rw [hac,hbc,← mul_pow,hf]
  have hsa : rp (a*b) (1/4)=s := by
    rw [hab,root4_23 s hs0]
  have hsb : rp ((1-a)*(1-b)) (1/4)=t := by
    rw [hcomp,root4_23 t ht0]
  have hsa' : Real.sqrt (a*b)=s^2 := by
    rw [hab,show s^4=(s^2)^2 by ring,Real.sqrt_sq (sq_nonneg s)]
  have hsb' : Real.sqrt ((1-a)*(1-b))=t^2 := by
    rw [hcomp,show t^4=(t^2)^2 by ring,Real.sqrt_sq (sq_nonneg t)]
  let p := a*b*(1-a)*(1-b)
  have hp0 : 0 < p := by
    dsimp only [p]
    exact mul_pos (mul_pos (mul_pos ha hb) (sub_pos.mpr ha1)) (sub_pos.mpr hb1)
  have hpfour : p=(s*t)^4 := by
    dsimp only [p]
    rw [show a*b*(1-a)*(1-b)=(a*b)*((1-a)*(1-b)) by ring,
      hab,hcomp,mul_pow]
  have hproot : rp p (1/4)=s*t := by
    rw [hpfour,root4_23 _ (mul_nonneg hs0 ht0)]
  let c := rp 2 (1/3)*rp p (1/12)
  have hc0 : 0 < c := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos hp0 _)
  have h2cube : (rp 2 (1/3))^3=2 := by
    change ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 2
    simpa only [one_div, Nat.cast_ofNat] using
      (Real.rpow_inv_natCast_pow (n := 3) (by norm_num : (0 : ℝ) ≤ 2) (by decide))
  have hpcube : (rp p (1/12))^3=rp p (1/4) := by
    change (p ^ ((1 : ℝ) / 12)) ^ (3 : ℕ) = p ^ ((1 : ℝ) / 4)
    have he : ((1 : ℝ) / 12) * ((3 : ℕ) : ℝ) = (1 : ℝ) / 4 := by norm_num
    simpa only [he] using
      (Real.rpow_mul_natCast hp0.le ((1 : ℝ) / 12) 3).symm
  have hccube : c^3=2*(s*t) := by
    dsimp only [c]
    rw [mul_pow,h2cube,hpcube,hproot]
  have hst : s*t=(2*q^3)^2/x^6 := by
    dsimp only [s,t]
    calc
      _ = (x*y*z)^2/x^6 := by field_simp [hx.ne'] <;> ring
      _ = _ := by rw [hxyz]
  have hceq : c=2*q^2/x^2 := by
    apply positive_cube_eq23 hc0 (div_pos (mul_pos (by norm_num) (pow_pos hq0 _))
      (pow_pos hx _))
    rw [hccube,hst]
    field_simp [hx.ne'] <;> ring
  have hrad :
      (1+Real.sqrt (a*b)+Real.sqrt ((1-a)*(1-b)))/2 =
        ((x^2+y^2+z^2+d^2)/(2*x^2))^2 := by
    rw [hsa',hsb']
    dsimp only [s,t]
    calc
      _ = (2*(x^4+y^4+z^4))/(4*x^4) := by
        field_simp [hx.ne'] <;> ring
      _ = _ := by rw [hquart]; field_simp [hx.ne'] <;> ring
  have hpos : 0 ≤ (x^2+y^2+z^2+d^2)/(2*x^2) := by positivity
  change S a b=(1/2)*(1+rp (a*b) (1/4)+rp ((1-a)*(1-b)) (1/4))+c
  rw [hsa,hsb,hceq]
  unfold S
  rw [hrad,Real.sqrt_sq hpos]
  dsimp only [s,t,d]
  field_simp [hx.ne'] <;> ring

end RNotes.PartI.Chapter17.Entry_17_3_17


