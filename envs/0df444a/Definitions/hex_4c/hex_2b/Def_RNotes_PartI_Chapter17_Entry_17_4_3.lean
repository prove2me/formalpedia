-- Prove2me | Definitions.hex_4c.hex_2b.Def_RNotes_PartI_Chapter17_Entry_17_4_3
-- name    : RNotes_PartI_Chapter17_Entry_17_4_3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T03:03:22.045668+00:00
-- url     : https://prove2.me/theorems/4c2bf3c0-c0aa-5b5b-9c4e-708538201c29
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Entry_17_4_3
-- statement:
--   Support module `RNotes.PartI.Chapter17.Entry_17_4_3` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 16 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Entry_17_4_3 of the rnote repository at 4d5ddaa8.

import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_05.hex_89.Def_RNotes_PartI_Chapter17_Degree39Sturm
import Definitions.hex_11.hex_09.Def_RNotes_PartI_Chapter17_Degree23EulerProducts
import Definitions.hex_89.hex_78.Def_RNotes_PartI_Chapter05_ClassInvariantBridge

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part I, Entry 17.4.3

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 17.4.3.
The statement is the proposition `RNotes.PartI.Chapter17.e17403` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter17.Entry_17_4_3

open RNotes RNotes.PartI.Chapter17


open RNotes.PartI.Chapter02 (qPochR qPochR_pos qPochR_self_even_odd qPochR_neg_mul_self)
open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ClassInvariantBridge
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter17.Degree39Certificate (F pp tt hh gg)
open RNotes.PartI.Chapter17.Degree39Sturm (H degree39_product)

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
  field_simp [he,hu]

private lemma theta_ratio_four (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    thetaFour q / thetaThree q = (V q/U q)^2 := by
  have h2 := RNotes.PartI.Chapter02.Euler251Products.pow_abs_lt q h0 h1 2 (by decide)
  have h := UVW_pos q h0 h1
  rw [thetaFour_product q h0 h1,thetaThree_product q h0 h1]
  simp only [realPoch_eq _ _ h2,U,V]
  have he := RNotes.PartI.Chapter02.Euler251Products.E_ne q h0 h1 2 (by decide)
  change qPochR (q^2) (q^2) ≠ 0 at he
  have hu : qPochR (-q) (q^2) ≠ 0 := h.1.ne'
  field_simp [he,hu]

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

private theorem normalized_identity (a b : ℝ) (h : Degree 39 a b) :
    F (1:ℝ) (A a b) (B a b)=0 := by
  rcases h with ⟨ha,ha1,hb,hb1,hn⟩
  let q := nome a
  obtain ⟨hq0,hq1,haa,hac⟩ := param_theta a ha ha1
  obtain ⟨_,_,hbb,hbc⟩ := param_theta b hb hb1
  rw [hn] at hbb hbc
  change 0<q at hq0
  change q<1 at hq1
  change a=(thetaTwo q/thetaThree q)^4 at haa
  change 1-a=(thetaFour q/thetaThree q)^4 at hac
  change b=(thetaTwo (q^39)/thetaThree (q^39))^4 at hbb
  change 1-b=(thetaFour (q^39)/thetaThree (q^39))^4 at hbc
  have h390 : 0<q^39 := pow_pos hq0 _
  have h391 : q^39<1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have hu0 := UVW_pos q hq0 hq1
  have hu39 := UVW_pos (q^39) h390 h391
  obtain ⟨_,hp,hw,hm⟩ := euler_atoms23 q hq0 hq1
  obtain ⟨_,hp39,hw39,hm39⟩ := euler_atoms23 (q^39) h390 h391
  let u := U q*U (q^39)
  let v := V q*V (q^39)
  let w := W q*W (q^39)
  have hu : 0<u := mul_pos hu0.1 hu39.1
  have hprod : u*v*w=1 := by
    calc
      _ = (U q*V q*W q)*(U (q^39)*V (q^39)*W (q^39)) := by dsimp only [u,v,w]; ring
      _ = 1 := by rw [hm,hm39,mul_one]
  have hH1 : H q 1=v*H q 2 := by
    unfold H
    simp only [pow_one,Nat.mul_one]
    unfold E at hp hp39
    rw [show q^(39*2)=(q^39)^2 by ring,hp,hp39]
    dsimp only [v]
    ring
  have hH4 : H q 4=w*H q 2 := by
    unfold H
    unfold E at hw hw39
    rw [show q^(39*4)=(q^39)^4 by ring,show q^(39*2)=(q^39)^2 by ring,hw,hw39]
    dsimp only [w]
    ring
  have hH (d : ℕ) (hd : d≠0) : 0<H q d := by
    unfold H
    have h1 := RNotes.PartI.Chapter02.Euler251Products.pow_abs_lt q hq0 hq1 d hd
    have h2 := RNotes.PartI.Chapter02.Euler251Products.pow_abs_lt q hq0 hq1
      (39*d) (by omega)
    exact mul_pos (qPochR_pos _ _ h1 h1) (qPochR_pos _ _ h2 h2)
  let X := H q 2^3
  let Y := 2*(q^5*H q 1*H q 4^2)
  let Z := H q 1^2*H q 4
  have hX : 0<X := pow_pos (hH 2 (by decide)) _
  have hY : 0<Y := by
    dsimp only [Y]
    exact mul_pos (by norm_num)
      (mul_pos (mul_pos (pow_pos hq0 _) (hH 1 (by decide))) (pow_pos (hH 4 (by decide)) _))
  have hZ : 0<Z := mul_pos (pow_pos (hH 1 (by decide)) _) (hH 4 (by decide))
  have hYr : Y/X=2*q^5*(w/u) := by
    calc
      _ = 2*q^5*v*w^2 := by
        dsimp only [Y,X]
        rw [hH1,hH4]
        field_simp [(hH 2 (by decide)).ne']
      _ = _ := by
        rw [← mul_div_assoc]
        apply (eq_div_iff hu.ne').2
        linear_combination (2*q^5*w)*hprod
  have hZr : Z/X=v/u := by
    calc
      _ = v^2*w := by
        dsimp only [Z,X]
        rw [hH1,hH4]
        field_simp [(hH 2 (by decide)).ne']
      _ = _ := by
        apply (eq_div_iff hu.ne').2
        linear_combination v*hprod
  have hroot : q^((1:ℝ)/4)*(q^39)^((1:ℝ)/4)=q^10 := by
    have hpow : (q^39)^((1:ℝ)/4)=q^((39:ℝ)/4) := by
      rw [← Real.rpow_natCast q 39,← Real.rpow_mul hq0.le]
      congr 1
      norm_num
    rw [hpow,← Real.rpow_add hq0,
      show (1:ℝ)/4+39/4=((10:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have ht : (thetaTwo q/thetaThree q)*
      (thetaTwo (q^39)/thetaThree (q^39))=(Y/X)^2 := by
    rw [theta_ratio_two q hq0 hq1,theta_ratio_two (q^39) h390 h391]
    calc
      _ = 4*(q^((1:ℝ)/4)*(q^39)^((1:ℝ)/4))*
          (W q/U q)^2*(W (q^39)/U (q^39))^2 := by ring
      _ = _ := by
        rw [hroot,hYr]
        dsimp only [w,u]
        field_simp [hu0.1.ne',hu39.1.ne']
        ring
  have hf : (thetaFour q/thetaThree q)*
      (thetaFour (q^39)/thetaThree (q^39))=(Z/X)^2 := by
    rw [theta_ratio_four q hq0 hq1,theta_ratio_four (q^39) h390 h391,hZr]
    dsimp only [u,v]
    field_simp [hu0.1.ne',hu39.1.ne']
  have hab : a*b=(Y/X)^8 := by rw [haa,hbb,← mul_pow,ht]; ring
  have hcomp : (1-a)*(1-b)=(Z/X)^8 := by rw [hac,hbc,← mul_pow,hf]; ring
  have hA : A a b=Y/X := by
    unfold A rp
    rw [hab]
    change ((Y/X)^8)^((1:ℝ)/8)=Y/X
    simpa only [one_div,Nat.cast_ofNat] using
      (Real.pow_rpow_inv_natCast (n := 8) (div_nonneg hY.le hX.le) (by decide))
  have hB : B a b=Z/X := by
    unfold B rp
    rw [hcomp]
    change ((Z/X)^8)^((1:ℝ)/8)=Z/X
    simpa only [one_div,Nat.cast_ofNat] using
      (Real.pow_rpow_inv_natCast (n := 8) (div_nonneg hZ.le hX.le) (by decide))
  have hF : F X Y Z=0 := degree39_product q hq0 hq1
  rw [hA,hB]
  apply (mul_left_cancel₀ (pow_ne_zero 7 hX.ne'))
  rw [mul_zero]
  calc
    _ = F X Y Z := by
      simp only [F,tt,gg,hh,pp]
      field_simp [hX.ne']
    _ = 0 := hF

-- The sign of the radical is selected algebraically. No continuity or
-- numerical assumption about the degree-39 real orbit is needed.
private theorem finish (a b : ℝ) (ha : 0<a) (ha1 : a<1) (hb : 0<b) (hb1 : b<1)
    (hf : F (1:ℝ) (A a b) (B a b)=0) :
    Q a b*(P a b^2-Q a b)=P a b*R a b := by
  let x := A a b
  let y := B a b
  let s := S a b
  have hab : 0<a*b := mul_pos ha hb
  have hcomp : 0<(1-a)*(1-b) := mul_pos (sub_pos.mpr ha1) (sub_pos.mpr hb1)
  have hx : 0<x := Real.rpow_pos_of_pos hab _
  have hy : 0<y := Real.rpow_pos_of_pos hcomp _
  have hx8 : x^8=a*b := by
    dsimp [x,A,rp]
    simpa only [one_div,Nat.cast_ofNat] using
      (Real.rpow_inv_natCast_pow (n := 8) hab.le (by decide))
  have hy8 : y^8=(1-a)*(1-b) := by
    dsimp [y,B,rp]
    simpa only [one_div,Nat.cast_ofNat] using
      (Real.rpow_inv_natCast_pow (n := 8) hcomp.le (by decide))
  have hs0 : 0<s := by
    dsimp only [s,S]
    positivity
  have hs2 : s^2=(1+x^4+y^4)/2 := by
    dsimp only [s,S]
    rw [← hx8,← hy8,show x^8=(x^4)^2 by ring,show y^8=(y^4)^2 by ring,
      Real.sqrt_sq (by positivity : 0≤x^4),Real.sqrt_sq (by positivity : 0≤y^4),
      Real.sq_sqrt (by positivity)]
  have hC : C a b=x*y := by
    unfold C rp
    rw [show a*b*(1-a)*(1-b)=(a*b)*((1-a)*(1-b)) by ring]
    exact Real.mul_rpow hab.le hcomp.le
  have hcross :
      (a*(1-b)+(1-a)*b)^2-(2*x^4*y^4)^2=(a-b)^2 := by
    calc
      _ = (4*(a*b)*((1-a)*(1-b))+(a-b)^2)-(2*x^4*y^4)^2 := by ring
      _ = _ := by rw [← hx8,← hy8]; ring
  have hxy : 2*x^4*y^4 ≤ a*(1-b)+(1-a)*b := by
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h)
      (show 0<2*x^4*y^4+(a*(1-b)+(1-a)*b) by
        exact add_pos (by positivity)
          (add_pos (mul_pos ha (sub_pos.mpr hb1)) (mul_pos (sub_pos.mpr ha1) hb)))
    nlinarith only [hp,hcross,sq_nonneg (a-b)]
  have hsum2 : (x^4+y^4)^2≤1 := by
    calc
      _ = x^8+y^8+2*x^4*y^4 := by ring
      _ = a*b+(1-a)*(1-b)+2*x^4*y^4 := by rw [hx8,hy8]
      _ ≤ 1 := by nlinarith only [hxy]
  have hsum : x^4+y^4≤1 := by
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h) (show 0<x^4+y^4+1 by positivity)
    nlinarith only [hp,hsum2]
  let u := x+y
  let v := x*y
  let p := 1-u
  let h := 1+x*x+y*y
  let t := u*p+v*(5+u)
  have hu0 : 0<u := add_pos hx hy
  have hv0 : 0<v := mul_pos hx hy
  have hh0 : 0<h := by dsimp only [h]; positivity
  have hu4 : u^4≤8 := by
    have hn := mul_nonneg (sq_nonneg (x-y))
      (show 0≤7*x^2+10*x*y+7*y^2 by positivity)
    dsimp only [u]
    nlinarith only [hn,hsum]
  have hub : u≤7/4 := by
    by_contra! h'
    have h2 : (7/4:ℝ)^2<u^2 := by
      have hp := mul_pos (sub_pos.mpr h') (show 0<u+7/4 by positivity)
      nlinarith only [hp]
    have h4 := mul_pos (sub_pos.mpr h2) (show 0<u^2+(7/4:ℝ)^2 by positivity)
    nlinarith only [h4,hu4]
  have hpoly : 4*p*t*t-(p*p*p-16*v)*h*h=0 := by
    simpa only [F,pp,tt,hh,gg,one_mul,mul_one,p,t,h,u,v,x,y] using hf
  have hKpos : 0<h*h+2*p*t := by
    by_cases hu : u≤1
    · have hp : 0≤p := sub_nonneg.mpr hu
      have ht : 0≤t := add_nonneg (mul_nonneg hu0.le hp)
        (mul_nonneg hv0.le (by positivity))
      exact add_pos_of_pos_of_nonneg (mul_pos hh0 hh0)
        (mul_nonneg (mul_nonneg (by norm_num) hp) ht)
    · have hu1 : 1≤u := (lt_of_not_ge hu).le
      have hd : 0≤u^2-4*v := by
        dsimp only [u,v]
        nlinarith only [sq_nonneg (x-y)]
      have hn : 0≤(u^2-4*v)/2*(h+1+u^2/2+(u-1)*(5+u)) := by
        apply mul_nonneg (div_nonneg hd (by norm_num))
        exact add_nonneg (by positivity)
          (mul_nonneg (sub_nonneg.mpr hu1) (by positivity))
      have he : h*h+2*p*t-(1+2*u-u^2/2-u^4/4) =
          (u^2-4*v)/2*(h+1+u^2/2+(u-1)*(5+u)) := by
        dsimp only [h,p,t,u,v]
        ring
      have hbound : 1+2*u-u^2/2-u^4/4 ≤ h*h+2*p*t := by linarith only [he,hn]
      have hu2 : u^2≤(7/4)*u := by
        nlinarith only [mul_le_mul_of_nonneg_right hub hu0.le]
      have hu3 : u^3≤(7/4)*u^2 := by
        nlinarith only [mul_le_mul_of_nonneg_right hub (sq_nonneg u)]
      have hu4' : u^4≤(7/4)*u^3 := by
        nlinarith only [mul_le_mul_of_nonneg_right hub (pow_nonneg hu0.le 3)]
      nlinarith only [hbound,hu2,hu3,hu4',hub]
  have hsq : (h*h+2*p*t)^2=(2*s*h)^2 := by
    have hpol := hpoly
    dsimp only [p,t,h,u,v] at hpol ⊢
    linear_combination (1-(x+y))*hpol-4*(1+x*x+y*y)^2*hs2
  have heq : h*h+2*p*t=2*s*h := by
    have hfac : (h*h+2*p*t-2*s*h)*(h*h+2*p*t+2*s*h)=0 := by
      linear_combination hsq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right
      (add_pos hKpos (mul_pos (mul_pos (by norm_num) hs0) hh0)).ne')
  have hD : (2*s-h)*h=2*p*t := by linear_combination -heq
  have hD2 : (2*s-h)^2=p^4-16*v*p := by
    apply (mul_right_cancel₀ (pow_ne_zero 2 hh0.ne'))
    calc
      _ = ((2*s-h)*h)^2 := by ring
      _ = (2*p*t)^2 := by rw [hD]
      _ = _ := by linear_combination p*hpoly
  unfold P Q R
  rw [hC]
  change (s-x-y+x*y)*((1-x-y)^2-(s-x-y+x*y))=(1-x-y)*(4*(x*y))
  dsimp only [p,h,u,v] at hD2
  linear_combination -(1/4:ℝ)*hD2

/-- Entry 17.4.3: `e17403` holds for all parameters. -/
theorem entry_17_4_3 (a b:ℝ) : RNotes.PartI.Chapter17.e17403 a b := by
  unfold e17403
  intro h
  exact finish a b h.1 h.2.1 h.2.2.1 h.2.2.2.1 (normalized_identity a b h)

end RNotes.PartI.Chapter17.Entry_17_4_3


