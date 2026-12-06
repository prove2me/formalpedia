-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_3_23_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T22:00:00.95254+00:00
-- url     : https://prove2.me/submissions/c09c3660-68be-4f07-a2cc-230342b5deb5

import Definitions.hex_a2.hex_5e.Def_RamanujanLostNotebook_PartI_ch17_ch17Degree
import Definitions.hex_51.hex_21.Def_RamanujanLostNotebook_PartI_ch17_ch17K
import Mathlib
import Definitions.hex_ad.hex_bd.Def_RNotes_PartI_Chapter17_Entry_17_3_23_Modular
import Definitions.hex_11.hex_09.Def_RNotes_PartI_Chapter17_Degree23EulerProducts
import Definitions.hex_89.hex_78.Def_RNotes_PartI_Chapter05_ClassInvariantBridge

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_3_23_a`

Title: Degree-7 elliptic modular identity, component a.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.3.23, p. 391.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter02 (qPochR qPochR_pos qPochR_self_even_odd qPochR_neg_mul_self)
open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter05.ClassInvariantBridge

noncomputable section

private abbrev e23 (q : ℝ) : ℝ := qPochR q q

private lemma realPoch_eq23 (a q : ℝ) (hq : |q|<1) :
    realQPoch a q=qPochR a q := by
  have h := congrArg Complex.re
    (RNotes.PartI.Chapter02.Euler251Products.poch_cast a q hq)
  simpa [realQPoch] using h.symm

private lemma e_ne23 (q : ℝ) (h0 : 0<q) (h1 : q<1)
    (n : ℕ) (hn : n≠0) : e23 (q^n) ≠ 0 :=
  RNotes.PartI.Chapter02.Euler251Products.E_ne q h0 h1 n hn

private lemma e_pos23 (q : ℝ) (h0 : 0<q) (h1 : q<1)
    (n : ℕ) (hn : n≠0) : 0 < e23 (q^n) := by
  have h := RNotes.PartI.Chapter02.Euler251Products.pow_abs_lt q h0 h1 n hn
  exact qPochR_pos _ _ h h

private lemma thetaSquares23 (q : ℝ) (h0 : 0<q) (h1 : q<1) :
    thetaTwo q^2 = 4*Real.sqrt q*(e23 (q^4))^4/(e23 (q^2))^2 ∧
    thetaThree q^2 = (e23 (q^2))^10/((e23 q)^4*(e23 (q^4))^4) ∧
    thetaFour q^2 = (e23 q)^4/(e23 (q^2))^2 := by
  have hq : |q|<1 := by simpa [abs_of_pos h0] using h1
  have hq2 : |q^2|<1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg q) hq (by decide)
  have hE1 : e23 q≠0 := by
    simpa only [pow_one] using e_ne23 q h0 h1 1 (by decide)
  have hE2 := e_ne23 q h0 h1 2 (by decide)
  have hE4 := e_ne23 q h0 h1 4 (by decide)
  have hodd := qPochR_self_even_odd q hq
  change e23 q=qPochR q (q^2)*e23 (q^2) at hodd
  have hv : qPochR q (q^2)=e23 q/e23 (q^2) :=
    (eq_div_iff hE2).2 hodd.symm
  have hn := qPochR_self_even_odd (-q) (by simpa only [abs_neg] using hq)
  rw [neg_sq] at hn
  change e23 (-q)=qPochR (-q) (q^2)*e23 (q^2) at hn
  have hw0 := qPochR_neg_mul_self (q^2) hq2
  rw [show (q^2)^2=q^4 by ring] at hw0
  have hw1 : e23 (q^4)=qPochR (-(q^2)) (q^2)*e23 (q^2) := hw0.symm
  have hw : qPochR (-(q^2)) (q^2)=e23 (q^4)/e23 (q^2) :=
    (eq_div_iff hE2).2 hw1.symm
  have hthree := RNotes.PartI.Chapter17.Degree23EulerProducts.euler_three_real q h0 h1
  change e23 (-q)*e23 q*e23 (q^4)=e23 (q^2)^3 at hthree
  rw [hn] at hthree
  have hu : qPochR (-q) (q^2)=e23 (q^2)^2/(e23 q*e23 (q^4)) := by
    apply (eq_div_iff (mul_ne_zero hE1 hE4)).2
    apply mul_right_cancel₀ hE2
    linear_combination hthree
  have hroot : (q^((1:ℝ)/4))^2=Real.sqrt q := by
    rw [← Real.rpow_mul_natCast h0.le, Real.sqrt_eq_rpow] <;> norm_num
  refine ⟨?_,?_,?_⟩
  · rw [thetaTwo_product q h0 h1]
    simp only [realPoch_eq23 _ _ hq2]
    change (2*q^((1:ℝ)/4)*e23 (q^2)*qPochR (-(q^2)) (q^2)^2)^2=_
    rw [hw]
    simp only [mul_pow,div_pow,hroot]
    field_simp [hE2] <;> ring
  · rw [thetaThree_product q h0 h1]
    simp only [realPoch_eq23 _ _ hq2]
    change (e23 (q^2)*qPochR (-q) (q^2)^2)^2=_
    rw [hu]
    field_simp [hE1,hE4] <;> ring
  · rw [thetaFour_product q h0 h1]
    simp only [realPoch_eq23 _ _ hq2]
    change (e23 (q^2)*qPochR q (q^2)^2)^2=_
    rw [hv]
    field_simp [hE2] <;> ring

private lemma thetaTriple23 (q : ℝ) (h0 : 0<q) (h1 : q<1) :
    thetaTwo q^2*thetaFour q^2*thetaThree q^2 =
      4*Real.sqrt q*(e23 (q^2))^6 := by
  obtain ⟨ht,hz,hy⟩ := thetaSquares23 q h0 h1
  have hE1 : e23 q≠0 := by
    simpa only [pow_one] using e_ne23 q h0 h1 1 (by decide)
  rw [ht,hy,hz]
  field_simp [hE1,e_ne23 q h0 h1 2 (by decide),
    e_ne23 q h0 h1 4 (by decide)] <;> ring

private lemma sqrt_seven23 (q : ℝ) (h0 : 0<q) :
    Real.sqrt (q^7)=(Real.sqrt q)^7 := by
  have h : ((Real.sqrt q)^7)^2=q^7 := by
    calc
      _ = ((Real.sqrt q)^2)^7 := by ring
      _ = _ := by rw [Real.sq_sqrt h0.le]
  rw [← h, Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg q) 7)]

private def L23 (q : ℝ) : ℝ :=
  q^2*(e23 (q^14)/e23 (q^2))^4

private lemma L_pos23 (q : ℝ) (h0 : 0<q) (h1 : q<1) : 0 < L23 q :=
  mul_pos (pow_pos h0 2)
    (pow_pos (div_pos (e_pos23 q h0 h1 14 (by decide))
      (e_pos23 q h0 h1 2 (by decide))) 4)

/-- The scale-sensitive degree-seven identity; the cube-root correction
will be recovered by positivity from the triple-theta product. -/
private lemma thetaMultiplier23 (q : ℝ) (h0 : 0<q) (h1 : q<1) :
    let x := thetaTwo q^2
    let y := thetaFour q^2
    let z := thetaThree q^2
    let X := thetaTwo (q^7)^2
    let Y := thetaFour (q^7)^2
    let Z := thetaThree (q^7)^2
    z*(x*y+X*Y)+8*L23 q*z*x*y=Z*(X*y+Y*x) := by
  let a := e23 q
  let b := e23 (q^2)
  let c := e23 (q^7)
  let d := e23 (q^4)
  let e := e23 (q^14)
  let f := e23 (q^28)
  let s := Real.sqrt q
  let x := thetaTwo q^2
  let y := thetaFour q^2
  let z := thetaThree q^2
  let X := thetaTwo (q^7)^2
  let Y := thetaFour (q^7)^2
  let Z := thetaThree (q^7)^2
  let l := L23 q
  change z*(x*y+X*Y)+8*l*z*x*y=Z*(X*y+Y*x)
  have ha : a≠0 := by
    simpa only [a,pow_one] using e_ne23 q h0 h1 1 (by decide)
  have hb : b≠0 := e_ne23 q h0 h1 2 (by decide)
  have hc : c≠0 := e_ne23 q h0 h1 7 (by decide)
  have hd : d≠0 := e_ne23 q h0 h1 4 (by decide)
  have he : e≠0 := e_ne23 q h0 h1 14 (by decide)
  have hf : f≠0 := e_ne23 q h0 h1 28 (by decide)
  have hs : s^2=q := Real.sq_sqrt h0.le
  obtain ⟨htwo,hthree,hfour⟩ := thetaSquares23 q h0 h1
  obtain ⟨hTwo,hThree,hFour⟩ := thetaSquares23 (q^7)
    (pow_pos h0 7) (pow_lt_one₀ h0.le h1 (by decide))
  rw [sqrt_seven23 q h0,show (q^7)^2=q^14 by ring,
    show (q^7)^4=q^28 by ring] at hTwo
  rw [show (q^7)^2=q^14 by ring,show (q^7)^4=q^28 by ring] at hThree
  rw [show (q^7)^2=q^14 by ring] at hFour
  have hx : x=4*s*d^4/b^2 := htwo
  have hy : y=a^4/b^2 := hfour
  have hz : z=b^10/(a^4*d^4) := hthree
  have hX : X=4*s^7*f^4/e^2 := hTwo
  have hY : Y=c^4/e^2 := hFour
  have hZ : Z=e^10/(c^4*f^4) := hThree
  have hl : l=q^2*(e/b)^4 := rfl
  let H := a^4*b^4*c^4*e^8*f^4
  have hH : H≠0 := mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 ha)
      (pow_ne_zero 4 hb)) (pow_ne_zero 4 hc)) (pow_ne_zero 8 he))
    (pow_ne_zero 4 hf)
  have hrow0 : x*z*x*y*H=16*(q*a^4*b^8*d^4*c^4*e^8*f^4) := by
    rw [hx,hy,hz]
    dsimp only [H]
    rw [← hs]
    field_simp [ha,hb,hd] <;> ring
  have hrow1 : x*z*X*Y*H=16*(q^4*b^12*c^8*e^4*f^8) := by
    rw [hx,hz,hX,hY]
    dsimp only [H]
    rw [← hs]
    field_simp [ha,hb,hd,he] <;> ring
  have hrow2 : x*Z*X*y*H=16*(q^4*a^8*d^4*e^16*f^4) := by
    rw [hx,hZ,hX,hy]
    dsimp only [H]
    rw [← hs]
    field_simp [hb,hc,he,hf] <;> ring
  have hrow3 : x*Z*Y*x*H=16*(q*a^4*d^8*c^4*e^16) := by
    rw [hx,hZ,hY]
    dsimp only [H]
    rw [← hs]
    field_simp [hb,hc,he,hf] <;> ring
  have hrow4 : x*z*x*y*l*H=16*(q^3*a^4*b^4*d^4*c^4*e^12*f^4) := by
    rw [hx,hy,hz,hl]
    dsimp only [H]
    rw [← hs]
    field_simp [ha,hb,hd] <;> ring
  have h := RNotes.PartI.Chapter17.Entry17323Modular.degree7_euler q h0 h1
  change q^1*a^4*b^8*d^4*c^4*e^8*f^4+q^4*b^12*c^8*e^4*f^8-
    q^4*a^8*d^4*e^16*f^4-q^1*a^4*d^8*c^4*e^16+
    8*(q^3*a^4*b^4*d^4*c^4*e^12*f^4)=0 at h
  simp only [pow_one] at h
  have hh : (x*H)*(z*(x*y+X*Y)+8*l*z*x*y-Z*(X*y+Y*x))=0 := by
    linear_combination hrow0+hrow1-hrow2-hrow3+8*hrow4+16*h
  have hx0 : x≠0 := (pow_pos (theta_constants_pos q h0 h1).1 2).ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero hx0 hH))

private lemma K_bridge23 (a : ℝ) (ha : 0≤a) :
    ch17K a=completeEllipticK (Real.sqrt a) := by
  unfold ch17K completeEllipticK
  rw [Real.sq_sqrt ha]

private def nome23 (a : ℝ) : ℝ :=
  Real.exp (-Real.pi*(ch17K (1-a)/ch17K a))

private lemma uniform23 (a : ℝ) (ha0 : 0<a) (ha1 : a<1) :
    0<nome23 a ∧ nome23 a<1 ∧
    Real.sqrt a=thetaModulus (nome23 a) ∧
    Real.sqrt (1-a)=thetaComplement (nome23 a) ∧
    ch17K a=Real.pi/2*thetaThree (nome23 a)^2 := by
  have hk0 : 0<Real.sqrt a := Real.sqrt_pos.2 ha0
  have hk1 : Real.sqrt a<1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt ha0.le ha1
  have hc : RNotes.PartI.Chapter05.ClassInvariantDefs.compl (Real.sqrt a)=
      Real.sqrt (1-a) := by
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
    rw [Real.sq_sqrt ha0.le]
  have hn : ellipticNome (Real.sqrt a)=nome23 a := by
    unfold ellipticNome ratioNome nome23
    rw [hc,← K_bridge23 (1-a) (sub_nonneg.mpr ha1.le),← K_bridge23 a ha0.le]
  have h := elliptic_nome_uniformization (Real.sqrt a) hk0 hk1
  dsimp only at h
  rw [hn] at h
  obtain ⟨hq0,hq1,hk,hkc,hK⟩ := h
  exact ⟨hq0,hq1,hk,hc.symm.trans hkc,(K_bridge23 a ha0.le).trans hK⟩

private lemma pos_cube_eq23 {u v : ℝ} (hu : 0<u) (hv : 0<v)
    (h : u^3=v^3) : u=v := by
  have hf : (u-v)*(u^2+u*v+v^2)=0 := by linear_combination h
  have hp : 0<u^2+u*v+v^2 := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hp.ne')

private lemma finish23 (x y z X Y Z l : ℝ)
    (hx : x≠0) (hy : y≠0) (hz : z≠0) (hZ : Z≠0)
    (h : z*(x*y+X*Y)+8*l*z*x*y=Z*(X*y+Y*x)) :
    (z/Z)^2=(X/Z)/(x/z)+(Y/Z)/(y/z)-
      ((X/Z)*(Y/Z))/((x/z)*(y/z))-8*(l*(z/Z)^2) := by
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hZ) hx) hy)
  calc
    _ = z^2*x*y := by field_simp [hZ] <;> ring
    _ = X*z*Z*y+Y*z*Z*x-X*Y*z^2-8*l*z^2*x*y := by
      linear_combination z*h
    _ = _ := by field_simp [hx,hy,hz,hZ] <;> ring

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter02 (qPochR qPochR_pos qPochR_self_even_odd qPochR_neg_mul_self)
open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter05.ClassInvariantBridge
theorem solution (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hdegree : ch17Degree 7 a b) :
    let m : ℝ := ch17K a / ch17K b;
    (m ^ 2) = ((((Real.sqrt (b / a)) + (Real.sqrt ((1 - b) / (1 - a)))) - (Real.sqrt ((b * (1 - b)) / (a * (1 - a))))) - (8 * (Real.rpow ((b * (1 - b)) / (a * (1 - a))) (1 / 3 : ℝ)))) := by
  let q := nome23 a
  let r := nome23 b
  have hratio : ch17K (1-b)/ch17K b = 7*(ch17K (1-a)/ch17K a) := by
    change (7:ℝ)*ch17K (1-a)/ch17K a=ch17K (1-b)/ch17K b at hdegree
    rw [mul_div_assoc] at hdegree
    exact hdegree.symm
  have hn : r=q^7 := by
    dsimp only [r,q,nome23]
    rw [hratio,← Real.exp_nat_mul]
    congr 1
    norm_num <;> ring
  obtain ⟨hq0,hq1,hsa,hsca,hKa⟩ := uniform23 a ha0 ha1
  obtain ⟨hr0,hr1,hsb,hscb,hKb⟩ := uniform23 b hb0 hb1
  change 0<q at hq0
  change q<1 at hq1
  change 0<r at hr0
  change r<1 at hr1
  let x := thetaTwo q^2
  let y := thetaFour q^2
  let z := thetaThree q^2
  let X := thetaTwo r^2
  let Y := thetaFour r^2
  let Z := thetaThree r^2
  let l := L23 q
  have hx : 0<x := pow_pos (theta_constants_pos q hq0 hq1).1 2
  have hy : 0<y := pow_pos (theta_constants_pos q hq0 hq1).2.2 2
  have hz : 0<z := pow_pos (theta_constants_pos q hq0 hq1).2.1 2
  have hZ : 0<Z := pow_pos (theta_constants_pos r hr0 hr1).2.1 2
  change Real.sqrt a=x/z at hsa
  change Real.sqrt (1-a)=y/z at hsca
  change Real.sqrt b=X/Z at hsb
  change Real.sqrt (1-b)=Y/Z at hscb
  change ch17K a=Real.pi/2*z at hKa
  change ch17K b=Real.pi/2*Z at hKb
  have hth : z*(x*y+X*Y)+8*l*z*x*y=Z*(X*y+Y*x) := by
    dsimp only [z,x,y,X,Y,Z,l]
    rw [hn]
    exact thetaMultiplier23 q hq0 hq1
  have hm : ch17K a/ch17K b=z/Z := by
    rw [hKa,hKb]
    field_simp [Real.pi_ne_zero,hZ.ne'] <;> ring
  let rad := b*(1-b)/(a*(1-a))
  have hrad : 0<rad := div_pos (mul_pos hb0 (sub_pos.mpr hb1))
    (mul_pos ha0 (sub_pos.mpr ha1))
  have hR1 : Real.sqrt (b/a)=(X/Z)/(x/z) := by
    rw [Real.sqrt_div hb0.le,hsb,hsa]
  have hR2 : Real.sqrt ((1-b)/(1-a))=(Y/Z)/(y/z) := by
    rw [Real.sqrt_div (sub_nonneg.mpr hb1.le),hscb,hsca]
  have hR3 : Real.sqrt rad=((X/Z)*(Y/Z))/((x/z)*(y/z)) := by
    dsimp only [rad]
    rw [Real.sqrt_div (mul_nonneg hb0.le (sub_nonneg.mpr hb1.le)),
      Real.sqrt_mul hb0.le,Real.sqrt_mul ha0.le,hsb,hscb,hsa,hsca]
  -- Identify the positive cube root without a complex power or
  -- a sign choice. The triple products retain the theta scale.
  let s := Real.sqrt q
  let e2 := e23 (q^2)
  let e14 := e23 (q^14)
  have hs : s^2=q := Real.sq_sqrt hq0.le
  have hspos : 0<s := Real.sqrt_pos.2 hq0
  have he2 : 0<e2 := e_pos23 q hq0 hq1 2 (by decide)
  have he14 : 0<e14 := e_pos23 q hq0 hq1 14 (by decide)
  have hpq : x*y*z=4*s*e2^6 := thetaTriple23 q hq0 hq1
  have hpr : X*Y*Z=4*s^7*e14^6 := by
    dsimp only [X,Y,Z]
    rw [hn]
    have h := thetaTriple23 (q^7) (pow_pos hq0 7)
      (pow_lt_one₀ hq0.le hq1 (by decide))
    rw [sqrt_seven23 q hq0,show (q^7)^2=q^14 by ring] at h
    exact h
  have hProdRatio : (X*Y*Z)/(x*y*z)=q^3*(e14/e2)^6 := by
    rw [hpq,hpr]
    calc
      _ = s^6*(e14/e2)^6 := by field_simp [hspos.ne',he2.ne'] <;> ring
      _ = _ := by rw [show s^6=q^3 by rw [← hs]; ring]
  have hR3' : Real.sqrt rad=q^3*(e14/e2)^6*(z/Z)^3 := by
    calc
      _ = ((X/Z)*(Y/Z))/((x/z)*(y/z)) := hR3
      _ = (X*Y*Z)/(x*y*z)*(z/Z)^3 := by
        field_simp [hx.ne',hy.ne',hz.ne',hZ.ne'] <;> ring
      _ = _ := by rw [hProdRatio]
  have hsq : (q^3*(e14/e2)^6*(z/Z)^3)^2=rad := by
    rw [← hR3',Real.sq_sqrt hrad.le]
  have hl : l=q^2*(e14/e2)^4 := rfl
  have hcub : (l*(z/Z)^2)^3=rad := by
    rw [hl,← hsq]
    ring
  have hrpow : (Real.rpow rad (1/3:ℝ))^3=rad := by
    change (rad^((1:ℝ)/3))^(3:ℕ)=rad
    simpa only [one_div,Nat.cast_ofNat] using
      (Real.rpow_inv_natCast_pow (n := 3) hrad.le (by decide))
  have hlpos : 0<l := L_pos23 q hq0 hq1
  have hR4 : Real.rpow rad (1/3:ℝ)=l*(z/Z)^2 :=
    pos_cube_eq23 (Real.rpow_pos_of_pos hrad _)
      (mul_pos hlpos (pow_pos (div_pos hz hZ) 2)) (hrpow.trans hcub.symm)
  change (ch17K a/ch17K b)^2=Real.sqrt (b/a)+
    Real.sqrt ((1-b)/(1-a))-Real.sqrt rad-8*Real.rpow rad (1/3:ℝ)
  rw [hm,hR1,hR2,hR3,hR4]
  exact finish23 x y z X Y Z l hx.ne' hy.ne' hz.ne' hZ.ne' hth
