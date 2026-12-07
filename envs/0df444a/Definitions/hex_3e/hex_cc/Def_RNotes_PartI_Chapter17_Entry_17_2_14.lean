-- Prove2me | Definitions.hex_3e.hex_cc.Def_RNotes_PartI_Chapter17_Entry_17_2_14
-- name    : RNotes_PartI_Chapter17_Entry_17_2_14
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T03:22:41.125741+00:00
-- url     : https://prove2.me/theorems/3ecccdab-3d4e-5213-97ec-0f09e6a97556
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Entry_17_2_14
-- statement:
--   Support module `RNotes.PartI.Chapter17.Entry_17_2_14` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 10 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Entry_17_2_14 of the rnote repository at 10f18208.

import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_f5.hex_f2.Def_RNotes_PartI_Chapter02_Euler251Products
import Definitions.hex_9d.hex_08.Def_RNotes_PartI_Chapter02_T1RRAnalytic
import Definitions.hex_8d.hex_82.Def_RNotes_PartI_Chapter03_RRDegreeThreeTheta
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 17.2.14

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 17.2.14.
The statement is the proposition `RNotes.PartI.Chapter17.e17214` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter17.Entry_17_2_14

open RNotes RNotes.PartI.Chapter17
open RNotes.PartI.Chapter02 (qPochR qPochR_pos)
open RNotes.PartI.Chapter02.T1RRAnalytic
  (E E_pos E_cast poch_cast abs_pow_lt fifth_root R_product R_pos rr_fifth_real)
open RNotes.PartI.Chapter03.RRDegreeThreeTheta
  (P_add P_inv P_shift P_splitShift qp_split3 degreeThree_rrUnit)
open scoped BigOperators

local notation "CP" => RNotes.PartI.Chapter03.RRDegreeThreeTheta.P
local notation "RR" => RNotes.PartI.Chapter02.R
local notation "RU" => RNotes.PartI.Chapter02.T1RRAnalytic.unit

set_option maxHeartbeats 1000000 in
/-- The second factor in the cubic theta identity, with its Euler
factor retained, rather than eliminated using the cube-root-of-unity
identity. -/
private theorem companion_complex (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    let A := CP (q^5) q
    let B := CP (q^5) (q^2)
    let C := CP ((q^5)^3) (q^3)
    let D := CP ((q^5)^3) (q^6)
    let W := CP ((q^5)^3) (q^5)
    B*D^3+q^2*A*C^3 = W^2*C^2*D^2 := by
  let A := CP (q^5) q
  let B := CP (q^5) (q^2)
  let C := CP ((q^5)^3) (q^3)
  let D := CP ((q^5)^3) (q^6)
  let W := CP ((q^5)^3) (q^5)
  change B*D^3+q^2*A*C^3 = W^2*C^2*D^2
  have hQ0 : q^5 ≠ 0 := pow_ne_zero 5 hq0
  have hQ : ‖q^5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hM0 : (q^5)^3 ≠ 0 := pow_ne_zero 3 hQ0
  have hM : ‖(q^5)^3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg (q^5)) hQ (by decide)
  have hP9 : CP ((q^5)^3) (q^9) = D := by
    change CP ((q^5)^3) (q^9) = CP ((q^5)^3) (q^6)
    unfold RNotes.PartI.Chapter03.RRDegreeThreeTheta.P
    rw [show (q^5)^3/q^9=q^6 by field_simp [hq0] <;> ring,
      show (q^5)^3/q^6=q^9 by field_simp [hq0] <;> ring]
    ring
  have hBreflect : CP (q^5) (q^3) = B := by
    change CP (q^5) (q^3) = CP (q^5) (q^2)
    unfold RNotes.PartI.Chapter03.RRDegreeThreeTheta.P
    rw [show q^5/q^3=q^2 by field_simp [hq0] <;> ring,
      show q^5/q^2=q^3 by field_simp [hq0] <;> ring]
    ring
  have hShift6 : CP (q^5) (q^6) = -A/q := by
    simpa only [A, show q^5*q=q^6 by ring] using
      P_shift (q^5) q hQ0 hQ hq0
  have hC : C*CP ((q^5)^3) (q^3*(q^5))*
      CP ((q^5)^3) (q^3/(q^5))=-(1/q^2)*B := by
    have h := P_splitShift (q^5) (q^3) hQ0 hQ (pow_ne_zero 3 hq0)
    have hr : q^3/q^5=1/q^2 := by field_simp [hq0] <;> ring
    rw [hBreflect,hr,mul_comm (q^5) (q^3)] at h
    simpa only [C,hr] using h
  have hD : D*CP ((q^5)^3) (q^6*(q^5))*
      CP ((q^5)^3) (q^6/(q^5))=A := by
    have h := P_splitShift (q^5) (q^6) hQ0 hQ (pow_ne_zero 6 hq0)
    have hr : q^6/q^5=q := by field_simp [hq0] <;> ring
    rw [hShift6,hr,mul_comm (q^5) (q^6)] at h
    calc
      _ = -q*(-A/q) := by simpa only [D,hr] using h
      _ = _ := by field_simp [hq0] <;> ring
  have hG :
      CP ((q^5)^3) (q^3*(q^5))*CP ((q^5)^3) (q^3/(q^5))*D^2 -
        C^2*CP ((q^5)^3) (q^6*(q^5))*CP ((q^5)^3) (q^6/(q^5)) =
        q*D*(-C/q^3)*W^2 := by
    have h := P_add ((q^5)^3) (q^3) (q^6) (q^5) hM0 hM
      (pow_ne_zero 3 hq0) (pow_ne_zero 6 hq0) hQ0
    rw [show q^3*q^6=q^9 by ring,hP9,
      show q^3/q^6=1/q^3 by field_simp [hq0] <;> ring,
      P_inv ((q^5)^3) (q^3) hM0 hM (pow_ne_zero 3 hq0)] at h
    have hr : q^6/(q^5)=q := by field_simp [hq0] <;> ring
    simpa only [hr,C,D,W] using h
  calc
    _ = -q^2*((-(1/q^2)*B)*D^3-A*C^3) := by
      field_simp [hq0] <;> ring
    _ = -q^2*C*D*
        (CP ((q^5)^3) (q^3*(q^5))*CP ((q^5)^3) (q^3/(q^5))*D^2 -
         C^2*CP ((q^5)^3) (q^6*(q^5))*CP ((q^5)^3) (q^6/(q^5))) := by
      rw [← hC,← hD]
      ring
    _ = _ := by rw [hG]; field_simp [hq0] <;> ring

private noncomputable def pair (q : ℝ) (n j : ℕ) : ℝ :=
  qPochR (q^j) (q^n) * qPochR (q^(n-j)) (q^n)

private lemma pair_pos (q : ℝ) (h0 : 0 < q) (h1 : q < 1)
    (n j : ℕ) (hj : 0 < j) (hjn : j < n) :
    0 < pair q n j := by
  have hn : n ≠ 0 := by omega
  have hs : n-j ≠ 0 := by omega
  exact mul_pos
    (qPochR_pos _ _ (abs_pow_lt q h0 h1 j hj.ne')
      (abs_pow_lt q h0 h1 n hn))
    (qPochR_pos _ _ (abs_pow_lt q h0 h1 (n-j) hs)
      (abs_pow_lt q h0 h1 n hn))

private lemma pair_cast (q : ℝ) (h0 : 0 < q) (h1 : q < 1)
    (n j : ℕ) (hn : n ≠ 0) (hj : j ≤ n) :
    (pair q n j : ℂ) = CP ((q:ℂ)^n) ((q:ℂ)^j) := by
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hdiv : (q:ℂ)^n/(q:ℂ)^j = (q:ℂ)^(n-j) := by
    calc
      _ = ((q:ℂ)^(n-j)*(q:ℂ)^j)/(q:ℂ)^j := by
        rw [← pow_add, Nat.sub_add_cancel hj]
      _ = _ := by field_simp [hq]
  have hb := abs_pow_lt q h0 h1 n hn
  simp only [pair, Complex.ofReal_mul, poch_cast _ _ hb,
    Complex.ofReal_pow, RNotes.PartI.Chapter03.RRDegreeThreeTheta.P, hdiv]

private theorem companion_real (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    pair q 5 2 * (pair q 15 6)^3 +
      q^2 * pair q 5 1 * (pair q 15 3)^3 =
      (pair q 15 5)^2 * (pair q 15 3)^2 * (pair q 15 6)^2 := by
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hd : ‖(q:ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0] using h1
  have h := companion_complex (q:ℂ) hq hd
  change CP ((q:ℂ)^5) ((q:ℂ)^2) * CP (((q:ℂ)^5)^3) ((q:ℂ)^6)^3 +
      (q:ℂ)^2 * CP ((q:ℂ)^5) (q:ℂ) * CP (((q:ℂ)^5)^3) ((q:ℂ)^3)^3 =
      CP (((q:ℂ)^5)^3) ((q:ℂ)^5)^2 *
        CP (((q:ℂ)^5)^3) ((q:ℂ)^3)^2 *
        CP (((q:ℂ)^5)^3) ((q:ℂ)^6)^2 at h
  rw [show ((q:ℂ)^5)^3=(q:ℂ)^15 by ring] at h
  have hA := pair_cast q h0 h1 5 1 (by decide) (by decide)
  simp only [pow_one] at hA
  rw [← hA,
    ← pair_cast q h0 h1 5 2 (by decide) (by decide),
    ← pair_cast q h0 h1 15 3 (by decide) (by decide),
    ← pair_cast q h0 h1 15 6 (by decide) (by decide),
    ← pair_cast q h0 h1 15 5 (by decide) (by decide)] at h
  exact_mod_cast h

private lemma split_five (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    E q = pair q 5 1 * pair q 5 2 * E (q^5) := by
  calc
    _ = ∏ r : Fin 5, qPochR (q*q^r.val) (q^5) :=
      RNotes.PartI.Chapter02.Euler251Products.split5 q q
        (by simpa only [abs_of_pos h0] using h1)
    _ = _ := by
      simp only [← pow_succ']
      norm_num [Fin.prod_univ_succ, pair] <;> ring

private lemma split_three_at_five (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    E (q^5) = pair q 15 5 * E (q^15) := by
  let z : ℂ := (q:ℂ)
  have hz : z ≠ 0 := by dsimp only [z]; exact_mod_cast h0.ne'
  have h5 : ‖z^5‖ < 1 := by
    dsimp only [z]
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
    exact pow_lt_one₀ h0.le h1 (by decide)
  have h : RNotes.eulerFunction (z^5) =
      CP (z^15) (z^5) * RNotes.eulerFunction (z^15) := by
    unfold RNotes.eulerFunction
    have hs : qPochhammerInfinity (z^5) (z^5) =
        qPochhammerInfinity (z^5) ((z^5)^3) *
          qPochhammerInfinity (z^5*z^5) ((z^5)^3) *
          qPochhammerInfinity (z^5*(z^5)^2) ((z^5)^3) :=
      qp_split3 (z^5) (z^5) h5
    rw [hs,
      show (z^5)^3=z^15 by ring,
      show z^5*z^5=z^10 by ring,
      show z^5*(z^5)^2=z^15 by ring]
    unfold RNotes.PartI.Chapter03.RRDegreeThreeTheta.P
    rw [show z^15/z^5=z^10 by field_simp [hz] <;> ring]
  have he5 : (E (q^5):ℂ) = RNotes.eulerFunction (z^5) := by
    simpa only [z, Complex.ofReal_pow] using
      E_cast (q^5) (pow_pos h0 5) (pow_lt_one₀ h0.le h1 (by decide))
  have he15 : (E (q^15):ℂ) = RNotes.eulerFunction (z^15) := by
    simpa only [z, Complex.ofReal_pow] using
      E_cast (q^15) (pow_pos h0 15) (pow_lt_one₀ h0.le h1 (by decide))
  have hp : (pair q 15 5:ℂ) = CP (z^15) (z^5) :=
    pair_cast q h0 h1 15 5 (by decide) (by decide)
  rw [← he5,← he15,← hp] at h
  exact_mod_cast h

set_option maxHeartbeats 2000000 in
/-- Exact elimination using the cubic RR curve and the two fifth-power
defects. The positive square root is selected algebraically. -/
private theorem algebra_finish (x y P T K L : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hP : 0 < P) (hT : 0 < T)
    (hcub : (y-x^3)*(1+x*y^3)=3*x^2*y^2)
    (hk : K=1/x^5-x^5-11) (hl : L=1/y^5-y^5-11)
    (hPL : P^2=K*L)
    (hTP : T*P=K*((1+x*y^3)^2/(x*y^3))) :
    P-125/P=T^2-(9/T)^2+T-9/T := by
  let p := x^2*y
  let r := x/y^2
  have hp : 0 < p := mul_pos (pow_pos hx 2) hy
  have hr : 0 < r := div_pos hx (pow_pos hy 2)
  let A := p-1/p
  let B := r-1/r
  let C := p+1/p
  let D := r+1/r
  have hAB : A+B = -3 := by
    calc
      _ = -((y-x^3)*(1+x*y^3)/(x^2*y^2)) := by
        dsimp only [A,B,p,r]
        field_simp [hx.ne',hy.ne'] <;> ring
      _ = _ := by rw [hcub]; field_simp [hx.ne',hy.ne'] <;> ring
  have hx5 : x^5=p^2*r := by
    dsimp only [p,r]
    field_simp [hy.ne'] <;> ring
  have hy5 : y^5=p/r^2 := by
    dsimp only [p,r]
    field_simp [hx.ne',hy.ne'] <;> ring
  have hC2 : C^2=A^2+4 := by
    dsimp only [C,A]
    field_simp [hp.ne'] <;> ring
  have hD2 : D^2=B^2+4 := by
    dsimp only [D,B]
    field_simp [hr.ne'] <;> ring
  have hX : 2*(-11-K)=A*C*D+(A^2+2)*B := by
    rw [hk,hx5]
    dsimp only [A,B,C,D]
    field_simp [hp.ne',hr.ne'] <;> ring
  have hY : 2*(-11-L)=A*(B^2+2)-C*B*D := by
    rw [hl,hy5]
    dsimp only [A,B,C,D]
    field_simp [hp.ne',hr.ne'] <;> ring
  let t := A*B
  let d := A-B
  let c := C*D
  have hc : 0 < c :=
    mul_pos (add_pos hp (one_div_pos.mpr hp))
      (add_pos hr (one_div_pos.mpr hr))
  have hd2 : d^2=9-4*t := by
    dsimp only [d,t]
    linear_combination (A+B-3)*hAB
  have hc2 : c^2=t^2-8*t+52 := by
    dsimp only [c,t]
    rw [mul_pow,hC2,hD2]
    linear_combination 4*(A+B-3)*hAB
  have hsum : 2*(K+L) = -38+3*t-d*c := by
    dsimp only [t,d,c]
    linear_combination -hX-hY-(A*B+2)*hAB
  have hdiff : 2*(K-L) = 3*c-d*(t-2) := by
    dsimp only [t,d,c]
    linear_combination hY-hX-C*D*hAB
  let H := (1+x*y^3)^2/(x*y^3)
  have hH0 : 0 < H := by
    dsimp only [H]
    positivity
  have hm : x*y^3=p/r := by
    dsimp only [p,r]
    field_simp [hx.ne',hy.ne'] <;> ring
  have hH : H=(4+c-t)/2 := by
    dsimp only [H,c,t,C,D,A,B]
    rw [hm]
    field_simp [hp.ne',hr.ne'] <;> ring
  have hG : 9/H=(c+t-4)/2 := by
    apply (div_eq_iff hH0.ne').2
    rw [hH]
    linear_combination -(1/4:ℝ)*hc2
  let U := K*H
  let V := L*(9/H)
  have hU : T*P=U := hTP
  have hUV : U*V=9*P^2 := by
    change (K*H)*(L*(9/H))=9*P^2
    rw [hPL]
    field_simp [hH0.ne'] <;> ring
  have huvDiff : 2*(U-V)=2+13*t-d*c := by
    change 2*(K*H-L*(9/H))=_
    rw [hG,hH]
    linear_combination (c/2)*hdiff+((4-t)/2)*hsum+(3/2:ℝ)*hc2
  have huvSum : 2*(U+V) = -13*c+d*(t-22) := by
    change 2*(K*H+L*(9/H))=_
    rw [hG,hH]
    linear_combination (c/2)*hsum+((4-t)/2)*hdiff-(d/2)*hc2
  have hsquared : (-13*c+d*(t-22))^2-(2+13*t-d*c)^2=144*P^2 := by
    rw [← huvSum,← huvDiff]
    linear_combination 16*hUV
  have hpoly1 : (-13*c+d*(t-22))^2-(2+13*t-d*c)^2 =
      144*(c+2*d)^2 := by
    linear_combination (t^2-44*t-92-c^2)*hd2+(16+4*t)*hc2
  have hPsq : P^2=(c+2*d)^2 := by
    linarith only [hsquared,hpoly1]
  have hcp : 0 ≤ c+2*d := by
    by_contra! hbad
    have hneg := mul_neg_of_neg_of_pos hbad (show 0 < c-2*d by linarith only [hc,hbad])
    nlinarith only [hc2,hd2,hneg,sq_nonneg (t+4)]
  have hPeq : P=c+2*d := by
    have hf : (P-(c+2*d))*(P+(c+2*d))=0 := by
      linear_combination hPsq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right
      (add_pos_of_pos_of_nonneg hP hcp).ne')
  have hpoly2 :
      4*(c+2*d)*((c+2*d)^2-125)-
        2*(c+2*d)*(2+13*t-d*c) =
        (2+13*t-d*c)*(-13*c+d*(t-22)) := by
    linear_combination (30*c+32*d+c*t)*hd2+(4*c+13*d)*hc2
  rw [← hPeq,← huvDiff,← huvSum] at hpoly2
  have hmain : P*(P^2-125-(U-V))=(U-V)*(U+V) := by
    linear_combination (1/4:ℝ)*hpoly2
  have hTe : T=U/P := (eq_div_iff hP.ne').2 hU
  have hTV : T*V=9*P := by
    have hz : P*(T*V-9*P)=0 := by
      calc
        _ = (T*P)*V-9*P^2 := by ring
        _ = _ := by rw [hU,hUV,sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hP.ne')
  have hTi : 9/T=V/P := by
    apply (div_eq_div_iff hT.ne' hP.ne').2
    linarith only [hTV]
  have hrhs : T^2-(9/T)^2+T-9/T =
      (U^2-V^2)/P^2+(U-V)/P := by
    rw [hTi,hTe]
    field_simp [hP.ne'] <;> ring
  rw [hrhs]
  have he : (P-125/P-((U^2-V^2)/P^2+(U-V)/P))*P^2 =
      P*(P^2-125-(U-V))-(U-V)*(U+V) := by
    field_simp [hP.ne'] <;> ring
  rw [hmain,sub_self] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (pow_ne_zero 2 hP.ne'))

private lemma f_eq_E (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    RNotes.PartI.Chapter17.f q = E q := by
  have h := poch_cast q q (by simpa only [abs_of_pos h0] using h1)
  simpa only [RNotes.PartI.Chapter17.f,Complex.ofReal_re] using
    (congrArg Complex.re h).symm

set_option maxHeartbeats 3000000 in
/-- Entry 17.2.14: `e17214` holds for all parameters. -/
theorem entry_17_2_14 (q : ℝ) : RNotes.PartI.Chapter17.e17214 q := by
  unfold RNotes.PartI.Chapter17.e17214
  intro hq
  rcases (show 0 < q ∧ q < 1 from hq) with ⟨hq0,hq1⟩
  have hq3 : q^3 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have hq5 : q^5 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have hq15 : q^15 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  let a := E q
  let b := E (q^3)
  let c := E (q^5)
  let d := E (q^15)
  have ha0 : 0 < a := E_pos q hq0 hq1
  have hb0 : 0 < b := E_pos _ (pow_pos hq0 _) hq3
  have hc0 : 0 < c := E_pos _ (pow_pos hq0 _) hq5
  have hd0 : 0 < d := E_pos _ (pow_pos hq0 _) hq15
  let A := pair q 5 1
  let B := pair q 5 2
  let C := pair q 15 3
  let D := pair q 15 6
  let W := pair q 15 5
  have hA0 : 0 < A := pair_pos q hq0 hq1 5 1 (by decide) (by decide)
  have hB0 : 0 < B := pair_pos q hq0 hq1 5 2 (by decide) (by decide)
  have hC0 : 0 < C := pair_pos q hq0 hq1 15 3 (by decide) (by decide)
  have hD0 : 0 < D := pair_pos q hq0 hq1 15 6 (by decide) (by decide)
  have hW0 : 0 < W := pair_pos q hq0 hq1 15 5 (by decide) (by decide)
  have ha : a=A*B*c := split_five q hq0 hq1
  have hb : b=C*D*d := by
    have h := split_five (q^3) (pow_pos hq0 3) hq3
    norm_num [b,C,D,d,pair,← pow_mul] at h ⊢
    exact h
  have hc : c=W*d := split_three_at_five q hq0 hq1
  have hcomp : B*D^3+q^2*A*C^3=W^2*C^2*D^2 :=
    companion_real q hq0 hq1
  have hunit1 : RU q=A/B := by
    norm_num [RNotes.PartI.Chapter02.T1RRAnalytic.unit,A,B,pair]
  have hunit3 : RU (q^3)=C/D := by
    norm_num [RNotes.PartI.Chapter02.T1RRAnalytic.unit,C,D,pair,← pow_mul]
  let z := q^((1:ℝ)/5)
  have hz0 : 0 < z := Real.rpow_pos_of_pos hq0 _
  have hz5 : z^5=q := fifth_root q hq0
  have hz3 : (q^3)^((1:ℝ)/5)=z^3 := by
    dsimp only [z]
    rw [← Real.rpow_natCast_mul hq0.le 3,← Real.rpow_mul_natCast hq0.le _ 3]
    congr 1
    ring
  let x := RR q
  let y := RR (q^3)
  have hx0 : 0 < x := R_pos q hq0 hq1
  have hy0 : 0 < y := R_pos (q^3) (pow_pos hq0 3) hq3
  have hx : x=z*(A/B) := by
    change RR q=z*(A/B)
    rw [R_product q hq0 hq1,hunit1]
  have hy : y=z^3*(C/D) := by
    change RR (q^3)=z^3*(C/D)
    rw [R_product (q^3) (pow_pos hq0 3) hq3,hunit3,hz3]
  have hcu := degreeThree_rrUnit q hq0 hq1
  change (RU (q^3)-(RU q)^3)*(1+q^2*RU q*(RU (q^3))^3)=
    3*q*(RU q)^2*(RU (q^3))^2 at hcu
  rw [hunit1,hunit3] at hcu
  have hcub : (y-x^3)*(1+x*y^3)=3*x^2*y^2 := by
    rw [hx,hy]
    rw [← hz5] at hcu
    linear_combination z^3*hcu
  let P := (a*b/(c*d))^3/q^2
  let T := (a*c/(b*d))^2/q
  let K := a^6/(q*c^6)
  let L := b^6/(q^3*d^6)
  have hP0 : 0 < P :=
    div_pos (pow_pos (div_pos (mul_pos ha0 hb0) (mul_pos hc0 hd0)) 3)
      (pow_pos hq0 2)
  have hT0 : 0 < T :=
    div_pos (pow_pos (div_pos (mul_pos ha0 hc0) (mul_pos hb0 hd0)) 2) hq0
  have hk : K=1/x^5-x^5-11 := (rr_fifth_real q hq0 hq1).symm
  have hl : L=1/y^5-y^5-11 := by
    have h := rr_fifth_real (q^3) (pow_pos hq0 3) hq3
    rw [show (q^3)^5=q^15 by ring] at h
    exact h.symm
  have hPL : P^2=K*L := by
    dsimp only [P,K,L]
    field_simp [hq0.ne',hc0.ne',hd0.ne'] <;> ring
  have hPs : P=(A*B*C*D)^3/q^2 := by
    dsimp only [P]
    rw [ha,hb]
    field_simp [hq0.ne',hc0.ne',hd0.ne'] <;> ring
  have hTs : T=(A*B/(C*D))^2*W^4/q := by
    dsimp only [T]
    rw [ha,hb,hc]
    field_simp [hq0.ne',hC0.ne',hD0.ne',hd0.ne'] <;> ring
  have hKs : K=(A*B)^6/q := by
    dsimp only [K]
    rw [ha]
    field_simp [hq0.ne',hc0.ne'] <;> ring
  have hm : x*y^3=q^2*A*C^3/(B*D^3) := by
    rw [hx,hy,← hz5]
    field_simp [hB0.ne',hD0.ne'] <;> ring
  have hW : W^2=(B*D/C^2)*(1+x*y^3) := by
    calc
      _ = (B*D^3+q^2*A*C^3)/(C^2*D^2) := by
        rw [hcomp]
        field_simp [hC0.ne',hD0.ne'] <;> ring
      _ = _ := by rw [hm]; field_simp [hB0.ne',hC0.ne',hD0.ne'] <;> ring
  have hTP : T*P=K*((1+x*y^3)^2/(x*y^3)) := by
    rw [hTs,hPs,hKs,show W^4=(W^2)^2 by ring,hW,hm]
    field_simp [hq0.ne',hA0.ne',hB0.ne',hC0.ne',hD0.ne'] <;> ring
  have he := algebra_finish x y P T K L hx0 hy0 hP0 hT0 hcub hk hl hPL hTP
  let g := q^((1:ℝ)/24)
  have hg0 : 0 < g := Real.rpow_pos_of_pos hq0 _
  have hg24 : g^24=q := by
    dsimp only [g]
    rw [← Real.rpow_natCast,← Real.rpow_mul hq0.le]
    norm_num
  have hg2 : g^2=q^((2:ℝ)/24) := by
    dsimp only [g]
    rw [← Real.rpow_natCast,← Real.rpow_mul hq0.le]
    norm_num
  have hg14 : g^14=q^((14:ℝ)/24) := by
    dsimp only [g]
    rw [← Real.rpow_natCast,← Real.rpow_mul hq0.le]
    norm_num
  let u := set4u q 3
  let v := set4v q 3
  have hu : u=b/(g^2*c) := by
    calc
      u = f (q^3)/(q^((2:ℝ)/24)*f (q^5)) := by norm_num [u,set4u,rp]
      _ = _ := by
        rw [← hg2,f_eq_E (q^3) (pow_pos hq0 3) hq3,
          f_eq_E (q^5) (pow_pos hq0 5) hq5]
  have hv : v=a/(g^14*d) := by
    calc
      v = f q/(q^((14:ℝ)/24)*f (q^15)) := by norm_num [v,set4v,rp]
      _ = _ := by
        rw [← hg14,f_eq_E q hq0 hq1,
          f_eq_E (q^15) (pow_pos hq0 15) hq15]
  have hu0 : 0 < u := by rw [hu]; positivity
  have hv0 : 0 < v := by rw [hv]; positivity
  have hg48 : g^48=q^2 := by
    rw [show g^48=(g^24)^2 by ring,hg24]
  have hP : (u*v)^3=P := by
    calc
      _ = (a*b/(c*d))^3/g^48 := by
        rw [hu,hv]
        field_simp [hg0.ne',hc0.ne',hd0.ne'] <;> ring
      _ = _ := by simpa only [P,hg48]
  have hT : (v/u)^2=T := by
    calc
      _ = (a*c/(b*d))^2/g^24 := by
        rw [hu,hv]
        field_simp [hg0.ne',hb0.ne',hc0.ne',hd0.ne'] <;> ring
      _ = _ := by simpa only [T,hg24]
  have h5 : (5/(u*v))^3=125/P := by
    rw [div_pow,hP]
    norm_num
  have h3 : (3*u/v)^2=9/T := by
    rw [← hT]
    field_simp [hu0.ne',hv0.ne'] <;> ring
  have hT4 : (v/u)^4=T^2 := by rw [← hT]; ring
  have h34 : (3*u/v)^4=(9/T)^2 := by rw [← h3]; ring
  change (u*v)^3-(5/(u*v))^3=(v/u)^4-(3*u/v)^4+(v/u)^2-(3*u/v)^2
  rw [hP,h5,hT4,h34,hT,h3]
  exact he

end RNotes.PartI.Chapter17.Entry_17_2_14


