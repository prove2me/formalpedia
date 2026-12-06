-- Prove2me | Definitions.hex_6e.hex_21.Def_RNotes_PartI_Chapter02_CM24NewCore
-- name    : RNotes_PartI_Chapter02_CM24NewCore
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:03:49.600287+00:00
-- url     : https://prove2.me/theorems/6e21ee91-5399-5724-bb3d-2284efefa6b6
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.CM24NewCore
-- statement:
--   Support module `RNotes.PartI.Chapter02.CM24NewCore` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 17 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.CM24NewCore of the rnote repository at 10f18208.

import Definitions.hex_14.hex_3d.Def_RNotes_PartI_Chapter02_CM24KReduction
import Definitions.hex_22.hex_98.Def_RNotes_PartI_Chapter02_CM24HeckeAlgebra
import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartI.Chapter02.CM24New
open RNotes.PartI.Chapter02
open CM24KReduction
open Filter
open scoped Topology BigOperators
local notation "K" => AlgebraicReciprocity.K

private lemma lt_sq {x y : ℝ} (hy : 0 ≤ y) (h : x^2 < y^2) : x < y := by
  by_contra! hn
  exact (not_lt_of_ge (pow_le_pow_left₀ hy hn 2)) h

private lemma sqrt_box {x l u : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u)
    (hlo : l^2 < x) (hhi : x < u^2) :
    l < Real.sqrt x ∧ Real.sqrt x < u := by
  have hx : 0 ≤ x := (sq_nonneg l).trans hlo.le
  have hs := Real.sq_sqrt hx
  exact ⟨lt_sq (Real.sqrt_nonneg _) (by rw [hs]; exact hlo),
    lt_sq hu (by rw [hs]; exact hhi)⟩

private lemma pos_eq_sq {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : x^2 = y^2) : x = y := by
  have hf : (x-y)*(x+y)=0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right
    (add_pos hx hy).ne')

private lemma s5box : (2.236067:ℝ) < Real.sqrt 5 ∧
    Real.sqrt 5 < 2.236069 :=
  sqrt_box (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem p3_factor (y : ℝ) :
    p3 y =
      (y^2+(1040*Real.sqrt 5-2250)*y+125) *
      (y^2-10*Real.sqrt 5*y+125) := by
  unfold p3
  dsimp
  linear_combination 10400*y^2*(Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5))

theorem K9_candidate_interval : -74 < -Entry_2_4_2.K9 ∧
    -Entry_2_4_2.K9 < -73 := by
  let s := Real.sqrt (5:ℝ)
  let t := Real.sqrt (15:ℝ)
  have hs := s5box
  change (2.236067:ℝ) < s ∧ s < 2.236069 at hs
  have ht : (3.872983:ℝ) < t ∧ t < 3.872984 :=
    sqrt_box (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let n := 2*t+3*s-1
  let d := 2*t-3*s+1
  have hnL : (13.454167:ℝ) < n := by dsimp [n]; linarith [hs.1,ht.1]
  have hnU : n < 13.454175 := by dsimp [n]; linarith [hs.2,ht.2]
  have hdL : (2.037759:ℝ) < d := by dsimp [d]; linarith [hs.2,ht.1]
  have hdU : d < 2.037767 := by dsimp [d]; linarith [hs.1,ht.2]
  have hd : 0 < d := by linarith
  have hform : Entry_2_4_2.K9 = n*(5*s)/d := by
    unfold Entry_2_4_2.K9 Entry_2_4_2.a Entry_2_4_2.b
    dsimp [n,d,s,t]
    ring
  have hl : 73 < n*(5*s)/d := by
    apply (lt_div_iff₀ hd).2
    have hm := mul_lt_mul_of_pos_right hnL (show 0 < 5*s by linarith [hs.1])
    have hm' := mul_lt_mul_of_pos_left
      (show 5*(2.236067:ℝ) < 5*s by linarith [hs.1])
      (by norm_num : 0 < (13.454167:ℝ))
    linarith only [hm,hm',hdU]
  have hu : n*(5*s)/d < 74 := by
    apply (div_lt_iff₀ hd).2
    have hm := mul_lt_mul_of_pos_right hnU (show 0 < 5*s by linarith [hs.1])
    have hm' := mul_lt_mul_of_pos_left
      (show 5*s < 5*(2.236069:ℝ) by linarith [hs.2])
      (by norm_num : 0 < (13.454175:ℝ))
    linarith only [hm,hm',hdL]
  rw [hform]
  exact ⟨by linarith, by linarith⟩

theorem K9_candidate_root : p3 (-Entry_2_4_2.K9) = 0 := by
  let s := Real.sqrt (5:ℝ)
  let a := Entry_2_4_2.a
  let b := Entry_2_4_2.b
  let n := 5*s*(a+b)
  let d := a-b
  have hs : s^2=5 := Real.sq_sqrt (by norm_num)
  have ha : a^2=60 := by
    dsimp [a,Entry_2_4_2.a]
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 15)]
    norm_num
  have hb : b^2=46-6*s := by
    dsimp [b,Entry_2_4_2.b,s] at ⊢
    dsimp [s] at hs
    nlinarith only [hs]
  have hd : 0 < d := by
    have ht : (3.872983:ℝ) < Real.sqrt 15 ∧ Real.sqrt 15 < 3.872984 :=
      sqrt_box (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    dsimp [d,a,b,Entry_2_4_2.a,Entry_2_4_2.b]
    linarith [s5box.2,ht.1]
  have hnum : n^2-(1040*s-2250)*n*d+125*d^2=0 := by
    calc
      _ = 250*(a^2+b^2)-(1040*s-2250)*5*s*(a^2-b^2) := by
        dsimp [n,d]
        linear_combination 25*(a+b)^2*hs
      _ = 0 := by
        rw [ha,hb]
        linear_combination -(5300+31200*s)*hs
  have hK : Entry_2_4_2.K9=n/d := by
    unfold Entry_2_4_2.K9
    dsimp [n,d,a,b,s]
    ring
  rw [p3_factor,hK]
  have hh : (-(n/d))^2+(1040*s-2250)*(-(n/d))+125=0 := by
    field_simp [hd.ne']
    <;> linear_combination hnum
  change ((-(n/d))^2+(1040*s-2250)*(-(n/d))+125) * _ = 0
  rw [hh,zero_mul]

theorem p3_unique (x y : ℝ) (hxL : -74 < x) (hxU : x < -73)
    (hyL : -74 < y) (hyU : y < -73)
    (hx : p3 x=0) (hy : p3 y=0) : x=y := by
  let s := Real.sqrt (5:ℝ)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have hsU : s < 2.236069 := s5box.2
  rw [p3_factor] at hx hy
  change (x^2+(1040*s-2250)*x+125)*(x^2-10*s*x+125)=0 at hx
  change (y^2+(1040*s-2250)*y+125)*(y^2-10*s*y+125)=0 at hy
  have hx2 : 0 < x^2-10*s*x+125 := by
    nlinarith [sq_nonneg x,mul_pos hs0 (show 0 < -x by linarith)]
  have hy2 : 0 < y^2-10*s*y+125 := by
    nlinarith [sq_nonneg y,mul_pos hs0 (show 0 < -y by linarith)]
  have hx1 := (mul_eq_zero.mp hx).resolve_right hx2.ne'
  have hy1 := (mul_eq_zero.mp hy).resolve_right hy2.ne'
  have hf : (x-y)*(x+y+1040*s-2250)=0 := by linear_combination hx1-hy1
  have hn : x+y+1040*s-2250 < 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hn.ne)

private lemma trace_cube (B : ℝ) (hB : 0 < B) :
    trace (B^3) = -((B+5/B)^3-15*(B+5/B)) := by
  unfold trace
  field_simp [hB.ne'] <;> ring

-- The key simplification is to compute B + 5/B BEFORE cubing.
theorem K11_candidate_trace_and_branch :
    trace (Entry_2_4_3.A1sq^3)=-(125+45*Real.sqrt 5)/2 ∧
    12 < Entry_2_4_3.A1sq^3 := by
  let s := Real.sqrt (5:ℝ)
  let b := Real.sqrt (3*s+7)
  let c := Real.sqrt (3*s-1)
  let d := Real.sqrt (9*s+27)
  let e := Real.sqrt (9*s+19)
  let B := Entry_2_4_3.A1sq
  have hs : s^2=5 := Real.sq_sqrt (by norm_num)
  have hs2 : 2 < s := by linarith [s5box.1]
  have hs0 : 0 < s := by linarith
  have hb0 : 0 < b := Real.sqrt_pos.2 (by linarith)
  have hc0 : 0 < c := Real.sqrt_pos.2 (by linarith)
  have hd0 : 0 < d := Real.sqrt_pos.2 (by linarith)
  have he0 : 0 < e := Real.sqrt_pos.2 (by linarith)
  have hb : b^2=3*s+7 := Real.sq_sqrt (by linarith)
  have hc : c^2=3*s-1 := Real.sq_sqrt (by linarith)
  have hd : d^2=9*s+27 := Real.sq_sqrt (by linarith)
  have he : e^2=9*s+19 := Real.sq_sqrt (by linarith)
  have hbc : c < b := lt_sq hb0.le (by rw [hc,hb]; linarith)
  have hed : e < d := lt_sq hd0.le (by rw [he,hd]; linarith)
  have hbc8 : (b-c)*(b+c)=8 := by linear_combination hb-hc
  have hde8 : (d-e)*(d+e)=8 := by linear_combination hd-he
  have hBdef : B=(b-c)/(d-e)*s := rfl
  have hB : 0 < B := by
    rw [hBdef]
    exact mul_pos (div_pos (sub_pos.mpr hbc) (sub_pos.mpr hed)) hs0
  have hmul : B*(d-e)=s*(b-c) := by
    rw [hBdef]
    field_simp [ne_of_gt (sub_pos.mpr hed)] <;> ring
  have hr : B=s*(b-c)*(d+e)/8 := by
    apply (eq_div_iff (by norm_num : (8:ℝ) ≠ 0)).2
    linear_combination (d+e)*hmul-B*hde8
  have hi : 5/B=s*(b+c)*(d-e)/8 := by
    apply (div_eq_iff hB.ne').2
    calc
      5 = s^2*((b-c)*(b+c))/8 := by rw [hs,hbc8]; norm_num
      _ = (B*(d-e))*s*(b+c)/8 := by rw [hmul]; ring
      _ = _ := by ring
  have hbd : b*d=6*(s+2) := by
    apply pos_eq_sq (mul_pos hb0 hd0) (by linarith)
    rw [mul_pow,hb,hd]
    linear_combination -9*hs
  have hce : c*e=6+4*s := by
    apply pos_eq_sq (mul_pos hc0 he0) (by linarith)
    rw [mul_pow,hc,he]
    linear_combination 11*hs
  have hU : B+5/B=(5+3*s)/2 := by
    rw [hi,hr]
    calc
      _ = s*(b*d-c*e)/4 := by ring
      _ = _ := by rw [hbd,hce]; linear_combination hs/2
  have hBsum : B*(b+c)=s*(d+e) := by
    rw [hr]
    calc
      _ = s*(d+e)*((b-c)*(b+c))/8 := by ring
      _ = _ := by rw [hbc8]; ring
  have hd' : (3/2:ℝ)*b < d := lt_sq hd0.le (by
    rw [mul_pow,hb,hd]; linarith)
  have he' : (3/2:ℝ)*c < e := lt_sq he0.le (by
    rw [mul_pow,hc,he]; linarith)
  have hgt : 3 < B := by
    by_contra! hn
    have hle := mul_le_mul_of_nonneg_right hn (add_pos hb0 hc0).le
    have hlt : 3*(b+c) < s*(d+e) := calc
      _ < 2*(d+e) := by linarith
      _ < _ := mul_lt_mul_of_pos_right hs2 (add_pos hd0 he0)
    linarith only [hle,hlt,hBsum]
  have hB3 : 12 < B^3 := by
    have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hgt.le 3
    norm_num at hp
    linarith
  constructor
  · change trace (B^3)=-(125+45*s)/2
    rw [trace_cube B hB,hU]
    linear_combination -(135+27*s)/8*hs
  · exact hB3

theorem K11_candidate_root : m11 (trace (Entry_2_4_3.A1sq^3))=0 := by
  rw [K11_candidate_trace_and_branch.1]
  exact CM24HeckeAlgebra.m11_radical_root

theorem K11_candidate_interval :
    -113 < trace (Entry_2_4_3.A1sq^3) ∧
    trace (Entry_2_4_3.A1sq^3) < -112 := by
  rw [K11_candidate_trace_and_branch.1]
  constructor <;> linarith [s5box.1,s5box.2]

theorem m11_unique (x y : ℝ) (hxL : -113 < x) (hxU : x < -112)
    (hyL : -113 < y) (hyU : y < -112)
    (hx : m11 x=0) (hy : m11 y=0) : x=y := by
  unfold m11 at hx hy
  have h : (x-y)*(x+y+125)=0 := by linear_combination hx-hy
  have hn : x+y+125 < 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hn.ne)

theorem K13_candidate_trace_and_branch :
    let s := Real.sqrt (65:ℝ)
    let h := Real.sqrt (640+80*s)
    trace (Entry_2_4_4.A1sq^3) =
      6225+775*s-((725+85*s)/4)*h ∧
    trace (Entry_2_4_4.A1sq^3) =
      -(((h-15-s)/2)^3-15*((h-15-s)/2)) ∧
    12 < Entry_2_4_4.A1sq^3 := by
  dsimp only
  let s := Real.sqrt (65:ℝ)
  let t := Real.sqrt (5:ℝ)
  let b := Real.sqrt (s+7)
  let c := Real.sqrt (s-1)
  let d := Real.sqrt (s+9)
  let h := Real.sqrt (640+80*s)
  let B := Entry_2_4_4.A1sq
  have hs : s^2=65 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < s := lt_sq (Real.sqrt_nonneg _) (by rw [hs]; norm_num)
  have ht : t^2=5 := Real.sq_sqrt (by norm_num)
  have ht2 : 2 < t := by linarith [s5box.1]
  have ht0 : 0 < t := by linarith
  have hb0 : 0 < b := Real.sqrt_pos.2 (by linarith)
  have hc0 : 0 < c := Real.sqrt_pos.2 (by linarith)
  have hd0 : 0 < d := Real.sqrt_pos.2 (by linarith)
  have hh0 : 0 < h := Real.sqrt_pos.2 (by linarith)
  have hb : b^2=s+7 := Real.sq_sqrt (by linarith)
  have hc : c^2=s-1 := Real.sq_sqrt (by linarith)
  have hd : d^2=s+9 := Real.sq_sqrt (by linarith)
  have hh : h^2=640+80*s := Real.sq_sqrt (by linarith)
  have hbc : c<b := lt_sq hb0.le (by rw [hc,hb]; linarith)
  have hbd : b<d := lt_sq hd0.le (by rw [hb,hd]; linarith)
  have hbc8 : (b-c)*(b+c)=8 := by linear_combination hb-hc
  have hdb2 : (d-b)*(d+b)=2 := by linear_combination hd-hb
  have hBdef : B=(b-c)/(d-b)*(t/2) := rfl
  have hB : 0 < B := by
    rw [hBdef]
    exact mul_pos (div_pos (sub_pos.mpr hbc) (sub_pos.mpr hbd)) (by positivity)
  have hmul : B*(d-b)=t*(b-c)/2 := by
    rw [hBdef]
    field_simp [ne_of_gt (sub_pos.mpr hbd)] <;> ring
  have hr : B=t*(b-c)*(d+b)/4 := by
    apply (eq_div_iff (by norm_num : (4:ℝ) ≠ 0)).2
    linear_combination 2*(d+b)*hmul-2*B*hdb2
  have hi : 5/B=t*(b+c)*(d-b)/4 := by
    apply (div_eq_iff hB.ne').2
    calc
      5 = t^2*((b-c)*(b+c))/8 := by rw [ht,hbc8]; norm_num
      _ = (B*(d-b))*t*(b+c)/4 := by rw [hmul]; ring
      _ = _ := by ring
  have htb_d : t*b*d=h := by
    apply pos_eq_sq (mul_pos (mul_pos ht0 hb0) hd0) hh0
    rw [mul_pow,mul_pow,ht,hb,hd,hh]
    linear_combination 5*hs
  have htb_c : t*b*c=15+s := by
    apply pos_eq_sq (mul_pos (mul_pos ht0 hb0) hc0) (by linarith)
    rw [mul_pow,mul_pow,ht,hb,hc]
    linear_combination 4*hs
  have hU : B+5/B=(h-15-s)/2 := by
    rw [hi,hr]
    calc
      _ = (t*b*d-t*b*c)/2 := by ring
      _ = _ := by rw [htb_d,htb_c]; ring
  have hBsum : B*(b+c)=2*t*(d+b) := by
    rw [hr]
    calc
      _ = t*(d+b)*((b-c)*(b+c))/4 := by ring
      _ = _ := by rw [hbc8]; ring
  have hgt : 4 < B := by
    by_contra! hn
    have hle := mul_le_mul_of_nonneg_right hn (add_pos hb0 hc0).le
    have hlt : 4*(b+c)<2*t*(d+b) := calc
      _ < 4*(d+b) := by linarith
      _ < _ := mul_lt_mul_of_pos_right (by linarith) (add_pos hd0 hb0)
    linarith only [hle,hlt,hBsum]
  have hB3 : 12 < B^3 := by
    have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hgt.le 3
    norm_num at hp
    linarith
  have htr : trace (B^3)=-(((h-15-s)/2)^3-15*((h-15-s)/2)) := by
    rw [trace_cube B hB,hU]
  change trace (B^3)=6225+775*s-((725+85*s)/4)*h ∧
    trace (B^3)=-(((h-15-s)/2)^3-15*((h-15-s)/2)) ∧ 12<B^3
  refine ⟨?_,htr,hB3⟩
  rw [htr]
  linear_combination (45-h+3*s)/8*hh+(285+s-3*h)/8*hs

theorem K13_candidate_root : m13 (trace (Entry_2_4_4.A1sq^3))=0 := by
  let s := Real.sqrt (65:ℝ)
  let h := Real.sqrt (640+80*s)
  have hs : s^2=65 := Real.sq_sqrt (by norm_num)
  have hh : h^2=640+80*s := Real.sq_sqrt (by positivity)
  have htr := K13_candidate_trace_and_branch.1
  change trace (Entry_2_4_4.A1sq^3)=6225+775*s-((725+85*s)/4)*h at htr
  have hq : (trace (Entry_2_4_4.A1sq^3))^2 -
      (12450+1550*s)*trace (Entry_2_4_4.A1sq^3) -
      2075000-257500*s=0 := by
    rw [htr]
    linear_combination (725+85*s)^2/16*hh+(4874000+578000*s)/16*hs
  exact CM24HeckeAlgebra.m13_of_quadratic _ s hs hq

theorem K13_candidate_interval :
    -166 < trace (Entry_2_4_4.A1sq^3) ∧
    trace (Entry_2_4_4.A1sq^3) < -165 := by
  let s := Real.sqrt (65:ℝ)
  let h := Real.sqrt (640+80*s)
  have hs : (8.06225:ℝ)<s ∧ s<8.06226 :=
    sqrt_box (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hh : (35.8466:ℝ)<h ∧ h<35.8467 :=
    sqrt_box (by norm_num) (by norm_num)
      (by nlinarith only [hs.1]) (by nlinarith only [hs.2])
  let u := (h-15-s)/2
  have hul : (6.392:ℝ)<u := by dsimp [u]; linarith [hh.1,hs.2]
  have huu : u<6.393 := by dsimp [u]; linarith [hh.2,hs.1]
  have hpL := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6.392) hul.le 3
  have hpU := pow_le_pow_left₀ (show 0≤u by linarith) huu.le 3
  have htr := K13_candidate_trace_and_branch.2.1
  change trace (Entry_2_4_4.A1sq^3)=-(u^3-15*u) at htr
  rw [htr]
  constructor <;> linarith only [hul,huu,hpL,hpU]

theorem m13_unique (x y : ℝ) (hxL : -166 < x) (hxU : x < -165)
    (hyL : -166 < y) (hyU : y < -165)
    (hx : m13 x=0) (hy : m13 y=0) : x=y := by
  let h := x+166
  let k := y+166
  have hh0 : 0 < h := by dsimp [h]; linarith
  have hk0 : 0 < k := by dsimp [k]; linarith
  have hh1 : h ≤ 1 := by dsimp [h]; linarith
  have hk1 : k ≤ 1 := by dsimp [k]; linarith
  let D := -532560384+7255536*(h+k)-25564*(h^2+h*k+k^2)
    +(h^3+h^2*k+h*k^2+k^3)
  have hf : (h-k)*D=0 := by
    dsimp [h,k,D]
    unfold m13 at hx hy
    linear_combination hx-hy
  have h2 := pow_le_one₀ hh0.le hh1 (n := 2)
  have k2 := pow_le_one₀ hk0.le hk1 (n := 2)
  have h3 := pow_le_one₀ hh0.le hh1 (n := 3)
  have k3 := pow_le_one₀ hk0.le hk1 (n := 3)
  have h2k : h^2*k≤1 := by
    simpa using mul_le_mul h2 hk1 hk0.le (by norm_num : (0:ℝ) ≤ 1)
  have hk2 : h*k^2≤1 := by
    simpa using mul_le_mul hh1 k2 (sq_nonneg k) (by norm_num : (0:ℝ) ≤ 1)
  have hmid : 0≤h^2+h*k+k^2 := by positivity
  have hn : D<0 := by
    dsimp [D]
    linarith only [hh1,hk1,h3,k3,h2k,hk2,hmid]
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hn.ne)
  dsimp [h,k] at he
  linarith

end RNotes.PartI.Chapter02.CM24New


