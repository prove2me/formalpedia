-- Prove2me | solution 1 for HlawkaSchatten.SchattenSharpness.hlawka_12336_of_dual_moments
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-18T01:40:02.599078+00:00
-- url     : https://prove2.me/submissions/74bcf626-07bd-4296-b49d-3b7d44ad039c

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Module
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem nest_amgm {A B c : ℝ} (hA : 0 < A) (hc : c^2 ≤ A*B)
    (x y : ℝ) : 2*c*x*y ≤ A*x^2+B*y^2 := by
  apply le_of_mul_le_mul_left _ hA
  linarith only [sq_nonneg (A*x-c*y), mul_le_mul_of_nonneg_right hc (sq_nonneg y)]

private theorem nest_cost {x y z m : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hm : m = x ∨ m = y ∨ m = z) :
    734.8 ≤ 123.36 * (y/x+z/x+x/y+z/y+x/z+y/z) - 13*z/x - (x+z)/y +
      (2*0.0128*123.36+0.89)*m*(1/x+1/y+1/z) -
      (3*0.0128+2*0.89) := by
  field_simp
  rcases hm with h | h | h <;> rw [h]
  · linarith only [
      mul_le_mul_of_nonneg_left (nest_amgm (A := 126.408016) (B := 123.36)
        (c := 124.8747) (by norm_num) (by norm_num) x y) hz.le,
      mul_le_mul_of_nonneg_left (nest_amgm (A := 127.408016) (B := 110.36)
        (c := 118.578) (by norm_num) (by norm_num) x z) hy.le,
      mul_le_mul_of_nonneg_left (nest_amgm (A := 123.36) (B := 122.36)
        (c := 122.8589) (by norm_num) (by norm_num) y z) hx.le,
      mul_pos (mul_pos hx hy) hz]
  · linarith only [
      mul_le_mul_of_nonneg_left (nest_amgm (A := 122.36) (B := 127.408016)
        (c := 124.8584) (by norm_num) (by norm_num) x y) hz.le,
      mul_le_mul_of_nonneg_left (nest_amgm (A := 123.36) (B := 110.36)
        (c := 116.679) (by norm_num) (by norm_num) x z) hy.le,
      mul_le_mul_of_nonneg_left (nest_amgm (A := 127.408016) (B := 122.36)
        (c := 124.8584) (by norm_num) (by norm_num) y z) hx.le,
      mul_pos (mul_pos hx hy) hz]
  · linarith only [
      mul_le_mul_of_nonneg_left (nest_amgm (A := 122.36) (B := 123.36)
        (c := 122.8589) (by norm_num) (by norm_num) x y) hz.le,
      mul_le_mul_of_nonneg_left (nest_amgm (A := 123.36) (B := 114.408016)
        (c := 118.7997) (by norm_num) (by norm_num) x z) hy.le,
      mul_le_mul_of_nonneg_left (nest_amgm (A := 123.36) (B := 126.408016)
        (c := 124.8747) (by norm_num) (by norm_num) y z) hx.le,
      mul_pos (mul_pos hx hy) hz]

private theorem nest_reciprocals {x y z : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) : 9 ≤ (x+y+z)*(1/x+1/y+1/z) := by
  have pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 2 ≤ a*(1/b)+b*(1/a) := by
    field_simp
    linarith only [sq_nonneg (a-b)]
  have diag {a : ℝ} (ha : 0 < a) : a*(1/a) = 1 := by
    field_simp
  simp only [div_eq_mul_inv, one_mul] at pair diag ⊢
  linarith only [pair hx hy,pair hx hz,pair hy hz,diag hx,diag hy,diag hz]

private theorem nest_gain {x y z m D H u v w : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hm : 0 < m)
    (mx : m ≤ x) (my : m ≤ y) (mz : m ≤ z)
    (hD : 0 ≤ D) (hH : 0.33*(x+y+z) ≤ H)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (uv : H*(110.3*D*(1/x+1/y)) ≤ 734.8*(u+v))
    (uw : H*(110.3*D*(1/x+1/z)) ≤ 734.8*(u+w))
    (vw : H*(110.3*D*(1/y+1/z)) ≤ 734.8*(v+w)) :
    0.89*(m*(1/x+1/y+1/z)-2)*D ≤
      (y/x+z/x)*u + (x/y+z/y)*v + (x/z+y/z)*w := by
  have sum : 0.445*D ≤ u+v+w := by
    have h₁ := mul_le_mul_of_nonneg_right (nest_reciprocals hx hy hz) hD
    have h₂ := mul_le_mul_of_nonneg_right hH
      (show 0 ≤ (1/x+1/y+1/z)*D by positivity)
    simp only [div_eq_mul_inv, one_mul] at h₁ h₂ uv uw vw
    linarith only [uv,uw,vw,h₁,h₂,hD]
  have ax : m/x ≤ 1 := (div_le_one hx).mpr mx
  have ay : m/y ≤ 1 := (div_le_one hy).mpr my
  have az : m/z ≤ 1 := (div_le_one hz).mpr mz
  have coeff {a b c : ℝ} (ma : m ≤ a) (mb : m ≤ b) (mc : m ≤ c)
      (ub : m/b ≤ 1) (uc : m/c ≤ 1) :
      2*(m*(1/a+1/b+1/c)-2) ≤ b/a+c/a := by
    have ha := lt_of_lt_of_le hm ma
    have eb := div_le_div_of_nonneg_right mb ha.le
    have ec := div_le_div_of_nonneg_right mc ha.le
    simp only [div_eq_mul_inv, one_mul] at ub uc eb ec ⊢
    linarith only [ub,uc,eb,ec]
  rcases le_total 0 (m*(1/x+1/y+1/z)-2) with h|h
  · linarith only [mul_le_mul_of_nonneg_left sum h,
      mul_le_mul_of_nonneg_right (coeff mx my mz ay az) hu,
      mul_le_mul_of_nonneg_right (coeff my mx mz ax az) hv,
      mul_le_mul_of_nonneg_right (coeff mz mx my ax ay) hw]
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h) hD) (by positivity)

set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem nest_rows {x y z m D a b c u v w r s t : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hm : 0 < m)
    (mx : m ≤ x) (my : m ≤ y) (mz : m ≤ z)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hD : D = u+v+w+r+s+t)
    (ha : 123.36*D < a+w+s)
    (hb : 123.36*D < b+u+t)
    (hc : 123.36*D < c+v+r) :
    0.0128*(2*123.36*m*(1/x+1/y+1/z)-3)*D <
    0.0128*m*(2*(a/x+b/y+c/z) - (u/x+v/x+w/y+r/y+s/z+t/z)) := by
  have row {n : ℝ} (hn : 0 < n) (mn : m ≤ n) (A I E : ℝ)
      (hI : 0 ≤ I) (hE : 0 ≤ E) (hA : 123.36*D < A + E) :
      2*123.36*D*(m/n) - (2*E+I) < (m/n)*(2*A-I) := by
    have hup : m/n ≤ 1 := (div_le_one hn).mpr mn
    linarith only [mul_lt_mul_of_pos_left hA (div_pos hm hn),
      mul_le_mul_of_nonneg_right hup (show 0 ≤ 2*E+I by positivity)]
  rw [add_assoc] at ha hb hc
  have ra := row hx mx a (u+v) (w+s) (add_nonneg hu hv) (add_nonneg hw hs) ha
  have rb := row hy my b (w+r) (u+t) (add_nonneg hw hr) (add_nonneg hu ht) hb
  have rc := row hz mz c (s+t) (v+r) (add_nonneg hs ht) (add_nonneg hv hr) hc
  simp only [div_eq_mul_inv, one_mul] at ra rb rc ⊢
  linarith only [ra,rb,rc,hD]

set_option maxHeartbeats 3500000

private theorem nest_arithmetic {x y z m D a b c u v w r s t : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hm : 0 < m)
    (mx : m ≤ x) (my : m ≤ y) (mz : m ≤ z)
    (me : m = x ∨ m = y ∨ m = z)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hD : D = u+v+w+r+s+t)
    (ha : 123.36*D < a+w+s) (hb : 123.36*D < b+u+t) (hc : 123.36*D < c+v+r)
    (gain : 0.89*(m*(1/x+1/y+1/z)-2)*D ≤
      (y/x+z/x)*(a+w+s-123.36*D) + (x/y+z/y)*(b+u+t-123.36*D) +
      (x/z+y/z)*(c+v+r-123.36*D))
    (agg : z*(a/x-13*(u/x))+y*(a/x-13*(v/x))+z*(b/y-13*(w/y))+
            x*(b/y-13*(r/y))+y*(c/z-13*(s/z))+x*(c/z-13*(t/z))+
      0.0128*m*(2*(a/x+b/y+c/z)-(u/x+v/x+w/y+r/y+s/z+t/z))
      ≤ 734.8*D) : False := by
  have pert := nest_rows hx hy hz hm mx my mz hu hv hw hr hs ht hD ha hb hc
  have hu' := mul_le_mul_of_nonneg_right (nest_cost hx hy hz me) hu
  have hv' := mul_le_mul_of_nonneg_right (nest_cost hx hz hy (by tauto : m = x ∨ m = z ∨ m = y)) hv
  have hw' := mul_le_mul_of_nonneg_right (nest_cost hy hx hz (by tauto : m = y ∨ m = x ∨ m = z)) hw
  have hr' := mul_le_mul_of_nonneg_right (nest_cost hy hz hx (by tauto : m = y ∨ m = z ∨ m = x)) hr
  have hs' := mul_le_mul_of_nonneg_right (nest_cost hz hx hy (by tauto : m = z ∨ m = x ∨ m = y)) hs
  have ht' := mul_le_mul_of_nonneg_right (nest_cost hz hy hx (by tauto : m = z ∨ m = y ∨ m = x)) ht
  subst D
  simp only [div_eq_mul_inv,one_mul] at gain agg pert hu' hv' hw' hr' hs' ht'
  linarith only [gain,agg,pert,hu',hv',hw',hr',hs',ht']

private theorem nest_floor {x D a e u : ℝ} (hx : 0 < x) (hd : 0 ≤ D)
    (hd' : e+u ≤ D) (he : 0 ≤ e) (ha : 123.36*D < a+e) :
    110.3*D*(1/x) ≤ a/x-13*(u/x) := by
  have hl : 110.3*D ≤ a-13*u := by linarith only [hd,hd',he,ha]
  simp only [div_eq_mul_inv,one_mul]
  linarith only [mul_le_mul_of_nonneg_right hl (inv_pos.mpr hx).le]

private theorem nest_from_pair {D x y t H a b u v : ℝ}
    (hH : 0 ≤ H)
    (left : 110.3*D*(1/x) ≤ a) (right : 110.3*D*(1/y) ≤ b)
    (hpair : a+b ≤ 734.8*t) (hT : H*t ≤ u+v) :
    H*(110.3*D*(1/x+1/y)) ≤ 734.8*(u+v) := by
  have h : 110.3*D*(1/x+1/y) ≤ 734.8*t := by linarith only [left,right,hpair]
  linarith only [mul_le_mul_of_nonneg_left h hH,hT]

private theorem nest_linear {x y z D a b c p q l m u v w r s t : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hD : D = u+v+w+r+s+t)
    (ha : 123.36*D < a+w+s) (hb : 123.36*D < b+u+t) (hc : 123.36*D < c+v+r)
    (amax : a ≤ 2*x) (bmax : b ≤ 2*y) (cmax : c ≤ 2*z)
    (mx : m ≤ x) (my : m ≤ y) (mz : m ≤ z) (hm : 0 < m) (me : m=x ∨ m=y ∨ m=z)
    (pq : (a/x-13*(u/x))+(b/y-13*(w/y)) ≤ 734.8*p)
    (pl : (a/x-13*(v/x))+(c/z-13*(s/z)) ≤ 734.8*q)
    (ql : (b/y-13*(r/y))+(c/z-13*(t/z)) ≤ 734.8*l)
    (tp : (x+y+z-123.36*D)*p ≤ (a+w+s-123.36*D)+(b+u+t-123.36*D))
    (tq : (x+y+z-123.36*D)*q ≤ (a+w+s-123.36*D)+(c+v+r-123.36*D))
    (tl : (x+y+z-123.36*D)*l ≤ (b+u+t-123.36*D)+(c+v+r-123.36*D))
    (agg : z*(a/x-13*(u/x))+y*(a/x-13*(v/x))+z*(b/y-13*(w/y))+
            x*(b/y-13*(r/y))+y*(c/z-13*(s/z))+x*(c/z-13*(t/z))+
      0.0128*m*(2*(a/x+b/y+c/z)-(u/x+v/x+w/y+r/y+s/z+t/z))
      ≤ 734.8*D) : False := by
  have hd : 0 ≤ D := by linarith only [hD,hu,hv,hw,hr,hs,ht]
  have hh : 0.33*(x+y+z) ≤ x+y+z-123.36*D := by
    linarith only [ha,hb,hc,amax,bmax,cmax,hD,hd]
  have h0 : 0 ≤ x+y+z-123.36*D := by linarith only [hh,hx,hy,hz]
  have ea : 0 ≤ w+s := add_nonneg hw hs
  have eb : 0 ≤ u+t := add_nonneg hu ht
  have ec : 0 ≤ v+r := add_nonneg hv hr
  refine nest_arithmetic hx hy hz hm mx my mz me hu hv hw hr hs ht hD ha hb hc ?_ agg
  refine nest_gain hx hy hz hm mx my mz hd hh (sub_nonneg.mpr ha.le)
    (sub_nonneg.mpr hb.le) (sub_nonneg.mpr hc.le) ?_ ?_ ?_
  · exact nest_from_pair h0
      (nest_floor hx hd (by linarith only [hD,hv,hr,ht]) ea (by simpa only [add_assoc] using ha))
      (nest_floor hy hd (by linarith only [hD,hv,hr,hs]) eb (by simpa only [add_assoc] using hb)) pq tp
  · exact nest_from_pair h0
      (nest_floor hx hd (by linarith only [hD,hu,hr,ht]) ea (by simpa only [add_assoc] using ha))
      (nest_floor hz hd (by linarith only [hD,hu,hw,ht]) ec (by simpa only [add_assoc] using hc)) pl tq
  · exact nest_from_pair h0
      (nest_floor hy hd (by linarith only [hD,hv,hw,hs]) eb (by simpa only [add_assoc] using hb))
      (nest_floor hz hd (by linarith only [hD,hu,hw,hs]) ec (by simpa only [add_assoc] using hc)) ql tl


set_option maxHeartbeats 4000000

private theorem nest_row {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : (E →L[ℝ] ℝ) → ℝ)
    (lower : ∀ (U : E →L[ℝ] ℝ) (X : E), ‖X‖ = 1 → U X-12 ≤ P U)
    (inner : ∀ U V : E →L[ℝ] ℝ,
      3*(P ((1/3:ℝ) • ((4:ℝ) • U-V)) + P ((1/3:ℝ) • ((4:ℝ) • V-U))) +
        (2*778.25)*P ((1/2:ℝ) • (U+V)) ≤ 781.25*(P U+P V))
    (f g h : E →L[ℝ] ℝ) (X Y Z : E)
    (hx : ‖X‖ = 1) (hy : ‖Y‖ = 1) (hz : ‖Z‖ = 1) :
    778.25*((13*g X-f X-12)+(13*h X-f X-12)) +
      (52*g Z-13*h Z-3*f Z-36) + (52*h Y-13*g Y-3*f Y-36) ≤
       781.25*(P ((13:ℝ) • g-f)+P ((13:ℝ) • h-f)) := by
  let U := (13:ℝ) • g-f
  let V := (13:ℝ) • h-f
  have a := lower ((1/3:ℝ) • ((4:ℝ) • U-V)) Z hz
  have b := lower ((1/3:ℝ) • ((4:ℝ) • V-U)) Y hy
  have c := lower ((1/2:ℝ) • (U+V)) X hx
  change 1/3*(4*(13*g Z-f Z)-(13*h Z-f Z))-12 ≤ _ at a
  change 1/3*(4*(13*h Y-f Y)-(13*g Y-f Y))-12 ≤ _ at b
  change 1/2*(13*g X-f X+(13*h X-f X))-12 ≤ _ at c
  linarith only [a,b,c,inner U V]

private theorem nested_transfer (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : (E →L[ℝ] ℝ) → ℝ)
    (lower : ∀ (U : E →L[ℝ] ℝ) (X : E), ‖X‖ = 1 → U X-12 ≤ P U)
    (inner : ∀ U V : E →L[ℝ] ℝ,
      3*(P ((1/3:ℝ) • ((4:ℝ) • U-V)) + P ((1/3:ℝ) • ((4:ℝ) • V-U))) +
        (2*778.25)*P ((1/2:ℝ) • (U+V)) ≤ 781.25*(P U+P V))
    (binary : ∀ F G : E →L[ℝ] ℝ, ‖F‖ = 1 → ‖G‖ = 1 →
       P ((13:ℝ) • G-F) + P ((13:ℝ) • F-G) ≤ 734.8*(2-‖F+G‖)) (A B C : E) :
    ‖A‖+‖B‖+‖C‖-‖A+B+C‖ ≤
      123.36*((‖A‖+‖B‖-‖A+B‖)+(‖A‖+‖C‖-‖A+C‖)+(‖B‖+‖C‖-‖B+C‖)) := by
  by_cases hA : A = 0
  · simp only [hA,norm_zero,zero_add,sub_self]
    linarith only [norm_add_le B C]
  by_cases hB : B = 0
  · simp only [hB,norm_zero,zero_add,add_zero,sub_self]
    linarith only [norm_add_le A C]
  by_cases hC : C = 0
  · simp only [hC,norm_zero,add_zero,sub_self]
    linarith only [norm_add_le A B]
  have : Nontrivial E := ⟨A,0,hA⟩
  have hx := norm_pos_iff.mpr hA
  have hy := norm_pos_iff.mpr hB
  have hz := norm_pos_iff.mpr hC
  obtain ⟨F,hf,ef⟩ := exists_dual_vector' ℝ (B+C)
  obtain ⟨G,hg,eg⟩ := exists_dual_vector' ℝ (A+C)
  obtain ⟨J,hj,ej⟩ := exists_dual_vector' ℝ (A+B)
  change F (B+C) = ‖B+C‖ at ef
  change G (A+C) = ‖A+C‖ at eg
  change J (A+B) = ‖A+B‖ at ej
  rw [map_add] at ef eg ej
  let d (X : E) (f : E →L[ℝ] ℝ) := ‖X‖-f X
  let D := d A G+d A J+d B F+d B J+d C F+d C G
  let H := ‖A‖+‖B‖+‖C‖-123.36*D
  by_contra! bad
  have fail : ‖A+B+C‖ < H := by
    unfold H D d
    linarith only [bad,ef,eg,ej]
  have ev (f : E →L[ℝ] ℝ) (X : E) : f X ≤ ‖f‖*‖X‖ :=
    (le_abs_self _).trans (f.le_opNorm _)
  have nn (X : E) {f : E →L[ℝ] ℝ} (h : ‖f‖ = 1) : 0 ≤ d X f :=
    sub_nonneg.mpr (by simpa only [h,one_mul] using ev f X)
  have up (X : E) {f : E →L[ℝ] ℝ} (h : ‖f‖ = 1) : d X f ≤ 2*‖X‖ := by
    have l := (abs_le.mp (show |f X| ≤ ‖X‖ by
      simpa only [Real.norm_eq_abs,h,one_mul] using f.le_opNorm X)).1
    unfold d
    linarith only [l]
  have high {f : E →L[ℝ] ℝ} (h : ‖f‖ = 1) :
      123.36*D < d A f+d B f+d C f := by
    have e := ev f (A+B+C)
    rw [h,one_mul,map_add,map_add] at e
    unfold H at fail
    unfold d
    linarith only [fail,e]
  have tot (f g : E →L[ℝ] ℝ) :
      H*(2-‖f+g‖) ≤ (d A f+d B f+d C f-123.36*D)+(d A g+d B g+d C g-123.36*D) := by
    have e : f (A+B+C)+g (A+B+C) ≤ ‖f+g‖*H :=
      (ev (f+g) _).trans (mul_le_mul_of_nonneg_left fail.le (norm_nonneg _))
    rw [map_add,map_add,map_add,map_add] at e
    unfold H at e ⊢
    unfold d
    linarith only [e]
  let m := min ‖A‖ (min ‖B‖ ‖C‖)
  have hm : 0 < m := lt_min hx (lt_min hy hz)
  have mx : m ≤ ‖A‖ := min_le_left _ _
  have my : m ≤ ‖B‖ := (min_le_right _ _).trans (min_le_left _ _)
  have mz : m ≤ ‖C‖ := (min_le_right _ _).trans (min_le_right _ _)
  have me : m=‖A‖ ∨ m=‖B‖ ∨ m=‖C‖ := by
    rcases min_choice ‖A‖ (min ‖B‖ ‖C‖) with l|l
    · exact .inl l
    · exact .inr ((min_choice ‖B‖ ‖C‖).imp (l.trans ·) (l.trans ·))
  let unit (X : E) := ‖X‖⁻¹ • X
  have pn {X : E} (p : 0 < ‖X‖) : ‖unit X‖ = 1 := by
    unfold unit
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),inv_mul_cancel₀ p.ne']
  let R (f g : E →L[ℝ] ℝ) := P ((13:ℝ) • g-f)
  have de (f : E →L[ℝ] ℝ) {X : E} (p : 0 < ‖X‖) :
      f (unit X) = 1 - d X f/‖X‖ := by
    unfold d unit
    rw [map_smul,smul_eq_mul]
    field_simp
    ring
  have low (f g : E →L[ℝ] ℝ) {X : E} (p : 0 < ‖X‖) :
      d X f/‖X‖-13*(d X g/‖X‖) ≤ R f g := by
    have l : 13*g (unit X)-f (unit X)-12 ≤ R f g := lower ((13:ℝ) • g-f) _ (pn p)
    rw [de f p,de g p] at l
    linarith only [l]
  have edge (f g : E →L[ℝ] ℝ) (p : ‖f‖=1) (q : ‖g‖=1) (X : E) :
      ‖X‖*(R f g+R g f) ≤ 734.8*(d X f+d X g) := by
    have a : f X+g X ≤ ‖f+g‖*‖X‖ := ev (f+g) X
    have b : R f g + R g f ≤ 734.8*(2-‖f+g‖) := binary f g p q
    unfold d
    linarith only [a,mul_le_mul_of_nonneg_left b (norm_nonneg X)]
  refine nest_linear hx hy hz (nn A hg) (nn A hj) (nn B hf) (nn B hj) (nn C hf)
    (nn C hg) (D := D) rfl (high hf) (by linarith only [high hg])
    (by linarith only [high hj]) (up A hf) (up B hg) (up C hj) mx my mz hm me
    (p := 2-‖F+G‖) (q := 2-‖F+J‖) (l := 2-‖G+J‖) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (add_le_add (low F G hx) (low G F hy)).trans (binary F G hf hg)
  · exact (add_le_add (low F J hx) (low J F hz)).trans (binary F J hf hj)
  · exact (add_le_add (low G J hy) (low J G hz)).trans (binary G J hg hj)
  · change H*_ ≤ _
    linarith only [tot F G]
  · change H*_ ≤ _
    linarith only [tot F J]
  · change H*_ ≤ _
    linarith only [tot G J]
  · have ra := nest_row P lower inner F G J (unit A) (unit B) (unit C) (pn hx) (pn hy) (pn hz)
    have rb := nest_row P lower inner G F J (unit B) (unit A) (unit C) (pn hy) (pn hx) (pn hz)
    have rc := nest_row P lower inner J F G (unit C) (unit A) (unit B) (pn hz) (pn hx) (pn hy)
    simp only [de G hx,de J hx,de F hy,de J hy,de F hz,de G hz,de F hx,de G hy,de J hz] at ra rb rc
    have gain :
        (d A F/‖A‖-13*(d A G/‖A‖))+(d A F/‖A‖-13*(d A J/‖A‖))+
        (d B G/‖B‖-13*(d B F/‖B‖))+(d B G/‖B‖-13*(d B J/‖B‖))+
        (d C J/‖C‖-13*(d C F/‖C‖))+(d C J/‖C‖-13*(d C G/‖C‖))+
        0.0128*(2*(d A F/‖A‖+d B G/‖B‖+d C J/‖C‖)-
          (d A G/‖A‖+d A J/‖A‖+d B F/‖B‖+d B J/‖B‖+d C F/‖C‖+d C G/‖C‖))
        ≤ R F G + R F J + R G F + R G J + R J F + R J G := by
      unfold R
      linarith only [ra,rb,rc]
    unfold D
    linarith only [mul_le_mul_of_nonneg_left gain hm.le,
      mul_le_mul_of_nonneg_left (low F G hx) (sub_nonneg.mpr mz),
      mul_le_mul_of_nonneg_left (low F J hx) (sub_nonneg.mpr my),
      mul_le_mul_of_nonneg_left (low G F hy) (sub_nonneg.mpr mz),
      mul_le_mul_of_nonneg_left (low G J hy) (sub_nonneg.mpr mx),
      mul_le_mul_of_nonneg_left (low J F hz) (sub_nonneg.mpr my),
      mul_le_mul_of_nonneg_left (low J G hz) (sub_nonneg.mpr mx),
      edge F G hf hg C,edge F J hf hj B,edge G J hg hj A]


set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem four_root_lo {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x)
    (h : a^255 ≤ x) : a ≤ x^(1/255:ℝ) := by
  apply (pow_le_pow_iff_left₀ ha (Real.rpow_nonneg hx _) (show (255:ℕ) ≠ 0 by decide)).mp
  rw [← Real.rpow_mul_natCast hx]
  norm_num
  exact h

private theorem four_root_hi {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x)
    (h : x ≤ a^255) : x^(1/255:ℝ) ≤ a := by
  apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hx _) ha (show (255:ℕ) ≠ 0 by decide)).mp
  rw [← Real.rpow_mul_natCast hx]
  norm_num
  exact h

private theorem four_three_lo : (1.00431757748 : ℝ) ≤ (3:ℝ)^(1/255:ℝ) := by
  apply four_root_lo <;> norm_num

private theorem four_root : (781.45 : ℝ) ≤ 778.1*(3:ℝ)^(1/255:ℝ) := by
  linarith only [four_three_lo]

private theorem four_q_split {x : ℝ} (h : 0 < x) :
    x^(256/255:ℝ) = x^(1/255:ℝ) * x := by
  rw [show (256/255 : ℝ) = 1/255+1 by norm_num, Real.rpow_add_one h.ne']

-- Rational bounds for the slopes on [0, 1/4]. Only the short interval
-- [0.0362, 0.038] needs a positive upper bound, paid by the slack at its left end.
private theorem four_near_numeric :
    let e := (1/255 : ℝ)
    let D := (3:ℝ)^(256/255:ℝ) + 781.45
    let R := (781.45:ℝ)*(1/2:ℝ)^e
    let a := (0.0362:ℝ)
    let b := (0.038:ℝ)
    let h := fun z : ℝ => (4-z)^e + 4*(1-4*z)^e
    0 ≤ R-D*a^e-h 0 ∧
    R*(1+e*a)-D*a^e-h b ≤ 0.12 ∧
    R*(1+e*b)-D*b^e-h 0.05 ≤ 0 ∧
    R*(1+e*0.05)-D*(0.05:ℝ)^e-h 0.20 ≤ 0 ∧
    R*(1+e*0.20)-D*(0.20:ℝ)^e-h 0.25 ≤ 0 ∧
    (4-a)^(256/255:ℝ)+(1-4*a)^(256/255:ℝ)-D*(1+a^(256/255:ℝ))+
       R*(1+a)^(256/255:ℝ) ≤ -0.00030 := by
  intro e D R a b h
  have e3hi : (3:ℝ)^e ≤ 1.00431757749 := by
    apply four_root_hi <;> norm_num
  have dlo : 1.00431757748*3 + 781.45 ≤ D := by
    dsimp only [D]
    rw [four_q_split (by norm_num)]
    linarith only [four_three_lo]
  have dhi : D ≤ 1.00431757749*3 + 781.45 := by
    dsimp only [D]
    rw [four_q_split (by norm_num)]
    linarith only [e3hi]
  have hlo : (0.99728546678:ℝ) ≤ (1/2:ℝ)^e := by
    apply four_root_lo <;> norm_num
  have hhi : (1/2:ℝ)^e ≤ 0.99728546679 := by
    apply four_root_hi <;> norm_num
  have rlo : 781.45*0.99728546678 ≤ R := by
    dsimp only [R]
    linarith only [hlo]
  have rhi : R ≤ 781.45*0.99728546679 := by
    dsimp only [R]
    linarith only [hhi]
  have alo : (0.98706982759:ℝ) ≤ a^e := by
    apply four_root_lo <;> norm_num [a]
  have ahi : a^e ≤ (0.98706982760:ℝ) := by
    apply four_root_hi <;> norm_num [a]
  have ha : 0 < a := by norm_num [a]
  have hb : 0 < b := by norm_num [b]
  have dpos : 0 ≤ D := le_trans (by norm_num) dlo
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have upper : (4:ℝ)^e ≤ 1.00545125278 := by
      apply four_root_hi <;> norm_num
    simp only [h, sub_zero, mul_zero, Real.one_rpow]
    have md := mul_le_mul dhi ahi (by positivity) (by norm_num)
    dsimp only [a,e] at upper md ⊢
    linarith only [rlo, upper, md]
  · have h₁ : (1.00541361643:ℝ) ≤ (4-b)^e := by
      apply four_root_lo <;> norm_num [b]
    have h₂ : (0.99935364175:ℝ) ≤ (1-4*b)^e := by
      apply four_root_lo <;> norm_num [b]
    dsimp only [h]
    have mr := mul_le_mul_of_nonneg_right rhi (show 0 ≤ 1+e*a by unfold e; positivity)
    have md := mul_le_mul dlo alo (by norm_num) dpos
    dsimp only [a,e] at mr md h₁ h₂ ⊢
    linarith only [mr,md,h₁,h₂]
  · have h₁ : (1.00540165653:ℝ) ≤ (4-0.05:ℝ)^e := by
      apply four_root_lo <;> norm_num
    have h₂ : (0.99912531001:ℝ) ≤ (1-4*0.05:ℝ)^e := by
      apply four_root_lo <;> norm_num
    have bl : (0.98725768694:ℝ) ≤ b^e := by
      apply four_root_lo <;> norm_num [b]
    dsimp only [h]
    have mr := mul_le_mul_of_nonneg_right rhi (show 0 ≤ 1+e*b by unfold e; positivity)
    have md := mul_le_mul dlo bl (by norm_num) dpos
    dsimp only [b,e] at mr md h₁ h₂ ⊢
    linarith only [mr,md,h₁,h₂]
  · have h₁ : (1.00524902642:ℝ) ≤ (4-0.20:ℝ)^e := by
      apply four_root_lo <;> norm_num
    have h₂ : (0.99370835458:ℝ) ≤ (1-4*0.20:ℝ)^e := by
      apply four_root_lo <;> norm_num
    have ll : (0.98832076825:ℝ) ≤ (0.05:ℝ)^e := by
      apply four_root_lo <;> norm_num
    dsimp only [h]
    have mr := mul_le_mul_of_nonneg_right rhi (show 0 ≤ 1+e*0.05 by norm_num [e])
    have md := mul_le_mul dlo ll (by norm_num) dpos
    dsimp only [e] at mr md h₁ h₂ ⊢
    linarith only [mr,md,h₁,h₂]
  · have h₁ : (1.00519681306:ℝ) ≤ (4-0.25:ℝ)^e := by
      apply four_root_lo <;> norm_num
    have h₂ : (0:ℝ) ≤ (1-4*0.25:ℝ)^e :=
      Real.rpow_nonneg (by norm_num) _
    have ll : (0.99370835458:ℝ) ≤ (0.20:ℝ)^e := by
      apply four_root_lo <;> norm_num
    dsimp only [h]
    have mr := mul_le_mul_of_nonneg_right rhi (show 0 ≤ 1+e*0.20 by norm_num [e])
    have md := mul_le_mul dlo ll (by norm_num) dpos
    dsimp only [e] at mr md h₁ h₂ ⊢
    linarith only [mr,md,h₁,h₂]
  · have hu : (4-a)^e ≤ 1.00541540731 := by
      apply four_root_hi <;> norm_num [a]
    have hv : (1-4*a)^e ≤ 0.99938677666 := by
      apply four_root_hi <;> norm_num [a]
    have hw : (1+a)^e ≤ 1.00013946140 := by
      apply four_root_hi <;> norm_num [a]
    have pa : 0 < 4-a := by norm_num [a]
    have pb : 0 < 1-4*a := by norm_num [a]
    have pc : 0 < 1+a := by positivity
    rw [four_q_split pa, four_q_split pb, four_q_split ha, four_q_split pc]
    have mu := mul_le_mul_of_nonneg_right hu pa.le
    have mv := mul_le_mul_of_nonneg_right hv pb.le
    have mr := mul_le_mul rhi (mul_le_mul_of_nonneg_right hw pc.le)
      (by positivity) (by norm_num)
    have md := mul_le_mul dlo (add_le_add (le_refl (1:ℝ))
      (mul_le_mul_of_nonneg_right alo ha.le)) (by positivity) dpos
    dsimp only [e,a] at mu mv mr md ⊢
    linarith only [mu,mv,mr,md]

private theorem four_near_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (256/255:ℝ)*x^(1/255:ℝ)*(y-x) ≤ y^(256/255:ℝ)-x^(256/255:ℝ) := by
  have h : Real.HolderConjugate 256 (256/255) :=
    Real.holderConjugate_iff.mpr (by norm_num)
  have b := Real.young_inequality_of_nonneg (Real.rpow_nonneg hx (1/255)) hy h
  rw [← Real.rpow_mul hx, show ((1/255:ℝ)*256) = 256/255 by norm_num] at b
  have c : x^(1/255:ℝ)*x = x^(256/255:ℝ) := by
    rw [← Real.rpow_add_one' hx (show ((1/255:ℝ)+1) ≠ 0 by norm_num)]
    norm_num
  linarith only [b,c]

private theorem four_near_root {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 0.25) :
    3*(1/255:ℝ)*(y-x) ≤ y^(1/255:ℝ)-x^(1/255:ℝ) := by
  have hy0 := hx.trans hxy
  have h : Real.HolderConjugate 255 (255/254) :=
    Real.holderConjugate_iff.mpr (by norm_num)
  have b := Real.young_inequality_of_nonneg (Real.rpow_nonneg hx (1/255))
    (Real.rpow_nonneg hy0 (254/255)) h
  rw [← Real.rpow_mul hx, ← Real.rpow_mul hy0,
    show (1/255:ℝ)*255=1 by norm_num, show (254/255:ℝ)*(255/254)=1 by norm_num,
    Real.rpow_one, Real.rpow_one] at b
  have c : y^(1/255:ℝ)*y^(254/255:ℝ) = y := by
    rw [← Real.rpow_add' hy0 (show (1/255:ℝ)+254/255 ≠ 0 by norm_num),
      show (1/255:ℝ)+254/255 = 1 by norm_num, Real.rpow_one]
  have m : y^(254/255:ℝ) ≤ 1/3 := by
    have l := rpow_one_add_le_one_add_mul_self (show -1 ≤ y-1 by linarith)
      (show (0:ℝ) ≤ 254/255 by norm_num) (by norm_num)
    rw [show 1+(y-1)=y by ring] at l
    linarith
  have pos := sub_nonneg.mpr (Real.rpow_le_rpow hx hxy (by norm_num : (0:ℝ) ≤ 1/255))
  linarith only [b,c,mul_le_mul_of_nonneg_left m pos]

-- Apply the tangent bound on three equal pieces. Together with the lower
-- bound on root increments this recovers the full linear correction in y - l.
private theorem four_near_increment {l x y : ℝ} (hl : 0 ≤ l) (hlx : l ≤ x)
    (hxy : x ≤ y) (hy : y ≤ 0.25) :
    (256/255:ℝ)*(l^(1/255:ℝ)+(1/255:ℝ)*(y-l))*(y-x) ≤
      y^(256/255:ℝ)-x^(256/255:ℝ) := by
  have hx := hl.trans hlx
  have hm : 0 ≤ (2*x+y)/3 := by linarith
  have hn : 0 ≤ (x+2*y)/3 := by linarith
  have r := four_near_root hl (show l ≤ (2*x+y)/3 by linarith) (by linarith)
  have s := four_near_root hl (show l ≤ (x+2*y)/3 by linarith) (by linarith)
  have t := Real.rpow_le_rpow hl hlx (show (0:ℝ) ≤ 1/255 by norm_num)
  have c : l^(1/255:ℝ)+(1/255:ℝ)*(y-l) ≤
      (x^(1/255:ℝ)+((2*x+y)/3)^(1/255:ℝ)+((x+2*y)/3)^(1/255:ℝ))/3 :=
    by linarith only [r,s,t,hlx]
  linarith only [four_near_tangent hx hm, four_near_tangent hm hn,
    four_near_tangent hn (hx.trans hxy), mul_le_mul_of_nonneg_right c (sub_nonneg.mpr hxy)]

private noncomputable def four_near_fun (D R z : ℝ) : ℝ :=
  (4-z)^(256/255:ℝ)+(1-4*z)^(256/255:ℝ)-D*(1+z^(256/255:ℝ))+
    R*(1+z)^(256/255:ℝ)

private theorem four_near_step {D R l r b x y : ℝ} (hR : 0 ≤ R) (hD : R ≤ D)
    (hl : 0 ≤ l) (hlx : l ≤ x) (hxy : x ≤ y) (hyr : y ≤ r) (hr : r ≤ 0.25)
    (hs : R*(1+(1/255:ℝ)*l)-D*l^(1/255:ℝ)-
      ((4-r)^(1/255:ℝ)+4*(1-4*r)^(1/255:ℝ)) ≤ b) :
    four_near_fun D R y ≤ four_near_fun D R x + (256/255:ℝ)*b*(y-x) := by
  have hx := hl.trans hlx
  have hy := hx.trans hxy
  have hem : (0:ℝ) ≤ 1/255 := by norm_num
  have h1 := four_near_tangent (show 0 ≤ 4-y by linarith) (show 0 ≤ 4-x by linarith)
  have h2 := four_near_tangent (show 0 ≤ 1-4*y by linarith) (show 0 ≤ 1-4*x by linarith)
  have t1 := Real.rpow_le_rpow (show 0 ≤ 4-r by linarith)
    (show 4-r ≤ 4-y by linarith) hem
  have t2 := Real.rpow_le_rpow (show 0 ≤ 1-4*r by linarith)
    (show 1-4*r ≤ 1-4*y by linarith) hem
  have h3 := four_near_tangent (show 0 ≤ 1+y by linarith) (show 0 ≤ 1+x by linarith)
  have t3 := rpow_one_add_le_one_add_mul_self (show -1 ≤ y by linarith) hem (by norm_num)
  have bound : R*(1+y)^(1/255:ℝ)-D*(l^(1/255:ℝ)+(1/255:ℝ)*(y-l))-
      ((4-y)^(1/255:ℝ)+4*(1-4*y)^(1/255:ℝ)) ≤ b := by
    linarith only [t1,t2,hs,mul_le_mul_of_nonneg_left t3 hR,
      mul_le_mul_of_nonneg_right hD (sub_nonneg.mpr (hlx.trans hxy))]
  unfold four_near_fun
  linarith only [h1,h2,mul_le_mul_of_nonneg_left h3 hR,
    mul_le_mul_of_nonneg_left (four_near_increment hl hlx hxy (hyr.trans hr)) (hR.trans hD),
    mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr hxy)]

private theorem four_near_before {D R a x : ℝ} (hR : 0 ≤ R) (hD : R ≤ D)
    (hx : 0 ≤ x) (hxa : x ≤ a) (ha : a ≤ 0.25)
    (hs : 0 ≤ R-D*a^(1/255:ℝ)-
      ((4-(0:ℝ))^(1/255:ℝ)+4*(1-4*(0:ℝ))^(1/255:ℝ))) :
    four_near_fun D R x ≤ four_near_fun D R a := by
  have ha0 := hx.trans hxa
  have hem : (0:ℝ) ≤ 1/255 := by norm_num
  have h1 := four_near_tangent (show 0 ≤ 4-x by linarith) (show 0 ≤ 4-a by linarith)
  have h2 := four_near_tangent (show 0 ≤ 1-4*x by linarith) (show 0 ≤ 1-4*a by linarith)
  have t1 := Real.rpow_le_rpow (show 0 ≤ 4-x by linarith)
    (show 4-x ≤ 4-0 by linarith) hem
  have t2 := Real.rpow_le_rpow (show 0 ≤ 1-4*x by linarith)
    (show 1-4*x ≤ 1-4*0 by linarith) hem
  have h3 := four_near_tangent (show 0 ≤ 1+x by linarith) (show 0 ≤ 1+a by linarith)
  have t3 := Real.one_le_rpow (show 1 ≤ 1+x by linarith) hem
  have bound : 0 ≤ R*(1+x)^(1/255:ℝ)-D*a^(1/255:ℝ)-
      ((4-x)^(1/255:ℝ)+4*(1-4*x)^(1/255:ℝ)) := by
    linarith only [t1,t2,hs,mul_le_mul_of_nonneg_left t3 hR]
  unfold four_near_fun
  linarith only [h1,h2,mul_le_mul_of_nonneg_left h3 hR,
    mul_le_mul_of_nonneg_left (four_near_tangent ha0 hx) (hR.trans hD),
    mul_nonneg bound (sub_nonneg.mpr hxa)]

private theorem four_near (z : ℝ) (h : 0 ≤ z) (k : z ≤ 0.25) :
    (4-z)^(256/255:ℝ) + |1-4*z|^(256/255:ℝ) -
      (3^(256/255:ℝ)+781.45)*(1+|z|^(256/255:ℝ)) +
      781.45*(1+z)*(((1+z)/2)^(1/255:ℝ)) ≤ 0 := by
  let D := (3:ℝ)^(256/255:ℝ) + 781.45
  let R := (781.45:ℝ)*(1/2:ℝ)^(1/255:ℝ)
  have hR : 0 ≤ R := by unfold R; positivity
  have hD : R ≤ D := by
    have s := Real.rpow_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      (by norm_num : (0:ℝ) ≤ 1/255)
    unfold D R
    linarith only [s, Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 3) (256/255)]
  have hz : 0 < 1+z := by linarith
  have he : 781.45*(1+z)*(((1+z)/2)^(1/255:ℝ)) = R*(1+z)^(256/255:ℝ) := by
    rw [show (1+z)/2 = 1/2*(1+z) by ring,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) hz.le,
      show (256/255:ℝ) = 1/255+1 by norm_num, Real.rpow_add_one hz.ne']
    unfold R
    ring
  rw [abs_of_nonneg h, abs_of_nonneg (show 0 ≤ 1-4*z by linarith), he]
  change four_near_fun D R z ≤ 0
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := four_near_numeric
  have low : four_near_fun D R 0.0362 ≤ -0.00030 := h₅
  have tiny (x : ℝ) (hx : 0.0362 ≤ x) (hx' : x ≤ 0.038) :
      four_near_fun D R x ≤ 0 := by
    have t := four_near_step hR hD (by norm_num : (0:ℝ) ≤ 0.0362) le_rfl hx hx'
      (by norm_num) h₁
    linarith only [t,low,hx']
  have small (x : ℝ) (hx : 0.038 ≤ x) (hx' : x ≤ 0.05) :
      four_near_fun D R x ≤ 0 := by
    have t := four_near_step hR hD (by norm_num : (0:ℝ) ≤ 0.038) le_rfl hx hx'
      (by norm_num) h₂
    exact t.trans (add_nonpos (tiny 0.038 (by norm_num) le_rfl) (by simp))
  have middle (x : ℝ) (hx : 0.05 ≤ x) (hx' : x ≤ 0.20) :
      four_near_fun D R x ≤ 0 := by
    have t := four_near_step hR hD (by norm_num : (0:ℝ) ≤ 0.05) le_rfl hx hx'
      (by norm_num) h₃
    exact t.trans (add_nonpos (small 0.05 (by norm_num) le_rfl) (by simp))
  rcases le_total z 0.0362 with h₆|h₆
  · exact (four_near_before hR hD h h₆ (by norm_num) h₀).trans (low.trans (by norm_num))
  rcases le_total z 0.038 with h₇|h₇
  · exact tiny z h₆ h₇
  rcases le_total z 0.05 with h₈|h₈
  · exact small z h₇ h₈
  rcases le_total z 0.20 with h₉|h₉
  · exact middle z h₈ h₉
  have t := four_near_step hR hD (by norm_num : (0:ℝ) ≤ 0.20) le_rfl h₉ k le_rfl h₄
  exact t.trans (add_nonpos (middle 0.20 (by norm_num) le_rfl) (by simp))

private theorem four_far_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    y^(1/255:ℝ) ≤ x^(1/255:ℝ) + (1/255)*(x^(1/255:ℝ)/x)*(y-x) := by
  have h := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ y/x-1 by linarith only [div_nonneg hy hx.le])
    (show (0:ℝ) ≤ 1/255 by norm_num) (by norm_num)
  rw [add_sub_cancel,Real.div_rpow hy hx.le] at h
  have u := (div_le_iff₀ (Real.rpow_pos_of_pos hx _)).mp h
  refine u.trans (le_of_eq ?_)
  rw [div_eq_mul_inv y x,div_eq_mul_inv (x^(1/255:ℝ)) x]
  have w : x * x⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
  linarith only [congrArg (fun t => t*x^(1/255:ℝ)) w]

private theorem four_far_q_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    (256/255)*x^(1/255:ℝ)*(x-y) ≥ x^(256/255:ℝ)-y^(256/255:ℝ) := by
  have h := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ y/x-1 by linarith only [div_nonneg hy hx.le])
    (show (1:ℝ) ≤ 256/255 by norm_num)
  rw [add_sub_cancel,Real.div_rpow hy hx.le] at h
  have u := (le_div_iff₀ (Real.rpow_pos_of_pos hx _)).mp h
  have w : x^(256/255:ℝ) = x^(1/255:ℝ)*x := by
    rw [show (256/255:ℝ) = 1/255+1 by norm_num,Real.rpow_add hx,Real.rpow_one]
  rw [w] at u ⊢
  linarith only [u,congrArg (fun z => z*x^(1/255:ℝ)) (div_mul_cancel₀ y hx.ne')]

private theorem four_far_lip {x y : ℝ}
    (hx : 0.25 ≤ x) (hx' : x ≤ 1) (hy : x ≤ y) :
    y^(1/255:ℝ)-x^(1/255:ℝ) ≤ (4/255)*(y-x) := by
  have hp : 0 < x := by linarith
  have bound : x^(1/255:ℝ)/x ≤ 4 := by
    rw [div_le_iff₀ hp]
    linarith only [hx,Real.rpow_le_one hp.le hx' (by norm_num : (0:ℝ) ≤ 1/255)]
  linarith only [four_far_tangent hp (hp.le.trans hy),
      mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr hy)]

private theorem four_far_gap (z : ℝ) (h : 0.25 ≤ z) (k : z ≤ 1) :
    (1/1020)*(1-z)^2 ≤ 1+z^(256/255:ℝ) - (1+z)*(((1+z)/2)^(1/255:ℝ)) := by
  let f : ℝ → ℝ := fun x => x^(256/255:ℝ) - (1/510)*x^2
  have df (x : ℝ) : HasDerivAt f ((256/255)*x^(1/255:ℝ) - (1/255)*x) x := by
    have d := (Real.hasDerivAt_rpow_const (x:=x)
      (Or.inr (by norm_num : (1:ℝ) ≤ 256/255))).sub
      ((hasDerivAt_pow 2 x).const_mul (1/510:ℝ))
    rw [show (256/255:ℝ)-1 = 1/255 by norm_num] at d
    convert! d using 1
    norm_num
    ring
  have co : ContinuousOn f (Set.Icc (0.25:ℝ) 1) :=
    (show Continuous f from continuous_iff_continuousAt.mpr (fun x => (df x).continuousAt)).continuousOn
  have mo : StrictMonoOn (deriv f) (interior (Set.Icc (0.25:ℝ) 1)) := by
    rw [interior_Icc]
    intro x hx y hy hxy
    rw [(df x).deriv,(df y).deriv]
    have xp : 0 < x := by linarith only [hx.1]
    have yp : 0 < y := xp.trans hxy
    have bd : 1 ≤ y^(1/255:ℝ)/y := by
      rw [le_div_iff₀ yp,one_mul]
      exact Real.self_le_rpow_of_le_one yp.le hy.2.le (by norm_num)
    linarith only [four_far_tangent yp xp.le,hxy,
      mul_le_mul_of_nonpos_right bd (sub_nonpos.mpr hxy.le)]
  have hc := (mo.strictConvexOn_of_deriv (convex_Icc _ _) co).convexOn
  have e := hc.2 (show (1:ℝ) ∈ Set.Icc (0.25:ℝ) 1 from ⟨by norm_num,le_rfl⟩)
    (show z ∈ Set.Icc (0.25:ℝ) 1 from ⟨h,k⟩)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul,f,Real.one_rpow] at e
  have w : ((1+z)/2)^(256/255:ℝ) = ((1+z)/2)^(1/255:ℝ)*((1+z)/2) := by
    rw [show (256/255:ℝ) = 1/255+1 by norm_num,
      Real.rpow_add (by linarith : 0 < (1+z)/2),Real.rpow_one]
  rw [show (1:ℝ)/2*1+1/2*z = (1+z)/2 by ring,w] at e
  linarith only [e]

private theorem four_far_upper {z u v : ℝ} (h : 0.25 ≤ z) (k : z ≤ 1)
    (hu : u = (4-z)/3) (hv : v = (4*z-1)/3) :
    u^(256/255:ℝ)+v^(256/255:ℝ)-(1+z^(256/255:ℝ)) ≤
    (6/255)*(1-z)^2 := by
  have up : 0 < u := by linarith only [hu,k]
  have vp : 0 ≤ v := by linarith only [hv,h]
  have zp : 0 < z := by linarith only [h]
  have vu : v ≤ u := by linarith only [hu,hv,k]
  have vz : v ≤ z := by linarith only [hv,k]
  have eq₁ : u-1 = (1-z)/3 := by linarith only [hu]
  have eq₂ : v-z = -((1-z)/3) := by linarith only [hv]
  have step : 0 ≤ (1-z)/3 := by linarith only [k]
  have first := four_far_q_tangent up (by norm_num : (0:ℝ) ≤ 1)
  rw [eq₁,Real.one_rpow] at first
  rcases le_total z (1/2) with case1|case2
  · have second : v^(256/255:ℝ)-z^(256/255:ℝ) ≤ -(1-z)/3*z^(1/255:ℝ) := by
      have w (x : ℝ) (hp : 0 ≤ x) : x^(256/255:ℝ) = x^(1/255:ℝ)*x := by
        rw [show (256/255:ℝ) = 1/255+1 by norm_num,Real.rpow_add' hp (by norm_num),Real.rpow_one]
      rw [w v vp,w z zp.le]
      linarith only [mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow vp vz (by norm_num : (0:ℝ) ≤ 1/255)) vp,
        congrArg (fun x => x*z^(1/255:ℝ)) eq₂]
    have small : (256/255)*u^(1/255:ℝ)-z^(1/255:ℝ) ≤ (18/255)*(1-z) := by
      linarith only [four_far_lip h k (show z ≤ u by linarith only [hu,k]),
        Real.rpow_le_one zp.le k (by norm_num : (0:ℝ) ≤ 1/255),case1,hu]
    linarith only [first,second,mul_le_mul_of_nonneg_right small step]
  · have heavy : 0.25 ≤ v := by linarith only [case2,hv]
    have second := four_far_q_tangent (show 0 < v by linarith only [heavy]) zp.le
    rw [eq₂] at second
    have large : (256/255)*(u^(1/255:ℝ)-v^(1/255:ℝ)) ≤ (18/255)*(1-z) := by
      linarith only [four_far_lip heavy (vz.trans k) vu,hu,hv,k]
    linarith only [first,second,mul_le_mul_of_nonneg_right large step]

private theorem four_far (z : ℝ) (h : 0.25 ≤ z) (k : z ≤ 1) :
    (4-z)^(256/255:ℝ) + |1-4*z|^(256/255:ℝ) -
    (3^(256/255:ℝ)+781.45)*(1+|z|^(256/255:ℝ)) +
    781.45*(1+z)*(((1+z)/2)^(1/255:ℝ)) ≤ 0 := by
  let u := (4-z)/3
  let v := (4*z-1)/3
  have hu : 0 ≤ u := by unfold u; linarith only [k]
  have hv : 0 ≤ v := by unfold v; linarith only [h]
  have p3 : 0 ≤ (3:ℝ)^(256/255:ℝ) := Real.rpow_nonneg (by norm_num) _
  have b3 : (3:ℝ)^(256/255:ℝ) ≤ 9 := by
    have b := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
      (by norm_num : (256/255:ℝ) ≤ 2)
    rw [Real.rpow_two] at b
    linarith only [b]
  have ub := four_far_upper h k (show u = (4-z)/3 from rfl) (show v = (4*z-1)/3 from rfl)
  rw [abs_of_nonneg (show 0 ≤ z by linarith only [h]),
    show |1-4*z| = 3*v by rw [abs_of_nonpos (by linarith only [h])]; unfold v; ring,
    show 4-z = 3*u by unfold u; ring,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hu,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hv]
  linarith only [mul_le_mul_of_nonneg_left ub p3,
    mul_le_mul_of_nonneg_right b3 (sq_nonneg (1-z)),four_far_gap z h k,sq_nonneg (1-z)]

private theorem four_negative (zero :
    (4:ℝ)^(256/255:ℝ)+1-(3^(256/255:ℝ)+781.45)+781.45*(1/2:ℝ)^(1/255:ℝ) ≤ 0)
    (z : ℝ) (h : -1 ≤ z) (k : z ≤ 0) :
    (4-z)^(256/255:ℝ) + |1-4*z|^(256/255:ℝ) -
      ((3:ℝ)^(256/255:ℝ)+781.45)*(1+|z|^(256/255:ℝ)) +
       781.45*(1+z)*(((1+z)/2)^(1/255:ℝ)) ≤ 0 := by
  let q := (256/255:ℝ)
  have h1 : ∀ a b : ℝ, 0 ≤ a → b = (1+z)*a+(-z)*5 →
      b^q ≤ a^q+(-z)*25 := by
    intro a b p e
    have H : b^q ≤ (1+z)*a^q+(-z)*(5:ℝ)^q := by
      rw [e]
      exact (convexOn_rpow (show 1 ≤ q by norm_num [q])).2 (show a ∈ Set.Ici (0:ℝ) from p)
        (show (5:ℝ) ∈ Set.Ici (0:ℝ) by exact (by norm_num : (0:ℝ) ≤ 5))
        (by linarith) (by linarith) (by ring)
    have U : (5:ℝ)^q ≤ 25 := by
      have t := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 5)
        (show q ≤ (2:ℝ) by norm_num [q])
      rw [Real.rpow_two] at t
      norm_num at t
      exact t
    linarith only [H,mul_le_mul_of_nonneg_left U (neg_nonneg.mpr k),
      mul_nonpos_of_nonpos_of_nonneg k (Real.rpow_nonneg p q)]
  have A := h1 4 (4-z) (by norm_num) (by ring)
  have B := h1 1 (1-4*z) (by norm_num) (by ring)
  rw [Real.one_rpow] at B
  have L : (1/2:ℝ) ≤ (1/2:ℝ)^(1/255:ℝ) := by
    have t := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 1/2)
      (by norm_num : (1/2:ℝ) ≤ 1) (by norm_num : (1/255:ℝ) ≤ 1)
    rwa [Real.rpow_one] at t
  have C := Real.rpow_le_rpow (by linarith : (0:ℝ) ≤ (1+z)/2)
    (by linarith : (1+z)/2 ≤ (1/2:ℝ)) (by norm_num : (0:ℝ) ≤ 1/255)
  have E : 0 ≤ ((3:ℝ)^q+781.45)*|z|^q := by positivity
  rw [abs_of_nonneg (show 0 ≤ 1-4*z by linarith)]
  unfold q at A B E
  linarith only [A,B,E,zero,k,mul_le_mul_of_nonneg_left C (by linarith : 0 ≤ 1+z),
    mul_le_mul_of_nonpos_left L k]

private theorem four_scale
    (base : ∀ z : ℝ, -1 ≤ z → z ≤ 1 →
      (4-z)^(256/255:ℝ) + |1-4*z|^(256/255:ℝ) -
      ((3:ℝ)^(256/255:ℝ)+781.45)*(1+|z|^(256/255:ℝ)) +
       781.45*(1+z)*(((1+z)/2)^(1/255:ℝ)) ≤ 0)
    (a b : ℝ) (large : |b| ≤ |a|) :
    |4*a-b|^(256/255:ℝ) + |4*b-a|^(256/255:ℝ) +
      (2*781.45)*|(a+b)/2|^(256/255:ℝ) ≤
      ((3:ℝ)^(256/255:ℝ)+781.45)*(|a|^(256/255:ℝ)+|b|^(256/255:ℝ)) := by
  by_cases ha : a=0
  · subst a
    have hb : b=0 := abs_nonpos_iff.mp (by simpa using large)
    subst b
    simp [Real.zero_rpow (by norm_num : (256/255:ℝ) ≠ 0)]
  let z := b/a
  have az : a*z=b := by unfold z; field_simp
  have range : |z| ≤ 1 := by
    rw [show z = b/a from rfl, abs_div]
    exact div_le_one_of_le₀ large (abs_nonneg _)
  obtain ⟨l,u⟩ := abs_le.mp range
  have e : 2*|(1+z)/2|^(256/255:ℝ) = (1+z)*(((1+z)/2)^(1/255:ℝ)) := by
    have p : 0 ≤ (1+z)/2 := by linarith
    rw [abs_of_nonneg p,show (256/255:ℝ) = 1/255+1 by norm_num,
      Real.rpow_add_of_nonneg p (by norm_num) (by norm_num), Real.rpow_one]
    ring
  have step : |4-z|^(256/255:ℝ)+|4*z-1|^(256/255:ℝ)+
      (2*781.45)*|(1+z)/2|^(256/255:ℝ) ≤
      ((3:ℝ)^(256/255:ℝ)+781.45)*(1+|z|^(256/255:ℝ)) := by
    rw [abs_of_nonneg (show 0 ≤ 4-z by linarith), abs_sub_comm (4*z)]
    linarith only [base z l u, e]
  rw [show 4*a-b=a*(4-z) by rw [mul_sub,az]; ring,
      show 4*b-a=a*(4*z-1) by linarith only [az],
      show (a+b)/2=a*((1+z)/2) by linarith only [az],
      show |b|^(256/255:ℝ)=|a*z|^(256/255:ℝ) by rw [az]]
  simp only [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  linarith only [mul_le_mul_of_nonneg_left step (Real.rpow_nonneg (abs_nonneg a) (256/255:ℝ))]

private theorem four_scalars (a b : ℝ) :
    |4*a-b|^(256/255:ℝ) + |4*b-a|^(256/255:ℝ) +
      (2*781.45)*|(a+b)/2|^(256/255:ℝ) ≤
      ((3:ℝ)^(256/255:ℝ)+781.45)*(|a|^(256/255:ℝ)+|b|^(256/255:ℝ)) := by
  have base (z : ℝ) (l : -1 ≤ z) (u : z ≤ 1) :
      (4-z)^(256/255:ℝ) + |1-4*z|^(256/255:ℝ) -
      ((3:ℝ)^(256/255:ℝ)+781.45)*(1+|z|^(256/255:ℝ)) +
       781.45*(1+z)*(((1+z)/2)^(1/255:ℝ)) ≤ 0 := by
    rcases le_total z 0 with h|h
    · apply four_negative _ z l h
      have hh := four_near 0 le_rfl (by norm_num)
      simpa only [sub_zero, mul_zero, abs_one, Real.one_rpow, abs_zero,
        Real.zero_rpow (by norm_num : (256/255:ℝ) ≠ 0), add_zero, mul_one] using hh
    rcases le_total z 0.25 with k|k
    · exact four_near z h k
    · exact four_far z k u
  rcases le_total |b| |a| with k|k
  · exact four_scale base a b k
  · rw [add_comm (|4*a-b|^(256/255:ℝ)), add_comm a b, add_comm (|a|^(256/255:ℝ))]
    exact four_scale base b a k


set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem thirteen_root_lo {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x)
    (h : a^255 ≤ x) : a ≤ x^(1/255:ℝ) := by
  apply (pow_le_pow_iff_left₀ ha (Real.rpow_nonneg hx _) (show (255:ℕ) ≠ 0 by decide)).mp
  rw [← Real.rpow_mul_natCast hx]
  norm_num
  exact h

private theorem thirteen_root_hi {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x)
    (h : x ≤ a^255) : x^(1/255:ℝ) ≤ a := by
  apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hx _) ha (show (255:ℕ) ≠ 0 by decide)).mp
  rw [← Real.rpow_mul_natCast hx]
  norm_num
  exact h

private theorem thirteen_twelve_lo : (1.00979236646 : ℝ) ≤ (12:ℝ)^(1/255:ℝ) := by
  apply thirteen_root_lo <;> norm_num

private theorem thirteen_root : (741.99 : ℝ) ≤ 734.8*(12:ℝ)^(1/255:ℝ) := by
  linarith only [thirteen_twelve_lo]

private theorem thirteen_q_split {x : ℝ} (h : 0 < x) :
    x^(256/255:ℝ) = x^(1/255:ℝ) * x := by
  rw [show (256/255 : ℝ) = 1/255+1 by norm_num, Real.rpow_add_one h.ne']

private theorem thirteen_numbers :
    let e := (1/255 : ℝ)
    let D := (12:ℝ)^(256/255:ℝ) + 741.99
    let R := (741.99:ℝ)*(1/2:ℝ)^e
    let a := (0.0000613:ℝ)
    let b := (0.0000615:ℝ)
    let h := fun z : ℝ => (13-z)^e + 13*(1-13*z)^e
    0 ≤ R-D*a^e-h 0 ∧
    R*(1+e*a)-D*a^e-h b ≤ 0.005 ∧
    R*(1+e*b)-D*b^e-h 0.002 ≤ 0 ∧
    R*(1+e*0.002)-D*(0.002:ℝ)^e-h 0.06 ≤ 0 ∧
    R*(1+e*0.06)-D*(0.06:ℝ)^e-h (1/13:ℝ) ≤ 0 ∧
    (13-a)^(256/255:ℝ)+(1-13*a)^(256/255:ℝ)-D*(1+a^(256/255:ℝ))+
       R*(1+a)^(256/255:ℝ) ≤ -0.000001 := by
  intro e D R a b h
  have e12hi : (12:ℝ)^e ≤ 1.00979236647 := by
    apply thirteen_root_hi <;> norm_num
  have dlo : 1.00979236646*12 + 741.99 ≤ D := by
    dsimp only [D]
    rw [thirteen_q_split (by norm_num)]
    linarith only [thirteen_twelve_lo]
  have dhi : D ≤ 1.00979236647*12 + 741.99 := by
    dsimp only [D]
    rw [thirteen_q_split (by norm_num)]
    linarith only [e12hi]
  have hlo : (0.99728546678:ℝ) ≤ (1/2:ℝ)^e := by
    apply thirteen_root_lo <;> norm_num
  have hhi : (1/2:ℝ)^e ≤ 0.99728546679 := by
    apply thirteen_root_hi <;> norm_num
  have rlo : 741.99*0.99728546678 ≤ R := by
    dsimp only [R]
    linarith only [hlo]
  have rhi : R ≤ 741.99*0.99728546679 := by
    dsimp only [R]
    linarith only [hhi]
  have alo : (0.96267620478:ℝ) ≤ a^e := by
    apply thirteen_root_lo <;> norm_num [a]
  have ahi : a^e ≤ (0.96267620479:ℝ) := by
    apply thirteen_root_hi <;> norm_num [a]
  have ha : 0 < a := by norm_num [a]
  have hb : 0 < b := by norm_num [b]
  have dpos : 0 ≤ D := le_trans (by norm_num) dlo
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have upper : (13:ℝ)^e ≤ 1.01010938295 := by
      apply thirteen_root_hi <;> norm_num
    simp only [h, sub_zero, mul_zero, Real.one_rpow]
    have md := mul_le_mul dhi ahi (by positivity) (by norm_num)
    dsimp only [a,e] at upper md ⊢
    linarith only [rlo, upper, md]
  · have h₁ : (1.01010936420:ℝ) ≤ (13-b)^e := by
      apply thirteen_root_lo <;> norm_num [b]
    have h₂ : (0.99999686345:ℝ) ≤ (1-13*b)^e := by
      apply thirteen_root_lo <;> norm_num [b]
    dsimp only [h]
    have mr := mul_le_mul_of_nonneg_right rhi (show 0 ≤ 1+e*a by unfold e; positivity)
    have md := mul_le_mul dlo alo (by norm_num) dpos
    dsimp only [a,e] at mr md h₁ h₂ ⊢
    linarith only [mr,md,h₁,h₂]
  · have h₁ : (1.01010877347:ℝ) ≤ (13-0.002:ℝ)^e := by
      apply thirteen_root_lo <;> norm_num
    have h₂ : (0.99989669562:ℝ) ≤ (1-13*0.002:ℝ)^e := by
      apply thirteen_root_lo <;> norm_num
    have bl : (0.96268850194:ℝ) ≤ b^e := by
      apply thirteen_root_lo <;> norm_num [b]
    dsimp only [h]
    have mr := mul_le_mul_of_nonneg_right rhi (show 0 ≤ 1+e*b by unfold e; positivity)
    have md := mul_le_mul dlo bl (by norm_num) dpos
    dsimp only [b,e] at mr md h₁ h₂ ⊢
    linarith only [mr,md,h₁,h₂]
  · have h₁ : (1.01009105826:ℝ) ≤ (13-0.06:ℝ)^e := by
      apply thirteen_root_lo <;> norm_num
    have h₂ : (0.99407983781:ℝ) ≤ (1-13*0.06:ℝ)^e := by
      apply thirteen_root_lo <;> norm_num
    have ll : (0.97592356:ℝ) ≤ (0.002:ℝ)^e := by
      apply thirteen_root_lo <;> norm_num
    dsimp only [h]
    have mr := mul_le_mul_of_nonneg_right rhi (show 0 ≤ 1+e*0.002 by norm_num [e])
    have md := mul_le_mul dlo ll (by norm_num) dpos
    dsimp only [e] at mr md h₁ h₂ ⊢
    linarith only [mr,md,h₁,h₂]
  · have h₁ : (1.01008587446:ℝ) ≤ (13-(1/13:ℝ):ℝ)^e := by
      apply thirteen_root_lo <;> norm_num
    have h₂ : (0:ℝ) ≤ (1-13*(1/13:ℝ):ℝ)^e :=
      Real.rpow_nonneg (by norm_num) _
    have ll : (0.98902765693:ℝ) ≤ (0.06:ℝ)^e := by
      apply thirteen_root_lo <;> norm_num
    dsimp only [h]
    have mr := mul_le_mul_of_nonneg_right rhi (show 0 ≤ 1+e*0.06 by norm_num [e])
    have md := mul_le_mul dlo ll (by norm_num) dpos
    dsimp only [e] at mr md h₁ h₂ ⊢
    linarith only [mr,md,h₁,h₂]
  · have hu : (13-a)^e ≤ 1.01010936427 := by
      apply thirteen_root_hi <;> norm_num [a]
    have hv : (1-13*a)^e ≤ 0.99999687367 := by
      apply thirteen_root_hi <;> norm_num [a]
    have hw : (1+a)^e ≤ 1.00000024039 := by
      apply thirteen_root_hi <;> norm_num [a]
    have pa : 0 < 13-a := by norm_num [a]
    have pb : 0 < 1-13*a := by norm_num [a]
    have pc : 0 < 1+a := by positivity
    rw [thirteen_q_split pa, thirteen_q_split pb, thirteen_q_split ha, thirteen_q_split pc]
    have mu := mul_le_mul_of_nonneg_right hu pa.le
    have mv := mul_le_mul_of_nonneg_right hv pb.le
    have mr := mul_le_mul rhi (mul_le_mul_of_nonneg_right hw pc.le)
      (by positivity) (by norm_num)
    have md := mul_le_mul dlo (add_le_add (le_refl (1:ℝ))
      (mul_le_mul_of_nonneg_right alo ha.le)) (by positivity) dpos
    dsimp only [e,a] at mu mv mr md ⊢
    linarith only [mu,mv,mr,md]

private theorem thirteen_near_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (256/255:ℝ)*x^(1/255:ℝ)*(y-x) ≤ y^(256/255:ℝ)-x^(256/255:ℝ) := by
  have h : Real.HolderConjugate 256 (256/255) :=
    Real.holderConjugate_iff.mpr (by norm_num)
  have b := Real.young_inequality_of_nonneg (Real.rpow_nonneg hx (1/255)) hy h
  rw [← Real.rpow_mul hx, show ((1/255:ℝ)*256) = 256/255 by norm_num] at b
  have c : x^(1/255:ℝ)*x = x^(256/255:ℝ) := by
    rw [← Real.rpow_add_one' hx (show ((1/255:ℝ)+1) ≠ 0 by norm_num)]
    norm_num
  linarith only [b,c]

private theorem thirteen_near_root {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ (1/13:ℝ)) :
    4*(1/255:ℝ)*(y-x) ≤ y^(1/255:ℝ)-x^(1/255:ℝ) := by
  have hy0 := hx.trans hxy
  have h : Real.HolderConjugate 255 (255/254) :=
    Real.holderConjugate_iff.mpr (by norm_num)
  have b := Real.young_inequality_of_nonneg (Real.rpow_nonneg hx (1/255))
    (Real.rpow_nonneg hy0 (254/255)) h
  rw [← Real.rpow_mul hx, ← Real.rpow_mul hy0,
    show (1/255:ℝ)*255=1 by norm_num, show (254/255:ℝ)*(255/254)=1 by norm_num,
    Real.rpow_one, Real.rpow_one] at b
  have c : y^(1/255:ℝ)*y^(254/255:ℝ) = y := by
    rw [← Real.rpow_add' hy0 (show (1/255:ℝ)+254/255 ≠ 0 by norm_num),
      show (1/255:ℝ)+254/255 = 1 by norm_num, Real.rpow_one]
  have m : y^(254/255:ℝ) ≤ 1/4 := by
    have l := rpow_one_add_le_one_add_mul_self (show -1 ≤ y-1 by linarith)
      (show (0:ℝ) ≤ 254/255 by norm_num) (by norm_num)
    rw [show 1+(y-1)=y by ring] at l
    linarith
  have pos := sub_nonneg.mpr (Real.rpow_le_rpow hx hxy (by norm_num : (0:ℝ) ≤ 1/255))
  linarith only [b,c,mul_le_mul_of_nonneg_left m pos]

private theorem thirteen_near_increment {l x y : ℝ} (hl : 0 ≤ l) (hlx : l ≤ x)
    (hxy : x ≤ y) (hy : y ≤ (1/13:ℝ)) :
    (256/255:ℝ)*(l^(1/255:ℝ)+(1/255:ℝ)*(y-l))*(y-x) ≤
      y^(256/255:ℝ)-x^(256/255:ℝ) := by
  have hx := hl.trans hlx
  have hm : 0 ≤ (x+y)/2 := by linarith
  have r := thirteen_near_root hl (show l ≤ (x+y)/2 by linarith) (by linarith)
  have t := Real.rpow_le_rpow hl hlx (show (0:ℝ) ≤ 1/255 by norm_num)
  have c : l^(1/255:ℝ)+(1/255:ℝ)*(y-l) ≤ (x^(1/255:ℝ)+((x+y)/2)^(1/255:ℝ))/2 :=
    by linarith only [r,t,hlx]
  linarith only [thirteen_near_tangent hx hm, thirteen_near_tangent hm (hx.trans hxy),
    mul_le_mul_of_nonneg_right c (sub_nonneg.mpr hxy)]

private noncomputable def thirteen_near_fun (D R z : ℝ) : ℝ :=
  (13-z)^(256/255:ℝ)+(1-13*z)^(256/255:ℝ)-D*(1+z^(256/255:ℝ))+
    R*(1+z)^(256/255:ℝ)

private theorem thirteen_near_step {D R l r b x y : ℝ} (hR : 0 ≤ R) (hD : R ≤ D)
    (hl : 0 ≤ l) (hlx : l ≤ x) (hxy : x ≤ y) (hyr : y ≤ r) (hr : r ≤ (1/13:ℝ))
    (hs : R*(1+(1/255:ℝ)*l)-D*l^(1/255:ℝ)-
      ((13-r)^(1/255:ℝ)+13*(1-13*r)^(1/255:ℝ)) ≤ b) :
    thirteen_near_fun D R y ≤ thirteen_near_fun D R x + (256/255:ℝ)*b*(y-x) := by
  have hx := hl.trans hlx
  have hy := hx.trans hxy
  have hem : (0:ℝ) ≤ 1/255 := by norm_num
  have h1 := thirteen_near_tangent (show 0 ≤ 13-y by linarith) (show 0 ≤ 13-x by linarith)
  have h2 := thirteen_near_tangent (show 0 ≤ 1-13*y by linarith) (show 0 ≤ 1-13*x by linarith)
  have t1 := Real.rpow_le_rpow (show 0 ≤ 13-r by linarith)
    (show 13-r ≤ 13-y by linarith) hem
  have t2 := Real.rpow_le_rpow (show 0 ≤ 1-13*r by linarith)
    (show 1-13*r ≤ 1-13*y by linarith) hem
  have h3 := thirteen_near_tangent (show 0 ≤ 1+y by linarith) (show 0 ≤ 1+x by linarith)
  have t3 := rpow_one_add_le_one_add_mul_self (show -1 ≤ y by linarith) hem (by norm_num)
  have bound : R*(1+y)^(1/255:ℝ)-D*(l^(1/255:ℝ)+(1/255:ℝ)*(y-l))-
      ((13-y)^(1/255:ℝ)+13*(1-13*y)^(1/255:ℝ)) ≤ b := by
    linarith only [t1,t2,hs,mul_le_mul_of_nonneg_left t3 hR,
      mul_le_mul_of_nonneg_right hD (sub_nonneg.mpr (hlx.trans hxy))]
  unfold thirteen_near_fun
  linarith only [h1,h2,mul_le_mul_of_nonneg_left h3 hR,
    mul_le_mul_of_nonneg_left (thirteen_near_increment hl hlx hxy (hyr.trans hr)) (hR.trans hD),
    mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr hxy)]

private theorem thirteen_near_before {D R a x : ℝ} (hR : 0 ≤ R) (hD : R ≤ D)
    (hx : 0 ≤ x) (hxa : x ≤ a) (ha : a ≤ (1/13:ℝ))
    (hs : 0 ≤ R-D*a^(1/255:ℝ)-
      ((13-(0:ℝ))^(1/255:ℝ)+13*(1-13*(0:ℝ))^(1/255:ℝ))) :
    thirteen_near_fun D R x ≤ thirteen_near_fun D R a := by
  have ha0 := hx.trans hxa
  have hem : (0:ℝ) ≤ 1/255 := by norm_num
  have h1 := thirteen_near_tangent (show 0 ≤ 13-x by linarith) (show 0 ≤ 13-a by linarith)
  have h2 := thirteen_near_tangent (show 0 ≤ 1-13*x by linarith) (show 0 ≤ 1-13*a by linarith)
  have t1 := Real.rpow_le_rpow (show 0 ≤ 13-x by linarith)
    (show 13-x ≤ 13-0 by linarith) hem
  have t2 := Real.rpow_le_rpow (show 0 ≤ 1-13*x by linarith)
    (show 1-13*x ≤ 1-13*0 by linarith) hem
  have h3 := thirteen_near_tangent (show 0 ≤ 1+x by linarith) (show 0 ≤ 1+a by linarith)
  have t3 := Real.one_le_rpow (show 1 ≤ 1+x by linarith) hem
  have bound : 0 ≤ R*(1+x)^(1/255:ℝ)-D*a^(1/255:ℝ)-
      ((13-x)^(1/255:ℝ)+13*(1-13*x)^(1/255:ℝ)) := by
    linarith only [t1,t2,hs,mul_le_mul_of_nonneg_left t3 hR]
  unfold thirteen_near_fun
  linarith only [h1,h2,mul_le_mul_of_nonneg_left h3 hR,
    mul_le_mul_of_nonneg_left (thirteen_near_tangent ha0 hx) (hR.trans hD),
    mul_nonneg bound (sub_nonneg.mpr hxa)]

private theorem thirteen_near (z : ℝ) (h : 0 ≤ z) (k : z ≤ (1/13:ℝ)) :
    (13-z)^(256/255:ℝ) + |1-13*z|^(256/255:ℝ) -
      (12^(256/255:ℝ)+741.99)*(1+|z|^(256/255:ℝ)) +
      741.99*(1+z)*(((1+z)/2)^(1/255:ℝ)) ≤ 0 := by
  let D := (12:ℝ)^(256/255:ℝ) + 741.99
  let R := (741.99:ℝ)*(1/2:ℝ)^(1/255:ℝ)
  have hR : 0 ≤ R := by unfold R; positivity
  have hD : R ≤ D := by
    have s := Real.rpow_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      (by norm_num : (0:ℝ) ≤ 1/255)
    unfold D R
    linarith only [s, Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 12) (256/255)]
  have hz : 0 < 1+z := by linarith
  have he : 741.99*(1+z)*(((1+z)/2)^(1/255:ℝ)) = R*(1+z)^(256/255:ℝ) := by
    rw [show (1+z)/2 = 1/2*(1+z) by ring,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) hz.le,
      show (256/255:ℝ) = 1/255+1 by norm_num, Real.rpow_add_one hz.ne']
    unfold R
    ring
  rw [abs_of_nonneg h, abs_of_nonneg (show 0 ≤ 1-13*z by linarith), he]
  change thirteen_near_fun D R z ≤ 0
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := thirteen_numbers
  have low : thirteen_near_fun D R 0.0000613 ≤ -0.000001 := h₅
  have tiny (x : ℝ) (hx : 0.0000613 ≤ x) (hx' : x ≤ 0.0000615) :
      thirteen_near_fun D R x ≤ 0 := by
    have t := thirteen_near_step hR hD (by norm_num : (0:ℝ) ≤ 0.0000613) le_rfl hx hx'
      (by norm_num) h₁
    linarith only [t,low,hx']
  have small (x : ℝ) (hx : 0.0000615 ≤ x) (hx' : x ≤ 0.002) :
      thirteen_near_fun D R x ≤ 0 := by
    have t := thirteen_near_step hR hD (by norm_num : (0:ℝ) ≤ 0.0000615) le_rfl hx hx'
      (by norm_num) h₂
    exact t.trans (add_nonpos (tiny 0.0000615 (by norm_num) le_rfl) (by simp))
  have middle (x : ℝ) (hx : 0.002 ≤ x) (hx' : x ≤ 0.06) :
      thirteen_near_fun D R x ≤ 0 := by
    have t := thirteen_near_step hR hD (by norm_num : (0:ℝ) ≤ 0.002) le_rfl hx hx'
      (by norm_num) h₃
    exact t.trans (add_nonpos (small 0.002 (by norm_num) le_rfl) (by simp))
  rcases le_total z 0.0000613 with h₆|h₆
  · exact (thirteen_near_before hR hD h h₆ (by norm_num) h₀).trans (low.trans (by norm_num))
  rcases le_total z 0.0000615 with h₇|h₇
  · exact tiny z h₆ h₇
  rcases le_total z 0.002 with h₈|h₈
  · exact small z h₇ h₈
  rcases le_total z 0.06 with h₉|h₉
  · exact middle z h₈ h₉
  have t := thirteen_near_step hR hD (by norm_num : (0:ℝ) ≤ 0.06) le_rfl h₉ k le_rfl h₄
  exact t.trans (add_nonpos (middle 0.06 (by norm_num) le_rfl) (by simp))

private theorem thirteen_far_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    y^(1/255:ℝ) ≤ x^(1/255:ℝ) + (1/255)*(x^(1/255:ℝ)/x)*(y-x) := by
  have h := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ y/x-1 by linarith only [div_nonneg hy hx.le])
    (show (0:ℝ) ≤ 1/255 by norm_num) (by norm_num)
  rw [add_sub_cancel,Real.div_rpow hy hx.le] at h
  have u := (div_le_iff₀ (Real.rpow_pos_of_pos hx _)).mp h
  refine u.trans (le_of_eq ?_)
  rw [div_eq_mul_inv y x,div_eq_mul_inv (x^(1/255:ℝ)) x]
  have w : x * x⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
  linear_combination (1/255)*x^(1/255:ℝ)*w

private theorem thirteen_far_q_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    (256/255)*x^(1/255:ℝ)*(x-y) ≥ x^(256/255:ℝ)-y^(256/255:ℝ) := by
  have h := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ y/x-1 by linarith only [div_nonneg hy hx.le])
    (show (1:ℝ) ≤ 256/255 by norm_num)
  rw [add_sub_cancel,Real.div_rpow hy hx.le] at h
  have u := (le_div_iff₀ (Real.rpow_pos_of_pos hx _)).mp h
  have w : x^(256/255:ℝ) = x^(1/255:ℝ)*x := by
    rw [show (256/255:ℝ) = 1/255+1 by norm_num,Real.rpow_add hx,Real.rpow_one]
  rw [w] at u ⊢
  linarith only [u,congrArg (fun z => z*x^(1/255:ℝ)) (div_mul_cancel₀ y hx.ne')]

private theorem thirteen_far_lip {x y : ℝ}
    (hx : (1/13:ℝ) ≤ x) (hx' : x ≤ 1) (hy : x ≤ y) :
    y^(1/255:ℝ)-x^(1/255:ℝ) ≤ (13/255)*(y-x) := by
  have hp : 0 < x := by linarith
  have bound : x^(1/255:ℝ)/x ≤ 13 := by
    rw [div_le_iff₀ hp]
    linarith only [hx,Real.rpow_le_one hp.le hx' (by norm_num : (0:ℝ) ≤ 1/255)]
  linarith only [thirteen_far_tangent hp (hp.le.trans hy),
      mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr hy)]

private theorem thirteen_far_gap (z : ℝ) (h : (1/13:ℝ) ≤ z) (k : z ≤ 1) :
    (1/1020)*(1-z)^2 ≤ 1+z^(256/255:ℝ) - (1+z)*(((1+z)/2)^(1/255:ℝ)) := by
  let f : ℝ → ℝ := fun x => x^(256/255:ℝ) - (1/510)*x^2
  have df (x : ℝ) : HasDerivAt f ((256/255)*x^(1/255:ℝ) - (1/255)*x) x := by
    have d := (Real.hasDerivAt_rpow_const (x:=x)
      (Or.inr (by norm_num : (1:ℝ) ≤ 256/255))).sub
      ((hasDerivAt_pow 2 x).const_mul (1/510:ℝ))
    rw [show (256/255:ℝ)-1 = 1/255 by norm_num] at d
    convert! d using 1
    norm_num
    ring
  have co : ContinuousOn f (Set.Icc ((1/13:ℝ):ℝ) 1) :=
    (show Continuous f from continuous_iff_continuousAt.mpr (fun x => (df x).continuousAt)).continuousOn
  have mo : StrictMonoOn (deriv f) (interior (Set.Icc ((1/13:ℝ):ℝ) 1)) := by
    rw [interior_Icc]
    intro x hx y hy hxy
    rw [(df x).deriv,(df y).deriv]
    have xp : 0 < x := by linarith only [hx.1]
    have yp : 0 < y := xp.trans hxy
    have bd : 1 ≤ y^(1/255:ℝ)/y := by
      rw [le_div_iff₀ yp,one_mul]
      exact Real.self_le_rpow_of_le_one yp.le hy.2.le (by norm_num)
    linarith only [thirteen_far_tangent yp xp.le,hxy,
      mul_le_mul_of_nonpos_right bd (sub_nonpos.mpr hxy.le)]
  have hc := (mo.strictConvexOn_of_deriv (convex_Icc _ _) co).convexOn
  have e := hc.2 (show (1:ℝ) ∈ Set.Icc ((1/13:ℝ):ℝ) 1 from ⟨by norm_num,le_rfl⟩)
    (show z ∈ Set.Icc ((1/13:ℝ):ℝ) 1 from ⟨h,k⟩)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul,f,Real.one_rpow] at e
  have w : ((1+z)/2)^(256/255:ℝ) = ((1+z)/2)^(1/255:ℝ)*((1+z)/2) := by
    rw [show (256/255:ℝ) = 1/255+1 by norm_num,
      Real.rpow_add (by linarith : 0 < (1+z)/2),Real.rpow_one]
  rw [show (1:ℝ)/2*1+1/2*z = (1+z)/2 by ring,w] at e
  linarith only [e]

private theorem thirteen_far_upper {z u v : ℝ} (h : (1/13:ℝ) ≤ z) (k : z ≤ 1)
    (hu : u = (13-z)/12) (hv : v = (13*z-1)/12) :
    u^(256/255:ℝ)+v^(256/255:ℝ)-(1+z^(256/255:ℝ)) ≤
    (2/255)*(1-z)^2 := by
  have up : 0 < u := by linarith only [hu,k]
  have vp : 0 ≤ v := by linarith only [hv,h]
  have zp : 0 < z := by linarith only [h]
  have vu : v ≤ u := by linarith only [hu,hv,k]
  have vz : v ≤ z := by linarith only [hv,k]
  have eq₁ : u-1 = (1-z)/12 := by linarith only [hu]
  have eq₂ : v-z = -((1-z)/12) := by linarith only [hv]
  have step : 0 ≤ (1-z)/12 := by linarith only [k]
  have first := thirteen_far_q_tangent up (by norm_num : (0:ℝ) ≤ 1)
  rw [eq₁,Real.one_rpow] at first
  rcases le_total z (1/2) with case1|case2
  · have second : v^(256/255:ℝ)-z^(256/255:ℝ) ≤ -(1-z)/12*z^(1/255:ℝ) := by
      have w (x : ℝ) (hp : 0 ≤ x) : x^(256/255:ℝ) = x^(1/255:ℝ)*x := by
        rw [show (256/255:ℝ) = 1/255+1 by norm_num,Real.rpow_add' hp (by norm_num),Real.rpow_one]
      rw [w v vp,w z zp.le]
      linarith only [mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow vp vz (by norm_num : (0:ℝ) ≤ 1/255)) vp,
        congrArg (fun x => x*z^(1/255:ℝ)) eq₂]
    have small : (256/255)*u^(1/255:ℝ)-z^(1/255:ℝ) ≤ (24/255)*(1-z) := by
      linarith only [thirteen_far_lip h k (show z ≤ u by linarith only [hu,k]),
        Real.rpow_le_one zp.le k (by norm_num : (0:ℝ) ≤ 1/255),case1,hu]
    linarith only [first,second,mul_le_mul_of_nonneg_right small step]
  · have heavy : (1/13:ℝ) ≤ v := by linarith only [case2,hv]
    have second := thirteen_far_q_tangent (show 0 < v by linarith only [heavy]) zp.le
    rw [eq₂] at second
    have large : (256/255)*(u^(1/255:ℝ)-v^(1/255:ℝ)) ≤ (24/255)*(1-z) := by
      linarith only [thirteen_far_lip heavy (vz.trans k) vu,hu,hv,k]
    linarith only [first,second,mul_le_mul_of_nonneg_right large step]

private theorem thirteen_far (z : ℝ) (h : (1/13:ℝ) ≤ z) (k : z ≤ 1) :
    (13-z)^(256/255:ℝ) + |1-13*z|^(256/255:ℝ) -
    (12^(256/255:ℝ)+741.99)*(1+|z|^(256/255:ℝ)) +
    741.99*(1+z)*(((1+z)/2)^(1/255:ℝ)) ≤ 0 := by
  let u := (13-z)/12
  let v := (13*z-1)/12
  have hu : 0 ≤ u := by unfold u; linarith only [k]
  have hv : 0 ≤ v := by unfold v; linarith only [h]
  have p12 : 0 ≤ (12:ℝ)^(256/255:ℝ) := Real.rpow_nonneg (by norm_num) _
  have b12 : (12:ℝ)^(256/255:ℝ) ≤ 13 := by
    rw [thirteen_q_split (by norm_num)]
    have hroot : (12:ℝ)^(1/255:ℝ) ≤ 1.01 := by
      apply thirteen_root_hi <;> norm_num
    linarith only [hroot]
  have ub := thirteen_far_upper h k (show u = (13-z)/12 from rfl) (show v = (13*z-1)/12 from rfl)
  rw [abs_of_nonneg (show 0 ≤ z by linarith only [h]),
    show |1-13*z| = 12*v by rw [abs_of_nonpos (by linarith only [h])]; unfold v; ring,
    show 13-z = 12*u by unfold u; ring,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 12) hu,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 12) hv]
  linarith only [mul_le_mul_of_nonneg_left ub p12,
    mul_le_mul_of_nonneg_right b12 (sq_nonneg (1-z)),thirteen_far_gap z h k,sq_nonneg (1-z)]

private theorem thirteen_negative (zero :
    (13:ℝ)^(256/255:ℝ)+1-(12^(256/255:ℝ)+741.99)+741.99*(1/2:ℝ)^(1/255:ℝ) ≤ 0)
    (z : ℝ) (h : -1 ≤ z) (k : z ≤ 0) :
    (13-z)^(256/255:ℝ) + |1-13*z|^(256/255:ℝ) -
      ((12:ℝ)^(256/255:ℝ)+741.99)*(1+|z|^(256/255:ℝ)) +
       741.99*(1+z)*(((1+z)/2)^(1/255:ℝ)) ≤ 0 := by
  let q := (256/255:ℝ)
  have h1 : ∀ a b : ℝ, 0 ≤ a → b = (1+z)*a+(-z)*14 →
      b^q ≤ a^q+(-z)*196 := by
    intro a b p e
    have H : b^q ≤ (1+z)*a^q+(-z)*(14:ℝ)^q := by
      rw [e]
      exact (convexOn_rpow (show 1 ≤ q by norm_num [q])).2 (show a ∈ Set.Ici (0:ℝ) from p)
        (show (14:ℝ) ∈ Set.Ici (0:ℝ) by exact (by norm_num : (0:ℝ) ≤ 14))
        (by linarith) (by linarith) (by ring)
    have U : (14:ℝ)^q ≤ 196 := by
      have t := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 14)
        (show q ≤ (2:ℝ) by norm_num [q])
      rw [Real.rpow_two] at t
      norm_num at t
      exact t
    linarith only [H,mul_le_mul_of_nonneg_left U (neg_nonneg.mpr k),
      mul_nonpos_of_nonpos_of_nonneg k (Real.rpow_nonneg p q)]
  have A := h1 13 (13-z) (by norm_num) (by ring)
  have B := h1 1 (1-13*z) (by norm_num) (by ring)
  rw [Real.one_rpow] at B
  have L : (0.9:ℝ) ≤ (1/2:ℝ)^(1/255:ℝ) := by
    apply thirteen_root_lo <;> norm_num
  have C := Real.rpow_le_rpow (by linarith : (0:ℝ) ≤ (1+z)/2)
    (by linarith : (1+z)/2 ≤ (1/2:ℝ)) (by norm_num : (0:ℝ) ≤ 1/255)
  have E : 0 ≤ ((12:ℝ)^q+741.99)*|z|^q := by positivity
  rw [abs_of_nonneg (show 0 ≤ 1-13*z by linarith)]
  unfold q at A B E
  linarith only [A,B,E,zero,k,mul_le_mul_of_nonneg_left C (by linarith : 0 ≤ 1+z),
    mul_le_mul_of_nonpos_left L k]

private theorem thirteen_scale
    (base : ∀ z : ℝ, -1 ≤ z → z ≤ 1 →
      (13-z)^(256/255:ℝ) + |1-13*z|^(256/255:ℝ) -
      ((12:ℝ)^(256/255:ℝ)+741.99)*(1+|z|^(256/255:ℝ)) +
       741.99*(1+z)*(((1+z)/2)^(1/255:ℝ)) ≤ 0)
    (a b : ℝ) (large : |b| ≤ |a|) :
    |13*a-b|^(256/255:ℝ) + |13*b-a|^(256/255:ℝ) +
      (2*741.99)*|(a+b)/2|^(256/255:ℝ) ≤
      ((12:ℝ)^(256/255:ℝ)+741.99)*(|a|^(256/255:ℝ)+|b|^(256/255:ℝ)) := by
  by_cases ha : a=0
  · subst a
    have hb : b=0 := abs_nonpos_iff.mp (by simpa using large)
    subst b
    simp [Real.zero_rpow (by norm_num : (256/255:ℝ) ≠ 0)]
  let z := b/a
  have az : a*z=b := by unfold z; field_simp
  have range : |z| ≤ 1 := by
    rw [show z = b/a from rfl, abs_div]
    exact div_le_one_of_le₀ large (abs_nonneg _)
  obtain ⟨l,u⟩ := abs_le.mp range
  have e : 2*|(1+z)/2|^(256/255:ℝ) = (1+z)*(((1+z)/2)^(1/255:ℝ)) := by
    have p : 0 ≤ (1+z)/2 := by linarith
    rw [abs_of_nonneg p,show (256/255:ℝ) = 1/255+1 by norm_num,
      Real.rpow_add_of_nonneg p (by norm_num) (by norm_num), Real.rpow_one]
    ring
  have step : |13-z|^(256/255:ℝ)+|13*z-1|^(256/255:ℝ)+
      (2*741.99)*|(1+z)/2|^(256/255:ℝ) ≤
      ((12:ℝ)^(256/255:ℝ)+741.99)*(1+|z|^(256/255:ℝ)) := by
    rw [abs_of_nonneg (show 0 ≤ 13-z by linarith), abs_sub_comm (13*z)]
    linarith only [base z l u, e]
  rw [show 13*a-b=a*(13-z) by rw [mul_sub,az]; ring,
      show 13*b-a=a*(13*z-1) by linarith only [az],
      show (a+b)/2=a*((1+z)/2) by linarith only [az],
      show |b|^(256/255:ℝ)=|a*z|^(256/255:ℝ) by rw [az]]
  simp only [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  linarith only [mul_le_mul_of_nonneg_left step (Real.rpow_nonneg (abs_nonneg a) (256/255:ℝ))]

private theorem thirteen_scalars (a b : ℝ) :
    |13*a-b|^(256/255:ℝ) + |13*b-a|^(256/255:ℝ) +
      (2*741.99)*|(a+b)/2|^(256/255:ℝ) ≤
      ((12:ℝ)^(256/255:ℝ)+741.99)*(|a|^(256/255:ℝ)+|b|^(256/255:ℝ)) := by
  have base (z : ℝ) (l : -1 ≤ z) (u : z ≤ 1) :
      (13-z)^(256/255:ℝ) + |1-13*z|^(256/255:ℝ) -
      ((12:ℝ)^(256/255:ℝ)+741.99)*(1+|z|^(256/255:ℝ)) +
       741.99*(1+z)*(((1+z)/2)^(1/255:ℝ)) ≤ 0 := by
    rcases le_total z 0 with h|h
    · apply thirteen_negative _ z l h
      have hh := thirteen_near 0 le_rfl (by norm_num)
      simpa only [sub_zero, mul_zero, abs_one, Real.one_rpow, abs_zero,
        Real.zero_rpow (by norm_num : (256/255:ℝ) ≠ 0), add_zero, mul_one] using hh
    rcases le_total z (1/13:ℝ) with k|k
    · exact thirteen_near z h k
    · exact thirteen_far z k u
  rcases le_total |b| |a| with k|k
  · exact thirteen_scale base a b k
  · rw [add_comm (|13*a-b|^(256/255:ℝ)), add_comm a b, add_comm (|a|^(256/255:ℝ))]
    exact thirteen_scale base b a k


open MeasureTheory
set_option maxHeartbeats 3000000

private theorem nested_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F G : E →L[ℝ] ℝ) (L base C : ℝ)
    (μ : Measure (ℝ × ℝ))
    (rep : ∀ a b : ℝ, Integrable (fun t : ℝ × ℝ => |a*t.1 + b*t.2|^(256/255:ℝ)) μ ∧
      ‖a • F + b • G‖^(256/255:ℝ) = ∫ t : ℝ × ℝ, |a*t.1 + b*t.2|^(256/255:ℝ) ∂μ)
    (scalar : ∀ a b : ℝ,
    |L*a-b|^(256/255:ℝ) + |L*b-a|^(256/255:ℝ) +
      (2*C)*|(a+b)/2|^(256/255:ℝ) ≤
      (base^(256/255:ℝ)+C)*(|a|^(256/255:ℝ)+|b|^(256/255:ℝ))) :
    ‖(L:ℝ) • F-G‖^(256/255:ℝ)+‖(L:ℝ) • G-F‖^(256/255:ℝ)+
      (2*C)*(‖F+G‖/2)^(256/255:ℝ) ≤ (base^(256/255:ℝ)+C)*(‖F‖^(256/255:ℝ)+‖G‖^(256/255:ℝ)) := by
  let V (a b : ℝ) := fun t : ℝ × ℝ => |a*t.1 + b*t.2|^(256/255:ℝ)
  have I (a b) : Integrable (V a b) μ := (rep a b).1
  have mono : ∀ t, V L (-1) t + V (-1) L t + (2*C)*V (1/2) (1/2) t ≤
       (base^(256/255:ℝ)+C)*(V 1 0 t+V 0 1 t) := by
    intro t
    simp only [V,neg_one_mul,one_mul,zero_mul,add_zero,zero_add]
    rw [show -t.1 + L*t.2 = L*t.2-t.1 by ring,
        show 1/2*t.1+1/2*t.2=(t.1+t.2)/2 by ring, ← sub_eq_add_neg]
    exact scalar _ _
  have e := integral_mono
    (((I L (-1)).add (I (-1) L)).add ((I (1/2) (1/2)).const_mul (2*C)))
    (((I 1 0).add (I 0 1)).const_mul (base^(256/255:ℝ)+C)) mono
  have eq (a b) : (∫ t, V a b t ∂μ) = ‖a • F+b • G‖^(256/255:ℝ) := (rep a b).2.symm
  simp only [Pi.add_apply] at e
  have I₁ : Integrable (fun t => V L (-1) t+V (-1) L t) μ :=
    (I L (-1)).add (I (-1) L)
  rw [integral_add I₁
      ((I (1/2) (1/2)).const_mul (2*C)),integral_add (I L (-1)) (I (-1) L),
      integral_const_mul,integral_const_mul,integral_add (I 1 0) (I 0 1)] at e
  have hmid : ‖(1/2:ℝ) • F+(1/2:ℝ) • G‖ = ‖F+G‖/2 := by
    rw [← smul_add,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    ring
  simp only [eq, hmid, one_smul,zero_smul,add_zero,zero_add] at e
  rw [show ((L:ℝ) • F+(-1:ℝ) • G)=(L:ℝ) • F-G by module,
    show ((-1:ℝ) • F+(L:ℝ) • G)=(L:ℝ) • G-F by module] at e
  exact e

private theorem nested_outer (A B T : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) (ht : 0 ≤ T)
    (hu : T ≤ 2) (root : (741.99:ℝ) ≤ (734.8:ℝ)*(12:ℝ)^(1/255:ℝ))
    (e : A^(256/255:ℝ)+B^(256/255:ℝ)+(2*741.99)*(T/2)^(256/255:ℝ)
      ≤ ((12:ℝ)^(256/255:ℝ)+741.99)*(1+1)) :
    (12/(256/255:ℝ))*((B/12)^(256/255:ℝ)-1) +
    (12/(256/255:ℝ))*((A/12)^(256/255:ℝ)-1) ≤ 734.8*(2-T) := by
  let q := (256/255:ℝ)
  have conj : Real.HolderConjugate 256 q :=
    Real.holderConjugate_iff.mpr (by norm_num [q])
  have y := Real.young_inequality_of_nonneg (by norm_num : (0:ℝ) ≤ 1)
    (div_nonneg ht (by norm_num : (0:ℝ) ≤ 2)) conj
  rw [one_mul, Real.one_rpow] at y
  unfold q at y
  have num : (12:ℝ)^(256/255:ℝ) = (12:ℝ)^(1/255:ℝ)*12 := by
    rw [show (256/255:ℝ)=1/255+1 by norm_num,Real.rpow_add_one (by norm_num)]
  have ex : A^(256/255:ℝ)+B^(256/255:ℝ)-2*(12:ℝ)^(256/255:ℝ) ≤
      (256/255:ℝ)*734.8*12^(1/255:ℝ)*(2-T) := by
    linarith only [e, y, mul_le_mul_of_nonneg_right root (sub_nonneg.mpr hu)]
  have hn : 0 < (12:ℝ)^(256/255:ℝ) := by positivity
  rw [Real.div_rpow hb (by norm_num), Real.div_rpow ha (by norm_num)]
  field_simp
  rw [num] at ex ⊢
  linarith only [ex]

private theorem nested_inner {x y a b t : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hxy : t ≤ x+y)
    (h : a^(256/255:ℝ)+b^(256/255:ℝ)+(2*781.45)*(t/2)^(256/255:ℝ) ≤
       ((3:ℝ)^(256/255:ℝ)+781.45)*(x^(256/255:ℝ)+y^(256/255:ℝ))) :
    3*((12/(256/255:ℝ))*(((a/3)/12)^(256/255:ℝ)-1)+
       (12/(256/255:ℝ))*(((b/3)/12)^(256/255:ℝ)-1)) +
    (2*778.25)*((12/(256/255:ℝ))*(((t/2)/12)^(256/255:ℝ)-1)) ≤
    781.25*((12/(256/255:ℝ))*((x/12)^(256/255:ℝ)-1)+
       (12/(256/255:ℝ))*((y/12)^(256/255:ℝ)-1)) := by
  have cen : 0 ≤ x^(256/255:ℝ)+y^(256/255:ℝ)-2*(t/2)^(256/255:ℝ) := by
    have t₁ : t/2 ≤ 1/2*x + 1/2*y := by linarith only [hxy]
    have t₂ := Real.rpow_le_rpow (by positivity) t₁ (by norm_num : (0:ℝ) ≤ 256/255)
    have t₃ := (convexOn_rpow (by norm_num : (1:ℝ) ≤ 256/255)).2
      (show x ∈ Set.Ici (0:ℝ) from hx) (show y ∈ Set.Ici (0:ℝ) from hy)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simp only [smul_eq_mul] at t₃
    linarith only [t₂,t₃]
  have root : (781.45 : ℝ) ≤ 778.25*(3:ℝ)^(1/255:ℝ) := by
    linarith only [four_root, show (0:ℝ) ≤ (3:ℝ)^(1/255:ℝ) by positivity]
  have num : (3:ℝ)^(256/255:ℝ) = (3:ℝ)^(1/255:ℝ)*3 := by
    rw [show (256/255:ℝ)=1/255+1 by norm_num,Real.rpow_add_one (by norm_num)]
  rw [Real.div_rpow (by positivity : 0 ≤ a/3) (by norm_num),
      Real.div_rpow (by positivity : 0 ≤ b/3) (by norm_num),
      Real.div_rpow (by positivity : 0 ≤ t/2) (by norm_num),
      Real.div_rpow hx (by norm_num), Real.div_rpow hy (by norm_num),
      Real.div_rpow ha (by norm_num), Real.div_rpow hb (by norm_num)]
  have h₁ : 0 < (12:ℝ)^(256/255:ℝ) := by positivity
  have h₂ : 0 < (3:ℝ)^(256/255:ℝ) := by positivity
  field_simp
  rw [num] at h ⊢
  linarith only [h, mul_le_mul_of_nonneg_right root cen]

theorem solution (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (two : ∀ F G : E →L[ℝ] ℝ,
      ∃ μ : Measure (ℝ × ℝ), ∀ a b : ℝ,
       Integrable (fun t : ℝ × ℝ => |a*t.1 + b*t.2|^(256/255:ℝ)) μ ∧
       ‖a • F + b • G‖^(256/255:ℝ) = ∫ t : ℝ × ℝ, |a*t.1 + b*t.2|^(256/255:ℝ) ∂μ)
    (A B C : E) :
    ‖A‖+‖B‖+‖C‖-‖A+B+C‖ ≤
      123.36*((‖A‖+‖B‖-‖A+B‖)+(‖A‖+‖C‖-‖A+C‖)+(‖B‖+‖C‖-‖B+C‖)) := by
  refine nested_transfer E (fun U => (12/(256/255:ℝ))*((‖U‖/12)^(256/255:ℝ)-1))
    ?_ ?_ ?_ A B C
  · intro U X hx
    have e : U X ≤ ‖U‖*‖X‖ := (le_abs_self _).trans (U.le_opNorm _)
    rw [hx] at e
    have h : Real.HolderConjugate 256 (256/255) :=
      Real.holderConjugate_iff.mpr (by norm_num)
    have y := Real.young_inequality_of_nonneg (by norm_num : (0:ℝ) ≤ 1)
      (div_nonneg (norm_nonneg U) (by norm_num : (0:ℝ) ≤ 12)) h
    rw [Real.one_rpow] at y
    linarith only [e,y]
  · intro U V
    obtain ⟨μ,rep⟩ := two U V
    have e := nested_integral U V 4 3 781.45 μ rep four_scalars
    have scale (W : E →L[ℝ] ℝ) (n : ℝ) (hn : 0 < n) : ‖(1/n) • W‖ = ‖W‖/n := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/n)]
      ring
    rw [scale _ 3 (by norm_num), scale _ 3 (by norm_num), scale _ 2 (by norm_num)]
    exact nested_inner (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (norm_add_le U V) e
  · intro F G hf hg
    obtain ⟨μ,rep⟩ := two F G
    have e := nested_integral F G 13 12 741.99 μ rep thirteen_scalars
    rw [hf,hg,Real.one_rpow] at e
    exact nested_outer _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      ((norm_add_le F G).trans (by rw [hf,hg]; norm_num)) thirteen_root e
