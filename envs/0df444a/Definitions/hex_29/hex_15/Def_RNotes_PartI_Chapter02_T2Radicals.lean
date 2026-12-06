-- Prove2me | Definitions.hex_29.hex_15.Def_RNotes_PartI_Chapter02_T2Radicals
-- name    : RNotes_PartI_Chapter02_T2Radicals
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T02:04:39.32601+00:00
-- url     : https://prove2.me/theorems/291527ed-5471-5195-a24f-0f7c2922c272
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.T2Radicals
-- statement:
--   Support module `RNotes.PartI.Chapter02.T2Radicals` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 19 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.T2Radicals of the rnote repository at 10f18208.

import Definitions.hex_af.hex_7c.Def_RNotes_PartI_Chapter02_T2Algebra

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartI.Chapter02.T2Radicals
open RNotes.PartI.Chapter02.T2Algebra

noncomputable def a : ℝ := (Real.sqrt 5+1)/2
noncomputable def b : ℝ := (Real.sqrt 5-1)/2
noncomputable def c (t : ℝ) : ℝ := Real.sqrt (1-t)
noncomputable def j (t : ℝ) : ℝ := (1+a*t)*c t
noncomputable def k (t : ℝ) : ℝ := (1-b*t)*c t
noncomputable def j2 (t : ℝ) : ℝ := (1-a*t)*c t
noncomputable def k2 (t : ℝ) : ℝ := (1+b*t)*c t
noncomputable def X (t : ℝ) : ℝ := (1-t)*(1+a*t)^2-4*a*t
noncomputable def Y (t : ℝ) : ℝ := (1-t)*(1-b*t)^2+4*b*t
noncomputable def x (t : ℝ) : ℝ := Real.sqrt (X t)
noncomputable def y (t : ℝ) : ℝ := Real.sqrt (Y t)

noncomputable def rad1 (t : ℝ) : ℝ :=
  (j t-x t)*(y t-k t)/(4*t)
noncomputable def rad2 (t : ℝ) : ℝ :=
  (j2 t-x t)*(y t-k2 t)/(4*t^2)

theorem golden :
    1<a ∧ a<2 ∧ 0<b ∧ b<1 ∧
      a-b=1 ∧ a*b=1 ∧ a^2=a+1 ∧ b^2=1-b := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have hp := Real.sqrt_nonneg (5:ℝ)
  have hlo : (2:ℝ)<Real.sqrt 5 := by
    by_contra! hn
    have hm := mul_nonneg (sub_nonneg.mpr hn)
      (show 0≤2+Real.sqrt 5 by linarith)
    nlinarith
  have hhi : Real.sqrt 5<3 := by
    by_contra! hn
    have hm := mul_nonneg (sub_nonneg.mpr hn)
      (show 0≤Real.sqrt 5+3 by linarith)
    nlinarith
  unfold a b
  refine ⟨by linarith,by linarith,by linarith,by linarith,
    by ring,by nlinarith only [hs],by nlinarith only [hs],
    by nlinarith only [hs]⟩

theorem disc_factor (t : ℝ) : X t*Y t=D t := by
  obtain ⟨_,_,_,_,hab,hm,ha,hb⟩ := golden
  let C := 1-t+t^2-t^3
  let L := 2*t+t^2+t^3
  have hx : X t=C-a*L := by
    unfold X
    dsimp [C,L]
    linear_combination (t^2*(1-t))*ha
  have hy : Y t=C+b*L := by
    unfold Y
    dsimp [C,L]
    linear_combination (t^2*(1-t))*hb
  rw [hx,hy]
  calc
    _=C^2-(a-b)*C*L-(a*b)*L^2 := by ring
    _=D t := by rw [hab,hm]; dsimp [C,L]; unfold D; ring

private theorem pos_diff_of_sq (z w : ℝ) (hz : 0≤z) (hw : 0≤w)
    (h : w^2<z^2) : 0<z-w := by
  by_contra! hn
  have hh := mul_nonpos_of_nonpos_of_nonneg hn (add_nonneg hz hw)
  nlinarith

/-- Generic positive reciprocal radical pair. No approximate root selection. -/
theorem reciprocal_pair (d J K x y : ℝ)
    (hd : 0<d) (hJ : 0<J) (hK : 0<K)
    (hx : 0≤x) (hy : 0≤y)
    (h1 : J^2-x^2=4*a*d) (h2 : y^2-K^2=4*b*d) :
    let z := (J-x)*(y-K)/(4*d)
    0<z ∧ 1/z-z=(J*K+x*y)/(2*d) := by
  obtain ⟨ha,_,hb,_,_,hab,_,_⟩ := golden
  have hp1 : 0<4*a*d := by positivity
  have hp2 : 0<4*b*d := by positivity
  have hJx : 0<J-x := pos_diff_of_sq J x hJ.le hx (by linarith)
  have hyK : 0<y-K := pos_diff_of_sq y K hy hK.le (by linarith)
  let z := (J-x)*(y-K)/(4*d)
  let w := (J+x)*(y+K)/(4*d)
  have hz : 0<z := by dsimp [z]; positivity
  have hzw : z*w=1 := by
    calc
      _=(J^2-x^2)*(y^2-K^2)/(16*d^2) := by
        dsimp [z,w]
        ring
      _=(4*a*d)*(4*b*d)/(16*d^2) := by rw [h1,h2]
      _=(a*b)*(16*d^2)/(16*d^2) := by ring
      _=1 := by rw [hab,one_mul]; exact div_self (by positivity)
  have hw : 1/z=w :=
    (div_eq_iff hz.ne').2 (by simpa [mul_comm] using hzw.symm)
  change 0<z ∧ 1/z-z=(J*K+x*y)/(2*d)
  refine ⟨hz,?_⟩
  rw [hw]
  dsimp [w,z]
  ring

theorem radical_data (t : ℝ) (ht : 0<t) (htb : t≤1/3)
    (hd : 0≤D t) :
    0<rad1 t ∧ 0<rad2 t ∧
      1/rad1 t-rad1 t=(1-2*t^2+t^3+Real.sqrt (D t))/(2*t) ∧
      1/rad2 t-rad2 t=(1-2*t+t^3+Real.sqrt (D t))/(2*t^2) := by
  obtain ⟨ha1,ha2,hb0,hb1,hab,hm,ha,hb⟩ := golden
  have ha0 : 0<a := by linarith
  have ht1 : t<1 := by linarith
  have hc : 0<c t := Real.sqrt_pos.2 (by linarith)
  have hc2 : c t^2=1-t := Real.sq_sqrt (by linarith)
  have hat : a*t≤2*(1/3:ℝ) :=
    mul_le_mul ha2.le htb ht.le (by norm_num)
  have hbt : b*t≤1*(1/3:ℝ) :=
    mul_le_mul hb1.le htb ht.le (by norm_num)
  have hj : 0<j t := by unfold j; positivity
  have hk : 0<k t := mul_pos (by linarith) hc
  have hj2 : 0<j2 t := mul_pos (by linarith) hc
  have hk2 : 0<k2 t := by unfold k2; positivity
  have hj_sq : j t^2=(1-t)*(1+a*t)^2 := by
    unfold j
    rw [mul_pow,hc2]
    ring
  have hk_sq : k t^2=(1-t)*(1-b*t)^2 := by
    unfold k
    rw [mul_pow,hc2]
    ring
  have hj2_sq : j2 t^2=(1-t)*(1-a*t)^2 := by
    unfold j2
    rw [mul_pow,hc2]
    ring
  have hk2_sq : k2 t^2=(1-t)*(1+b*t)^2 := by
    unfold k2
    rw [mul_pow,hc2]
    ring
  have hYpos : 0<Y t := by
    have he : Y t=k t^2+4*b*t := by rw [hk_sq]; rfl
    rw [he]
    positivity
  have hXY := disc_factor t
  have hX0 : 0≤X t := by
    by_contra! hneg
    have hp := mul_neg_of_neg_of_pos hneg hYpos
    linarith
  have hx : 0≤x t := Real.sqrt_nonneg _
  have hy : 0≤y t := Real.sqrt_nonneg _
  have hx2 : x t^2=X t := Real.sq_sqrt hX0
  have hy2 : y t^2=Y t := Real.sq_sqrt hYpos.le
  have hxy : x t*y t=Real.sqrt (D t) := by
    apply sq_unique (mul_nonneg hx hy) (Real.sqrt_nonneg _)
    rw [mul_pow,hx2,hy2,hXY,Real.sq_sqrt hd]
  have h1 : j t^2-x t^2=4*a*t := by
    rw [hj_sq,hx2]
    unfold X
    ring
  have h2 : y t^2-k t^2=4*b*t := by
    rw [hy2,hk_sq]
    unfold Y
    ring
  have h3 : j2 t^2-x t^2=4*a*t^2 := by
    rw [hj2_sq,hx2]
    unfold X
    ring
  have h4 : y t^2-k2 t^2=4*b*t^2 := by
    rw [hy2,hk2_sq]
    unfold Y
    ring
  have hJK : j t*k t=1-2*t^2+t^3 := by
    calc
      _=(1+a*t)*(1-b*t)*c t^2 := by unfold j k; ring
      _=(1+(a-b)*t-(a*b)*t^2)*(1-t) := by rw [hc2]; ring
      _=_ := by rw [hab,hm]; ring
  have hJK2 : j2 t*k2 t=1-2*t+t^3 := by
    calc
      _=(1-a*t)*(1+b*t)*c t^2 := by unfold j2 k2; ring
      _=(1-(a-b)*t-(a*b)*t^2)*(1-t) := by rw [hc2]; ring
      _=_ := by rw [hab,hm]; ring
  obtain ⟨hp1,hi1⟩ := reciprocal_pair t (j t) (k t) (x t) (y t)
    ht hj hk hx hy h1 h2
  obtain ⟨hp2,hi2⟩ := reciprocal_pair (t^2) (j2 t) (k2 t) (x t) (y t)
    (pow_pos ht _) hj2 hk2 hx hy h3 h4
  change 0<rad1 t at hp1
  change 0<rad2 t at hp2
  change 1/rad1 t-rad1 t=(j t*k t+x t*y t)/(2*t) at hi1
  change 1/rad2 t-rad2 t=(j2 t*k2 t+x t*y t)/(2*t^2) at hi2
  rw [hJK,hxy] at hi1
  rw [hJK2,hxy] at hi2
  exact ⟨hp1,hp2,hi1,hi2⟩

theorem match_radicals (t u v : ℝ)
    (ht : 0<t) (htb : t≤1/3) (hu : 0<u) (hv : 0<v)
    (hd : 0≤D t)
    (h1 : 1/u-u=(1-2*t^2+t^3+Real.sqrt (D t))/(2*t))
    (h2 : 1/v-v=(1-2*t+t^3+Real.sqrt (D t))/(2*t^2)) :
    u=rad1 t ∧ v=rad2 t := by
  obtain ⟨hp1,hp2,hi1,hi2⟩ := radical_data t ht htb hd
  exact ⟨invsub_injective hu hp1 (h1.trans hi1.symm),
    invsub_injective hv hp2 (h2.trans hi2.symm)⟩

end RNotes.PartI.Chapter02.T2Radicals


