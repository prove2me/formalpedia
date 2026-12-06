-- Prove2me | Definitions.hex_91.hex_03.Def_RNotes_PartI_Chapter02_T1RRRadicals
-- name    : RNotes_PartI_Chapter02_T1RRRadicals
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T01:41:22.480196+00:00
-- url     : https://prove2.me/theorems/91032686-df9c-5f23-b406-0c70bf982b08
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.T1RRRadicals
-- statement:
--   Support module `RNotes.PartI.Chapter02.T1RRRadicals` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 8 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.T1RRRadicals of the rnote repository at 10f18208.

import Definitions.hex_a0.hex_91.Def_RNotes_PartI_Chapter02_T1RRAlgebra
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Radical algebra for Entry 2.6.2 rhs17 and rhs18

This file provides the radical algebra for the right-hand sides of (2.6.17) and (2.6.18)
in Entry 2.6.2, used in the refutation proof (Q16946).
-/

namespace RNotes.PartI.Chapter02.T1RRRadicals
open T1RRAlgebra

noncomputable def A : ℝ := ((Real.sqrt 5+1)/2)^6
noncomputable def B : ℝ := ((Real.sqrt 5-1)/2)^6
noncomputable def r17 (T : ℝ) : ℝ :=
  (Real.sqrt (1-T)-Real.sqrt (1-T*A))*
    (Real.sqrt (1-T*B)-Real.sqrt (1-T))/(4*T)
noncomputable def r18 (T : ℝ) : ℝ :=
  (Real.sqrt (A-T)-Real.sqrt (1-T))*
    (Real.sqrt (B-T)+Real.sqrt (1-T))/4

theorem golden_data :
    1<A ∧ A<18 ∧ 0<B ∧ B<1 ∧ A+B=18 ∧ A*B=1 := by
  let d := Real.sqrt 5
  have hd2 : d^2=5 := Real.sq_sqrt (by norm_num)
  have hd0 : 0≤d := Real.sqrt_nonneg _
  have hdlo : 2<d := by
    by_contra! hn
    have hh := mul_nonneg (show 0≤2-d by linarith) (show 0≤2+d by linarith)
    nlinarith
  have hdhi : d<9/4 := by
    by_contra! hn
    have hh := mul_nonneg (show 0≤d-9/4 by linarith)
      (show 0≤d+9/4 by linarith)
    nlinarith
  have ha3 : ((d+1)/2)^3=2+d := by
    linear_combination ((d+3)/8)*hd2
  have hb3 : ((d-1)/2)^3=d-2 := by
    linear_combination ((d-3)/8)*hd2
  have ha : A=9+4*d := by
    change ((d+1)/2)^6=9+4*d
    calc
      _=(((d+1)/2)^3)^2 := by ring
      _=_ := by rw [ha3]; nlinarith
  have hb : B=9-4*d := by
    change ((d-1)/2)^6=9-4*d
    calc
      _=(((d-1)/2)^3)^2 := by ring
      _=_ := by rw [hb3]; nlinarith
  rw [ha,hb]
  refine ⟨by linarith,by linarith,by linarith,by linarith,by ring,?_⟩
  nlinarith

theorem disc_factor (T : ℝ) :
    (1-T*A)*(1-T*B)=D T := by
  obtain ⟨_,_,_,_,hs,hp⟩ := golden_data
  unfold D
  linear_combination -T*hs+T^2*hp

/-- Both square-root products and reciprocal differences, branch-free. -/
theorem radical_data (T : ℝ) (ht : 0<T) (ht1 : T<1) (hd : 0≤D T) :
    0<r17 T ∧ 0<r18 T ∧
    1/r17 T-r17 T=(1-T+Real.sqrt (D T))/(2*T) ∧
    1/r18 T-r18 T=(1-T-Real.sqrt (D T))/2 := by
  obtain ⟨hA,hA18,hB,hB1,hABs,hABp⟩ := golden_data
  have hY : 0<1-T*B := by
    have hlt := mul_lt_mul_of_pos_left hB1 ht
    linarith
  have hX : 0≤1-T*A := by
    by_contra! hn
    have hh := mul_neg_of_neg_of_pos hn hY
    rw [disc_factor] at hh
    linarith
  have hBT : 0≤B-T := by
    have hh : B*(1-T*A)=B-T := by linear_combination -T*hABp
    rw [← hh]
    positivity
  have hAT : 0<A-T := by linarith
  let c := Real.sqrt (1-T)
  let x := Real.sqrt (1-T*A)
  let y := Real.sqrt (1-T*B)
  let d := Real.sqrt (A-T)
  let e := Real.sqrt (B-T)
  have hc : 0<c := Real.sqrt_pos.2 (by linarith)
  have hx : 0≤x := Real.sqrt_nonneg _
  have hy : 0≤y := Real.sqrt_nonneg _
  have hd0 : 0≤d := Real.sqrt_nonneg _
  have he : 0≤e := Real.sqrt_nonneg _
  have hc2 : c^2=1-T := Real.sq_sqrt (by linarith)
  have hx2 : x^2=1-T*A := Real.sq_sqrt hX
  have hy2 : y^2=1-T*B := Real.sq_sqrt hY.le
  have hd2 : d^2=A-T := Real.sq_sqrt hAT.le
  have he2 : e^2=B-T := Real.sq_sqrt hBT
  have hxy : x*y=Real.sqrt (D T) := by
    apply sq_unique (mul_nonneg hx hy) (Real.sqrt_nonneg _)
    rw [mul_pow,hx2,hy2,disc_factor,Real.sq_sqrt hd]
  have hde : d*e=Real.sqrt (D T) := by
    apply sq_unique (mul_nonneg hd0 he) (Real.sqrt_nonneg _)
    rw [mul_pow,hd2,he2,Real.sq_sqrt hd]
    unfold D
    linear_combination hABp-T*hABs
  have hcX : c^2-x^2=(A-1)*T := by rw [hc2,hx2]; ring
  have hyC : y^2-c^2=(1-B)*T := by rw [hy2,hc2]; ring
  have hdC : d^2-c^2=A-1 := by rw [hd2,hc2]; ring
  have hcE : c^2-e^2=1-B := by rw [hc2,he2]; ring
  have hcx : 0<c-x := by
    by_contra! hn
    have hh := mul_nonpos_of_nonpos_of_nonneg hn (show 0≤c+x by linarith)
    nlinarith [mul_pos (sub_pos.mpr hA) ht]
  have hyc : 0<y-c := by
    by_contra! hn
    have hh := mul_nonpos_of_nonpos_of_nonneg hn (show 0≤y+c by linarith)
    nlinarith [mul_pos (sub_pos.mpr hB1) ht]
  have hdc : 0<d-c := by
    by_contra! hn
    have hh := mul_nonpos_of_nonpos_of_nonneg hn (show 0≤d+c by linarith)
    nlinarith
  have hce : 0<c-e := by
    by_contra! hn
    have hh := mul_nonpos_of_nonpos_of_nonneg hn (show 0≤c+e by linarith)
    nlinarith
  have h16 : (A-1)*(1-B)=16 := by
    linear_combination hABs-hABp
  change 0<(c-x)*(y-c)/(4*T) ∧ 0<(d-c)*(e+c)/4 ∧
    1/((c-x)*(y-c)/(4*T))-(c-x)*(y-c)/(4*T)=
      (1-T+Real.sqrt (D T))/(2*T) ∧
    1/((d-c)*(e+c)/4)-(d-c)*(e+c)/4=
      (1-T-Real.sqrt (D T))/2
  let z1 := (c-x)*(y-c)/(4*T)
  let z2 := (d-c)*(e+c)/4
  have hz1 : 0<z1 := div_pos (mul_pos hcx hyc) (by positivity)
  have hz2 : 0<z2 := div_pos (mul_pos hdc (by linarith)) (by norm_num)
  have hi1 : 1/z1=(c+x)*(y+c)/(4*T) := by
    apply (div_eq_iff hz1.ne').2
    dsimp [z1]
    symm
    calc
      _=(c^2-x^2)*(y^2-c^2)/(16*T^2) := by ring
      _=((A-1)*(1-B))*T^2/(16*T^2) := by rw [hcX,hyC]; ring
      _=1 := by rw [h16]; field_simp [ht.ne']
  have hi2 : 1/z2=(d+c)*(c-e)/4 := by
    apply (div_eq_iff hz2.ne').2
    dsimp [z2]
    symm
    calc
      _=(d^2-c^2)*(c^2-e^2)/16 := by ring
      _=1 := by rw [hdC,hcE,h16]; norm_num
  change 0<z1 ∧ 0<z2 ∧ 1/z1-z1=_ ∧ 1/z2-z2=_
  refine ⟨hz1,hz2,?_,?_⟩
  · rw [hi1]
    dsimp [z1]
    calc
      _=(c^2+x*y)/(2*T) := by ring
      _=_ := by rw [hc2,hxy]
  · rw [hi2]
    dsimp [z2]
    calc
      _=(c^2-d*e)/2 := by ring
      _=_ := by rw [hc2,hde]

theorem match_radicals (k T S : ℝ) (hk : 0<k) (hk1 : k<1)
    (hw4 : W k<1/4)
    (hT : T=W k*(1-4*W k)/(1+W k)) (hS : S=1-4*W k)
    (hb : 5*T≤S^2) :
    k=r17 T ∧ (1-k)/(1+k)=r18 T := by
  have hz : 0<Z k := by
    unfold Z
    have hh := mul_pos (show 0<1-k by linarith) (show 0<1+k by positivity)
    nlinarith
  have hw : 0<W k := div_pos hk hz
  have hp : 0<1+k := by positivity
  have hm : 0<1-k := by linarith
  obtain ⟨ht,ht1,_,_,_,_⟩ := quadratic_data (W k) T S hw hw4 hT hS
  obtain ⟨hd,hsmall,hinv⟩ := small_branch (W k) T S hw hw4 hT hS hb
  obtain ⟨hr17,hr18,hi17,hi18⟩ := radical_data T ht ht1 hd
  have hkdiff : 1/k-k=1/W k := by
    unfold W Z
    field_simp [hk.ne',show 1-k^2≠0 from hz.ne']
    <;> ring
  let l := (1-k)/(1+k)
  have hl : 0<l := div_pos hm hp
  have hldiff : 1/l-l=4*W k := by
    dsimp [l]
    unfold W
    rw [show Z k=(1-k)*(1+k) by unfold Z; ring]
    field_simp [hm.ne',hp.ne']
    <;> ring
  refine ⟨invsub_injective hk hr17 (hkdiff.trans (hinv.trans hi17.symm)),?_⟩
  apply invsub_injective hl hr18
  rw [hldiff,hi18]
  linarith

end RNotes.PartI.Chapter02.T1RRRadicals


