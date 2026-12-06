-- Prove2me | Definitions.hex_a0.hex_91.Def_RNotes_PartI_Chapter02_T1RRAlgebra
-- name    : RNotes_PartI_Chapter02_T1RRAlgebra
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T01:19:29.614173+00:00
-- url     : https://prove2.me/theorems/a091d813-569b-5163-94c3-76e6f4a13eaa
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.T1RRAlgebra
-- statement:
--   Support module `RNotes.PartI.Chapter02.T1RRAlgebra` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 16 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.T1RRAlgebra of the rnote repository at 10f18208.

import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# t₁ and RR CF algebra for Entry 2.6.2

This file provides the algebraic machinery for the t₁ parameter and its relation
to the Rogers-Ramanujan continued fraction, used in the refutation of Entry 2.6.2's
literal statement (Q16946).
-/

namespace RNotes.PartI.Chapter02.T1RRAlgebra

noncomputable section

def Z (k : ℝ) := 1-k^2
def G (k : ℝ) := 1-4*k-k^2
def H (k : ℝ) := 1+k-k^2
def W (k : ℝ) := k/Z k
def D (T : ℝ) := 1-18*T+T^2

theorem factor_u (k : ℝ) :
    (1+k)^4-11*k*(1-k)^2*(1+k)^2-k^2*(1-k)^4 =
      G k^2*H k := by
  unfold G H
  ring

theorem factor_v (k : ℝ) :
    (1-k)^2-11*k^2*(1+k)*(1-k)-k^4*(1+k)^2 =
      G k*H k^2 := by
  unfold G H
  ring

theorem sq_unique {a b : ℝ} (ha : 0≤a) (hb : 0≤b)
    (h : a^2=b^2) : a=b := by
  have hf : (a-b)*(a+b)=0 := by linear_combination h
  rcases mul_eq_zero.mp hf with h0|h0 <;> linarith

theorem cube_unique {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (h : a^3=b^3) : a=b := by
  have hf : (a-b)*(a^2+a*b+b^2)=0 := by linear_combination h
  rcases mul_eq_zero.mp hf with h0|h0
  · exact sub_eq_zero.mp h0
  · exact ((show 0<a^2+a*b+b^2 by positivity).ne' h0).elim

theorem invsub_injective {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (he : 1/a-a=1/b-b) : a=b := by
  have hf : (a-b)*(1+a*b)=0 := by
    calc
      _=((1/b-b)-(1/a-a))*(a*b) := by
        field_simp [ha.ne',hb.ne']
        <;> ring
      _=0 := by rw [he,sub_self,zero_mul]
  rcases mul_eq_zero.mp hf with h0|h0
  · exact sub_eq_zero.mp h0
  · exact ((show 0<1+a*b by positivity).ne' h0).elim

/-- Internal fifth-power parameterization, not the public task-03 formulas. -/
theorem parameters (u v k : ℝ) (hu : 0<u) (hv : 0<v)
    (hk : k=u*v^2) (he : v*(1-k)=u^2*(1+k)) :
    0<k ∧ k<1 ∧
    u^5=k*((1-k)/(1+k))^2 ∧
    v^5=k^2/((1-k)/(1+k)) := by
  have hk0 : 0<k := by rw [hk]; positivity
  have hkp : 0<1+k := by positivity
  have hkm : 0<1-k := by
    by_contra! hn
    have hbad := mul_nonpos_of_nonneg_of_nonpos hv.le hn
    have hgood := mul_pos (pow_pos hu 2) hkp
    linarith
  let l := (1-k)/(1+k)
  have hl : 0<l := div_pos hkm hkp
  have hu2 : u^2=v*l := by
    change u^2 = v*((1-k)/(1+k))
    rw [← mul_div_assoc]
    exact (eq_div_iff hkp.ne').2 he.symm
  have hU : u^5=k*l^2 := by
    calc
      _=u*(u^2)^2 := by ring
      _=u*(v*l)^2 := by rw [hu2]
      _=(u*v^2)*l^2 := by ring
      _=_ := by rw [hk]
  have hV : v^5=k^2/l := by
    apply (eq_div_iff hl.ne').2
    calc
      _=v^4*(v*l) := by ring
      _=v^4*u^2 := by rw [← hu2]
      _=(u*v^2)^2 := by ring
      _=_ := by rw [hk]
  exact ⟨hk0,by linarith,hU,hV⟩

/-- The eta numerators factor exactly; nonzero 1±k is explicit. -/
theorem eta_factor (k U V P Q : ℝ)
    (hk : 0<k) (hk1 : k<1)
    (hU : U=k*((1-k)/(1+k))^2)
    (hV : V=k^2/((1-k)/(1+k)))
    (hP : P^6=1/U-U-11) (hQ : Q^6=1/V-V-11) :
    P^6=G k^2*H k/(k*Z k^2) ∧
    Q^6=G k*H k^2/(k^2*Z k) := by
  have hm : 0<1-k := by linarith
  have hp : 0<1+k := by positivity
  have hZ : Z k=(1-k)*(1+k) := by unfold Z; ring
  have hz : 0<Z k := by rw [hZ]; positivity
  constructor
  · rw [hP,hU]
    calc
      _=((1+k)^4-11*k*(1-k)^2*(1+k)^2-k^2*(1-k)^4)/
          (k*Z k^2) := by
        rw [hZ]
        field_simp [hk.ne',hm.ne',hp.ne']
        <;> ring
      _=_ := by rw [factor_u]
  · rw [hQ,hV]
    calc
      _=((1-k)^2-11*k^2*(1+k)*(1-k)-k^4*(1+k)^2)/
          (k^2*Z k) := by
        rw [hZ]
        field_simp [hk.ne',hm.ne',hp.ne']
        <;> ring
      _=_ := by rw [factor_v]

/-- T and S in the single quadratic variable w. -/
theorem reduced (k t s U V P Q : ℝ)
    (hk : 0<k) (hk1 : k<1)
    (ht : 0<t) (hs : 0<s) (hP0 : 0<P) (hQ0 : 0<Q)
    (hU : U=k*((1-k)/(1+k))^2)
    (hV : V=k^2/((1-k)/(1+k)))
    (hP : P^6=1/U-U-11) (hQ : Q^6=1/V-V-11)
    (hPt : P=s/t) (hQt : Q=s/t^2) :
    0<W k ∧ W k<1/4 ∧
    t^6=W k*(1-4*W k)/(1+W k) ∧ s^2=1-4*W k := by
  have hz : 0<Z k := by
    unfold Z
    have hh : 0<(1-k)*(1+k) := mul_pos (by linarith) (by positivity)
    nlinarith
  have hh : 0<H k := by
    have he : H k=Z k+k := by unfold H Z; ring
    rw [he]
    positivity
  obtain ⟨hP6,hQ6⟩ := eta_factor k U V P Q hk hk1 hU hV hP hQ
  have hg : 0<G k := by
    by_contra! hn
    have hbad : G k*H k^2/(k^2*Z k)≤0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg _)) (by positivity)
    rw [← hQ6] at hbad
    exact (not_le_of_gt (pow_pos hQ0 6)) hbad
  have hw : 0<W k := div_pos hk hz
  have hw4 : W k<1/4 := by
    unfold W
    apply (div_lt_iff₀ hz).2
    unfold G at hg
    unfold Z
    linarith
  have ht' : t=P/Q := by
    rw [hPt,hQt]
    field_simp [ht.ne',hs.ne']
    <;> ring
  have hs' : s=P^2/Q := by
    rw [hPt,hQt]
    field_simp [ht.ne',hs.ne']
    <;> ring
  have hT : t^6=k*G k/(Z k*H k) := by
    calc
      _=P^6/Q^6 := by rw [ht',div_pow]
      _=_ := by
        rw [hP6,hQ6]
        field_simp [hk.ne',hz.ne',hh.ne',hg.ne']
        <;> ring
  have hS6 : s^6=(G k/Z k)^3 := by
    calc
      _=(P^6)^2/Q^6 := by rw [hs',div_pow]; ring
      _=_ := by
        rw [hP6,hQ6]
        field_simp [hk.ne',hz.ne',hh.ne',hg.ne']
        <;> ring
  have hS : s^2=G k/Z k :=
    cube_unique (pow_pos hs 2) (div_pos hg hz)
      (by calc
        (s^2)^3=s^6 := by ring
        _=_ := hS6)
  have hgw : G k/Z k=1-4*W k := by
    unfold G W Z
    field_simp [show 1-k^2≠0 from hz.ne']
    <;> ring
  have hhw : H k/Z k=1+W k := by
    unfold H W Z
    field_simp [show 1-k^2≠0 from hz.ne']
    <;> ring
  refine ⟨hw,hw4,?_,hS.trans hgw⟩
  calc
    t^6=k*G k/(Z k*H k) := hT
    _=W k*(G k/Z k)/(H k/Z k) := by
      unfold W
      field_simp [hz.ne',hh.ne']
      <;> ring
    _=_ := by rw [hgw,hhw]

/-- Branch-free quadratic and its exact discriminant. -/
theorem quadratic_data (w T S : ℝ) (hw : 0<w) (hw4 : w<1/4)
    (hT : T=w*(1-4*w)/(1+w)) (hS : S=1-4*w) :
    0<T ∧ T<1 ∧ 0<S ∧
    4*w^2+(T-1)*w+T=0 ∧
    S^2-(1+T)*S+5*T=0 ∧ (1-T-8*w)^2=D T := by
  have hp : 0<1+w := by positivity
  have hn : 0<1-4*w := by linarith
  have ht0 : 0<T := by rw [hT]; positivity
  have ht1 : T<1 := by
    rw [hT]
    apply (div_lt_iff₀ hp).2
    nlinarith [sq_nonneg w]
  have he : T*(1+w)=w*(1-4*w) := (eq_div_iff hp.ne').mp hT
  have hq : 4*w^2+(T-1)*w+T=0 := by linear_combination he
  have hs : 0<S := by rw [hS]; linarith
  refine ⟨ht0,ht1,hs,hq,?_,?_⟩
  · rw [hS]
    linear_combination 4*hq
  · unfold D
    linear_combination 16*hq

/-- Select the small root for w from the actual plus branch of S. -/
theorem small_branch (w T S : ℝ) (hw : 0<w) (hw4 : w<1/4)
    (hT : T=w*(1-4*w)/(1+w)) (hS : S=1-4*w)
    (hb : 5*T≤S^2) :
    0≤D T ∧ 8*w=1-T-Real.sqrt (D T) ∧
    1/w=(1-T+Real.sqrt (D T))/(2*T) := by
  obtain ⟨ht0,ht1,hs,hq,hS2,hD⟩ := quadratic_data w T S hw hw4 hT hS
  have hdisc : 0≤D T := by rw [← hD]; positivity
  have hsign : 0≤2*S-1-T := by
    by_contra! hn
    have hbad := mul_neg_of_pos_of_neg hs hn
    nlinarith
  have hsign' : 0≤1-T-8*w := by rw [hS] at hsign; linarith
  have hroot : Real.sqrt (D T)=1-T-8*w :=
    sq_unique (Real.sqrt_nonneg _) hsign'
      ((Real.sq_sqrt hdisc).trans hD.symm)
  have hmul : w*(1-T+Real.sqrt (D T))=2*T := by
    rw [hroot]
    linear_combination -2*hq
  refine ⟨hdisc,by linarith,?_⟩
  apply (div_eq_div_iff hw.ne' (by positivity : 2*T≠0)).2
  linarith

theorem branch_from_pq (t s P Q : ℝ) (ht : 0<t) (hs : 0<s)
    (hP : P=s/t) (hQ : Q=s/t^2) (hb : Real.sqrt 5≤P*Q) :
    5*t^6≤(s^2)^2 := by
  have hh : (P*Q)^2*t^6=(s^2)^2 := by
    rw [hP,hQ]
    field_simp [ht.ne']
    <;> ring
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg 5) hb 2
  rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)] at h
  exact (mul_le_mul_of_nonneg_right h (pow_nonneg ht.le 6)).trans_eq hh

end

end RNotes.PartI.Chapter02.T1RRAlgebra


