-- Prove2me | Definitions.hex_af.hex_7c.Def_RNotes_PartI_Chapter02_T2Algebra
-- name    : RNotes_PartI_Chapter02_T2Algebra
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T01:40:49.27961+00:00
-- url     : https://prove2.me/theorems/af7ca069-31ea-5072-a32d-b510cde349bb
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.T2Algebra
-- statement:
--   Support module `RNotes.PartI.Chapter02.T2Algebra` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 16 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.T2Algebra of the rnote repository at 10f18208.

import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartI.Chapter02.T2Algebra

def A (t : ℝ) : ℝ := 1-2*t-2*t^2+t^3
def B (t : ℝ) : ℝ := 1-4*t-4*t^5+t^6
def D (t : ℝ) : ℝ := 1-4*t-10*t^3-4*t^5+t^6

def etaPoly (P Q : ℝ) : ℝ :=
  P^4*Q^4+25*P^2*Q^2-Q^6+4*P*Q^5+4*P^5*Q-P^6

def cross (u v : ℝ) : ℝ := v-u^2-u*v^3-u^3*v^2

-- Integer polynomial quotient computed independently by exact division.
def crossMultiplier (u v : ℝ) : ℝ :=
    u^9*(v^4) +
    u^8*(-4*v^5  + 2*v^4  + 4*v^3 -v^2) +
    u^7*(-v^8 -4*v^7 -2*v^6 -13*v^5 -6*v^4  + 16*v^3 -4*v^2) +
    u^6*(-4*v^8 -16*v^7 -3*v^6  + 14*v^5 -12*v^4  + 3*v^3 -2*v^2) +
    u^5*(v^9  + 2*v^8 -6*v^7 -12*v^6  + 28*v^5  + 28*v^4 -14*v^3 -13*v^2  + 4*v) +
    u^4*(4*v^8  + 13*v^7 -14*v^6 -28*v^5  + 28*v^4  + 12*v^3 -6*v^2 -2*v  + 1) +
    u^3*(-2*v^7 -3*v^6 -12*v^5 -14*v^4 -3*v^3  + 16*v^2 -4*v) +
    u^2*(4*v^7  + 16*v^6  + 6*v^5 -13*v^4  + 2*v^3 -4*v^2  + v) +
    u*(-v^7 -4*v^6  + 2*v^5  + 4*v^4) +
    (-v^5)

set_option maxHeartbeats 0 in
theorem cleared_cross_certificate (u v : ℝ) :
    let p := 1-u-u^2
    let q := 1-v-v^2
    u^2*v^2*p^4*q^4+25*u^4*v^4*p^2*q^2-u^6*q^6+
      4*u^5*v*p*q^5+4*u*v^5*p^5*q-v^6*p^6 =
        cross u v * crossMultiplier u v := by
  simp only [cross,crossMultiplier]
  ring

set_option maxHeartbeats 0 in
theorem etaPoly_of_cross (u v P Q : ℝ)
    (hu : 0<u) (hv : 0<v)
    (hP : P=1/u-1-u) (hQ : Q=1/v-1-v)
    (hc : cross u v=0) : etaPoly P Q=0 := by
  have hp : P=(1-u-u^2)/u := by
    rw [hP]
    field_simp [hu.ne'] <;> ring
  have hq : Q=(1-v-v^2)/v := by
    rw [hQ]
    field_simp [hv.ne'] <;> ring
  let p := 1-u-u^2
  let q := 1-v-v^2
  have hcleared : u^6*v^6*etaPoly P Q =
      u^2*v^2*p^4*q^4+25*u^4*v^4*p^2*q^2-u^6*q^6+
        4*u^5*v*p*q^5+4*u*v^5*p^5*q-v^6*p^6 := by
    rw [hp,hq]
    dsimp only [p,q]
    unfold etaPoly
    field_simp [hu.ne',hv.ne'] <;> ring
  have hcert := cleared_cross_certificate u v
  change u^2*v^2*p^4*q^4+25*u^4*v^4*p^2*q^2-u^6*q^6+
      4*u^5*v*p*q^5+4*u*v^5*p^5*q-v^6*p^6 =
        cross u v * crossMultiplier u v at hcert
  have hz : u^6*v^6*etaPoly P Q=0 := by
    rw [hcleared,hcert,hc,zero_mul]
  exact (mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (pow_ne_zero _ hu.ne') (pow_ne_zero _ hv.ne'))

theorem quartic_of_eta (t s P Q : ℝ)
    (ht : 0<t) (hs : 0<s)
    (hP : P=s/t) (hQ : Q=s/t^2)
    (hM : etaPoly P Q=0) :
    s^4-B t*s^2+25*t^6=0 := by
  have h : t^12*etaPoly P Q =
      s^4*(s^4-B t*s^2+25*t^6) := by
    rw [hP,hQ]
    unfold etaPoly B
    field_simp [ht.ne'] <;> ring
  rw [hM,mul_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hs.ne')

theorem branch_from_PQ (t s P Q : ℝ)
    (ht : 0<t) (hP : P=s/t) (hQ : Q=s/t^2)
    (hPQ : 5≤P*Q) : 5*t^3 ≤ s^2 := by
  have he : (P*Q)*t^3=s^2 := by
    rw [hP,hQ]
    field_simp [ht.ne'] <;> ring
  rw [← he]
  exact mul_le_mul_of_nonneg_right hPQ (pow_nonneg ht.le _)

theorem sq_unique {x y : ℝ} (hx : 0≤x) (hy : 0≤y)
    (h : x^2=y^2) : x=y := by
  have hf : (x-y)*(x+y)=0 := by linear_combination h
  rcases mul_eq_zero.mp hf with h0|h0 <;> linarith

theorem invsub_injective {x y : ℝ} (hx : 0<x) (hy : 0<y)
    (he : 1/x-x=1/y-y) : x=y := by
  have hf : (x-y)*(1+x*y)=0 := by
    calc
      _=((1/y-y)-(1/x-x))*(x*y) := by
        field_simp [hx.ne',hy.ne'] <;> ring
      _=0 := by rw [he,sub_self,zero_mul]
  exact sub_eq_zero.mp
    ((mul_eq_zero.mp hf).resolve_right
      (by positivity : 0<1+x*y).ne')

lemma A_square (t : ℝ) : A t^2=B t+10*t^3 := by
  unfold A B
  ring

lemma A_pos (t : ℝ) (ht : 0<t) (htb : t≤1/3) : 0<A t := by
  have h2 := pow_le_pow_left₀ ht.le htb 2
  have h3 := pow_nonneg ht.le 3
  unfold A
  norm_num at h2
  linarith

theorem select_root (t s : ℝ)
    (ht : 0<t) (htb : t≤1/3) (hs : 0<s)
    (hq : s^4-B t*s^2+25*t^6=0)
    (hb : 5*t^3 ≤ s^2) :
    0≤D t ∧ s=(A t+Real.sqrt (D t))/2 := by
  let w := 5*t^3/s
  have hw : 0<w := by dsimp [w]; positivity
  have hsw : s*w=5*t^3 := by
    dsimp [w]
    field_simp [hs.ne'] <;> ring
  have hsw2 : s^2*w^2=25*t^6 := by
    calc
      _=(s*w)^2 := by ring
      _=_ := by rw [hsw]; ring
  have hh : s^2*(s^2+w^2-B t)=0 := by
    linear_combination hq+hsw2
  have hsum : s^2+w^2=B t :=
    sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hs.ne'))
  have hwle : w≤ s := by
    dsimp [w]
    apply (div_le_iff₀ hs).2
    simpa only [pow_two] using hb
  have hplus : (s+w)^2=A t^2 := by
    linear_combination hsum+2*hsw-A_square t
  have hminus : (s-w)^2=D t := by
    have hD : D t=B t-10*t^3 := by unfold D B; ring
    linear_combination hsum-2*hsw-hD
  have hd : 0≤D t := hminus ▸ sq_nonneg (s-w)
  have hA := sq_unique (by positivity : 0≤ s+w) (A_pos t ht htb).le hplus
  have hR := sq_unique (sub_nonneg.mpr hwle) (Real.sqrt_nonneg (D t))
    (hminus.trans (Real.sq_sqrt hd).symm)
  exact ⟨hd,by linarith⟩

/-- Inverse differences for the two genuine positive RR values. -/
theorem inverse_data (t s P Q u v : ℝ)
    (ht : 0<t) (htb : t≤1/3) (hs : 0<s)
    (hP : P=s/t) (hQ : Q=s/t^2)
    (hu : P=1/u-1-u) (hv : Q=1/v-1-v)
    (hM : etaPoly P Q=0) (hPQ : 5≤P*Q) :
    0≤D t ∧
      1/u-u=(1-2*t^2+t^3+Real.sqrt (D t))/(2*t) ∧
      1/v-v=(1-2*t+t^3+Real.sqrt (D t))/(2*t^2) := by
  obtain ⟨hd,he⟩ := select_root t s ht htb hs
    (quartic_of_eta t s P Q ht hs hP hQ hM)
    (branch_from_PQ t s P Q ht hP hQ hPQ)
  refine ⟨hd,?_,?_⟩
  · have hu' : 1/u-u=P+1 := by linarith
    rw [hu',hP,he]
    unfold A
    field_simp [ht.ne'] <;> ring
  · have hv' : 1/v-v=Q+1 := by linarith
    rw [hv',hQ,he]
    unfold A
    field_simp [ht.ne'] <;> ring

end RNotes.PartI.Chapter02.T2Algebra


