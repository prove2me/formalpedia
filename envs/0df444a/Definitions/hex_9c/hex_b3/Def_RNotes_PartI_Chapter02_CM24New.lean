-- Prove2me | Definitions.hex_9c.hex_b3.Def_RNotes_PartI_Chapter02_CM24New
-- name    : RNotes_PartI_Chapter02_CM24New
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:05:56.63532+00:00
-- url     : https://prove2.me/theorems/9cb305d6-2e2c-59ed-b8da-26bd04a90f83
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.CM24New
-- statement:
--   Support module `RNotes.PartI.Chapter02.CM24New` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 22 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.CM24New of the rnote repository at 10f18208.

import Definitions.hex_6e.hex_21.Def_RNotes_PartI_Chapter02_CM24NewCore
import Definitions.hex_8d.hex_82.Def_RNotes_PartI_Chapter03_RRDegreeThreeTheta
import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartI.Chapter02.CM24New
open RNotes.PartI.Chapter02
open CM24KReduction
open Filter
open scoped BigOperators Topology
local notation "K" => AlgebraicReciprocity.K
local notation "qN" => AlgebraicReciprocity.q

private theorem tail_box (q : ℝ) (hq : 0<q) (hq1 : q<1) :
    ∃ t : ℝ, 1-q≤t ∧ t≤1-q+q^2 ∧ S q^5=q/t^5 := by
  have hx : |-q|<1 := by simpa [abs_of_pos hq] using hq1
  obtain ⟨t,ht,hl,_,_⟩ :=
    RRRealConvergence.cfTail_exists_limit (-q) hx 0
  have htL : 1-q≤t := by
    simpa [RRRealConvergence.gap,abs_of_pos hq] using hl
  have ht0 : 0<t := (sub_pos.mpr hq1).trans_le htL
  have htU : t≤1-q+q^2 := by
    apply le_of_tendsto ht
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    cases n with
    | zero => omega
    | succ m =>
      let u := cfTail (-q) m 1
      have hu0 : 0<u := RRRealConvergence.cfTail_pos _ hx _ _
      have hu : u≤1/(1-q) := by
        simpa [u,RRRealConvergence.gap,abs_of_pos hq] using
          (RRRealConvergence.cfTail_bounds (-q) hx m 1).2.1
      have hu' : (1-q)*u≤1 := by
        simpa [mul_comm] using (le_div_iff₀ (sub_pos.mpr hq1)).1 hu
      have hrat : q*(1-q)≤q/u := by
        apply (le_div_iff₀ hu0).2
        calc
          _ = q*((1-q)*u) := by ring
          _ ≤ q*1 := mul_le_mul_of_nonneg_left hu' hq.le
          _ = q := by ring
      change 1+(-q)^(0+1)/u≤1-q+q^2
      simp only [Nat.zero_add,pow_one,neg_div]
      nlinarith only [hrat]
  have hlim : Tendsto (srApprox q) atTop
      (nhds (q^((1:ℝ)/5)/t)) :=
    (tendsto_const_nhds (x := q^((1:ℝ)/5))).div ht ht0.ne'
  have hS := S_eq_of_tendsto hlim
  have hroot : (q^((1:ℝ)/5))^5=q := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hq.le]
    norm_num
  exact ⟨t,htL,htU,by rw [hS,div_pow,hroot]⟩

/-- Monotone elementary enclosure for the actual K, using the actual
continued fraction and the already-proved signed quintic identity.
No infinite product tail estimates, and no modular polynomial assumption. -/
theorem K_box (a L U : ℝ) (ha : 0<a) (hL : 1<L) (hLU : L≤U)
    (heL : L≤Real.exp (Real.pi*a)) (heU : Real.exp (Real.pi*a)≤U) :
    let wL := L*(1-1/L)^5
    let wU := U*(1-1/U+(1/L)^2)^5
    11+wL-1/wL≤K a ∧ K a≤11+wU-1/wU := by
  dsimp only
  let E := Real.exp (Real.pi*a)
  let q := qN a
  let wL := L*(1-1/L)^5
  let wU := U*(1-1/U+(1/L)^2)^5
  have hE : 0<E := Real.exp_pos _
  have hq : 0<q := CM24Core.nome_pos _
  have hq1 : q<1 := CM24Core.nome_lt_one a ha
  have hqE : q=1/E := by
    change Real.exp (-Real.pi*a) = 1 / Real.exp (Real.pi*a)
    rw [show -Real.pi*a=-(Real.pi*a) by ring,Real.exp_neg,one_div]
  have hLp : 0<L := by linarith
  have hUp : 0<U := hLp.trans_le hLU
  have hqL : 1/U≤q := by
    rw [hqE]
    exact one_div_le_one_div_of_le hE heU
  have hqU : q≤1/L := by
    rw [hqE]
    exact one_div_le_one_div_of_le hLp heL
  obtain ⟨t,htL,htU,hS5⟩ := tail_box q hq hq1
  have ht0 : 0<t := (sub_pos.mpr hq1).trans_le htL
  have hbase : 0<1-1/L := by
    have hi : 1/L<1 := (div_lt_iff₀ hLp).2 (by simpa using hL)
    linarith
  have htl : 1-1/L≤t := by linarith
  have htu : t≤1-1/U+(1/L)^2 := by
    have hs := pow_le_pow_left₀ hq.le hqU 2
    linarith only [htU,hqL,hs]
  let w := E*t^5
  have hw : 0<w := mul_pos hE (pow_pos ht0 _)
  have hwL : 0<wL := mul_pos hLp (pow_pos hbase _)
  have hwU : w≤wU :=
    mul_le_mul heU (pow_le_pow_left₀ ht0.le htu 5) (pow_nonneg ht0.le _) hUp.le
  have hl : wL≤w :=
    mul_le_mul heL (pow_le_pow_left₀ hbase.le htl 5)
      (pow_nonneg hbase.le _) hE.le
  have hk := CM24Core.signedRRAt q hq hq1
  unfold SpecialValueReduction.SignedRRAt at hk
  change 1/S q^5-S q^5=SpecialValueReduction.P (qN a)-11 at hk
  rw [← CM24Core.K_eq_P a ha,hS5,hqE] at hk
  have heq : 1/E/t^5=1/w := by
    dsimp [w]
    field_simp [hE.ne',ht0.ne'] <;> ring
  rw [heq] at hk
  have hinv : 1/(1/w)=w := by field_simp [hw.ne']
  rw [hinv] at hk
  have hK : K a=11+w-1/w := by linarith only [hk]
  change 11+wL-1/wL≤K a ∧ K a≤11+wU-1/wU
  rw [hK]
  exact ⟨sub_le_sub (show 11+wL≤11+w by linarith only [hl])
      (one_div_le_one_div_of_le hwL hl),
    sub_le_sub (show 11+w≤11+wU by linarith only [hwU])
      (one_div_le_one_div_of_le hw hwU)⟩

noncomputable def taylorLo (z : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 10, z^i / (i.factorial:ℝ)
noncomputable def taylorHi (z : ℝ) : ℝ :=
  taylorLo z+z^10*11/(Nat.factorial 10*10:ℝ)

private lemma exp8 (z : ℝ) : Real.exp z=(Real.exp (z/8))^8 := by
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem exp_box (x l u L U : ℝ) (hl : 0≤l) (hu : u≤8)
    (hxl : l≤x) (hxu : x≤u)
    (hL : L≤(taylorLo (l/8))^8)
    (hU : (taylorHi (u/8))^8≤U) :
    L≤Real.exp x ∧ Real.exp x≤U := by
  have h0 : 0≤l/8 := by positivity
  have hu0 : 0≤u/8 := by linarith
  have hu1 : u/8≤1 := by linarith
  have hsl : taylorLo (l/8)≤Real.exp (l/8) :=
    Real.sum_le_exp_of_nonneg h0 10
  have hsu : Real.exp (u/8)≤taylorHi (u/8) := by
    unfold taylorHi taylorLo
    have hexp := Real.exp_bound' hu0 hu1 (n := 10) (by decide)
    norm_num at hexp ⊢ <;> exact hexp
  have hsum : 0≤taylorLo (l/8) := by
    unfold taylorLo
    positivity
  have hlo := pow_le_pow_left₀ hsum hsl 8
  have hhi := pow_le_pow_left₀ (Real.exp_pos _).le hsu 8
  rw [← exp8 l] at hlo
  rw [← exp8 u] at hhi
  exact ⟨hL.trans (hlo.trans (Real.exp_le_exp.mpr hxl)),
    (Real.exp_le_exp.mpr hxu).trans (hhi.trans hU)⟩

-- Rational products, squares and finite Taylor sums in these certificates
-- are exact; no approximate theorem about exp is being assumed.
private lemma pi_sqrt_box (r l u L U : ℝ) (hl : 0≤l) (hu : 0≤u)
    (hlo : l^2<r) (hhi : r<u^2)
    (hL : L≤3.141592*l) (hU : 3.141593*u≤U) :
    L≤Real.pi*Real.sqrt r ∧ Real.pi*Real.sqrt r≤U := by
  have hsr : 0≤r := (sq_nonneg l).trans hlo.le
  have hs := Real.sq_sqrt hsr
  have hsl : l<Real.sqrt r := by
    by_contra! hn
    have hp := pow_le_pow_left₀ (Real.sqrt_nonneg r) hn 2
    linarith only [hp,hs,hlo]
  have hsu : Real.sqrt r<u := by
    by_contra! hn
    have hp := pow_le_pow_left₀ hu hn 2
    linarith only [hp,hs,hhi]
  exact ⟨hL.trans (mul_le_mul Real.pi_gt_d6.le hsl.le hl Real.pi_pos.le),
    (mul_le_mul Real.pi_lt_d6.le hsu.le (Real.sqrt_nonneg _) (by norm_num)).trans hU⟩

private theorem exp9_box :
    (67.68:ℝ)≤Real.exp (Real.pi*Real.sqrt (9/5)) ∧
    Real.exp (Real.pi*Real.sqrt (9/5))≤67.70 := by
  have h := pi_sqrt_box (9/5) 1.341640 1.341642 4.21488 4.21490
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact exp_box _ 4.21488 4.21490 67.68 67.70
    (by norm_num) (by norm_num) h.1 h.2
    (by norm_num [taylorLo,Finset.sum_range_succ])
    (by norm_num [taylorHi,taylorLo,Finset.sum_range_succ])

private theorem exp11_box :
    (105.60:ℝ)≤Real.exp (Real.pi*Real.sqrt (11/5)) ∧
    Real.exp (Real.pi*Real.sqrt (11/5))≤105.62 := by
  have h := pi_sqrt_box (11/5) 1.483239 1.483241 4.65973 4.65975
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact exp_box _ 4.65973 4.65975 105.60 105.62
    (by norm_num) (by norm_num) h.1 h.2
    (by norm_num [taylorLo,Finset.sum_range_succ])
    (by norm_num [taylorHi,taylorLo,Finset.sum_range_succ])

private theorem exp13_box :
    (158.48:ℝ)≤Real.exp (Real.pi*Real.sqrt (13/5)) ∧
    Real.exp (Real.pi*Real.sqrt (13/5))≤158.50 := by
  have h := pi_sqrt_box (13/5) 1.612451 1.612453 5.06565 5.06568
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact exp_box _ 5.06565 5.06568 158.48 158.50
    (by norm_num) (by norm_num) h.1 h.2
    (by norm_num [taylorLo,Finset.sum_range_succ])
    (by norm_num [taylorHi,taylorLo,Finset.sum_range_succ])


theorem k9_box : (73:ℝ)<k9 ∧ k9<74 := by
  have h := K_box (Real.sqrt (9/5)) 67.68 67.70
    (by positivity) (by norm_num) (by norm_num) exp9_box.1 exp9_box.2
  change _≤k9 ∧ k9≤_ at h
  norm_num at h
  constructor <;> linarith [h.1,h.2]

theorem k11_box : (111.5:ℝ)<k11 ∧ k11<111.8 := by
  have h := K_box (Real.sqrt (11/5)) 105.60 105.62
    (by positivity) (by norm_num) (by norm_num) exp11_box.1 exp11_box.2
  change _≤k11 ∧ k11≤_ at h
  norm_num at h
  constructor <;> linarith [h.1,h.2]

theorem k13_box : (164.4:ℝ)<k13 ∧ k13<164.7 := by
  have h := K_box (Real.sqrt (13/5)) 158.48 158.50
    (by positivity) (by norm_num) (by norm_num) exp13_box.1 exp13_box.2
  change _≤k13 ∧ k13≤_ at h
  norm_num at h
  constructor <;> linarith [h.1,h.2]

theorem k9_actual_interval : -74 < -k9 ∧ -k9 < -73 :=
  ⟨by linarith [k9_box.2],by linarith [k9_box.1]⟩

private theorem trace_box {x L U : ℝ} (hL : 0<L) (hxL : L<x) (hxU : x<U) :
    -(U+125/L) < trace x ∧ trace x < -(L+125/U) := by
  have hx : 0<x := hL.trans hxL
  have hUp : 0<U := hx.trans hxU
  have hl : 125/U≤125/x :=
    div_le_div_of_nonneg_left (by norm_num) hx hxU.le
  have hu : 125/x≤125/L :=
    div_le_div_of_nonneg_left (by norm_num) hL hxL.le
  unfold trace
  constructor <;> linarith

theorem k11_actual_interval : -113 < trace k11 ∧ trace k11 < -112 := by
  have h := trace_box (by norm_num : (0:ℝ)<111.5) k11_box.1 k11_box.2
  norm_num at h
  constructor <;> linarith [h.1,h.2]

theorem k13_actual_interval : -166 < trace k13 ∧ trace k13 < -165 := by
  have h := trace_box (by norm_num : (0:ℝ)<164.4) k13_box.1 k13_box.2
  norm_num at h
  constructor <;> linarith [h.1,h.2]

theorem k11_actual_branch : 12<k11 := by linarith [k11_box.1]
theorem k13_actual_branch : 12<k13 := by linarith [k13_box.1]


/-- Algebraic elimination of the signed degree-three identity, at the
self-dual level-five K value. All certificates are polynomial identities. -/
private theorem actual_p3_eliminate (u t v k : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hU : u^2-(11-5*Real.sqrt 5)*u-1=0)
    (hT : t^4-u*t^3+3*u*t^2+u*t-u^2=0)
    (hT5 : t^5=u^2*v)
    (hV : 1/v-v=k-11) : p3 (-k)=0 := by
  let s := Real.sqrt (5:ℝ)
  let d := 11-5*s
  have hs : s^2=5 := Real.sq_sqrt (by norm_num)
  change u^2-d*u-1=0 at hU
  -- The characteristic polynomial of t^5 modulo the monic quartic hT.
  have hpoly : (t^5)^4 + u^2*(-15-45*u+15*u^2-u^3)*(t^5)^3 +
      u^4*(45+528*u-45*u^2)*(t^5)^2 +
      u^5*(1+15*u+45*u^2-15*u^3)*(t^5)-u^10=0 := by
    linear_combination
      (t^16 + u*t^15 + (-3*u+u^2)*t^14 +
       (-u-6*u^2+u^3)*t^13 +
       (8*u^2-9*u^3+u^4)*t^12 +
       (-9*u^2-19*u^3+3*u^4)*t^11 +
       (u^2-30*u^3+8*u^4)*t^10 +
       (19*u^3+30*u^4-u^5)*t^9 +
       (6*u^3+136*u^4-6*u^5)*t^8 +
       (-u^3-30*u^4+19*u^5)*t^7 +
       (8*u^4+30*u^5+u^6)*t^6 +
       (-3*u^4-19*u^5+9*u^6)*t^5 +
       (u^4+9*u^5+8*u^6)*t^4 +
       (u^5+6*u^6-u^7)*t^3 +
       (u^6+3*u^7)*t^2+u^7*t+u^8)*hT
  rw [hT5] at hpoly
  have hfmul : u^7*(u*v^4+u*(-15-45*u+15*u^2-u^3)*v^3+
      u*(45+528*u-45*u^2)*v^2+
      (1+15*u+45*u^2-15*u^3)*v-u^3)=0 := by
    linear_combination hpoly
  have hf := (mul_eq_zero.mp hfmul).resolve_left (pow_ne_zero 7 hu)
  let P := v^4-d*v^3-d*v-1
  let Q := -(d^2-15*d+46)*v^3+(528-45*d)*v^2+
    (46-15*d)*v-d
  have hpqmul : u*(P+u*Q)=0 := by
    dsimp only [P,Q]
    linear_combination hf -
      ((-u^2+(15-d)*u)*v^3-45*u*v^2+(-15*u-1)*v-u)*hU
  have hpq := (mul_eq_zero.mp hpqmul).resolve_left hu
  have hnorm : P^2+d*P*Q-Q^2=0 := by
    linear_combination (P+(d-u)*Q)*hpq+Q^2*hU
  let w := v^2-11*v-1
  have htarget :
      (w^2+(1040*s-2250)*w*v+125*v^2)*
      (w^2-10*s*w*v+125*v^2)=0 := by
    dsimp only [P,Q,d] at hnorm
    dsimp only [w]
    linear_combination hnorm -
      (450*v+14900*v^2+219350*v^3+1197075*v^4-
       219350*v^5+14900*v^6-450*v^7+
       s*(-125*v-1875*v^2-5625*v^3-1750*v^4+
          5625*v^5-1875*v^6+125*v^7)+625*s^2*v^4)*hs
  have hdiv : 1/v=k-11+v := by linarith only [hV]
  have he := (div_eq_iff hv).mp hdiv
  have hw : w=(-k)*v := by
    dsimp only [w]
    linear_combination -he
  rw [hw] at htarget
  have hresult : v^4*p3 (-k)=0 := by
    rw [p3_factor]
    change v^4*(((-k)^2+(1040*s-2250)*(-k)+125)*
      ((-k)^2-10*s*(-k)+125))=0
    linear_combination htarget
  exact (mul_eq_zero.mp hresult).resolve_left (pow_ne_zero 4 hv)

/-- Specialization of the complex cubic identity to the signed real
continued fraction; this uses no assertion about a CM root. -/
private theorem signed_cubic_for_k9 (q : ℝ) (hq : 0<q) (hq1 : q<1) :
    (S (q^3)-S q^3)*(1+S q*S (q^3)^3)+
      3*S q^2*S (q^3)^2=0 := by
  let r := q^((1:ℝ)/5)
  let A := RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR (-q)
  let B := RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR (-(q^3))
  have hr0 : 0 < r := Real.rpow_pos_of_pos hq _
  have hr5 : r^5=q := by
    dsimp only [r]
    rw [← Real.rpow_natCast,← Real.rpow_mul hq.le]
    norm_num
  have hr35 : (r^3)^5 = q^3 := by
    calc
      _ = (r^5)^3 := by ring
      _ = _ := by rw [hr5]
  have hr3 : (q^3)^((1:ℝ)/5)=r^3 := by
    rw [← hr35, ← Real.rpow_natCast, ← Real.rpow_mul (pow_pos hr0 3).le]
    norm_num
  have hq3 : q^3<1 := pow_lt_one₀ hq.le hq1 (by decide)
  have hqa : |-q|<1 := by simpa [abs_of_pos hq] using hq1
  have hq3a : |-(q^3)|<1 := by
    simpa [abs_of_pos (pow_pos hq 3)] using hq3
  have hz0 : ((-q : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (neg_ne_zero.mpr hq.ne')
  have hz : ‖((-q : ℝ) : ℂ)‖<1 := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using hqa
  have h := RNotes.PartI.Chapter03.RRDegreeThreeTheta.degreeThree_unitC
    ((-q : ℝ) : ℂ) hz0 hz
  dsimp only at h
  have hA : (A:ℂ)=RNotes.PartI.Chapter03.RRThetaBridge.rrUnitC ((-q : ℝ) : ℂ) :=
    RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR_cast (-q) hqa
  have hcast : ((-(q^3) : ℝ) : ℂ) = (((-q : ℝ) : ℂ)^3) := by
    push_cast <;> ring
  have hB : (B:ℂ)=RNotes.PartI.Chapter03.RRThetaBridge.rrUnitC (((-q : ℝ) : ℂ)^3) := by
    rw [← hcast]
    exact RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR_cast (-(q^3)) hq3a
  rw [← hA,← hB] at h
  have hreal : (B-A^3)*(1+(-q)^2*A*B^3)=3*(-q)*A^2*B^2 := by
    exact_mod_cast h
  have hS1 : S q=r*A :=
    RNotes.PartI.Chapter03.RRThetaBridge.S_eq_rrUnit q hq hq1
  have hS3 : S (q^3)=r^3*B := by
    rw [RNotes.PartI.Chapter03.RRThetaBridge.S_eq_rrUnit
      (q^3) (pow_pos hq 3) hq3,hr3]
  rw [neg_sq, ← hr5] at hreal
  rw [hS1,hS3]
  linear_combination r^3*hreal

/-- Actual CM root, independent of the printed candidate radical. -/
theorem k9_actual_root : p3 (-k9)=0 := by
  let q := qN CM24Core.self5
  have hq : 0<q := CM24Core.nome_pos _
  have hq1 : q<1 := CM24Core.nome_lt_one _ CM24Core.self5_pos
  have hq3 : q^3<1 := pow_lt_one₀ hq.le hq1 (by decide)
  have ha : 3*CM24Core.self5=Real.sqrt (9/5) := by
    unfold CM24Core.self5
    rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 9),
      show Real.sqrt (9:ℝ)=3 by norm_num]
    ring
  have hqeq : q^3=qN (Real.sqrt (9/5)) := by
    dsimp only [q,AlgebraicReciprocity.q]
    rw [← Real.exp_nat_mul,← ha]
    congr 1 <;> norm_num <;> ring
  let x := S q
  let y := S (q^3)
  let u := x^5
  let v := y^5
  let t := x^2*y
  have hx : 0<x := (RRRealConvergence.srApprox_tendsto_S q hq hq1).2
  have hy : 0<y := (RRRealConvergence.srApprox_tendsto_S
    (q^3) (pow_pos hq 3) hq3).2
  have hu : u≠0 := pow_ne_zero 5 hx.ne'
  have hv : v≠0 := pow_ne_zero 5 hy.ne'
  have hUdiv := CM24Core.signedRRAt q hq hq1
  unfold SpecialValueReduction.SignedRRAt at hUdiv
  change 1/u-u=SpecialValueReduction.P (qN CM24Core.self5)-11 at hUdiv
  rw [← CM24Core.K_eq_P _ CM24Core.self5_pos,CM24Core.K_self5] at hUdiv
  have hU : u^2-(11-5*Real.sqrt 5)*u-1=0 := by
    have hd : 1/u=u+5*Real.sqrt 5-11 := by linarith only [hUdiv]
    have he := (div_eq_iff hu).mp hd
    linear_combination -he
  have hV := CM24Core.signedRRAt (q^3) (pow_pos hq 3) hq3
  unfold SpecialValueReduction.SignedRRAt at hV
  change 1/v-v=SpecialValueReduction.P (q^3)-11 at hV
  rw [hqeq,← CM24Core.K_eq_P _ (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<9/5))] at hV
  change 1/v-v=k9-11 at hV
  have hc := signed_cubic_for_k9 q hq hq1
  change (y-x^3)*(1+x*y^3)+3*x^2*y^2=0 at hc
  have hT : t^4-u*t^3+3*u*t^2+u*t-u^2=0 := by
    dsimp only [t,u]
    linear_combination x^7*hc
  have hT5 : t^5=u^2*v := by
    dsimp only [t,u,v]
    ring
  exact actual_p3_eliminate u t v k9 hu hv hU hT hT5 hV

end RNotes.PartI.Chapter02.CM24New


