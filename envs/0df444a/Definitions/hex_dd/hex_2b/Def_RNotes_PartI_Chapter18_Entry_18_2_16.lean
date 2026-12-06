-- Prove2me | Definitions.hex_dd.hex_2b.Def_RNotes_PartI_Chapter18_Entry_18_2_16
-- name    : RNotes_PartI_Chapter18_Entry_18_2_16
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:52:21.463313+00:00
-- url     : https://prove2.me/theorems/dd2b6984-b28d-5903-b20b-723ccaff5206
-- title:
--   Lost Notebook formalization support module PartI.Chapter18.Entry_18_2_16
-- statement:
--   Support module `RNotes.PartI.Chapter18.Entry_18_2_16` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 32 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter18.Entry_18_2_16 of the rnote repository at 10f18208.

import Definitions.hex_8a.hex_aa.Def_RNotes_PartI_Chapter18_Statements
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Definitions.hex_04.hex_ec.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaAddition
import Definitions.hex_3c.hex_24.Def_RNotes_PartII_Chapter01_QPochhammerLogDerivative
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 18.2.16

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 18.2.16.
The statement is the proposition `RNotes.PartI.Chapter18.entry16` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter18.Entry_18_2_16

open RNotes RNotes.PartI.Chapter18


open Filter
open scoped BigOperators Topology
open RNotes.PartIII.Basic.QSeries
open RNotes.PartIII.Chapter02.Entry_2_1_2.GDup
open RNotes.PartII.Chapter01.QPochhammerLogDerivative

noncomputable section

private abbrev qp := qPochhammerInfinity
private abbrev B := thetaPair212
private abbrev L := thetaLog212
private def E (q : ℂ) : ℂ := qp q q
private def U (q : ℂ) : ℂ := qp (-q) q

/-! Product and orbit lemmas adapted from the pinned Entries 18.2.1,
18.2.12 and 18.2.13. All are local proofs, not imports of other entry claims. -/

private theorem diskPow (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) (hn : n ≠ 0) :
    ‖q^n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hn

private theorem poch_ne (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz : ‖z‖ < 1) :
    qp z Q ≠ 0 :=
  qPochhammerInfinity_ne_zero z Q hQ
    (qPochhammerFactor_ne_zero_of_norm_lt_one hz hQ)

private theorem E_ne (Q : ℂ) (hQ : ‖Q‖ < 1) : E Q ≠ 0 :=
  poch_ne Q Q hQ hQ

private theorem U_ne (Q : ℂ) (hQ : ‖Q‖ < 1) : U Q ≠ 0 :=
  poch_ne Q (-Q) hQ (by simpa using hQ)

private theorem unit_avoid (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hz : ‖z‖=1) (hz1 : z ≠ 1) : ∀ m : ℤ, z ≠ Q^m := by
  intro m hm
  have he : ‖Q‖^m=‖Q‖^(0:ℤ) := by rw [zpow_zero,← norm_zpow,← hm,hz]
  have hm0 : m=0 := zpow_right_injective₀ (norm_pos_iff.mpr hQ0) (ne_of_lt hQ) he
  exact hz1 (by simpa [hm0] using hm)

private theorem BnegOne (Q : ℂ) (hQ : ‖Q‖ < 1) :
    B Q (-1)=2*U Q^2 := by
  change qPochhammerInf (-1) Q*qPochhammerInf (Q/(-1)) Q=_
  rw [poch_head212 Q (-1) hQ]
  simp only [mul_neg,mul_one,div_neg,div_one,sub_neg_eq_add]
  change (1+1)*U Q*U Q=2*U Q^2
  ring

private theorem phi_neg (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) :
    phi (-Q)=E Q/U Q := by
  have hphi : phi (-Q)=ramanujanTheta (-Q) (-Q) := by
    unfold phi ramanujanTheta
    apply tsum_congr
    intro n
    rw [thetaTerm_eq_jacobiTerm_of_sq (-Q) (-Q) (-Q)
      (neg_ne_zero.mpr hQ0) (neg_ne_zero.mpr hQ0) (by ring) n,
      div_self (neg_ne_zero.mpr hQ0),one_zpow,one_mul]
  have h2 := diskPow Q hQ 2 (by decide)
  have hd : ‖(-Q)*(-Q)‖ < 1 := by
    rw [show (-Q)*(-Q)=Q^2 by ring]; exact h2
  rw [hphi,ramanujanTheta_eq_thetaProduct _ _ (neg_ne_zero.mpr hQ0)
    (neg_ne_zero.mpr hQ0) hd]
  let A := qp Q (Q^2)
  have hs : E Q=A*E (Q^2) := by
    simpa only [E,A,← pow_two] using qPochhammerInfinity_even_odd Q Q hQ
  have hm : E Q*U Q=E (Q^2) := qPochhammerInfinity_mul_neg Q Q hQ
  have hau : A*U Q=1 := by
    apply mul_right_cancel₀ (E_ne _ h2)
    calc
      _ = E Q*U Q := by rw [hs]; ring
      _ = _ := by rw [hm,one_mul]
  unfold ramanujanThetaProduct
  rw [neg_neg,show (-Q)*(-Q)=Q^2 by ring]
  change A*A*E (Q^2)=E Q/U Q
  apply (eq_div_iff (U_ne Q hQ)).2
  calc
    _ = (A*U Q)*(A*E (Q^2)) := by ring
    _ = _ := by rw [hau,one_mul,← hs]

private lemma orbitZero181 (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) (m : ℤ) :
    thetaPair212 Q (Q^m) = 0 := by
  have hh := orbit_predicate_transport212 Q 1 hQ0 one_ne_zero
    (fun w => thetaPair212 Q w = 0) (by
      intro w hw
      change thetaPair212 Q (Q*w) = 0 ↔ thetaPair212 Q w = 0
      rw [thetaPair_shift212 Q w hQ hQ0 hw]
      simp [hw]) m
  simpa only [mul_one] using hh.mpr (thetaPair_one212 Q hQ)

private def modThree : Fin 3 × ℕ ≃ ℕ where
  toFun x := 3*x.2+x.1.val
  invFun n := (⟨n%3,Nat.mod_lt _ (by decide)⟩,n/3)
  left_inv x := by
    rcases x with ⟨i,n⟩
    have hi := i.isLt
    apply Prod.ext
    · apply Fin.ext
      change (3*n+i.val)%3=i.val
      omega
    · change (3*n+i.val)/3=n
      omega
  right_inv n := by
    change 3*(n/3)+n%3=n
    omega

private theorem qp_split3 (a Q : ℂ) (hQ : ‖Q‖ < 1) :
    qp a Q = ∏ i : Fin 3, qp (a*Q^i.val) (Q^3) := by
  let f := qPochhammerFactor a Q
  have hm : Multipliable (fun x : Fin 3 × ℕ => f (modThree x)) :=
    (modThree.multipliable_iff (f := f)).mpr (qPochhammer_converges a Q hQ).multipliable
  have hrow (i : Fin 3) :
      (fun n : ℕ => f (modThree (i,n))) =
        qPochhammerFactor (a*Q^i.val) (Q^3) := by
    funext n
    simp only [f,modThree,Equiv.coe_fn_mk,qPochhammerFactor,pow_add,pow_mul]
    ring
  have hQ3 := diskPow Q hQ 3 (by decide)
  have hrows (i : Fin 3) : Multipliable (fun n : ℕ => f (modThree (i,n))) := by
    rw [hrow]
    exact (qPochhammer_converges _ _ hQ3).multipliable
  calc
    qp a Q = ∏' x : Fin 3 × ℕ, f (modThree x) :=
      (modThree.tprod_eq f).symm
    _ = ∏' i : Fin 3, ∏' n : ℕ, f (modThree (i,n)) :=
      hm.tprod_prod' hrows
    _ = ∏' i : Fin 3, qp (a*Q^i.val) (Q^3) := by
      apply tprod_congr
      intro i
      rw [hrow]
      rfl
    _ = _ := by rw [tprod_fintype]


private theorem split_three (a q : ℂ) (hq : ‖q‖ < 1) :
    qp a q = qp a (q^3)*qp (a*q) (q^3)*qp (a*q^2) (q^3) := by
  rw [qp_split3 a q hq]
  norm_num [Fin.prod_univ_succ] <;> ring

private theorem quot_square (q : ℂ) (hq0 : q ≠ 0) : q^3/q^2=q := by
  apply (div_eq_iff (pow_ne_zero 2 hq0)).2
  ring

private theorem quot_neg (q : ℂ) (hq0 : q ≠ 0) : q^3/(-q)=-(q^2) := by
  apply (div_eq_iff (neg_ne_zero.mpr hq0)).2
  ring

private theorem E_split (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    E q = B (q^3) (q^2)*E (q^3) := by
  have hs := split_three q q hq
  rw [show q*q=q^2 by ring,show q*q^2=q^3 by ring] at hs
  change qp q q = (qp (q^2) (q^3)*qp (q^3/q^2) (q^3))*qp (q^3) (q^3)
  rw [quot_square q hq0,hs] <;> ring

private theorem U_split (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    U q = B (q^3) (-q)*U (q^3) := by
  have hs := split_three (-q) q hq
  rw [show (-q)*q=-(q^2) by ring,show (-q)*q^2=-(q^3) by ring] at hs
  change qp (-q) q = (qp (-q) (q^3)*qp (q^3/(-q)) (q^3))*qp (-(q^3)) (q^3)
  rw [quot_neg q hq0,hs]

private theorem BnegBase (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) :
    B Q (-Q)=2*U Q^2 := by
  have h := thetaPair_reflect212 Q (-1) hQ0 (by norm_num)
  change B Q (Q/(-1:ℂ)) = B Q (-1) at h
  rw [show Q/(-1:ℂ)=-Q by ring,BnegOne Q hQ] at h
  exact h

private theorem LnegOne (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) :
    L Q (-1) = -1/2 := by
  have ha := unit_avoid Q (-1) hQ hQ0 (by norm_num) (by norm_num)
  have h := thetaLog_inv212 Q (-1) hQ hQ0 (by norm_num) ha
  change L Q ((-1:ℂ)⁻¹) = -1-L Q (-1) at h
  norm_num at h
  linear_combination (1/2:ℂ)*h

private theorem LnegBase (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) :
    L Q (-Q) = 1/2 := by
  have ha := unit_avoid Q (-1) hQ hQ0 (by norm_num) (by norm_num)
  have h := thetaLog_shift212 Q (-1) hQ hQ0 (by norm_num) ha
  change L Q (Q*(-1)) = L Q (-1)+1 at h
  rw [show Q*(-1)=-Q by ring,LnegOne Q hQ hQ0] at h
  linear_combination h

/-- Specialize the theta logarithmic addition formula at (-q,-q,-q)
with base q^3. The numerator pair is B(q^3,q^2); the final
denominator pair is B(q^3,-q^3). -/
private theorem theta_special (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    phi (-q)^3/phi (-(q^3)) = 1+6*L (q^3) (-q) := by
  let Q := q^3
  have hQ : ‖Q‖ < 1 := diskPow q hq 3 (by decide)
  have hQ0 : Q ≠ 0 := pow_ne_zero 3 hq0
  have hnq : -q ≠ 0 := neg_ne_zero.mpr hq0
  have hEq := E_ne q hq
  have hUq := U_ne q hq
  have hE := E_ne Q hQ
  have hU := U_ne Q hQ
  have hEs : E q=B Q (q^2)*E Q := E_split q hq hq0
  have hUs : U q=B Q (-q)*U Q := U_split q hq hq0
  have hBp : B Q (q^2) ≠ 0 := by
    intro h
    rw [h,zero_mul] at hEs
    exact hEq hEs
  have hBn : B Q (-q) ≠ 0 := by
    intro h
    rw [h,zero_mul] at hUs
    exact hUq hUs
  have hBm : B Q (-Q) ≠ 0 := by
    rw [BnegBase Q hQ hQ0]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hU)
  have hav (z : ℂ) (hz : B Q z ≠ 0) : ∀ m : ℤ, z ≠ Q^m := by
    intro m he
    apply hz
    rw [he]
    exact orbitZero181 Q hQ hQ0 m
  have h2 : (-q)*(-q)=q^2 := by ring
  have h3 : (-q)*(-q)*(-q) = -Q := by dsimp only [Q]; ring
  have h := theta_addition212 Q (-q) (-q) (-q) hQ hQ0 hnq hnq hnq
    (hav _ hBn) (hav _ hBn) (hav _ hBn)
    (by rw [h2]; exact hav _ hBp)
    (by rw [h3]; exact hav _ hBm)
  change 1+L Q (-q)+L Q (-q)+L Q (-q)-L Q ((-q)*(-q)*(-q)) =
    E Q^2*B Q ((-q)*(-q))*B Q ((-q)*(-q))*B Q ((-q)*(-q))/
      (B Q (-q)*B Q (-q)*B Q (-q)*B Q ((-q)*(-q)*(-q))) at h
  rw [h3,h2,LnegBase Q hQ hQ0] at h
  have hp : B Q (q^2)=E q/E Q := (eq_div_iff hE).2 hEs.symm
  have hn : B Q (-q)=U q/U Q := (eq_div_iff hU).2 hUs.symm
  have hr :
      E Q^2*B Q (q^2)*B Q (q^2)*B Q (q^2)/
        (B Q (-q)*B Q (-q)*B Q (-q)*B Q (-Q)) =
        (phi (-q)^3/phi (-Q))/2 := by
    rw [hp,hn,BnegBase Q hQ hQ0,phi_neg q hq hq0,phi_neg Q hQ hQ0]
    field_simp [hE,hU,hEq,hUq] <;> ring
  rw [hr] at h
  change phi (-q)^3/phi (-Q) = 1+6*L Q (-q)
  linear_combination -2*h

/-! The logarithmic derivative in the open bidisk. The two lanes
already appear directly, so no double geometric sum is needed. -/

private theorem log_disk (Q z : ℂ) (hQ : ‖Q‖ < 1)
    (hz0 : z ≠ 0) (hz : ‖z‖ < 1) (hz' : ‖Q/z‖ < 1) :
    L Q z = z*(∑' n : ℕ, lambertTerm z Q n)-
      (Q/z)*(∑' n : ℕ, lambertTerm (Q/z) Q n) := by
  have hd : HasDerivAt (fun u : ℂ => Q/u) (Q * -(z^2)⁻¹) z := by
    simpa only [div_eq_mul_inv] using (hasDerivAt_inv hz0).const_mul Q
  have hc := logDeriv_comp (poch_differentiable212 Q hQ (Q/z)) hd.differentiableAt
  change logDeriv (fun u : ℂ => qp (Q/u) Q) z =
    logDeriv (fun u : ℂ => qp u Q) (Q/z) * deriv (fun u : ℂ => Q/u) z at hc
  have h1 := logDeriv_qPochhammerInfinity hz hQ
  have h2 := logDeriv_qPochhammerInfinity hz' hQ
  change logDeriv (fun u : ℂ => qp u Q) z =
    -(∑' n : ℕ, lambertTerm z Q n) at h1
  change logDeriv (fun u : ℂ => qp u Q) (Q/z) =
    -(∑' n : ℕ, lambertTerm (Q/z) Q n) at h2
  rw [hd.deriv,h2] at hc
  change -z*logDeriv (fun u : ℂ => qp u Q*qp (Q/u) Q) z = _
  rw [logDeriv_mul (f := fun u : ℂ => qp u Q) (g := fun u : ℂ => qp (Q/u) Q)
    z (poch_ne Q z hQ hz) (poch_ne Q (Q/z) hQ hz')
    (poch_differentiable212 Q hQ z)
    ((poch_differentiable212 Q hQ (Q/z)).comp z hd.differentiableAt),
    h1,hc]
  field_simp [hz0] <;> ring

private def lane (q : ℂ) (r : ℕ) : ℂ :=
  ∑' n : ℕ, q^(3*n+r)/(1+q^(3*n+r))

private theorem neg_lane (q : ℂ) (r : ℕ) :
    -(q^r)*(∑' n : ℕ, lambertTerm (-(q^r)) (q^3) n) = -lane q r := by
  unfold lane
  rw [← tsum_mul_left,← tsum_neg]
  apply tsum_congr
  intro n
  have he : q^r*(q^3)^n=q^(3*n+r) := by
    rw [← pow_mul,← pow_add]
    congr 1
    omega
  simp only [lambertTerm,neg_mul,sub_neg_eq_add]
  rw [← mul_div_assoc,he]

private theorem log_lanes (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    L (q^3) (-q) = -lane q 1+lane q 2 := by
  have hQ := diskPow q hq 3 (by decide)
  have hnq : ‖-q‖ < 1 := by simpa using hq
  have hnq2 : ‖-(q^2)‖ < 1 := by simpa using diskPow q hq 2 (by decide)
  have hquot : ‖q^3/(-q)‖ < 1 := by rw [quot_neg q hq0]; exact hnq2
  have h := log_disk (q^3) (-q) hQ (neg_ne_zero.mpr hq0) hnq hquot
  have h1 := neg_lane q 1
  rw [pow_one] at h1
  rw [quot_neg q hq0,h1,neg_lane q 2] at h
  linear_combination h

/-! Absolute convergence and the residue-class decomposition of chi3. -/

private theorem chi_norm (n : ℕ) : ‖(chi3 n : ℂ)‖ ≤ 1 := by
  unfold chi3
  split_ifs <;> norm_num

private def S (q : ℂ) : ℂ :=
  ∑' n : ℕ, (chi3 (n+1):ℂ)*q^(n+1)/(1+q^(n+1))

private theorem S_lanes (q : ℂ) (hq : ‖q‖ < 1) :
    S q = lane q 1-lane q 2 := by
  let f : ℕ → ℂ := fun n => (chi3 (n+1):ℂ)*q^(n+1)/(1+q^(n+1))
  have hnq : ‖-q‖ < 1 := by simpa using hq
  have hs : Summable (fun n : ℕ => q^(n+1)/(1+q^(n+1))) := by
    have hh := (lambertTerm_summable hnq hq).mul_left q
    apply hh.congr
    intro n
    change q*(q^n/(1-(-q)*q^n))=q^(n+1)/(1+q^(n+1))
    rw [neg_mul,sub_neg_eq_add,← mul_div_assoc,← pow_succ']
  have hf : Summable f := by
    apply hs.norm.of_norm_bounded
    intro n
    dsimp only [f]
    rw [mul_div_assoc,norm_mul]
    calc
      _ ≤ 1*‖q^(n+1)/(1+q^(n+1))‖ :=
        mul_le_mul_of_nonneg_right (chi_norm (n+1)) (norm_nonneg _)
      _ = _ := one_mul _
  have hcomp : Summable (fun x : Fin 3 × ℕ => f (3*x.2+x.1.val)) :=
    modThree.summable_iff.mpr hf
  have hrow (i : Fin 3) :
      (∑' n : ℕ, f (3*n+i.val)) =
        (chi3 (i.val+1):ℂ)*lane q (i.val+1) := by
    unfold lane
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    have hc : chi3 (3*n+i.val+1) = chi3 (i.val+1) := by
      unfold chi3
      rw [show (3*n+i.val+1)%3=(i.val+1)%3 by omega]
    dsimp only [f]
    rw [hc,show 3*n+i.val+1=3*n+(i.val+1) by omega,mul_div_assoc]
  change (∑' n : ℕ, f n) = _
  calc
    _ = ∑' x : Fin 3 × ℕ, f (3*x.2+x.1.val) := (modThree.tsum_eq f).symm
    _ = ∑' i : Fin 3, ∑' n : ℕ, f (3*n+i.val) := hcomp.tsum_prod
    _ = _ := by
      rw [tsum_fintype]
      simp_rw [hrow]
      norm_num [Fin.sum_univ_succ,chi3] <;> ring

end

/-- Entry 18.2.16: `entry16` holds for all parameters. -/
theorem entry_18_2_16 (q : ℂ) : RNotes.PartI.Chapter18.entry16 q := by
  unfold entry16
  intro hq
  change ‖q‖ < 1 at hq
  by_cases hq0 : q=0
  · subst q
    have hphi : phi 0=1 := by
      unfold phi
      rw [tsum_eq_single (0:ℤ)]
      · norm_num
      · intro n hn
        simp [zero_zpow,pow_ne_zero 2 hn]
    simp [hphi,pow_succ]
  · have h := theta_special q hq hq0
    rw [log_lanes q hq hq0] at h
    have hs := S_lanes q hq
    change phi (-q)^3/phi (-(q^3)) = 1-6*S q
    linear_combination h+6*hs

end RNotes.PartI.Chapter18.Entry_18_2_16


