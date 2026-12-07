-- Prove2me | Definitions.hex_e1.hex_76.Def_RNotes_PartI_Chapter18_Entry_18_2_24
-- name    : RNotes_PartI_Chapter18_Entry_18_2_24
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T14:39:03.217351+00:00
-- url     : https://prove2.me/theorems/e1769292-add1-590e-bed6-dec829959979
-- title:
--   Lost Notebook formalization support module PartI.Chapter18.Entry_18_2_24
-- statement:
--   Support module `RNotes.PartI.Chapter18.Entry_18_2_24` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 35 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter18.Entry_18_2_24 of the rnote repository at 1c2af71d.

import Definitions.hex_8a.hex_aa.Def_RNotes_PartI_Chapter18_Statements
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Definitions.hex_04.hex_ec.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaAddition
import Definitions.hex_3c.hex_24.Def_RNotes_PartII_Chapter01_QPochhammerLogDerivative
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 18.2.24

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 18.2.24.
The statement is the proposition `RNotes.PartI.Chapter18.entry24` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter18.Entry_18_2_24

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

private theorem LnegOne (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) :
    L Q (-1) = -1/2 := by
  have ha := unit_avoid Q (-1) hQ hQ0 (by norm_num) (by norm_num)
  have h := thetaLog_inv212 Q (-1) hQ hQ0 (by norm_num) ha
  change L Q ((-1:ℂ)⁻¹) = -1-L Q (-1) at h
  norm_num at h
  linear_combination (1/2:ℂ)*h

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

private theorem pow_div (q : ℂ) (hq0 : q ≠ 0) (m n : ℕ) (hn : n ≤ m) :
    q^m/q^n = q^(m-n) := by
  apply (div_eq_iff (pow_ne_zero n hq0)).2
  rw [← pow_add, Nat.sub_add_cancel hn]

private def modSix : Fin 6 × ℕ ≃ ℕ where
  toFun x := 6*x.2+x.1.val
  invFun n := (⟨n%6,Nat.mod_lt _ (by decide)⟩,n/6)
  left_inv x := by
    rcases x with ⟨i,n⟩
    have hi := i.isLt
    apply Prod.ext
    · apply Fin.ext
      change (6*n+i.val)%6=i.val
      omega
    · change (6*n+i.val)/6=n
      omega
  right_inv n := by
    change 6*(n/6)+n%6=n
    omega

private theorem chi_norm (n : ℕ) : ‖(chi3 n : ℂ)‖ ≤ 1 := by
  unfold chi3
  split_ifs <;> norm_num

/-! ## The theta products at base q^6 -/

private theorem phi_product (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    phi q = E (q^2)*qp (-q) (q^2)^2 := by
  have hphi : phi q = ramanujanTheta q q := by
    unfold phi ramanujanTheta
    apply tsum_congr
    intro n
    rw [thetaTerm_eq_jacobiTerm_of_sq q q q hq0 hq0 (by ring) n,
      div_self hq0,one_zpow,one_mul]
  have h2 := diskPow q hq 2 (by decide)
  have hd : ‖q*q‖ < 1 := by rw [← pow_two]; exact h2
  rw [hphi,ramanujanTheta_eq_thetaProduct q q hq0 hq0 hd]
  unfold ramanujanThetaProduct
  rw [show q*q=q^2 by ring]
  change qp (-q) (q^2)*qp (-q) (q^2)*qp (q^2) (q^2) = _
  unfold E
  ring

private theorem pair_pos (q : ℂ) (hq0 : q ≠ 0) (r : ℕ) (hr : r ≤ 6) :
    B (q^6) (q^r) = qp (q^r) (q^6)*qp (q^(6-r)) (q^6) := by
  change qp (q^r) (q^6)*qp (q^6/q^r) (q^6) = _
  rw [pow_div q hq0 6 r hr]

private theorem pair_neg (q : ℂ) (hq0 : q ≠ 0) (r : ℕ) (hr : r ≤ 6) :
    B (q^6) (-(q^r)) = qp (-(q^r)) (q^6)*qp (-(q^(6-r))) (q^6) := by
  change qp (-(q^r)) (q^6)*qp (q^6/(-(q^r))) (q^6) = _
  rw [div_neg,pow_div q hq0 6 r hr]

private theorem pair_pos_ne (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (r : ℕ) (hr : 0 < r) (hr' : r < 6) : B (q^6) (q^r) ≠ 0 := by
  rw [pair_pos q hq0 r hr'.le]
  have h6 := diskPow q hq 6 (by decide)
  exact mul_ne_zero (poch_ne _ _ h6 (diskPow q hq r (by omega)))
    (poch_ne _ _ h6 (diskPow q hq (6-r) (by omega)))

private theorem pair_neg_ne (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (r : ℕ) (hr : 0 < r) (hr' : r < 6) : B (q^6) (-(q^r)) ≠ 0 := by
  rw [pair_neg q hq0 r hr'.le]
  have h6 := diskPow q hq 6 (by decide)
  exact mul_ne_zero
    (poch_ne _ _ h6 (by simpa using diskPow q hq r (by omega)))
    (poch_ne _ _ h6 (by simpa using diskPow q hq (6-r) (by omega)))

private theorem theta_products (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    E (q^6)^2*B (q^6) (-(q^3))*B (q^6) (-q)*B (q^6) (q^2)/
      (B (q^6) q*B (q^6) (-(q^2))*B (q^6) (-1)*B (q^6) (q^3)) =
      phi q*phi (q^3)/2 := by
  let Q : ℂ := q^6
  let a : ℂ := B Q q
  let b : ℂ := B Q (-q)
  let c : ℂ := B Q (q^2)
  let d : ℂ := B Q (-(q^2))
  let p : ℂ := qp (q^3) Q
  let m : ℂ := qp (-(q^3)) Q
  let e : ℂ := E Q
  let u : ℂ := U Q
  have hQ : ‖Q‖ < 1 := diskPow q hq 6 (by decide)
  have h2 := diskPow q hq 2 (by decide)
  have h3 := diskPow q hq 3 (by decide)
  have ha0 : a ≠ 0 := by
    simpa only [Q,a,pow_one] using pair_pos_ne q hq hq0 1 (by decide) (by decide)
  have hc0 : c ≠ 0 := pair_pos_ne q hq hq0 2 (by decide) (by decide)
  have hd0 : d ≠ 0 := pair_neg_ne q hq hq0 2 (by decide) (by decide)
  have hp0 : p ≠ 0 := poch_ne Q _ hQ h3
  have hu0 : u ≠ 0 := U_ne Q hQ
  have hae : a=qp q Q*qp (q^5) Q := by
    simpa only [Q,a,pow_one] using pair_pos q hq0 1 (by decide)
  have hbe : b=qp (-q) Q*qp (-(q^5)) Q := by
    simpa only [Q,b,pow_one] using pair_neg q hq0 1 (by decide)
  have hce : c=qp (q^2) Q*qp (q^4) Q := pair_pos q hq0 2 (by decide)
  have hde : d=qp (-(q^2)) Q*qp (-(q^4)) Q := pair_neg q hq0 2 (by decide)
  have hBp : B Q (q^3)=p^2 := by
    rw [show B Q (q^3)=p*p from pair_pos q hq0 3 (by decide)]
    ring
  have hBm : B Q (-(q^3))=m^2 := by
    rw [show B Q (-(q^3))=m*m from pair_neg q hq0 3 (by decide)]
    ring
  have hB1 : B Q (-1)=2*u^2 := BnegOne Q hQ
  have hs2 : qp (q^2) Q=qp (q^2) (Q^2)*qp (q^8) (Q^2) := by
    have hs := qPochhammerInfinity_even_odd (q^2) Q hQ
    rw [show q^2*Q=q^8 by dsimp [Q]; ring] at hs
    exact hs
  have hs4 : qp (q^4) Q=qp (q^4) (Q^2)*qp (q^10) (Q^2) := by
    have hs := qPochhammerInfinity_even_odd (q^4) Q hQ
    rw [show q^4*Q=q^10 by dsimp [Q]; ring] at hs
    exact hs
  have habcd : (a*b)*(c*d)=c := by
    rw [hae,hbe,hce,hde]
    calc
      _ = (qp q Q*qp (-q) Q)*(qp (q^5) Q*qp (-(q^5)) Q)*
          ((qp (q^2) Q*qp (-(q^2)) Q)*(qp (q^4) Q*qp (-(q^4)) Q)) := by ring
      _ = _ := by
        rw [qPochhammerInfinity_mul_neg q Q hQ,
          qPochhammerInfinity_mul_neg (q^5) Q hQ,
          qPochhammerInfinity_mul_neg (q^2) Q hQ,
          qPochhammerInfinity_mul_neg (q^4) Q hQ,
          show (q^5)^2=q^10 by ring,show (q^2)^2=q^4 by ring,
          show (q^4)^2=q^8 by ring,hs2,hs4]
        ring
  have hunit : a*b*d=1 := by
    apply mul_right_cancel₀ hc0
    calc
      _ = (a*b)*(c*d) := by ring
      _ = c := habcd
      _ = _ := by ring
  have hpm : p*m=qp Q (Q^2) := by
    change qp (q^3) Q*qp (-(q^3)) Q=_
    rw [qPochhammerInfinity_mul_neg (q^3) Q hQ,
      show (q^3)^2=Q by dsimp [Q]; ring]
  have hEs : e=qp Q (Q^2)*E (Q^2) := by
    simpa only [e,E,pow_two] using qPochhammerInfinity_even_odd Q Q hQ
  have hEu : e*u=E (Q^2) := qPochhammerInfinity_mul_neg Q Q hQ
  have hu : qp Q (Q^2)*u=1 := by
    apply mul_right_cancel₀ (E_ne _ (diskPow Q hQ 2 (by decide)))
    calc
      _ = e*u := by rw [hEs]; ring
      _ = _ := by rw [hEu,one_mul]
  have hunit2 : p*m*u=1 := by rw [hpm,hu]
  have hE2 : E (q^2)=e*c := by
    have h := split_three (q^2) (q^2) h2
    rw [show (q^2)^3=Q by dsimp [Q]; ring,
      show q^2*q^2=q^4 by ring,
      show q^2*(q^2)^2=q^6 by ring] at h
    change qp (q^2) (q^2)=qp Q Q*c
    rw [h,hce]
    change qp (q^2) Q*qp (q^4) Q*qp Q Q =
      qp Q Q*(qp (q^2) Q*qp (q^4) Q)
    ring
  have hOdd : qp (-q) (q^2)=b*m := by
    have h := split_three (-q) (q^2) h2
    rw [show (q^2)^3=Q by dsimp [Q]; ring,
      show (-q)*q^2=-(q^3) by ring,
      show (-q)*(q^2)^2=-(q^5) by ring] at h
    rw [h,hbe]
    change qp (-q) Q*qp (-(q^3)) Q*qp (-(q^5)) Q =
      (qp (-q) Q*qp (-(q^5)) Q)*qp (-(q^3)) Q
    ring
  have hf : phi q=e*c*(b*m)^2 := by
    rw [phi_product q hq hq0,hE2,hOdd]
  have hf3 : phi (q^3)=e*m^2 := by
    rw [phi_product (q^3) h3 (pow_ne_zero _ hq0),
      show (q^3)^2=Q by dsimp [Q]; ring] <;> rfl
  change e^2*B Q (-(q^3))*b*c/(a*d*B Q (-1)*B Q (q^3)) =
    phi q*phi (q^3)/2
  rw [hBm,hB1,hBp,hf,hf3]
  have hden : a*d*(2*u^2)*p^2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero ha0 hd0)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ hu0))) (pow_ne_zero _ hp0)
  apply (div_eq_iff hden).2
  symm
  calc
    _ = (e^2*m^2*b*c)*(a*b*d)*(p*m*u)^2 := by ring
    _ = _ := by rw [hunit,hunit2]; ring

/-! ## The six residue classes -/

private def lane (q s : ℂ) (r : ℕ) : ℂ :=
  ∑' n : ℕ, q^(6*n+r)/(1-s*q^(6*n+r))

private theorem lane_eval (q s : ℂ) (r : ℕ) :
    (s*q^r)*(∑' n : ℕ, lambertTerm (s*q^r) (q^6) n) =
      s*lane q s r := by
  unfold lane
  simp only [← tsum_mul_left]
  apply tsum_congr
  intro n
  have hp : q^r*(q^6)^n=q^(6*n+r) := by
    rw [← pow_mul,← pow_add]
    congr 1
    omega
  change (s*q^r)*((q^6)^n/(1-(s*q^r)*(q^6)^n)) =
    s*(q^(6*n+r)/(1-s*q^(6*n+r)))
  calc
    _ = (s*q^(6*n+r))/(1-s*q^(6*n+r)) := by
      have he : (s*q^r)*(q^6)^n=s*q^(6*n+r) := by
        rw [mul_assoc,hp]
      rw [← mul_div_assoc,he]
    _ = _ := by ring

private theorem log_lanes (q s : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hs : s*s=1) (hsn : ‖s‖=1)
    (r : ℕ) (hr : 0 < r) (hr' : r < 6) :
    L (q^6) (s*q^r) = s*lane q s r-s*lane q s (6-r) := by
  have hs0 : s ≠ 0 := by
    intro he
    rw [he,zero_mul] at hs
    norm_num at hs
  have hz0 : s*q^r ≠ 0 := mul_ne_zero hs0 (pow_ne_zero _ hq0)
  have hdiv : q^6/(s*q^r)=s*q^(6-r) := by
    apply (div_eq_iff hz0).2
    symm
    calc
      _ = (s*s)*(q^(6-r)*q^r) := by ring
      _ = _ := by rw [hs,one_mul,← pow_add,Nat.sub_add_cancel hr'.le]
  have hnorm (k : ℕ) (hk : k ≠ 0) : ‖s*q^k‖ < 1 := by
    rw [norm_mul,hsn,one_mul]
    exact diskPow q hq k hk
  have h := log_disk (q^6) (s*q^r) (diskPow q hq 6 (by decide))
    hz0 (hnorm r (by omega)) (by rw [hdiv]; exact hnorm (6-r) (by omega))
  calc
    _ = (s*q^r)*(∑' n : ℕ, lambertTerm (s*q^r) (q^6) n) -
          (s*q^(6-r))*(∑' n : ℕ, lambertTerm (s*q^(6-r)) (q^6) n) := by
      simpa only [hdiv] using h
    _ = _ := by simp only [lane_eval]

private theorem log_half (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    L (q^6) (q^3)=0 := by
  have h := log_lanes q 1 hq hq0 (by norm_num) (by norm_num) 3 (by decide) (by decide)
  change L (q^6) (1*q^3)=1*lane q 1 3-1*lane q 1 3 at h
  simpa only [one_mul,sub_self] using h

private def S (q : ℂ) : ℂ :=
  ∑' n : ℕ, (chi3 (n+1):ℂ)*q^(n+1)/(1+(-q)^(n+1))

-- Evaluate the finite character/sign calculation without unfolding any
-- analytic series: A is an arbitrary function, not a Lambert sum.
private theorem lane_residue_sum (A : ℂ → ℕ → ℂ) :
    (∑ i : Fin 6, (chi3 (i.val+1):ℂ)*A (-((-1:ℂ)^(i.val+1))) (i.val+1)) =
      A 1 1-A 1 5-A (-1) 2+A (-1) 4 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change
    (chi3 1 : ℂ)*A (-((-1:ℂ)^(1:ℕ))) 1 +
      ((chi3 2 : ℂ)*A (-((-1:ℂ)^(2:ℕ))) 2 +
        ((chi3 3 : ℂ)*A (-((-1:ℂ)^(3:ℕ))) 3 +
          ((chi3 4 : ℂ)*A (-((-1:ℂ)^(4:ℕ))) 4 +
            ((chi3 5 : ℂ)*A (-((-1:ℂ)^(5:ℕ))) 5 +
              ((chi3 6 : ℂ)*A (-((-1:ℂ)^(6:ℕ))) 6 + 0))))) = _
  norm_num [chi3] <;> ring

private theorem S_lanes (q : ℂ) (hq : ‖q‖ < 1) :
    S q = lane q 1 1-lane q 1 5-lane q (-1) 2+lane q (-1) 4 := by
  let f : ℕ → ℂ := fun n =>
    (chi3 (n+1):ℂ)*q^(n+1)/(1+(-q)^(n+1))
  have hs : Summable (fun n : ℕ => q^(n+1)/(1+(-q)^(n+1))) := by
    have hg := (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left
      (1/(1-‖q‖))
    apply hg.of_norm_bounded
    intro n
    have hp : ‖q‖^(n+1) ≤ ‖q‖ := by
      rw [pow_succ]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)
    have hd := norm_sub_norm_le (1:ℂ) (-((-q)^(n+1)))
    rw [sub_neg_eq_add,norm_one,norm_neg,norm_pow,norm_neg] at hd
    have hd' : 1-‖q‖ ≤ ‖1+(-q)^(n+1)‖ := by linarith
    rw [norm_div,norm_pow]
    calc
      _ ≤ ‖q‖^(n+1)/(1-‖q‖) :=
        div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hq) hd'
      _ ≤ ‖q‖^n/(1-‖q‖) := div_le_div_of_nonneg_right
        (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)) (by linarith)
      _ = _ := by ring
  have hf : Summable f := by
    apply hs.norm.of_norm_bounded
    intro n
    dsimp only [f]
    rw [mul_div_assoc,norm_mul]
    calc
      _ ≤ 1*‖q^(n+1)/(1+(-q)^(n+1))‖ :=
        mul_le_mul_of_nonneg_right (chi_norm (n+1)) (norm_nonneg _)
      _ = _ := one_mul _
  have hcomp : Summable (fun x : Fin 6 × ℕ => f (6*x.2+x.1.val)) :=
    modSix.summable_iff.mpr hf
  have hrow (i : Fin 6) :
      (∑' n : ℕ, f (6*n+i.val)) =
        (chi3 (i.val+1):ℂ)*lane q (-((-1:ℂ)^(i.val+1))) (i.val+1) := by
    unfold lane
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    have hc : chi3 (6*n+i.val+1) = chi3 (i.val+1) := by
      unfold chi3
      rw [show (6*n+i.val+1)%3=(i.val+1)%3 by omega]
    have hp : (-1:ℂ)^(6*n)=1 := by rw [pow_mul]; norm_num
    have hsign : (-q)^(6*n+(i.val+1)) =
        (-1:ℂ)^(i.val+1)*q^(6*n+(i.val+1)) := by
      rw [show -q=(-1:ℂ)*q by ring,mul_pow,pow_add (-1:ℂ),hp,one_mul]
    dsimp only [f]
    rw [hc,show 6*n+i.val+1=6*n+(i.val+1) by omega,hsign]
    simp only [neg_mul,sub_neg_eq_add,mul_div_assoc]
  change (∑' n : ℕ, f n) = _
  calc
    _ = ∑' x : Fin 6 × ℕ, f (6*x.2+x.1.val) := (modSix.tsum_eq f).symm
    _ = ∑' i : Fin 6, ∑' n : ℕ, f (6*n+i.val) := hcomp.tsum_prod
    _ = _ := by
      rw [tsum_fintype]
      calc
        _ = ∑ i : Fin 6, (chi3 (i.val+1):ℂ)*lane q (-((-1:ℂ)^(i.val+1))) (i.val+1) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hrow i
        _ = _ := lane_residue_sum (lane q)

private theorem theta_special (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    phi q*phi (q^3)=1+2*(L (q^6) q+L (q^6) (-(q^2))) := by
  let Q : ℂ := q^6
  have hQ : ‖Q‖ < 1 := diskPow q hq 6 (by decide)
  have hQ0 : Q ≠ 0 := pow_ne_zero 6 hq0
  have hq1 : B Q q ≠ 0 := by
    simpa only [Q,pow_one] using pair_pos_ne q hq hq0 1 (by decide) (by decide)
  have hn2 : B Q (-(q^2)) ≠ 0 :=
    pair_neg_ne q hq hq0 2 (by decide) (by decide)
  have hp2 : B Q (q^2) ≠ 0 :=
    pair_pos_ne q hq hq0 2 (by decide) (by decide)
  have hp3 : B Q (q^3) ≠ 0 :=
    pair_pos_ne q hq hq0 3 (by decide) (by decide)
  have hm : B Q (-1) ≠ 0 := by
    rw [BnegOne Q hQ]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (U_ne Q hQ))
  have hav (z : ℂ) (hz : B Q z ≠ 0) : ∀ k : ℤ, z ≠ Q^k := by
    intro k he
    apply hz
    rw [he]
    exact orbitZero181 Q hQ hQ0 k
  have hxy : q*(-(q^2))=-(q^3) := by ring
  have hxz : q*(-1)=-q := by ring
  have hyz : (-(q^2))*(-1)=q^2 := by ring
  have hxyz : q*(-(q^2))*(-1)=q^3 := by ring
  have h := theta_addition212 Q q (-(q^2)) (-1) hQ hQ0 hq0
    (neg_ne_zero.mpr (pow_ne_zero _ hq0)) (by norm_num)
    (hav _ hq1) (hav _ hn2) (hav _ hm)
    (by rw [hyz]; exact hav _ hp2) (by rw [hxyz]; exact hav _ hp3)
  change 1+L Q q+L Q (-(q^2))+L Q (-1)-L Q (q*(-(q^2))*(-1)) =
    E Q^2*B Q (q*(-(q^2)))*B Q (q*(-1))*B Q ((-(q^2))*(-1))/
      (B Q q*B Q (-(q^2))*B Q (-1)*B Q (q*(-(q^2))*(-1))) at h
  rw [hxyz,hxy,hxz,hyz,LnegOne Q hQ hQ0] at h
  have hh : L Q (q^3)=0 := log_half q hq hq0
  have hp : E Q^2*B Q (-(q^3))*B Q (-q)*B Q (q^2)/
      (B Q q*B Q (-(q^2))*B Q (-1)*B Q (q^3)) =
      phi q*phi (q^3)/2 := theta_products q hq hq0
  rw [hh,hp] at h
  change phi q*phi (q^3)=1+2*(L Q q+L Q (-(q^2)))
  linear_combination -2*h

end

/-- Entry 18.2.24: `entry24` holds for all parameters. -/
theorem entry_18_2_24 (q : ℂ) : RNotes.PartI.Chapter18.entry24 q := by
  unfold entry24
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
    have h1 : L (q^6) q=lane q 1 1-lane q 1 5 := by
      simpa only [one_mul,pow_one] using
        log_lanes q 1 hq hq0 (by norm_num) (by norm_num) 1 (by decide) (by decide)
    have h2 : L (q^6) (-(q^2)) = -lane q (-1) 2+lane q (-1) 4 := by
      have hh := log_lanes q (-1) hq hq0 (by norm_num) (by norm_num) 2 (by decide) (by decide)
      simp only [neg_one_mul,sub_neg_eq_add] at hh
      exact hh
    rw [h1,h2] at h
    have hs := S_lanes q hq
    change phi q*phi (q^3)=1+2*S q
    linear_combination h-2*hs

end RNotes.PartI.Chapter18.Entry_18_2_24


