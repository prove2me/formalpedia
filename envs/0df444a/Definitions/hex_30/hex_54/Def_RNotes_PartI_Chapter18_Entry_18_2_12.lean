-- Prove2me | Definitions.hex_30.hex_54.Def_RNotes_PartI_Chapter18_Entry_18_2_12
-- name    : RNotes_PartI_Chapter18_Entry_18_2_12
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T07:04:49.905744+00:00
-- url     : https://prove2.me/theorems/30540f08-4362-52a2-8f50-26c2ec16978c
-- title:
--   Lost Notebook formalization support module PartI.Chapter18.Entry_18_2_12
-- statement:
--   Support module `RNotes.PartI.Chapter18.Entry_18_2_12` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 52 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter18.Entry_18_2_12 of the rnote repository at 10f18208.

import Definitions.hex_8a.hex_aa.Def_RNotes_PartI_Chapter18_Statements
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Definitions.hex_04.hex_ec.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaAddition
import Definitions.hex_3c.hex_24.Def_RNotes_PartII_Chapter01_QPochhammerLogDerivative
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 18.2.12

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 18.2.12.
The statement is the proposition `RNotes.PartI.Chapter18.entry12` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter18.Entry_18_2_12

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

private def w : ℂ := Complex.exp (2 * Real.pi * Complex.I / 7)

private theorem wprim : IsPrimitiveRoot w 7 := by
  simpa [w] using (Complex.isPrimitiveRoot_exp 7 (by decide : (7:ℕ) ≠ 0))

private theorem w7 : w^7=1 := wprim.pow_eq_one

private theorem w0 : w ≠ 0 := by
  intro h
  have h' := w7
  rw [h] at h'
  norm_num at h'

private theorem wcycl : 1+w+w^2+w^3+w^4+w^5+w^6=0 := by
  have h := wprim.geom_sum_eq_zero (by decide : 1 < 7)
  norm_num [Finset.sum_range_succ] at h
  linear_combination h

private theorem wnorm : ‖w‖=1 := by
  have h : ‖w‖^7=1 := by rw [← norm_pow,w7,norm_one]
  by_cases hlt : ‖w‖ < 1
  · have hp := pow_lt_one₀ (norm_nonneg w) hlt (by decide : (7:ℕ) ≠ 0)
    linarith
  · have hle : 1 ≤ ‖w‖ := le_of_not_gt hlt
    have hpow : ‖w‖ ≤ ‖w‖^7 := by
      calc
        ‖w‖ = ‖w‖^1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ hle (by decide : 1 ≤ 7)
    linarith

private theorem wpowmod (n : ℕ) : w^n=w^(n%7) := by
  calc
    _ = w^(7*(n/7)+n%7) := by congr 1; omega
    _ = _ := by rw [pow_add,pow_mul,w7,one_pow,one_mul]

private theorem wpair (j k : ℕ) (hjk : j+k=7) : w^j*w^k=1 := by
  rw [← pow_add,hjk,w7]

private theorem negwpow_ne_one (j : ℕ) : -(w^j) ≠ 1 := by
  intro h
  have h' := congrArg (fun x : ℂ => x^7) h
  change (-(w^j))^7 = (1:ℂ)^7 at h'
  have hh : (w^j)^7=1 := by
    rw [← pow_mul,Nat.mul_comm j 7,pow_mul,w7,one_pow]
  have hneg : (-(w^j))^7= -(w^j)^7 := by ring
  rw [hneg,hh] at h'
  norm_num at h'

private theorem plus_ne (j : ℕ) : 1+w^j ≠ 0 := by
  intro h
  apply negwpow_ne_one j
  linear_combination -h

private def G : ℂ := w+w^2+w^4-w^3-w^5-w^6

private theorem Gsq : G^2= -7 := by
  unfold G
  linear_combination (-6+w-w^3+2*w^4+w^5)*w7+wcycl

private theorem Gne : G ≠ 0 := by
  intro h
  have he := Gsq
  rw [h] at he
  norm_num at he

private def N : ℂ := (1-w)*(1-w^2)*(1-w^3)
private def D : ℂ := (1+w)*(1+w^2)*(1+w^3)

private theorem Dne : D ≠ 0 := by
  unfold D
  have h1 : 1+w ≠ 0 := by simpa only [pow_one] using plus_ne 1
  exact mul_ne_zero (mul_ne_zero h1 (plus_ne 2)) (plus_ne 3)

private theorem ND : N=G*D := by
  unfold N G D
  linear_combination (-1+2*w+3*w^2+w^3+2*w^4+w^5)*w7

private theorem rootConst :
    1/2-w/(1+w)-w^2/(1+w^2)+w^3/(1+w^3)=G/2 := by
  have h1 : 1+w ≠ 0 := by simpa using plus_ne 1
  have h2 := plus_ne 2
  have h3 := plus_ne 3
  apply mul_right_cancel₀ Dne
  calc
    _ = N/2 := by
      unfold D N
      field_simp [h1,h2,h3] <;> ring
    _ = _ := by rw [ND]; ring

private theorem rootChar (n : ℕ) :
    w^n-w^(6*n)+w^(2*n)-w^(5*n)-(w^(3*n)-w^(4*n)) =
      G*(chi7 n:ℂ) := by
  rw [wpowmod n,wpowmod (6*n),wpowmod (2*n),wpowmod (5*n),
    wpowmod (3*n),wpowmod (4*n)]
  have hm := Nat.mod_lt n (by decide : 0<7)
  interval_cases h : n%7
  · have h6 : (6*n)%7=0 := by omega
    have h2 : (2*n)%7=0 := by omega
    have h5 : (5*n)%7=0 := by omega
    have h3 : (3*n)%7=0 := by omega
    have h4 : (4*n)%7=0 := by omega
    norm_num [h,h6,h2,h5,h3,h4,chi7,G] <;> ring
  · have h6 : (6*n)%7=6 := by omega
    have h2 : (2*n)%7=2 := by omega
    have h5 : (5*n)%7=5 := by omega
    have h3 : (3*n)%7=3 := by omega
    have h4 : (4*n)%7=4 := by omega
    norm_num [h,h6,h2,h5,h3,h4,chi7,G] <;> ring
  · have h6 : (6*n)%7=5 := by omega
    have h2 : (2*n)%7=4 := by omega
    have h5 : (5*n)%7=3 := by omega
    have h3 : (3*n)%7=6 := by omega
    have h4 : (4*n)%7=1 := by omega
    norm_num [h,h6,h2,h5,h3,h4,chi7,G] <;> ring
  · have h6 : (6*n)%7=4 := by omega
    have h2 : (2*n)%7=6 := by omega
    have h5 : (5*n)%7=1 := by omega
    have h3 : (3*n)%7=2 := by omega
    have h4 : (4*n)%7=5 := by omega
    norm_num [h,h6,h2,h5,h3,h4,chi7,G] <;> ring
  · have h6 : (6*n)%7=3 := by omega
    have h2 : (2*n)%7=1 := by omega
    have h5 : (5*n)%7=6 := by omega
    have h3 : (3*n)%7=5 := by omega
    have h4 : (4*n)%7=2 := by omega
    norm_num [h,h6,h2,h5,h3,h4,chi7,G] <;> ring
  · have h6 : (6*n)%7=2 := by omega
    have h2 : (2*n)%7=3 := by omega
    have h5 : (5*n)%7=4 := by omega
    have h3 : (3*n)%7=1 := by omega
    have h4 : (4*n)%7=6 := by omega
    norm_num [h,h6,h2,h5,h3,h4,chi7,G] <;> ring
  · have h6 : (6*n)%7=1 := by omega
    have h2 : (2*n)%7=5 := by omega
    have h5 : (5*n)%7=2 := by omega
    have h3 : (3*n)%7=4 := by omega
    have h4 : (4*n)%7=3 := by omega
    norm_num [h,h6,h2,h5,h3,h4,chi7,G] <;> ring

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

private theorem root_avoid (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) (j : ℕ) :
    ∀ m : ℤ, -(w^j) ≠ Q^m :=
  unit_avoid Q _ hQ hQ0 (by simp [norm_pow,wnorm]) (negwpow_ne_one j)

private theorem Bneg_ne (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) (j : ℕ) :
    B Q (-(w^j)) ≠ 0 :=
  thetaPair_ne_zero212 Q _ hQ hQ0 (neg_ne_zero.mpr (pow_ne_zero _ w0))
    (root_avoid Q hQ hQ0 j)

/-! Finite cyclotomic factorization and the associated infinite products. -/

private theorem septFactor (a : ℂ) :
    (1-a)*(1-w*a)*(1-w^2*a)*(1-w^3*a)*(1-w^4*a)*(1-w^5*a)*(1-w^6*a)=1-a^7 := by
  linear_combination (a^2*(3 + 2*w + 2*w^2 + w^3 + w^4) +
      a^3*(-5 - 5*w - 5*w^2 - 4*w^3 - 4*w^4 - 3*w^5 - 2*w^6 - w^7 - w^8) +
      a^4*(5 + 5*w + 5*w^2 + 5*w^3 + 5*w^4 + 5*w^5 + 4*w^6 + 4*w^7 + 3*w^8 + 2*w^9 + w^10 + w^11) +
      a^5*(-3 - 3*w - 3*w^2 - 3*w^3 - 3*w^4 - 3*w^5 - 3*w^6 - 3*w^7 - 3*w^8 - 3*w^9 - 2*w^10 - 2*w^11 - w^12 - w^13) +
      a^6*(1 + w + w^2 + w^3 + w^4 + w^5 + w^6 + w^7 + w^8 + w^9 + w^10 + w^11 + w^12 + w^13 + w^14) +
      a^7*(-1 - w^7 - w^14))*w7+
    (a^1*(-1) +
      a^2*(3) +
      a^3*(-5) +
      a^4*(5) +
      a^5*(-3) +
      a^6*(1))*wcycl

private theorem septProd (Q a : ℂ) (hQ : ‖Q‖ < 1) :
    qp a Q*qp (w*a) Q*qp (w^2*a) Q*qp (w^3*a) Q*
      qp (w^4*a) Q*qp (w^5*a) Q*qp (w^6*a) Q=qp (a^7) (Q^7) := by
  let f (i n : ℕ) := qPochhammerFactor (w^i*a) Q n
  have hm : ∀ i ∈ Finset.range 7, Multipliable (f i) := by
    intro i _
    exact (qPochhammer_converges (w^i*a) Q hQ).multipliable
  calc
    _ = ∏ i ∈ Finset.range 7, ∏' n : ℕ, f i n := by
      simp only [Finset.prod_range_succ,Finset.prod_range_zero,f,pow_zero,pow_one,one_mul] <;> rfl
    _ = ∏' n : ℕ, ∏ i ∈ Finset.range 7, f i n :=
      (Multipliable.tprod_finsetProd hm).symm
    _ = _ := by
      change (∏' n : ℕ, ∏ i ∈ Finset.range 7, f i n) =
        (∏' n : ℕ, qPochhammerFactor (a^7) (Q^7) n)
      apply tprod_congr
      intro n
      simp only [Finset.prod_range_succ,Finset.prod_range_zero,f,
        qPochhammerFactor,pow_zero,pow_one,one_mul]
      -- Collect the seven factors before applying the cyclotomic identity.
      calc
        _ = (1-a*Q^n)*(1-w*(a*Q^n))*(1-w^2*(a*Q^n))*
            (1-w^3*(a*Q^n))*(1-w^4*(a*Q^n))*
            (1-w^5*(a*Q^n))*(1-w^6*(a*Q^n)) := by ring
        _ = _ := by rw [septFactor,mul_pow,← pow_mul,Nat.mul_comm n 7,pow_mul]

private theorem B_lanes (Q s : ℂ) (hQ : ‖Q‖ < 1) (hs : s*s=1)
    (j k : ℕ) (hjk : j+k=7) :
    B Q (s*w^j)=(1-s*w^j)*qp (w^j*(s*Q)) Q*qp (w^k*(s*Q)) Q := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h,zero_mul] at hs
    norm_num at hs
  have hdiv : Q/(s*w^j)=w^k*(s*Q) := by
    apply (div_eq_iff (mul_ne_zero hs0 (pow_ne_zero _ w0))).2
    symm
    calc
      _ = s*s*Q*(w^j*w^k) := by ring
      _ = _ := by rw [hs,wpair j k hjk,one_mul,mul_one]
  change qPochhammerInf (s*w^j) Q*qPochhammerInf (Q/(s*w^j)) Q=_
  rw [poch_head212 Q (s*w^j) hQ,hdiv,
    show Q*(s*w^j)=w^j*(s*Q) by ring] <;> rfl

private theorem BposProd (Q : ℂ) (hQ : ‖Q‖ < 1) :
    B Q w*B Q (w^2)*B Q (w^3)*E Q=N*E (Q^7) := by
  have h1 := B_lanes Q 1 hQ (by norm_num) 1 6 (by decide)
  have h2 := B_lanes Q 1 hQ (by norm_num) 2 5 (by decide)
  have h3 := B_lanes Q 1 hQ (by norm_num) 3 4 (by decide)
  simp only [one_mul,pow_one] at h1 h2 h3
  rw [h1,h2,h3]
  unfold N E
  calc
    _ = ((1-w)*(1-w^2)*(1-w^3))*
        (qp Q Q*qp (w*Q) Q*qp (w^2*Q) Q*qp (w^3*Q) Q*
          qp (w^4*Q) Q*qp (w^5*Q) Q*qp (w^6*Q) Q) := by ring
    _ = _ := by rw [septProd Q Q hQ]

private theorem BnegProd (Q : ℂ) (hQ : ‖Q‖ < 1) :
    B Q (-w)*B Q (-(w^2))*B Q (-(w^3))*U Q=D*U (Q^7) := by
  have h1 := B_lanes Q (-1) hQ (by norm_num) 1 6 (by decide)
  have h2 := B_lanes Q (-1) hQ (by norm_num) 2 5 (by decide)
  have h3 := B_lanes Q (-1) hQ (by norm_num) 3 4 (by decide)
  simp only [neg_one_mul,sub_neg_eq_add,pow_one] at h1 h2 h3
  rw [h1,h2,h3]
  unfold D U
  calc
    _ = ((1+w)*(1+w^2)*(1+w^3))*
        (qp (-Q) Q*qp (w*(-Q)) Q*qp (w^2*(-Q)) Q*qp (w^3*(-Q)) Q*
          qp (w^4*(-Q)) Q*qp (w^5*(-Q)) Q*qp (w^6*(-Q)) Q) := by ring
    _ = _ := by rw [septProd Q (-Q) hQ]; norm_num [neg_pow]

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

/-! Absolutely convergent geometric re-expansion of the logarithm. -/

private def H (Q z : ℂ) : ℂ := ∑' n : ℕ, z^(n+1)/(1-Q^(n+1))

private theorem Hsummable (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => z^(n+1)/(1-Q^(n+1))) := by
  have hg := (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left
    (1/(1-‖Q‖))
  apply hg.of_norm_bounded
  intro n
  have hp : ‖Q‖^(n+1) ≤ ‖Q‖ := by
    rw [pow_succ]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hQ.le)
  have hd := norm_sub_norm_le (1:ℂ) (Q^(n+1))
  rw [norm_one,norm_pow] at hd
  have hd' : 1-‖Q‖ ≤ ‖1-Q^(n+1)‖ := by linarith
  rw [norm_div,norm_pow]
  calc
    _ ≤ ‖z‖^(n+1)/(1-‖Q‖) :=
      div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hQ) hd'
    _ ≤ ‖z‖^n/(1-‖Q‖) := div_le_div_of_nonneg_right
      (pow_le_pow_of_le_one (norm_nonneg z) hz.le (by omega)) (by linarith)
    _ = _ := by ring

private theorem Hgeom (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz : ‖z‖ < 1) :
    H Q z=z*(∑' n : ℕ, lambertTerm z Q n) := by
  let t : ℕ × ℕ → ℂ := fun p => z^(p.1+1)*(Q^(p.1+1))^p.2
  have ht : Summable t := by
    have ha := summable_geometric_of_lt_one (norm_nonneg z) hz
    have hb := summable_geometric_of_lt_one (norm_nonneg Q) hQ
    apply (ha.mul_of_nonneg hb (fun n => pow_nonneg (norm_nonneg z) n)
      (fun n => pow_nonneg (norm_nonneg Q) n)).of_norm_bounded
    intro p
    simp only [t,norm_mul,norm_pow]
    have h1 : ‖z‖^(p.1+1) ≤ ‖z‖^p.1 :=
      pow_le_pow_of_le_one (norm_nonneg z) hz.le (by omega)
    have h2 : ‖Q‖^(p.1+1) ≤ ‖Q‖ := by
      rw [pow_succ]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hQ.le)
    exact mul_le_mul h1 (pow_le_pow_left₀ (by positivity) h2 _)
      (by positivity) (by positivity)
  have hrow (n : ℕ) : (∑' j : ℕ, t (n,j))=z^(n+1)/(1-Q^(n+1)) := by
    change (∑' j : ℕ, z^(n+1)*(Q^(n+1))^j)=_
    rw [tsum_mul_left,tsum_geometric_of_norm_lt_one (diskPow Q hQ (n+1) (by omega))]
    ring
  have hcol (j : ℕ) : (∑' n : ℕ, t (n,j))=z*lambertTerm z Q j := by
    have hj : ‖z*Q^j‖ < 1 := by
      rw [norm_mul,norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg z)
        (pow_le_one₀ (norm_nonneg Q) hQ.le)).trans_lt hz
    calc
      _ = ∑' n : ℕ, (z*Q^j)*(z*Q^j)^n := by
        apply tsum_congr
        intro n
        rw [← pow_succ']
        simp only [t,mul_pow,← pow_mul,Nat.mul_comm]
      _ = _ := by
        rw [tsum_mul_left,tsum_geometric_of_norm_lt_one hj]
        unfold lambertTerm
        ring
  unfold H
  calc
    _ = ∑' n : ℕ, ∑' j : ℕ, t (n,j) := tsum_congr (fun n => (hrow n).symm)
    _ = ∑' p : ℕ × ℕ, t p := ht.tsum_prod.symm
    _ = ∑' p : ℕ × ℕ, t (p.2,p.1) := ((Equiv.prodComm ℕ ℕ).tsum_eq t).symm
    _ = ∑' j : ℕ, ∑' n : ℕ, t (n,j) := ht.prod_symm.tsum_prod
    _ = _ := by simp_rw [hcol,tsum_mul_left]

private theorem pochLog (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz : ‖z‖ < 1)
    (hz0 : z ≠ 0) :
    logDeriv (fun x => qPochhammerInf x Q) z= -H Q z/z := by
  change logDeriv (fun x => qPochhammerInfinity x Q) z=_
  rw [logDeriv_qPochhammerInfinity hz hQ,Hgeom Q z hQ hz]
  field_simp [hz0] <;> ring

private theorem pairLog (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (ha : ‖Q*z‖ < 1) (hb : ‖Q/z‖ < 1) :
    L Q z=z/(1-z)+H Q (Q*z)-H Q (Q/z) := by
  let f := fun x : ℂ => qPochhammerInf (Q*x) Q
  let g := fun x : ℂ => qPochhammerInf (Q/x) Q
  have hd1 : HasDerivAt (fun x : ℂ => Q*x) Q z := by
    first | exact (hasDerivAt_id z).const_mul Q | (have hsimpa_aux := (hasDerivAt_id z).const_mul Q; simp only [mul_one] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id z).const_mul Q; simp only [mul_one] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta mul_one; simpa only [mul_one] using (hasDerivAt_id z).const_mul Q) | simpa only [mul_one] using (hasDerivAt_id z).const_mul Q
  have hd2 : HasDerivAt (fun x : ℂ => Q/x) (Q * -(z^2)⁻¹) z := by
    simpa only [div_eq_mul_inv] using (hasDerivAt_inv hz0).const_mul Q
  have hf : DifferentiableAt ℂ f z :=
    (poch_differentiable212 Q hQ (Q*z)).comp z hd1.differentiableAt
  have hg : DifferentiableAt ℂ g z :=
    (poch_differentiable212 Q hQ (Q/z)).comp z hd2.differentiableAt
  have hf0 : f z ≠ 0 := poch_ne Q (Q*z) hQ ha
  have hg0 : g z ≠ 0 := poch_ne Q (Q/z) hQ hb
  have h1 := logDeriv_comp (poch_differentiable212 Q hQ (Q*z)) hd1.differentiableAt
  change logDeriv f z=logDeriv (fun x => qPochhammerInf x Q) (Q*z)*
    deriv (fun x : ℂ => Q*x) z at h1
  rw [hd1.deriv,pochLog Q (Q*z) hQ ha (mul_ne_zero hQ0 hz0)] at h1
  have h2 := logDeriv_comp (poch_differentiable212 Q hQ (Q/z)) hd2.differentiableAt
  change logDeriv g z=logDeriv (fun x => qPochhammerInf x Q) (Q/z)*
    deriv (fun x : ℂ => Q/x) z at h2
  rw [hd2.deriv,pochLog Q (Q/z) hQ hb (div_ne_zero hQ0 hz0)] at h2
  have he : B Q = fun x => (1-x)*(f x*g x) := by
    funext x
    change qPochhammerInf x Q*qPochhammerInf (Q/x) Q=_
    rw [poch_head212 Q x hQ]
    dsimp [f,g]
    ring
  have hd3 : HasDerivAt (fun x : ℂ => 1-x) (-1) z := by
    first | exact (hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z)
          | (have hsimpa_aux := (hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z); simp only [Pi.sub_apply, id_eq, zero_sub] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := (hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z); simp only [Pi.sub_apply, id_eq, zero_sub] at hsimpa_aux ⊢; exact hsimpa_aux)
          | (delta Pi.sub_apply; simpa only [Pi.sub_apply, id_eq, zero_sub] using (hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z))
          | (delta id_eq; simpa only [Pi.sub_apply, id_eq, zero_sub] using (hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z))
          | (delta zero_sub; simpa only [Pi.sub_apply, id_eq, zero_sub] using (hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z))
          | simpa only [Pi.sub_apply, id_eq, zero_sub] using (hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z)
  have hl : logDeriv (fun x : ℂ => 1-x) z = -1/(1-z) := by
    rw [logDeriv_apply,hd3.deriv]
  change -z*logDeriv (B Q) z=_
  rw [he,logDeriv_mul (f := fun x : ℂ => 1-x) (g := fun x => f x*g x) z
      (sub_ne_zero.mpr hz1.symm) (mul_ne_zero hf0 hg0)
      hd3.differentiableAt (hf.mul hg),
    logDeriv_mul z hf0 hg0 hf hg,hl,h1,h2]
  field_simp [hz0,hQ0,sub_ne_zero.mpr hz1.symm] <;> ring

private def T (Q : ℂ) (j : ℕ) : ℂ := H Q ((-Q)*w^j)

private theorem Tnorm (Q : ℂ) (hQ : ‖Q‖ < 1) (j : ℕ) : ‖(-Q)*w^j‖ < 1 := by
  simpa [norm_mul,norm_pow,wnorm] using hQ

private theorem Lroot (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (j k : ℕ) (hjk : j+k=7) :
    L Q (-(w^j))= -(w^j)/(1+w^j)+T Q j-T Q k := by
  have hz0 : -(w^j) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ w0)
  have hdiv : Q/(-(w^j))=(-Q)*w^k := by
    apply (div_eq_iff hz0).2
    symm
    calc
      _ = Q*(w^j*w^k) := by ring
      _ = _ := by rw [wpair j k hjk,mul_one]
  have hm : Q*(-(w^j))=(-Q)*w^j := by ring
  have h := pairLog Q (-(w^j)) hQ hQ0 hz0 (negwpow_ne_one j)
    (by rw [hm]; exact Tnorm Q hQ j) (by rw [hdiv]; exact Tnorm Q hQ k)
  simpa only [hm,hdiv,T,sub_neg_eq_add] using h

private theorem LnegOne (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) :
    L Q (-1)= -1/2 := by
  have h := thetaLog_inv212 Q (-1) hQ hQ0 (by norm_num)
    (by simpa using root_avoid Q hQ hQ0 0)
  change L Q (-1:ℂ)⁻¹= -1-L Q (-1) at h
  norm_num at h
  linear_combination (1/2:ℂ)*h

private def S (Q : ℂ) : ℂ :=
  ∑' n : ℕ, (chi7 (n+1):ℂ)*(-Q)^(n+1)/(1-Q^(n+1))

private theorem Tchar (Q : ℂ) (hQ : ‖Q‖ < 1) :
    (T Q 1-T Q 6)+(T Q 2-T Q 5)-(T Q 3-T Q 4)=G*S Q := by
  let f (j n : ℕ) : ℂ := ((-Q)*w^j)^(n+1)/(1-Q^(n+1))
  have hs (j : ℕ) : Summable (f j) := Hsummable Q _ hQ (Tnorm Q hQ j)
  have hsum := (((hs 1).hasSum.sub (hs 6).hasSum).add
    ((hs 2).hasSum.sub (hs 5).hasSum)).sub ((hs 3).hasSum.sub (hs 4).hasSum)
  have hterm (n : ℕ) : (f 1 n-f 6 n)+(f 2 n-f 5 n)-(f 3 n-f 4 n)=
      G*((chi7 (n+1):ℂ)*(-Q)^(n+1)/(1-Q^(n+1))) := by
    change (((-Q)*w^1)^(n+1)/(1-Q^(n+1))-((-Q)*w^6)^(n+1)/(1-Q^(n+1)))+
      (((-Q)*w^2)^(n+1)/(1-Q^(n+1))-((-Q)*w^5)^(n+1)/(1-Q^(n+1)))-
      (((-Q)*w^3)^(n+1)/(1-Q^(n+1))-((-Q)*w^4)^(n+1)/(1-Q^(n+1)))=_
    simp only [mul_pow,← pow_mul,one_mul]
    have h := rootChar (n+1)
    linear_combination (((-Q)^(n+1))/(1-Q^(n+1)))*h
  have hh : HasSum (fun n : ℕ => G*((chi7 (n+1):ℂ)*(-Q)^(n+1)/(1-Q^(n+1))))
      ((T Q 1-T Q 6)+(T Q 2-T Q 5)-(T Q 3-T Q 4)) :=
    hsum.congr_fun (fun n => (hterm n).symm)
  have he := hh.tsum_eq
  rw [tsum_mul_left] at he
  exact he.symm

private theorem additionSpecial (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) :
    1/2+L Q (-w)+L Q (-(w^2))-L Q (-(w^3)) =
      (G/2)*(phi (-Q)*phi (-(Q^7))) := by
  have hx : -w ≠ 0 := neg_ne_zero.mpr w0
  have hy : -(w^2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ w0)
  have hxy : (-w)*(-(w^2))=w^3 := by ring
  have hxz : (-w)*(-1)=w := by ring
  have hyz : (-(w^2))*(-1)=w^2 := by ring
  have hxyz : (-w)*(-(w^2))*(-1)=-(w^3) := by ring
  have hz : ∀ m : ℤ, (-1:ℂ) ≠ Q^m := by simpa using root_avoid Q hQ hQ0 0
  have hyz' : ∀ m : ℤ, (-(w^2))*(-1) ≠ Q^m := by
    rw [hyz]
    exact unit_avoid Q _ hQ hQ0 (by simp [norm_pow,wnorm])
      (wprim.pow_ne_one_of_pos_of_lt (by decide : (2:ℕ) ≠ 0) (by decide : 2<7))
  have hh := theta_addition212 Q (-w) (-(w^2)) (-1) hQ hQ0 hx hy
    (by norm_num) (by simpa only [pow_one] using root_avoid Q hQ hQ0 1)
    (root_avoid Q hQ hQ0 2) hz hyz'
    (by rw [hxyz]; exact root_avoid Q hQ hQ0 3)
  have hL : thetaLog212 Q (-1) = -1/2 := LnegOne Q hQ hQ0
  rw [hxy,hxz,hyz,show w^3*(-1)= -(w^3) by ring,hL] at hh
  have hE := E_ne Q hQ
  have hU := U_ne Q hQ
  have hQ7 := diskPow Q hQ 7 (by decide)
  have hU7 := U_ne (Q^7) hQ7
  have hpos : B Q w*B Q (w^2)*B Q (w^3)=N*E (Q^7)/E Q :=
    (eq_div_iff hE).2 (BposProd Q hQ)
  have hneg : B Q (-w)*B Q (-(w^2))*B Q (-(w^3))=D*U (Q^7)/U Q :=
    (eq_div_iff hU).2 (BnegProd Q hQ)
  have hratio :
      E Q^2*B Q (w^3)*B Q w*B Q (w^2)/
        (B Q (-w)*B Q (-(w^2))*B Q (-1)*B Q (-(w^3))) =
      (G/2)*(phi (-Q)*phi (-(Q^7))) := by
    calc
      _ = E Q^2*(B Q w*B Q (w^2)*B Q (w^3))/
          ((B Q (-w)*B Q (-(w^2))*B Q (-(w^3)))*B Q (-1)) := by
        congr 1 <;> ring
      _ = _ := by
        rw [hpos,hneg,BnegOne Q hQ,ND,phi_neg Q hQ hQ0,
          phi_neg (Q^7) hQ7 (pow_ne_zero _ hQ0)]
        field_simp [hE,hU,hU7,Dne] <;> ring
  change 1+L Q (-w)+L Q (-(w^2))+(-1/2)-L Q (-(w^3))=
    E Q^2*B Q (w^3)*B Q w*B Q (w^2)/
      (B Q (-w)*B Q (-(w^2))*B Q (-1)*B Q (-(w^3))) at hh
  rw [hratio] at hh
  linear_combination hh

private theorem phi_lambert (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) :
    phi (-Q)*phi (-(Q^7))=1+2*S Q := by
  have h := additionSpecial Q hQ hQ0
  rw [show -w= -(w^1) by rw [pow_one],
    Lroot Q hQ hQ0 1 6 (by decide),
    Lroot Q hQ hQ0 2 5 (by decide),
    Lroot Q hQ hQ0 3 4 (by decide),pow_one] at h
  have he : G/2+G*S Q=(G/2)*(phi (-Q)*phi (-(Q^7))) := by
    linear_combination h-rootConst-Tchar Q hQ
  apply mul_left_cancel₀ Gne
  linear_combination -2*he

end

/-- Entry 18.2.12: `entry12` holds for all parameters. -/
theorem entry_18_2_12 (q : ℂ) : RNotes.PartI.Chapter18.entry12 q := by
  unfold entry12
  intro hq
  change ‖q‖ < 1 at hq
  by_cases hq0 : q = 0
  · subst q
    have hphi : phi 0=1 := by
      unfold phi
      rw [tsum_eq_single (0:ℤ)]
      · norm_num
      · intro n hn
        simp [zero_zpow,pow_ne_zero 2 hn]
    simp [hphi]
  · have h := phi_lambert (-q) (by simpa using hq) (neg_ne_zero.mpr hq0)
    have hp : -((-q)^7)=q^7 := by ring
    simpa only [neg_neg,hp,S] using h

end RNotes.PartI.Chapter18.Entry_18_2_12


