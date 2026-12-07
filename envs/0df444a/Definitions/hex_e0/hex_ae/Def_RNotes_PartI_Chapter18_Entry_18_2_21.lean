-- Prove2me | Definitions.hex_e0.hex_ae.Def_RNotes_PartI_Chapter18_Entry_18_2_21
-- name    : RNotes_PartI_Chapter18_Entry_18_2_21
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T14:38:15.096643+00:00
-- url     : https://prove2.me/theorems/e0ae952d-26d5-5c83-abfb-a525c61185b7
-- title:
--   Lost Notebook formalization support module PartI.Chapter18.Entry_18_2_21
-- statement:
--   Support module `RNotes.PartI.Chapter18.Entry_18_2_21` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 26 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter18.Entry_18_2_21 of the rnote repository at 1c2af71d.

import Definitions.hex_8a.hex_aa.Def_RNotes_PartI_Chapter18_Statements
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Definitions.hex_81.hex_fc.Def_RNotes_PartIII_Chapter04_Entry_4_2_2
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 18.2.21

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 18.2.21.
The statement is the proposition `RNotes.PartI.Chapter18.entry21` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter18.Entry_18_2_21

open RNotes RNotes.PartI.Chapter18
open Filter
open scoped Topology BigOperators

private noncomputable abbrev qp (z Q : ℂ) : ℂ := qPochhammerInfinity z Q

private noncomputable def P (Q z : ℂ) : ℂ := qp z Q * qp (Q/z) Q

private theorem powDisk (Q : ℂ) (hQ : ‖Q‖ < 1)
    (k : ℕ) (hk : k ≠ 0) : ‖Q^k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg Q) hQ hk

private theorem qp_head (z Q : ℂ) (hQ : ‖Q‖ < 1) :
    qp z Q = (1-z)*qp (z*Q) Q :=
  RNotes.qPochhammerInfinity_one_step z Q hQ

private theorem P_reflect (Q z : ℂ) (hQ0 : Q ≠ 0) (hz : z ≠ 0) :
    P Q (Q/z) = P Q z := by
  unfold P
  rw [show Q/(Q/z)=z by field_simp [hQ0,hz] <;> ring]
  ring

private theorem pow_div (q : ℂ) (hq0 : q ≠ 0) (m n : ℕ) (hn : n ≤ m) :
    q^m/q^n = q^(m-n) := by
  apply (div_eq_iff (pow_ne_zero n hq0)).2
  rw [← pow_add, Nat.sub_add_cancel hn]

private theorem one_sub_pow (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) (hn : n ≠ 0) :
    1-q^n ≠ 0 := by
  intro h
  have hpow := powDisk q hq n hn
  have he : q^n = 1 := (sub_eq_zero.mp h).symm
  rw [he, norm_one] at hpow
  exact (lt_irrefl 1) hpow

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
  have hQ3 := powDisk Q hQ 3 (by decide)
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

private theorem qp_split_pow (q : ℂ) (hq : ‖q‖ < 1) :
    qp (q^3) (q^3) = ∏ i : Fin 3, qp (q^(3+3*i.val)) (q^9) := by
  rw [qp_split3 _ _ (powDisk q hq 3 (by decide)),
    show (q^3)^3=q^9 by ring]
  apply Finset.prod_congr rfl
  intro i hi
  rw [pow_add,pow_mul]

/-! ## Character reindexing -/

private noncomputable def L (q : ℂ) (n : ℕ) : ℂ := q^n/(1-q^n)

private noncomputable def H (q : ℂ) (n : ℕ) : ℂ := L q n-L (q^3) n

private noncomputable def T (q : ℂ) (k n : ℕ) : ℂ :=
  q^(k*n)/(1-q^(3*n))

private noncomputable def R (q : ℂ) (r : ℕ) : ℂ :=
  ∑' n : ℕ, H q (r+3*n)

private noncomputable def S (q : ℂ) (k r : ℕ) : ℂ :=
  ∑' n : ℕ, T q k (r+3*n)

private theorem L_summable (q : ℂ) (hq : ‖q‖ < 1) : Summable (L q) := by
  first | exact (summable_norm_pow_mul_geometric_div_one_sub (𝕜 := ℂ) 0 (r := q) hq) | (have hsimpa_aux := (summable_norm_pow_mul_geometric_div_one_sub (𝕜 := ℂ) 0 (r := q) hq); simp [L] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (summable_norm_pow_mul_geometric_div_one_sub (𝕜 := ℂ) 0 (r := q) hq); simp [L] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [L] using (summable_norm_pow_mul_geometric_div_one_sub (𝕜 := ℂ) 0 (r := q) hq)

private theorem H_summable (q : ℂ) (hq : ‖q‖ < 1) : Summable (H q) :=
  (L_summable q hq).sub (L_summable (q^3) (powDisk q hq 3 (by decide)))

private theorem H_eq_add (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    H q n = T q 1 n+T q 2 n := by
  by_cases hn : n=0
  · subst n
    simp [H,L,T]
  · have h1 := one_sub_pow q hq n hn
    have h3 := one_sub_pow q hq (3*n) (by omega)
    have hp : (q^3)^n = (q^n)^3 := by
      rw [← pow_mul,← pow_mul,Nat.mul_comm]
    have hp2 : q^(2*n) = (q^n)^2 := by rw [← pow_mul,Nat.mul_comm]
    have hp3 : q^(3*n) = (q^n)^3 := by rw [← pow_mul,Nat.mul_comm]
    simp only [H,L,T,one_mul]
    rw [hp,hp2,hp3]
    rw [hp3] at h3
    field_simp [h1,h3] <;> ring

private theorem chi_norm (n : ℕ) : ‖(chi3 n : ℂ)‖ ≤ 1 := by
  unfold chi3
  split_ifs <;> norm_num

private theorem chi_period (r n : ℕ) : chi3 (r+3*n) = chi3 r := by
  unfold chi3
  rw [show (r+3*n)%3=r%3 by omega]

private theorem weighted_summable {f : ℕ → ℂ} (hf : Summable f) :
    Summable (fun n => (chi3 n : ℂ)*f n) := by
  apply hf.norm.of_norm_bounded
  intro n
  rw [norm_mul]
  calc
    _ ≤ 1*‖f n‖ := mul_le_mul_of_nonneg_right (chi_norm n) (norm_nonneg _)
    _ = _ := one_mul _

private theorem weighted_shift {f : ℕ → ℂ} (hf : Summable f) :
    Summable (fun n => (chi3 (n+1):ℂ)*f (n+1)) :=
  (weighted_summable hf).comp_injective (by
    intro i j hij
    change i+1=j+1 at hij
    omega)

private theorem residue_split (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (chi3 (n+1):ℂ)*H q (n+1)) = R q 1-R q 2 := by
  let f : ℕ → ℂ := fun n => (chi3 (n+1):ℂ)*H q (n+1)
  have hf : Summable f := weighted_shift (H_summable q hq)
  have hcomp : Summable (fun x : Fin 3 × ℕ => f (3*x.2+x.1.val)) :=
    modThree.summable_iff.mpr hf
  have hrow (i : Fin 3) :
      (∑' n : ℕ, f (3*n+i.val)) = (chi3 (i.val+1):ℂ)*R q (i.val+1) := by
    unfold R
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    dsimp only [f]
    rw [show 3*n+i.val+1=(i.val+1)+3*n by omega,chi_period]
  change (∑' n : ℕ, f n) = _
  calc
    _ = ∑' x : Fin 3 × ℕ, f (3*x.2+x.1.val) := (modThree.tsum_eq f).symm
    _ = ∑' i : Fin 3, ∑' n : ℕ, f (3*n+i.val) := hcomp.tsum_prod
    _ = _ := by
      rw [tsum_fintype]
      simp_rw [hrow]
      norm_num [Fin.sum_univ_succ,chi3] <;> ring

private theorem lambert_difference (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (chi3 (n+1):ℂ)*q^(n+1)/(1-q^(n+1))) -
      (∑' n : ℕ, (chi3 (n+1):ℂ)*q^(3*(n+1))/(1-q^(3*(n+1)))) =
      R q 1-R q 2 := by
  have hq3 := powDisk q hq 3 (by decide)
  have h :
      (∑' n : ℕ, (chi3 (n+1):ℂ)*L q (n+1)) -
        (∑' n : ℕ, (chi3 (n+1):ℂ)*L (q^3) (n+1)) =
        R q 1-R q 2 := by
    rw [← (weighted_shift (L_summable q hq)).tsum_sub
      (weighted_shift (L_summable (q^3) hq3))]
    calc
      _ = ∑' n : ℕ, (chi3 (n+1):ℂ)*H q (n+1) := by
        apply tsum_congr
        intro n
        unfold H
        ring
      _ = _ := residue_split q hq
  simpa only [L,← mul_div_assoc,← pow_mul] using h

/-! ## Two bilateral rows at base q^9

For k=1,2, the nonnegative indices give the exponent class
k(1+3n).  The negative indices give minus the class (3-k)(2+3n).
Both halves are summable by the bilateral HasSum, before taking
any differences of infinite sums.
-/

private theorem kronecker_lane (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (k : ℕ) (hk : 0 < k) (hk' : k < 3) :
    Summable (fun n : ℕ => T q k (1+3*n)) ∧
      Summable (fun n : ℕ => T q (3-k) (2+3*n)) ∧
      S q k 1-S q (3-k) 2 =
        q^k*(qp (q^9) (q^9))^2*P (q^9) (q^3*q^(3*k))/
          (P (q^9) (q^3)*P (q^9) (q^(3*k))) := by
  let Q : ℂ := q^9
  let a : ℂ := q^3
  let z : ℂ := q^(3*k)
  have hQ : ‖Q‖ < 1 := powDisk q hq 9 (by decide)
  have hQ0 : Q ≠ 0 := pow_ne_zero 9 hq0
  have ha : a ≠ 0 := pow_ne_zero 3 hq0
  have hz0 : z ≠ 0 := pow_ne_zero (3*k) hq0
  have hz : ‖z‖ < 1 := powDisk q hq (3*k) (by omega)
  have haq : ‖a*Q‖ < 1 := by
    change ‖q^3*q^9‖ < 1
    rw [← pow_add]
    exact powDisk q hq 12 (by decide)
  have hqa' : Q/a = q^6 := pow_div q hq0 9 3 (by decide)
  have hqa : ‖Q/a‖ < 1 := by
    rw [hqa']
    exact powDisk q hq 6 (by decide)
  have hqz' : Q/z = q^(9-3*k) := pow_div q hq0 9 (3*k) (by omega)
  have hqz : ‖Q/z‖ < 1 := by
    rw [hqz']
    exact powDisk q hq (9-3*k) (by omega)
  have h1 : 1-a ≠ 0 := one_sub_pow q hq 3 (by decide)
  have ha1 : a ≠ 1 := by
    intro h
    apply h1
    rw [h,sub_self]
  have hkron := RNotes.PartIII.Chapter04.Entry_4_2_2.kronecker_hasSum
    a Q z ha hQ0 hQ haq hqa hz0 hz hqz ha1
  let g : ℤ → ℂ := fun n => q^k*z^n/(1-a*Q^n)
  have hfun :
      (fun n : ℤ => (q^k/(1-a))*((1-a)/(1-a*Q^n)*z^n)) = g := by
    funext n
    change (q^k/(1-a))*((1-a)/(1-a*Q^n)*z^n) = q^k*z^n/(1-a*Q^n)
    by_cases hd : 1-a*Q^n=0
    · simp [hd]
    · field_simp [h1,hd] <;> ring
  have hg : HasSum g ((q^k/(1-a))*
      RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue a (a*Q) Q z) := by
    rw [← hfun]
    exact hkron.mul_left _
  have hpos (n : ℕ) : g (n : ℤ) = T q k (1+3*n) := by
    change q^k*(q^(3*k))^(n:ℤ)/(1-q^3*(q^9)^(n:ℤ)) =
      q^(k*(1+3*n))/(1-q^(3*(1+3*n)))
    simp only [zpow_natCast]
    have hnum : q^k*(q^(3*k))^n=q^(k*(1+3*n)) := by
      rw [← pow_mul,← pow_add]
      congr 1 <;> ring
    have hden : q^3*(q^9)^n=q^(3*(1+3*n)) := by
      rw [← pow_mul,← pow_add]
      congr 1 <;> omega
    rw [hnum,hden]
  have hneg (n : ℕ) : g (-((n : ℤ)+1)) = -T q (3-k) (2+3*n) := by
    let d := 2+3*n
    change q^k*(q^(3*k))^(-((n:ℤ)+1))/(1-q^3*(q^9)^(-((n:ℤ)+1))) =
      -(q^((3-k)*d)/(1-q^(3*d)))
    rw [show (n:ℤ)+1=((n+1:ℕ):ℤ) by push_cast; ring]
    simp only [zpow_neg,zpow_natCast]
    have hnum : (q^(3*k))^(n+1)=q^k*q^(k*d) := by
      rw [← pow_mul,← pow_add]
      congr 1 <;> dsimp [d] <;> ring
    have hden : (q^9)^(n+1)=q^3*q^(3*d) := by
      rw [← pow_mul,← pow_add]
      congr 1 <;> dsimp [d] <;> omega
    rw [hnum,hden]
    rw [show q^k*(q^k*q^(k*d))⁻¹=(q^(k*d))⁻¹ by
          field_simp [pow_ne_zero k hq0,pow_ne_zero (k*d) hq0] <;> ring,
        show q^3*(q^3*q^(3*d))⁻¹=(q^(3*d))⁻¹ by
          field_simp [pow_ne_zero 3 hq0,pow_ne_zero (3*d) hq0] <;> ring]
    have hsplit : q^(3*d)=q^(k*d)*q^((3-k)*d) := by
      rw [← pow_add,← Nat.add_mul,show k+(3-k)=3 by omega]
    have hcancel : (q^(k*d))⁻¹*q^(3*d)=q^((3-k)*d) := by
      rw [hsplit,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero (k*d) hq0),one_mul]
    rw [show 1-(q^(3*d))⁻¹=(q^(3*d)-1)/q^(3*d) by
          field_simp [pow_ne_zero (3*d) hq0] <;> ring,
      div_div_eq_mul_div,hcancel,
      show q^(3*d)-1=-(1-q^(3*d)) by ring,div_neg]
  have hposSum : Summable (fun n : ℕ => g (n : ℤ)) := by
    refine hg.summable.comp_injective ?_
    intro i j hij
    change (i : ℤ) = (j : ℤ) at hij
    omega
  have hnegSum : Summable (fun n : ℕ => g (-((n : ℤ)+1))) := by
    refine hg.summable.comp_injective ?_
    intro i j hij
    change -((i : ℤ)+1) = -((j : ℤ)+1) at hij
    omega
  refine ⟨hposSum.congr hpos,hnegSum.neg.congr ?_,?_⟩
  · intro n
    change -g (-((n:ℤ)+1)) = T q (3-k) (2+3*n)
    rw [hneg,neg_neg]
  · have hrow : S q k 1-S q (3-k) 2 =
        (q^k/(1-a))*
          RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue a (a*Q) Q z := by
      calc
        _ = (∑' n : ℕ, g (n:ℤ)) + (∑' n : ℕ, g (-((n:ℤ)+1))) := by
          simp only [hpos,hneg,tsum_neg,S,sub_eq_add_neg]
        _ = ∑' n : ℤ, g n :=
          (tsum_of_nat_of_neg_add_one hposSum hnegSum).symm
        _ = _ := hg.tsum_eq
    have hBA : (a*Q)/a=Q := by field_simp [ha]
    have hBz : (a*Q)/(a*z)=Q/z := by field_simp [ha,hz0] <;> ring
    have hP : P Q a=(1-a)*qp (a*Q) Q*qp (Q/a) Q := by
      unfold P
      rw [qp_head a Q hQ]
    have hpa : qp (a*Q) Q ≠ 0 := qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ haq hQ
    have hpqa : qp (Q/a) Q ≠ 0 := qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hqa hQ
    have hpz : qp z Q ≠ 0 := qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hz hQ
    have hpqz : qp (Q/z) Q ≠ 0 := qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hqz hQ
    rw [hrow]
    change (q^k/(1-a))*RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue a (a*Q) Q z =
      q^k*(qp Q Q)^2*P Q (a*z)/(P Q a*P Q z)
    rw [RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue,hBA,hBz,hP]
    unfold P
    field_simp [h1,hpa,hpqa,hpz,hpqz] <;> ring

/-- Entry 18.2.21: `entry21` holds for all parameters. -/
theorem entry_18_2_21 (q : ℂ) : RNotes.PartI.Chapter18.entry21 q := by
  unfold entry21
  intro hq
  change ‖q‖ < 1 at hq
  by_cases hq0 : q=0
  · subst q
    have hA :
        (∑' n : ℕ, (chi3 (n+1):ℂ)*(0:ℂ)^(n+1)/(1-(0:ℂ)^(n+1)))=0 := by
      calc
        _ = ∑' _ : ℕ, (0:ℂ) := by
          apply tsum_congr
          intro n
          simp [zero_pow (show n+1 ≠ 0 by omega)]
        _ = _ := tsum_zero
    have hB :
        (∑' n : ℕ, (chi3 (n+1):ℂ)*(0:ℂ)^(3*(n+1))/(1-(0:ℂ)^(3*(n+1))))=0 := by
      calc
        _ = ∑' _ : ℕ, (0:ℂ) := by
          apply tsum_congr
          intro n
          simp [zero_pow (show 3*(n+1) ≠ 0 by omega)]
        _ = _ := tsum_zero
    rw [hA,hB,sub_self,zero_mul,zero_div]
  · let Q : ℂ := q^9
    let a : ℂ := q^3
    let E : ℂ := qp Q Q
    let B : ℂ := P Q a
    have hQ : ‖Q‖ < 1 := powDisk q hq 9 (by decide)
    have hQ0 : Q ≠ 0 := pow_ne_zero 9 hq0
    have ha : a ≠ 0 := pow_ne_zero 3 hq0
    have h3 := powDisk q hq 3 (by decide)
    have h6 := powDisk q hq 6 (by decide)
    have hdiv : Q/a=q^6 := pow_div q hq0 9 3 (by decide)
    have hE0 : E ≠ 0 := qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hQ hQ
    have hBeval : B=qp (q^3) Q*qp (q^6) Q := by
      change qp a Q*qp (Q/a) Q=qp a Q*qp (q^6) Q
      rw [hdiv]
    have hB0 : B ≠ 0 := by
      rw [hBeval]
      exact mul_ne_zero
        (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ h3 hQ)
        (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ h6 hQ)
    have hB6 : P Q (q^6)=B := by
      rw [← hdiv]
      exact P_reflect Q a hQ0 ha
    have hPQ : P Q Q=0 := by
      unfold P
      rw [div_self hQ0,qp_head 1 Q hQ]
      simp
    obtain ⟨s11,s22,hrow1⟩ := kronecker_lane q hq hq0 1 (by decide) (by decide)
    obtain ⟨s21,s12,hrow2⟩ := kronecker_lane q hq hq0 2 (by decide) (by decide)
    simp only [Nat.mul_one,pow_one] at hrow1
    change S q 1 1-S q 2 2=q*E^2*P Q (q^3*q^3)/(B*B) at hrow1
    change S q 2 1-S q 1 2=q^2*E^2*P Q (q^3*q^6)/(B*P Q (q^6)) at hrow2
    have hfirst : S q 1 1-S q 2 2=q*E^2/B := by
      rw [hrow1,show q^3*q^3=q^6 by ring,hB6]
      field_simp [hB0] <;> ring
    have hsecond : S q 2 1-S q 1 2=0 := by
      rw [hrow2,show q^3*q^6=Q by dsimp [Q]; ring,hPQ]
      simp
    have hR1 : R q 1=S q 1 1+S q 2 1 := by
      unfold R S
      rw [← s11.tsum_add s21]
      apply tsum_congr
      intro n
      exact H_eq_add q hq (1+3*n)
    have hR2 : R q 2=S q 1 2+S q 2 2 := by
      unfold R S
      rw [← s12.tsum_add s22]
      apply tsum_congr
      intro n
      exact H_eq_add q hq (2+3*n)
    have hR : R q 1-R q 2=q*E^2/B := by
      rw [hR1,hR2]
      linear_combination hfirst+hsecond
    have hF : qp (q^3) (q^3)=E*B := by
      rw [qp_split_pow q hq,hBeval]
      change (∏ i : Fin 3, qp (q^(3+3*i.val)) (q^9)) =
        qp (q^9) (q^9)*(qp (q^3) (q^9)*qp (q^6) (q^9))
      norm_num [Fin.prod_univ_succ] <;> ring
    rw [lambert_difference q hq]
    change q*E^3/qp (q^3) (q^3)=R q 1-R q 2
    rw [hR,hF]
    field_simp [hE0,hB0] <;> ring

end RNotes.PartI.Chapter18.Entry_18_2_21


