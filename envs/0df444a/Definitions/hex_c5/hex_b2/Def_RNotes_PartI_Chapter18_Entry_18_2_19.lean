-- Prove2me | Definitions.hex_c5.hex_b2.Def_RNotes_PartI_Chapter18_Entry_18_2_19
-- name    : RNotes_PartI_Chapter18_Entry_18_2_19
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T19:52:29.124531+00:00
-- url     : https://prove2.me/theorems/c5b217ca-a0bd-5788-9bbc-42721d0c18c3
-- title:
--   Lost Notebook formalization support module PartI.Chapter18.Entry_18_2_19
-- statement:
--   Support module `RNotes.PartI.Chapter18.Entry_18_2_19` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 29 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter18.Entry_18_2_19 of the rnote repository at 10f18208.

import Definitions.hex_8a.hex_aa.Def_RNotes_PartI_Chapter18_Statements
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6
import Definitions.hex_81.hex_fc.Def_RNotes_PartIII_Chapter04_Entry_4_2_2
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 18.2.19

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 18.2.19.
The statement is the proposition `RNotes.PartI.Chapter18.entry19` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter18.Entry_18_2_19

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
    qp z Q = (1-z)*qp (z*Q) Q := by
  exact RNotes.qPochhammerInfinity_one_step z Q hQ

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

private noncomputable def p (q : ℂ) (j : ℕ) : ℂ := P (q^6) (q^j)

private theorem p_eval (q : ℂ) (hq0 : q ≠ 0) (j : ℕ) (hj : j ≤ 6) :
    p q j = qp (q^j) (q^6)*qp (q^(6-j)) (q^6) := by
  unfold p P
  rw [pow_div q hq0 6 j hj]

private theorem p_reflect (q : ℂ) (hq0 : q ≠ 0) (j : ℕ) (hj : j ≤ 6) :
    p q (6-j) = p q j := by
  rw [p_eval q hq0 (6-j) (by omega), p_eval q hq0 j hj]
  rw [show 6-(6-j)=j by omega]
  ring

private theorem p_ne (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (j : ℕ) (hj : 0 < j) (hj' : j < 6) : p q j ≠ 0 := by
  rw [p_eval q hq0 j hj'.le]
  exact mul_ne_zero
    (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (powDisk q hq j (by omega)) (powDisk q hq 6 (by decide)))
    (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (powDisk q hq (6-j) (by omega)) (powDisk q hq 6 (by decide)))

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

private theorem qp_split_pow (q : ℂ) (hq : ‖q‖ < 1) (r : ℕ) :
    qp (q^r) (q^2) = ∏ i : Fin 3, qp (q^(r+2*i.val)) (q^6) := by
  rw [qp_split3 _ _ (powDisk q hq 2 (by decide)),
    show (q^2)^3=q^6 by ring]
  apply Finset.prod_congr rfl
  intro i hi
  rw [pow_add,pow_mul]

/-- The even and odd factors of modulus six. -/
private theorem E2_split (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    qp (q^2) (q^2) = qp (q^6) (q^6)*p q 2 := by
  rw [p_eval q hq0 2 (by decide),qp_split_pow q hq 2]
  norm_num [Fin.prod_univ_succ] <;> ring

private theorem odd_split (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    qp q (q^2) = qp (q^3) (q^6)*p q 1 := by
  have h := qp_split_pow q hq 1
  rw [pow_one] at h
  rw [p_eval q hq0 1 (by decide),h]
  norm_num [Fin.prod_univ_succ] <;> ring

private theorem gauss (q : ℂ) (hq : ‖q‖ < 1) :
    RNotes.PartI.Chapter18.psi q = (qp (q^2) (q^2))^2/qp q q := by
  change RNotes.PartII.Chapter01.Entry_1_6_6.psi q =
    (qp (q^2) (q^2))^2/qp q q
  rw [RNotes.PartII.Chapter01.Entry_1_6_6.psi_eq_gaussProduct q hq]
  have hE : qp q q ≠ 0 := qPochhammerInfinity_ne_zero_of_norm_lt_one q q hq hq
  apply (eq_div_iff hE).2
  calc
    _ = qp (q^2) (q^2)*(qp q q*qp (-q) q) := by ring
    _ = _ := by rw [qPochhammerInfinity_mul_neg q q hq]; ring

/-! ## Absolute summability and character reindexing -/

private noncomputable def L (q : ℂ) (n : ℕ) : ℂ := q^n/(1-q^n)
private noncomputable def H (q : ℂ) (n : ℕ) : ℂ := q^n/(1-q^(2*n))
private noncomputable def R (q : ℂ) (r : ℕ) : ℂ :=
  ∑' n : ℕ, H q (r+3*n)

private theorem L_summable (q : ℂ) (hq : ‖q‖ < 1) : Summable (L q) := by
  first | exact (summable_norm_pow_mul_geometric_div_one_sub (𝕜 := ℂ) 0 (r := q) hq)
        | (have hsimpa_aux := (summable_norm_pow_mul_geometric_div_one_sub (𝕜 := ℂ) 0 (r := q) hq); simp [L] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := (summable_norm_pow_mul_geometric_div_one_sub (𝕜 := ℂ) 0 (r := q) hq); simp [L] at hsimpa_aux ⊢; exact hsimpa_aux)
        | (delta L; simpa [L] using (summable_norm_pow_mul_geometric_div_one_sub (𝕜 := ℂ) 0 (r := q) hq))
        | simpa [L] using (summable_norm_pow_mul_geometric_div_one_sub (𝕜 := ℂ) 0 (r := q) hq)

private theorem H_eq_sub (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    H q n = L q n-L (q^2) n := by
  by_cases hn : n = 0
  · subst n
    simp [H,L]
  · have h1 := one_sub_pow q hq n hn
    have h2 := one_sub_pow q hq (2*n) (by omega)
    have hp : (q^2)^n = q^(2*n) := (pow_mul q 2 n).symm
    have hp' : q^(2*n) = (q^n)^2 := by rw [Nat.mul_comm 2 n,pow_mul]
    simp only [H,L,hp,hp']
    rw [hp'] at h2
    field_simp [h1,h2] <;> ring

private theorem H_summable (q : ℂ) (hq : ‖q‖ < 1) : Summable (H q) :=
  ((L_summable q hq).sub (L_summable (q^2) (powDisk q hq 2 (by decide)))).congr
    (fun n => (H_eq_sub q hq n).symm)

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

/-- The shifted character sum has just two nonzero residue classes. -/
private theorem residue_split (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (chi3 (n+1):ℂ)*H q (n+1)) = R q 1-R q 2 := by
  let f : ℕ → ℂ := fun n => (chi3 (n+1):ℂ)*H q (n+1)
  have hf : Summable f :=
    (weighted_summable (H_summable q hq)).comp_injective (by
      intro i j hij
      change i+1=j+1 at hij
      omega)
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

private theorem kronecker_row (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (r : ℕ) (hr : 0 < r) (hr' : r ≤ 1) :
    R q r-R q (3-r) =
      q^r*(qp (q^6) (q^6))^2*p q (3-2*r)/(p q (2*r)*p q 3) := by
  let Q : ℂ := q^6
  let a : ℂ := q^(2*r)
  let z : ℂ := q^3
  have hQ : ‖Q‖ < 1 := powDisk q hq 6 (by decide)
  have hQ0 : Q ≠ 0 := pow_ne_zero 6 hq0
  have ha : a ≠ 0 := pow_ne_zero (2*r) hq0
  have hz0 : z ≠ 0 := pow_ne_zero 3 hq0
  have hz : ‖z‖ < 1 := powDisk q hq 3 (by decide)
  have haq : ‖a*Q‖ < 1 := by
    change ‖q^(2*r)*q^6‖ < 1
    rw [← pow_add]
    exact powDisk q hq (2*r+6) (by omega)
  have hqr : Q/a = q^(6-2*r) := pow_div q hq0 6 (2*r) (by omega)
  have hqz' : Q/z = q^3 := pow_div q hq0 6 3 (by decide)
  have hqa : ‖Q/a‖ < 1 := by
    rw [hqr]
    exact powDisk q hq (6-2*r) (by omega)
  have hqz : ‖Q/z‖ < 1 := by rw [hqz']; exact hz
  have h1 : 1-a ≠ 0 := one_sub_pow q hq (2*r) (by omega)
  have ha1 : a ≠ 1 := by
    intro h
    apply h1
    rw [h,sub_self]
  have hk := RNotes.PartIII.Chapter04.Entry_4_2_2.kronecker_hasSum
    a Q z ha hQ0 hQ haq hqa hz0 hz hqz ha1
  let g : ℤ → ℂ := fun n => q^r*z^n/(1-a*Q^n)
  have hfun : (fun n : ℤ => (q^r/(1-a))*((1-a)/(1-a*Q^n)*z^n)) = g := by
    funext n
    change (q^r/(1-a))*((1-a)/(1-a*Q^n)*z^n) = q^r*z^n/(1-a*Q^n)
    by_cases hd : 1-a*Q^n=0
    · simp [hd]
    · field_simp [h1,hd] <;> ring
  have hg : HasSum g ((q^r/(1-a))*
      RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue a (a*Q) Q z) := by
    rw [← hfun]
    exact hk.mul_left _
  have hpos (n : ℕ) : g (n : ℤ) = H q (r+3*n) := by
    change q^r*(q^3)^(n:ℤ)/(1-q^(2*r)*(q^6)^(n:ℤ)) =
      q^(r+3*n)/(1-q^(2*(r+3*n)))
    simp only [zpow_natCast]
    have hnum : q^r*(q^3)^n=q^(r+3*n) := by rw [pow_add,pow_mul]
    have hden : q^(2*r)*(q^6)^n=q^(2*(r+3*n)) := by
      rw [← pow_mul,← pow_add]
      congr 1 <;> omega
    rw [hnum,hden]
  have hneg (n : ℕ) : g (-((n : ℤ)+1)) = -H q (3-r+3*n) := by
    let d := 3-r+3*n
    change q^r*(q^3)^(-((n:ℤ)+1))/(1-q^(2*r)*(q^6)^(-((n:ℤ)+1))) =
      -(q^d/(1-q^(2*d)))
    rw [show (n:ℤ)+1=((n+1:ℕ):ℤ) by push_cast; ring]
    simp only [zpow_neg,zpow_natCast]
    have h7 : (q^3)^(n+1)=q^r*q^d := by
      rw [← pow_mul,← pow_add]
      congr 1 <;> dsimp [d] <;> omega
    have h14 : (q^6)^(n+1)=q^(2*r)*q^(2*d) := by
      rw [← pow_mul,← pow_add]
      congr 1 <;> dsimp [d] <;> omega
    rw [h7,h14]
    rw [show q^r*(q^r*q^d)⁻¹=(q^d)⁻¹ by
          field_simp [pow_ne_zero r hq0,pow_ne_zero d hq0] <;> ring,
        show q^(2*r)*(q^(2*r)*q^(2*d))⁻¹=(q^(2*d))⁻¹ by
          field_simp [pow_ne_zero (2*r) hq0,pow_ne_zero (2*d) hq0] <;> ring]
    rw [show 1-(q^(2*d))⁻¹=(q^(2*d)-1)/q^(2*d) by
          field_simp [pow_ne_zero (2*d) hq0] <;> ring,
      div_div_eq_mul_div,
      show q^(2*d)=(q^d)^2 by rw [Nat.mul_comm 2 d,pow_mul],
      show (q^d)⁻¹*(q^d)^2=q^d by field_simp [pow_ne_zero d hq0] <;> ring,
      show (q^d)^2-1=-(1-(q^d)^2) by ring,div_neg]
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
  have hrow : R q r-R q (3-r) =
      (q^r/(1-a))*
        RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue a (a*Q) Q z := by
    calc
      _ = (∑' n : ℕ, g (n:ℤ)) + (∑' n : ℕ, g (-((n:ℤ)+1))) := by
        simp only [hpos,hneg,tsum_neg,R,sub_eq_add_neg]
      _ = ∑' n : ℤ, g n :=
        (tsum_of_nat_of_neg_add_one hposSum hnegSum).symm
      _ = _ := hg.tsum_eq
  have hAZ : a*z = q^(2*r+3) := by
    change q^(2*r)*q^3=q^(2*r+3)
    rw [pow_add]
  have hquot : Q/(a*z)=q^(3-2*r) := by
    rw [hAZ]
    change q^6/q^(2*r+3)=q^(3-2*r)
    rw [pow_div q hq0 6 (2*r+3) (by omega),show 6-(2*r+3)=3-2*r by omega]
  have hpReflect : p q (3-2*r) = P Q (a*z) := by
    change P Q (q^(3-2*r))=P Q (a*z)
    rw [← hquot]
    exact P_reflect Q (a*z) hQ0 (mul_ne_zero ha hz0)
  have hBA : (a*Q)/a=Q := by field_simp [ha]
  have hBz : (a*Q)/(a*z)=Q/z := by field_simp [ha,hz0] <;> ring
  have hP : P Q a=(1-a)*qp (a*Q) Q*qp (Q/a) Q := by
    unfold P
    rw [qp_head a Q hQ]
  have hpa : qp (a*Q) Q ≠ 0 := qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ haq hQ
  have hpqa : qp (Q/a) Q ≠ 0 := qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hqa hQ
  have hpz : qp z Q ≠ 0 := qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hz hQ
  have hpqz : qp (Q/z) Q ≠ 0 := qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hqz hQ
  rw [hrow,hpReflect]
  change (q^r/(1-a))*RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue a (a*Q) Q z =
    q^r*(qp Q Q)^2*P Q (a*z)/(P Q a*P Q z)
  rw [RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue,hBA,hBz,hP]
  unfold P
  field_simp [h1,hpa,hpqa,hpz,hpqz] <;> ring

/-- Entry 18.2.19: `entry19` holds for all parameters. -/
theorem entry_18_2_19 (q : ℂ) : RNotes.PartI.Chapter18.entry19 q := by
  unfold entry19
  intro hq
  change ‖q‖ < 1 at hq
  by_cases hq0 : q=0
  · subst q
    simp only [zero_mul,zero_div]
    symm
    calc
      _ = ∑' _ : ℕ, (0:ℂ) := by
        apply tsum_congr
        intro n
        simp [zero_pow (show n+1 ≠ 0 by omega)]
      _ = _ := tsum_zero
  · let E := qp (q^6) (q^6)
    let o := qp (q^3) (q^6)
    have h6 := powDisk q hq 6 (by decide)
    have h3 := powDisk q hq 3 (by decide)
    have hE0 : E ≠ 0 := qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ h6 h6
    have ho0 : o ≠ 0 := qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ h3 h6
    have hp1 := p_ne q hq hq0 1 (by decide) (by decide)
    have hp2 := p_ne q hq hq0 2 (by decide) (by decide)
    have hp3 := p_ne q hq hq0 3 (by decide) (by decide)
    have hR : R q 1-R q 2=q*E^2*p q 1/(p q 2*p q 3) := by
      simpa only [E,pow_one] using kronecker_row q hq hq0 1 (by decide) (by decide)
    have hE2 : qp (q^2) (q^2) = E*p q 2 := E2_split q hq hq0
    have hO : qp q (q^2) = o*p q 1 := odd_split q hq hq0
    have hE1 : qp q q = qp q (q^2)*qp (q^2) (q^2) := by
      simpa only [pow_two] using qPochhammerInfinity_even_odd q q hq
    have hE3 : qp (q^3) (q^3)=o*E := by
      have h := qPochhammerInfinity_even_odd (q^3) (q^3) h3
      rw [show (q^3)^2=q^6 by ring,show q^3*q^3=q^6 by ring] at h
      exact h
    have hP3 : p q 3=o^2 := by
      rw [p_eval q hq0 3 (by decide)]
      change o*o=o^2
      ring
    have hg3 := gauss (q^3) h3
    simp only [show (q^3)^2=q^6 by ring] at hg3
    have hseries : (∑' n : ℕ, (chi3 (n+1):ℂ)*q^(n+1)/(1-q^(2*(n+1)))) =
        R q 1-R q 2 := by
      simpa only [H, ← mul_div_assoc] using residue_split q hq
    rw [hseries,hR,hP3,gauss q hq,hg3,hE1,hE2,hE3,hO]
    change q*(E^2/(o*E))^3/((E*p q 2)^2/((o*p q 1)*(E*p q 2))) =
      q*E^2*p q 1/(p q 2*o^2)
    field_simp [hE0,ho0,hp1,hp2] <;> ring

end RNotes.PartI.Chapter18.Entry_18_2_19


