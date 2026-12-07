-- Prove2me | Definitions.hex_22.hex_85.Def_RNotes_PartI_Chapter18_Entry_18_2_4
-- name    : RNotes_PartI_Chapter18_Entry_18_2_4
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T15:04:05.535545+00:00
-- url     : https://prove2.me/theorems/2285eb0f-d07b-5640-b5ca-418e5707b9d5
-- title:
--   Lost Notebook formalization support module PartI.Chapter18.Entry_18_2_4
-- statement:
--   Support module `RNotes.PartI.Chapter18.Entry_18_2_4` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter18.Entry_18_2_4 of the rnote repository at 1c2af71d.

import Definitions.hex_8a.hex_aa.Def_RNotes_PartI_Chapter18_Statements
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6
import Definitions.hex_81.hex_fc.Def_RNotes_PartIII_Chapter04_Entry_4_2_2
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 18.2.4

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 18.2.4.
The statement is the proposition `RNotes.PartI.Chapter18.entry04` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter18.Entry_18_2_4

open RNotes RNotes.PartI.Chapter18

open Filter
open scoped BigOperators Topology

private noncomputable abbrev qp (a Q : ℂ) : ℂ :=
  qPochhammerInfinity a Q

private theorem diskPow (x : ℂ) (hx : ‖x‖ < 1) (n : ℕ) (hn : n ≠ 0) :
    ‖x^n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg x) hx hn

private theorem gauss_product (x : ℂ) (hx : ‖x‖ < 1) :
    RNotes.PartI.Chapter18.psi x = qp (x^2) (x^2) * qp (-x) x := by
  change RNotes.PartII.Chapter01.Entry_1_6_6.psi x = _
  exact RNotes.PartII.Chapter01.Entry_1_6_6.psi_eq_gaussProduct x hx

/-- Specialize the bilateral Kronecker summation at a=x, base x², z=-x.
The positive and negative halves are identical, and the product is twice
the square of the Gauss product. -/
private theorem square_lambert (x : ℂ) (hx : ‖x‖ < 1) :
    RNotes.PartI.Chapter18.psi (x^2)^2 =
      ∑' n : ℕ, ((-x)^n / (1-x*(x^2)^n)) := by
  by_cases hx0 : x=0
  · subst x
    have hp : RNotes.PartI.Chapter18.psi (0:ℂ)=1 := by
      rw [gauss_product 0 (by norm_num)]
      simp [qp,qPochhammerInfinity,qPochhammerFactor]
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),hp,one_pow,neg_zero,
      zero_mul,sub_zero,div_one]
    symm
    rw [tsum_eq_single (0:ℕ)]
    · simp
    · intro n hn
      simp [zero_pow hn]
  · let Q : ℂ := x^2
    have hQ : ‖Q‖ < 1 := diskPow x hx 2 (by decide)
    have hQ0 : Q ≠ 0 := pow_ne_zero 2 hx0
    have hx1 : x ≠ 1 := by
      intro h
      rw [h,norm_one] at hx
      exact (lt_irrefl _) hx
    have h1 : 1-x ≠ 0 := sub_ne_zero.mpr hx1.symm
    have hxa : ‖x*Q‖ < 1 := by
      rw [norm_mul]
      calc
        _ ≤ ‖x‖*1 := mul_le_mul_of_nonneg_left hQ.le (norm_nonneg x)
        _ < 1 := by simpa only [mul_one] using hx
    have hQA : Q/x=x := by
      dsimp only [Q]
      field_simp [hx0] <;> ring
    have hQz : Q/(-x)=-x := by
      dsimp only [Q]
      field_simp [hx0] <;> ring
    have hkn := RNotes.PartIII.Chapter04.Entry_4_2_2.kronecker_hasSum
      x Q (-x) hx0 hQ0 hQ hxa (by rw [hQA]; exact hx)
      (neg_ne_zero.mpr hx0) (by simpa only [norm_neg] using hx)
      (by rw [hQz,norm_neg]; exact hx) hx1
    let g : ℤ → ℂ := fun n => (-x)^n / (1-x*Q^n)
    let f : ℕ → ℂ := fun n => (-x)^n / (1-x*Q^n)
    have hfun :
        (fun n : ℤ => (1/(1-x))*((1-x)/(1-x*Q^n)*(-x)^n)) = g := by
      funext n
      change (1/(1-x))*((1-x)/(1-x*Q^n)*(-x)^n) =
        (-x)^n/(1-x*Q^n)
      by_cases hd : 1-x*Q^n=0
      · simp [hd]
      · field_simp [h1,hd] <;> ring
    have hg : HasSum g ((1/(1-x))*
        RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue x (x*Q) Q (-x)) := by
      rw [← hfun]
      exact hkn.mul_left _
    have hpos (n : ℕ) : g (n:ℤ) = f n := by
      simp only [g,f,zpow_natCast]
    have hneg (n : ℕ) : g (-((n:ℤ)+1)) = f n := by
      let A : ℂ := (-x)^n
      let B : ℂ := x*Q^n
      have hB : B ≠ 0 := mul_ne_zero hx0 (pow_ne_zero n hQ0)
      have hBnorm : ‖B‖ < 1 := by
        dsimp only [B]
        rw [norm_mul,norm_pow]
        calc
          _ ≤ ‖x‖*1 := mul_le_mul_of_nonneg_left
            (pow_le_one₀ (norm_nonneg Q) hQ.le) (norm_nonneg x)
          _ < 1 := by simpa only [mul_one] using hx
      have hB1 : 1-B ≠ 0 := by
        apply sub_ne_zero.mpr
        intro h
        rw [← h,norm_one] at hBnorm
        exact (lt_irrefl _) hBnorm
      have hAB : (-x)^(n+1)*A = -B := by
        dsimp only [A,B]
        calc
          _ = (-x)*((-x)^n*(-x)^n) := by rw [pow_succ]; ring
          _ = -(x*Q^n) := by
            rw [← mul_pow,show (-x)*(-x)=Q by dsimp only [Q]; ring]
            ring
      have hQn : Q^(n+1)=x*B := by
        dsimp only [B]
        rw [pow_succ]
        dsimp only [Q]
        ring
      have hBform : B = -((-x)^(n+1)*A) := by rw [hAB,neg_neg]
      have hnum : ((-x)^(n+1))⁻¹ = -A/B := by
        apply (eq_div_iff hB).2
        rw [hBform]
        field_simp [pow_ne_zero (n+1) (neg_ne_zero.mpr hx0)] <;> ring
      have hden : x*(Q^(n+1))⁻¹=B⁻¹ := by
        rw [hQn]
        field_simp [hx0,hB] <;> ring
      change (-x)^(-((n:ℤ)+1))/(1-x*Q^(-((n:ℤ)+1))) =
        A/(1-B)
      rw [show (n:ℤ)+1=((n+1:ℕ):ℤ) by push_cast <;> ring]
      simp only [zpow_neg,zpow_natCast]
      rw [hnum,hden]
      have he : 1-B⁻¹ = -(1-B)/B := by
        field_simp [hB] <;> ring
      rw [he]
      field_simp [hB,hB1] <;> ring
    have hposSum : Summable (fun n : ℕ => g (n:ℤ)) := by
      refine hg.summable.comp_injective ?_
      intro i j hij
      change (i:ℤ)=(j:ℤ) at hij
      omega
    have hnegSum : Summable (fun n : ℕ => g (-((n:ℤ)+1))) := by
      refine hg.summable.comp_injective ?_
      intro i j hij
      change -((i:ℤ)+1)=-((j:ℤ)+1) at hij
      omega
    have htotal : (∑' n : ℕ, f n)+(∑' n : ℕ, f n) =
        (1/(1-x))*RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue
          x (x*Q) Q (-x) := by
      calc
        _ = (∑' n : ℕ, g (n:ℤ))+(∑' n : ℕ, g (-((n:ℤ)+1))) := by
          simp only [hpos,hneg]
        _ = ∑' n : ℤ, g n :=
          (tsum_of_nat_of_neg_add_one hposSum hnegSum).symm
        _ = _ := hg.tsum_eq
    let e := qp Q Q
    let u := qp (-Q) Q
    let b := qp x Q
    let c := qp (-x) Q
    let d := qp (x*Q) Q
    have he0 : e ≠ 0 :=
      qPochhammerInfinity_ne_zero_of_norm_lt_one Q Q hQ hQ
    have hb0 : b ≠ 0 :=
      qPochhammerInfinity_ne_zero_of_norm_lt_one x Q hx hQ
    have hc0 : c ≠ 0 :=
      qPochhammerInfinity_ne_zero_of_norm_lt_one (-x) Q
        (by simpa only [norm_neg] using hx) hQ
    have hd0 : d ≠ 0 :=
      qPochhammerInfinity_ne_zero_of_norm_lt_one (x*Q) Q hxa hQ
    have hb : b=(1-x)*d := qPochhammerInfinity_one_step x Q hQ
    have hm : qPochhammerInfinity (-1) Q = 2*u := by
      have h := qPochhammerInfinity_one_step (-1) Q hQ
      simp only [neg_one_mul,sub_neg_eq_add] at h
      rw [show (1 : ℂ) + 1 = 2 by norm_num] at h
      exact h
    have heU : e*u=qp (Q^2) (Q^2) :=
      qPochhammerInfinity_mul_neg Q Q hQ
    have he_split : e=(b*c)*qp (Q^2) (Q^2) := by
      change qp Q Q=(qp x Q*qp (-x) Q)*qp (Q^2) (Q^2)
      rw [qPochhammerInfinity_mul_neg x Q hQ]
      change qp Q Q=qp Q (Q^2)*qp (Q^2) (Q^2)
      simpa only [pow_two] using qPochhammerInfinity_even_odd Q Q hQ
    have hbcU : b*c*u=1 := by
      apply mul_left_cancel₀ he0
      calc
        e*(b*c*u) = b*c*(e*u) := by ring
        _ = e := by rw [heU,← he_split]
        _ = e*1 := by ring
    have hpsi : RNotes.PartI.Chapter18.psi Q=e*u*u := by
      calc
        _ = qp (Q^2) (Q^2)*u := gauss_product Q hQ
        _ = _ := by rw [← heU]
    have hBA : (x*Q)/x=Q := by field_simp [hx0]
    have hAZ : x*(-x)=-Q := by dsimp only [Q]; ring
    have hQAz : Q/(-Q)=(-1:ℂ) := by field_simp [hQ0]
    have hBAz : (x*Q)/(-Q)=-x := by field_simp [hQ0] <;> ring
    have hprod : (1/(1-x))*RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue
        x (x*Q) Q (-x) = 2*RNotes.PartI.Chapter18.psi Q^2 := by
      rw [RNotes.PartII.Chapter03.RamanujanOnePsiOne.productValue,
        hBA,hAZ,hQAz,hQA,hBAz,hm,hpsi]
      change (1/(1-x))*(e*e*u*(2*u)/(d*b*c*c))=2*(e*u*u)^2
      calc
        _ = (2*e^2*u^2)/((1-x)*d*b*c*c) := by
          field_simp [h1,hd0,hb0,hc0] <;> ring
        _ = (2*e^2*u^2)/(b*c)^2 := by
          rw [← hb]
          congr 1 <;> ring
        _ = _ := by
          apply (div_eq_iff (pow_ne_zero 2 (mul_ne_zero hb0 hc0))).2
          calc
            _ = 2*e^2*u^2*(b*c*u)^2 := by rw [hbcU]; ring
            _ = _ := by ring
    rw [hprod] at htotal
    change RNotes.PartI.Chapter18.psi Q^2 = (∑' n : ℕ, f n)
    linear_combination -(1/2:ℂ)*htotal

/-- Entry 18.2.4: `entry04` holds for all parameters. -/
theorem entry_18_2_4 (q : ℂ) : RNotes.PartI.Chapter18.entry04 q := by
  intro hq
  change ‖q‖ < 1 at hq
  change RNotes.PartI.Chapter18.psi (q^4)^2 =
    ∑' n : ℕ, ((-1:ℂ)^n*q^(2*n)/(1-q^(4*n+2)))
  have h := square_lambert (q^2) (diskPow q hq 2 (by decide))
  rw [show (q^2)^2=q^4 by ring] at h
  calc
    _ = ∑' n : ℕ, ((-(q^2))^n/(1-q^2*(q^4)^n)) := h
    _ = _ := by
      apply tsum_congr
      intro n
      have hn : (-(q^2))^n=(-1:ℂ)^n*q^(2*n) := by
        rw [show -(q^2)=(-1:ℂ)*q^2 by ring,mul_pow,pow_mul]
      have hd : q^2*(q^4)^n=q^(4*n+2) := by
        rw [← pow_mul,← pow_add]
        congr 1 <;> omega
      rw [hn,hd]

end RNotes.PartI.Chapter18.Entry_18_2_4


