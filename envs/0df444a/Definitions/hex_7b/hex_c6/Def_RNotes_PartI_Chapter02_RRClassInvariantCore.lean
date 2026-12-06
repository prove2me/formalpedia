-- Prove2me | Definitions.hex_7b.hex_c6.Def_RNotes_PartI_Chapter02_RRClassInvariantCore
-- name    : RNotes_PartI_Chapter02_RRClassInvariantCore
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:58:41.990307+00:00
-- url     : https://prove2.me/theorems/7bc66bb5-8a7b-5faa-808a-1277776c3f27
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.RRClassInvariantCore
-- statement:
--   Support module `RNotes.PartI.Chapter02.RRClassInvariantCore` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 53 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.RRClassInvariantCore of the rnote repository at 10f18208.

import Definitions.hex_cb.hex_ff.Def_RNotes_PartI_Chapter02_QPochRLemmas
import Definitions.hex_fd.hex_81.Def_RNotes_PartI_Chapter01_SecondIdentity
import Definitions.hex_c0.hex_27.Def_RNotes_PartI_Chapter01_ThirdIdentityProducts
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Generic degree-five class invariant identity (Theorem 2.3.2(ii), Q16901)

The proof uses square and triangular index-five lattice dissections.
It requires neither a Rogers--Ramanujan evaluation nor an elliptic
multiplier theorem. The generic product polynomial is established first
over the punctured complex unit disk, then transported to the real
positive class invariants of Chapter 2.

Key results:
- `square_dissection`, `triangular_dissection`: index-five lattice dissections
- `mod5_product_complex`: generic degree-five product relation on ℂ
- `mod5_product_real`: real form for 0 < q < 1
-/

namespace RNotes.PartI.Chapter02.RRClassInvariantCore

open RNotes
open Filter Topology
open scoped BigOperators

local notation "Th" => RNotes.ramanujanTheta
local notation "Tm" => RNotes.ramanujanThetaTerm
local notation "QP" => RNotes.qPochhammerInfinity

private lemma smallPow (z : ℂ) (hz : ‖z‖ < 1)
    (k : ℕ) (hk : k ≠ 0) : ‖z^k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg z) hz hk

/-! ### Finite lattice certificates -/

-- false = square; true = triangular.
private def shA : Bool → Fin 5 → ℤ
  | false => ![0,1,0,0,-1]
  | true  => ![1,-1,0,-1,0]

private def shB : Bool → Fin 5 → ℤ
  | false => ![0,0,1,-1,0]
  | true  => ![0,-1,-1,0,0]

private def off : Bool → ℤ
  | false => 0
  | true => 1

private def res (t : Bool) (p : ℤ × ℤ) : Fin 5 :=
  ⟨((p.1+2*p.2-off t)%5).toNat, by
    have h₁ := Int.emod_nonneg (p.1+2*p.2-off t)
      (by norm_num : (5:ℤ) ≠ 0)
    have h₂ := Int.emod_lt_of_pos (p.1+2*p.2-off t)
      (by norm_num : (0:ℤ) < 5)
    omega⟩

private def cosetEquiv (t : Bool) : (Fin 5 × ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun c := (c.2.1+2*c.2.2+shA t c.1,
    2*c.2.1-c.2.2+shB t c.1)
  invFun p := let k := res t p
    (k, (p.1-shA t k+2*(p.2-shB t k))/5,
      (2*(p.1-shA t k)-(p.2-shB t k))/5)
  left_inv c := by
    rcases c with ⟨k,m,j⟩
    have hk : res t (m+2*j+shA t k,2*m-j+shB t k) = k := by
      apply Fin.ext
      cases t <;> fin_cases k <;>
        simp [res,off,shA,shB] <;> omega
    dsimp
    rw [hk]
    apply Prod.ext
    · rfl
    · apply Prod.ext <;> dsimp <;> omega
  right_inv p := by
    rcases p with ⟨x,y⟩
    dsimp only
    have hk : (x+2*y-off t)%5 = ((res t (x,y)).val : ℤ) := by
      simp only [res]
      exact (Int.toNat_of_nonneg
        (Int.emod_nonneg _ (by norm_num))).symm
    generalize he : res t (x,y) = k at *
    change ((x-shA t k+2*(y-shB t k))/5 +
      2*((2*(x-shA t k)-(y-shB t k))/5)+shA t k,
      2*((x-shA t k+2*(y-shB t k))/5)-
      (2*(x-shA t k)-(y-shB t k))/5+shB t k) = (x,y)
    cases t <;> fin_cases k <;>
      norm_num [off,shA,shB] at * <;> constructor <;> omega

private def inputB : Bool → ℕ
  | false => 1
  | true => 0

private def weight : Bool → Fin 5 → ℕ
  | false => ![0,1,1,1,1]
  | true => ![1,0,0,0,0]

private def a1 : Bool → Fin 5 → ℕ
  | false => ![5,7,9,1,3]
  | true => ![5,1,2,3,4]
private def b1 : Bool → Fin 5 → ℕ
  | false => ![5,3,1,9,7]
  | true => ![0,4,3,2,1]
private def a2 : Bool → Fin 5 → ℕ
  | false => ![5,9,3,7,1]
  | true => ![5,2,4,1,3]
private def b2 : Bool → Fin 5 → ℕ
  | false => ![5,1,7,3,9]
  | true => ![0,3,1,4,2]

private def exponent (a b : ℕ) (i : ℤ) : ℕ :=
  a*thetaForwardExponent i+b*thetaBackwardExponent i

private def quad (a b : ℕ) (i : ℤ) : ℤ :=
  ((a:ℤ)+b)*i^2+((a:ℤ)-b)*i

private lemma twice_exponent (a b : ℕ) (i : ℤ) :
    2*(exponent a b i : ℤ) = quad a b i := by
  have hF := two_mul_thetaForwardInteger i
  have hB := two_mul_thetaBackwardInteger i
  simp only [exponent,quad,Nat.cast_add,Nat.cast_mul,
    thetaForwardExponent_cast,thetaBackwardExponent_cast]
  linear_combination (a:ℤ)*hF+(b:ℤ)*hB

private lemma coset_exponent (t : Bool) (k : Fin 5) (m j : ℤ) :
    exponent 1 (inputB t) (cosetEquiv t (k,m,j)).1 +
      exponent 1 (inputB t) (cosetEquiv t (k,m,j)).2 =
      weight t k + exponent (a1 t k) (b1 t k) m +
        exponent (a2 t k) (b2 t k) j := by
  have hquad :
      quad 1 (inputB t) (cosetEquiv t (k,m,j)).1 +
        quad 1 (inputB t) (cosetEquiv t (k,m,j)).2 =
        2*(weight t k : ℤ)+quad (a1 t k) (b1 t k) m+
          quad (a2 t k) (b2 t k) j := by
    cases t <;> fin_cases k <;>
      norm_num [quad,cosetEquiv,shA,shB,inputB,weight,a1,b1,a2,b2] <;>
      ring
  have h₁ := twice_exponent 1 (inputB t)
    (cosetEquiv t (k,m,j)).1
  have h₂ := twice_exponent 1 (inputB t)
    (cosetEquiv t (k,m,j)).2
  have h₃ := twice_exponent (a1 t k) (b1 t k) m
  have h₄ := twice_exponent (a2 t k) (b2 t k) j
  apply Int.ofNat_inj.mp
  push_cast
  linarith only [hquad,h₁,h₂,h₃,h₄]

private lemma term_pow (z : ℂ) (a b : ℕ) (i : ℤ) :
    Tm (z^a) (z^b) i = z^exponent a b i := by
  unfold ramanujanThetaTerm exponent
  simp only [← pow_mul, ← pow_add]

private lemma coset_term (z : ℂ) (t : Bool) (k : Fin 5)
    (m j : ℤ) :
    Tm (z^1) (z^(inputB t)) (cosetEquiv t (k,m,j)).1 *
      Tm (z^1) (z^(inputB t)) (cosetEquiv t (k,m,j)).2 =
      z^(weight t k) * Tm (z^(a1 t k)) (z^(b1 t k)) m *
        Tm (z^(a2 t k)) (z^(b2 t k)) j := by
  simp only [term_pow, ← pow_add]
  rw [coset_exponent]

private lemma summablePow (z : ℂ) (hz : ‖z‖ < 1)
    (a b : ℕ) (hab : a+b ≠ 0) : ThetaSummable (z^a) (z^b) := by
  apply thetaSummable_of_norm_mul_lt_one
  rw [← pow_add]
  exact smallPow z hz _ hab

/-- The common analytic lift of the two finite dissection certificates. -/
private theorem splitFive (z : ℂ) (hz : ‖z‖ < 1) (t : Bool) :
    Th (z^1) (z^(inputB t))^2 =
      ∑ k : Fin 5, z^(weight t k) *
        Th (z^(a1 t k)) (z^(b1 t k)) *
        Th (z^(a2 t k)) (z^(b2 t k)) := by
  let H : ℤ × ℤ → ℂ := fun p =>
    Tm (z^1) (z^(inputB t)) p.1 *
      Tm (z^1) (z^(inputB t)) p.2
  have hf := summablePow z hz 1 (inputB t) (by omega)
  have hH : Summable H := summable_mul_of_summable_norm hf.norm hf.norm
  have hs : Summable (fun c : Fin 5 × ℤ × ℤ =>
      H (cosetEquiv t c)) :=
    hH.comp_injective (cosetEquiv t).injective
  have hsplit : Th (z^1) (z^(inputB t))^2 =
      ∑' k : Fin 5, ∑' p : ℤ × ℤ, H (cosetEquiv t (k,p)) := by
    rw [pow_two]
    change (∑' i : ℤ, Tm (z^1) (z^(inputB t)) i) *
      (∑' j : ℤ, Tm (z^1) (z^(inputB t)) j) = _
    rw [hf.tsum_mul_tsum hf hH]
    change (∑' p, H p) = _
    rw [← (cosetEquiv t).tsum_eq H]
    exact hs.tsum_prod
  rw [tsum_fintype] at hsplit
  refine hsplit.trans (Finset.sum_congr rfl ?_)
  intro k _
  have h₁ : a1 t k+b1 t k ≠ 0 := by
    cases t <;> fin_cases k <;> decide
  have h₂ : a2 t k+b2 t k ≠ 0 := by
    cases t <;> fin_cases k <;> decide
  calc
    _ = ∑' p : ℤ × ℤ, z^(weight t k) *
        Tm (z^(a1 t k)) (z^(b1 t k)) p.1 *
        Tm (z^(a2 t k)) (z^(b2 t k)) p.2 := by
      apply tsum_congr
      intro p
      exact coset_term z t k p.1 p.2
    _ = _ := RNotes.SecondIdentity.weightedProduct _ _ _ _ _
      (summablePow z hz _ _ h₁) (summablePow z hz _ _ h₂)

/-- Square lattice dissection. -/
theorem square_dissection (z : ℂ) (hz : ‖z‖ < 1) :
    Th z z ^ 2 - Th (z^5) (z^5)^2 =
      4*z*Th z (z^9)*Th (z^3) (z^7) := by
  have h := splitFive z hz false
  norm_num [inputB,weight,a1,b1,a2,b2,Fin.sum_univ_succ] at h
  simp only [RNotes.Entry_1_2_2_Probe.ramanujanTheta_swap (z^7) (z^3),
    RNotes.Entry_1_2_2_Probe.ramanujanTheta_swap (z^9) z] at h
  linear_combination h

/-- Parity bijection for the triangular case. -/
private def parityEquiv : (Fin 2 × ℤ) ≃ ℤ where
  toFun p := if p.1=0 then 2*p.2 else -2*p.2-1
  invFun i := if i%2=0 then (0,i/2) else (1,(-i-1)/2)
  left_inv p := by
    rcases p with ⟨k,m⟩
    fin_cases k
    · have he : (2*m)%2=0 := by omega
      simp [he] <;> omega
    · have he : (-2*m-1)%2≠0 := by omega
      simp [he] <;> omega
  right_inv i := by
    dsimp
    by_cases h : i%2=0 <;> simp [h] <;> omega

private lemma parity_term (z : ℂ) (k : Fin 2) (m : ℤ) :
    Tm z 1 (parityEquiv (k,m)) = Tm (z^3) z m := by
  have hquad : quad 1 0 (parityEquiv (k,m)) = quad 3 1 m := by
    fin_cases k <;> norm_num [quad,parityEquiv] <;> ring
  have h₁ := twice_exponent 1 0 (parityEquiv (k,m))
  have h₂ := twice_exponent 3 1 m
  have he : exponent 1 0 (parityEquiv (k,m)) = exponent 3 1 m := by
    apply Int.ofNat_inj.mp
    linarith only [hquad,h₁,h₂]
  calc
    _ = z^exponent 1 0 (parityEquiv (k,m)) := by
      simpa only [pow_one,pow_zero] using term_pow z 1 0
        (parityEquiv (k,m))
    _ = z^exponent 3 1 m := by rw [he]
    _ = _ := by simpa only [pow_one] using (term_pow z 3 1 m).symm

private theorem thetaDouble (z : ℂ) (hz : ‖z‖ < 1) :
    Th z 1 = 2*Th (z^3) z := by
  have hf : ThetaSummable z 1 := by
    apply thetaSummable_of_norm_mul_lt_one
    simpa only [mul_one] using hz
  have hs : Summable (fun p : Fin 2 × ℤ => Tm z 1 (parityEquiv p)) :=
    hf.comp_injective parityEquiv.injective
  have hh : Th z 1 = ∑' k : Fin 2, ∑' m : ℤ,
      Tm z 1 (parityEquiv (k,m)) := by
    unfold ramanujanTheta
    rw [← parityEquiv.tsum_eq (Tm z 1)]
    exact hs.tsum_prod
  simp_rw [parity_term] at hh
  change Th z 1 = ∑' _k : Fin 2, Th (z^3) z at hh
  rw [tsum_fintype] at hh
  simpa [Fin.sum_univ_succ,two_mul] using hh

/-- Triangular lattice dissection. -/
theorem triangular_dissection (z : ℂ) (hz : ‖z‖ < 1) :
    Th (z^3) z ^ 2 - z*Th ((z^5)^3) (z^5)^2 =
      Th z (z^4)*Th (z^2) (z^3) := by
  have h := splitFive z hz true
  norm_num [inputB,weight,a1,b1,a2,b2,Fin.sum_univ_succ] at h
  rw [thetaDouble z hz, thetaDouble (z^5) (smallPow z hz 5 (by decide))] at h
  simp only [RNotes.Entry_1_2_2_Probe.ramanujanTheta_swap (z^4) z,
    RNotes.Entry_1_2_2_Probe.ramanujanTheta_swap (z^3) (z^2)] at h
  linear_combination (1/4 : ℂ)*h

/-! ### Jacobi products and residue regrouping -/

private lemma theta_pow_prod (z : ℂ) (hz : ‖z‖ < 1) (hz0 : z ≠ 0)
    (a b : ℕ) (hab : a+b ≠ 0) :
    Th (z^a) (z^b) =
      QP (-(z^a)) (z^(a+b)) * QP (-(z^b)) (z^(a+b)) *
        QP (z^(a+b)) (z^(a+b)) := by
  rw [ramanujanTheta_eq_thetaProduct _ _ (pow_ne_zero _ hz0)
    (pow_ne_zero _ hz0) (by
      rw [← pow_add]
      exact smallPow z hz _ hab),
    ramanujanThetaProduct, ← pow_add]

private lemma fiveSplit (a z : ℂ) (hz : ‖z‖ < 1) :
    QP a z =
      QP a (z^5)*QP (a*z) (z^5)*QP (a*z^2) (z^5)*
        QP (a*z^3) (z^5)*QP (a*z^4) (z^5) := by
  have h := RNotes.PartI.Chapter01.ThirdIdentityProducts.qpoch_five_dissection
    a z hz
  simp only [Fin.prod_univ_succ] at h
  norm_num at h
  calc
    _ = _ := h
    _ = _ := by ring

private lemma euler_pair (z : ℂ) (hz : ‖z‖ < 1) :
    QP (-z) z * QP z (z^2) = 1 := by
  have h₂ := smallPow z hz 2 (by decide)
  have h := qPochhammerInfinity_mul_neg z z hz
  have he := qPochhammerInfinity_even_odd z z hz
  rw [show z*z=z^2 by ring] at he
  rw [he] at h
  have hn := qPochhammerInfinity_ne_zero_of_norm_lt_one
    (z^2) (z^2) h₂ h₂
  have hh : QP (z^2) (z^2)*(QP (-z) z * QP z (z^2)-1)=0 := by
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hn)

noncomputable def Bc (z : ℂ) : ℂ := QP (z^2) (z^2)
noncomputable def Cc (z : ℂ) : ℂ := QP (-z) (z^2)
private noncomputable def Fc (z : ℂ) : ℂ := QP (-z) (-z)

private lemma Bc_ne (z : ℂ) (hz : ‖z‖ < 1) : Bc z ≠ 0 := by
  exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
    (smallPow z hz 2 (by decide)) (smallPow z hz 2 (by decide))

private lemma Cc_ne (z : ℂ) (hz : ‖z‖ < 1) : Cc z ≠ 0 := by
  apply qPochhammerInfinity_ne_zero_of_norm_lt_one
  · simpa only [norm_neg] using hz
  · exact smallPow z hz 2 (by decide)

private lemma Fc_eq (z : ℂ) (hz : ‖z‖ < 1) :
    Fc z = Bc z * Cc z := by
  have h := qPochhammerInfinity_even_odd (-z) (-z)
    (by simpa only [norm_neg] using hz)
  unfold Fc Bc Cc
  rw [h]
  simp only [neg_sq,neg_mul_neg]
  rw [show z*z=z^2 by ring]
  ring

private lemma phi_prod (z : ℂ) (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    Th z z = Bc z * Cc z ^ 2 := by
  have h := theta_pow_prod z hz hz0 1 1 (by decide)
  norm_num at h
  unfold Bc Cc
  linear_combination h

private lemma psi_neg_prod (z : ℂ) (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    Th ((-z)^3) (-z) = Bc z / Cc z := by
  have h := theta_pow_prod (-z) (by simpa only [norm_neg] using hz)
    (neg_ne_zero.mpr hz0) 3 1 (by decide)
  norm_num at h
  simp only [show -((-z)^3)=z^3 by ring] at h
  have h₂ := smallPow z hz 2 (by decide)
  have hodd := qPochhammerInfinity_even_odd z (z^2) h₂
  simp only [show (z^2)^2=z^4 by ring,show z*z^2=z^3 by ring] at hodd
  have hB := qPochhammerInfinity_even_odd (z^2) (z^2) h₂
  simp only [show (z^2)^2=z^4 by ring,show z^2*z^2=z^4 by ring] at hB
  have hC := qPochhammerInfinity_mul_neg z (z^2) h₂
  simp only [show (z^2)^2=z^4 by ring] at hC
  apply (eq_div_iff (Cc_ne z hz)).2
  unfold Bc Cc
  calc
    _ = (QP (z^3) (z^4)*QP z (z^4)) *
        QP (z^4) (z^4)*QP (-z) (z^2) := by rw [h]
    _ = (QP z (z^4)*QP (z^3) (z^4))*
        QP (-z) (z^2)*QP (z^4) (z^4) := by ring
    _ = QP z (z^2)*QP (-z) (z^2)*QP (z^4) (z^4) := by rw [← hodd]
    _ = QP (z^2) (z^4)*QP (z^4) (z^4) := by rw [hC]
    _ = _ := hB.symm

private lemma square_residue_prod (z : ℂ) (hz : ‖z‖ < 1)
    (hz0 : z ≠ 0) :
    Th z (z^9)*Th (z^3) (z^7)*Cc (z^5) =
      Cc z * Bc (z^5)^2 := by
  have h1 := theta_pow_prod z hz hz0 1 9 (by decide)
  have h2 := theta_pow_prod z hz hz0 3 7 (by decide)
  norm_num at h1 h2
  have h := fiveSplit (-z) (z^2) (smallPow z hz 2 (by decide))
  rw [show (z^2)^5=z^10 by ring,
    show (-z)*z^2= -(z^3) by ring,
    show (-z)*(z^2)^2= -(z^5) by ring,
    show (-z)*(z^2)^3= -(z^7) by ring,
    show (-z)*(z^2)^4= -(z^9) by ring] at h
  rw [h1,h2]
  unfold Cc Bc
  rw [show (z^5)^2=z^10 by ring,h]
  ring

private lemma triangular_residue_prod (z : ℂ) (hz : ‖z‖ < 1)
    (hz0 : z ≠ 0) :
    Th z (z^4)*Th (z^2) (z^3)*QP (-(z^5)) (z^5) =
      QP (-z) z * QP (z^5) (z^5)^2 := by
  have h1 := theta_pow_prod z hz hz0 1 4 (by decide)
  have h2 := theta_pow_prod z hz hz0 2 3 (by decide)
  norm_num at h1 h2
  have h := fiveSplit (-z) z hz
  rw [show (-z)*z= -(z^2) by ring,
    show (-z)*z^2= -(z^3) by ring,
    show (-z)*z^3= -(z^4) by ring,
    show (-z)*z^4= -(z^5) by ring] at h
  rw [h1,h2,h]
  ring

private lemma triangular_neg_residue_prod (z : ℂ) (hz : ‖z‖ < 1)
    (hz0 : z ≠ 0) :
    Th (-z) ((-z)^4)*Th ((-z)^2) ((-z)^3)*Cc z =
      Bc (z^5)^2 * Cc (z^5)^3 := by
  let E := Th (-z) ((-z)^4)*Th ((-z)^2) ((-z)^3)
  have h := triangular_residue_prod (-z)
    (by simpa only [norm_neg] using hz) (neg_ne_zero.mpr hz0)
  simp only [show (-z)^5= -(z^5) by ring,neg_neg] at h
  change E*QP (z^5) (-(z^5)) = QP z (-z)*Fc (z^5)^2 at h
  have h₁ : QP z (-z)*Cc z=1 := by
    simpa only [Cc,neg_neg,neg_sq] using
      euler_pair (-z) (by simpa only [norm_neg] using hz)
  have h₅ : QP (z^5) (-(z^5))*Cc (z^5)=1 := by
    simpa only [Cc,neg_neg,neg_sq] using
      euler_pair (-(z^5)) (by
        simpa only [norm_neg] using smallPow z hz 5 (by decide))
  change E*Cc z = _
  calc
    _ = E*Cc z*(QP (z^5) (-(z^5))*Cc (z^5)) := by rw [h₅,mul_one]
    _ = (E*QP (z^5) (-(z^5)))*Cc z*Cc (z^5) := by ring
    _ = QP z (-z)*Fc (z^5)^2*Cc z*Cc (z^5) := by rw [h]
    _ = (QP z (-z)*Cc z)*Fc (z^5)^2*Cc (z^5) := by ring
    _ = _ := by
      rw [h₁,one_mul,Fc_eq (z^5) (smallPow z hz 5 (by decide))]
      ring

/-! ### Algebraic elimination of the auxiliary theta products -/

private theorem ratio_algebra (z B C b c D E : ℂ)
    (hb : b ≠ 0) (hc : c ≠ 0) (hC : C ≠ 0)
    (hD : D*c=C*b^2) (hE : E*C=b^2*c^3)
    (hp : (B*C^2)^2-(b*c^2)^2=4*z*D)
    (hs : (B/C)^2+z*(b/c)^2=E) :
    (B/b)^4*(C/c)^4-(B/b)^2+
      z*(B/b)^2*(C/c)^6-5*z*(C/c)^2=0 := by
  let u := B/b
  let v := C/c
  have hv : v ≠ 0 := div_ne_zero hC hc
  have hB' : B=u*b := by dsimp [u]; field_simp [hb]
  have hC' : C=v*c := by dsimp [v]; field_simp [hc]
  have hD' : D=v*b^2 := by
    have hh : c*(D-v*b^2)=0 := by
      rw [hC'] at hD
      linear_combination hD
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hc)
  have hE' : E=b^2*c^2/v := by
    apply (eq_div_iff hv).2
    have hh : c*(E*v-b^2*c^2)=0 := by
      rw [hC'] at hE
      linear_combination hE
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hc)
  have ha : (u^2*v^4-1)*c^4=4*z*v := by
    rw [hB',hC',hD'] at hp
    have hh : b^2*((u^2*v^4-1)*c^4-4*z*v)=0 := by
      linear_combination hp
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left
      (pow_ne_zero _ hb))
  have hbeta : u^2+z*v^2=c^4*v := by
    rw [hB',hC',hE'] at hs
    have hh : b^2*(u^2+z*v^2-c^4*v)=0 := by
      calc
        _ = (v*c)^2*((u*b/(v*c))^2+z*(b/c)^2-b^2*c^2/v) := by
          field_simp [hv,hc] <;> ring
        _ = _ := by rw [hs]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left
      (pow_ne_zero _ hb))
  change u^4*v^4-u^2+z*u^2*v^6-5*z*v^2=0
  linear_combination v*ha+(u^2*v^4-1)*hbeta

noncomputable def uc (z : ℂ) : ℂ := Bc z / Bc (z^5)
noncomputable def vc (z : ℂ) : ℂ := Cc z / Cc (z^5)

/-- The generic degree-five product relation on the punctured disk.
This is the actual modular producer, independent of continued fractions. -/
theorem mod5_product_complex (z : ℂ) (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    uc z ^ 4 * vc z ^ 4 - uc z ^ 2 +
      z * uc z ^ 2 * vc z ^ 6 - 5*z*vc z ^ 2 = 0 := by
  have hz5 := smallPow z hz 5 (by decide)
  have hz50 := pow_ne_zero 5 hz0
  have hp := square_dissection z hz
  rw [phi_prod z hz hz0,phi_prod (z^5) hz5 hz50] at hp
  have hs := triangular_dissection (-z)
    (by simpa only [norm_neg] using hz)
  rw [show (-z)^5= -(z^5) by ring,
    psi_neg_prod z hz hz0,psi_neg_prod (z^5) hz5 hz50] at hs
  simp only [neg_mul,sub_neg_eq_add] at hs
  unfold uc vc
  exact ratio_algebra z (Bc z) (Cc z) (Bc (z^5)) (Cc (z^5))
    (Th z (z^9)*Th (z^3) (z^7))
    (Th (-z) ((-z)^4)*Th ((-z)^2) ((-z)^3))
    (Bc_ne _ hz5) (Cc_ne _ hz5) (Cc_ne _ hz)
    (square_residue_prod z hz hz0)
    (triangular_neg_residue_prod z hz hz0)
    (by simpa only [mul_assoc] using hp) hs

/-! ### Real product transport and exact class-invariant definitions -/

open RNotes.PartI.Chapter02

private lemma cast_qPochR (a q : ℝ) (hq : |q| < 1) :
    (qPochR a q : ℂ) = QP (a:ℂ) (q:ℂ) := by
  have h := (qPochR_multipliable a q hq).map_tprod
    Complex.ofRealHom Complex.continuous_ofReal
  simpa only [qPochR,RNotes.qPochhammerInfinity,
    RNotes.qPochhammerFactor,Complex.ofRealHom_eq_coe,
    Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul,
    Complex.ofReal_pow] using h

noncomputable def Br (q : ℝ) : ℝ := qPochR (q^2) (q^2)
noncomputable def ur (q : ℝ) : ℝ := Br q / Br (q^5)
noncomputable def vr (q : ℝ) : ℝ := chi q / chi (q^5)

private lemma realPowSmall (q : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (k : ℕ) (hk : k ≠ 0) : q^k < 1 :=
  pow_lt_one₀ hq.le hq1 hk

private lemma Br_pos (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    0 < Br q := by
  have h₂ : |q^2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg q)]
    exact realPowSmall q hq hq1 2 (by decide)
  exact qPochR_pos _ _ h₂ h₂

private lemma chi_pos' (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    0 < chi q := by
  have h₂ : |q^2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg q)]
    exact realPowSmall q hq hq1 2 (by decide)
  exact qPochR_pos _ _
    (by simpa only [abs_neg,abs_of_pos hq] using hq1) h₂

private lemma cast_Br (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    (Br q : ℂ) = Bc (q:ℂ) := by
  have h₂ : |q^2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg q)]
    exact realPowSmall q hq hq1 2 (by decide)
  unfold Br Bc
  calc
    _ = QP ((q^2 : ℝ) : ℂ) ((q^2 : ℝ) : ℂ) := cast_qPochR (q^2) (q^2) h₂
    _ = _ := congrArg₂ RNotes.qPochhammerInfinity
      (Complex.ofReal_pow q 2) (Complex.ofReal_pow q 2)

private lemma cast_chi (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    (chi q : ℂ) = Cc (q:ℂ) := by
  have h₂ : |q^2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg q)]
    exact realPowSmall q hq hq1 2 (by decide)
  simpa only [chi,Cc,Complex.ofReal_neg,Complex.ofReal_pow] using
    cast_qPochR (-q) (q^2) h₂

/-- The denominator-free real form of the generic modular equation. -/
theorem mod5_product_real (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    ur q ^ 4 * vr q ^ 4 - ur q ^ 2 +
      q * ur q ^ 2 * vr q ^ 6 - 5*q*vr q ^ 2 = 0 := by
  have hq5 := realPowSmall q hq hq1 5 (by decide)
  have hq5pos : 0 < q^5 := pow_pos hq 5
  have hz : ‖(q:ℂ)‖ < 1 := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq] using hq1
  have hz0 : (q:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hq)
  have hu : (ur q : ℂ) = uc (q:ℂ) := by
    unfold ur uc
    calc
      _ = (Br q : ℂ) / (Br (q^5) : ℂ) := Complex.ofReal_div _ _
      _ = _ := congrArg₂ (fun a b : ℂ => a / b) (cast_Br q hq hq1)
        ((cast_Br (q^5) hq5pos hq5).trans (congrArg Bc (Complex.ofReal_pow q 5)))
  have hv : (vr q : ℂ) = vc (q:ℂ) := by
    unfold vr vc
    calc
      _ = (chi q : ℂ) / (chi (q^5) : ℂ) := Complex.ofReal_div _ _
      _ = _ := congrArg₂ (fun a b : ℂ => a / b) (cast_chi q hq hq1)
        ((cast_chi (q^5) hq5pos hq5).trans (congrArg Cc (Complex.ofReal_pow q 5)))
  have h := mod5_product_complex (q:ℂ) hz hz0
  rw [← hu, ← hv] at h
  exact_mod_cast h

end RNotes.PartI.Chapter02.RRClassInvariantCore


