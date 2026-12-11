-- Prove2me | Definitions.hex_d7.hex_7a.Def_RNotes_P2M_PartI_lemma_15_8_2_a_aux
-- name    : RNotes_P2M_PartI_lemma_15_8_2_a_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-11T20:09:09.773056+00:00
-- url     : https://prove2.me/theorems/d77a7c80-40a4-574a-8e6e-d06d2de778f0
-- title:
--   Lost Notebook formalization support module P2M.PartI.lemma_15_8_2_a_aux
-- statement:
--   Support module `RNotes.P2M.PartI.lemma_15_8_2_a_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 75 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.lemma_15_8_2_a_aux of the rnote repository at f810ff7f026e32b56f9960d07109ffda1a941ea0.

import Mathlib
import Definitions.hex_0a.hex_4e.Def_RNotes_PartIII_Chapter06_EtaQuotientModularity
import Definitions.hex_4a.hex_a0.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_EulerTaylor
import Definitions.hex_45.hex_50.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_ProductSeries
import Definitions.hex_f5.hex_f2.Def_RNotes_PartI_Chapter02_Euler251Products

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-! The weight-four multiplier identity behind Lemma 15.8.2(a).  The six eta
quotients are weight four on Gamma0(14); clearing them by the single eta
product H = (η1 η2 η7 η14)^4 permits a short kernel-checked integer
coefficient comparison through Sturm bound 8. -/
namespace RNotes.P2M.PartI.Lemma1582AAux

open RNotes Complex Filter Matrix Matrix.SpecialLinearGroup
open UpperHalfPlane hiding I
open scoped Topology BigOperators MatrixGroups ModularForm Manifold
open RNotes.PartIII.Chapter06
open RNotes.PartIII.Chapter06.EtaQuotientModularity
open RNotes.PartIII.Chapter06.Entry_6_4_3_Period
  (eulerDisk643 hasSum_qPochInfPS_complex643 hasSum_coeff_mul643)
open RNotesQseries.PartIV.Ch19
  (qPochInfPS coeff_qPochInfPS_eq_pentagonalSign constantCoeff_qPochInfPS)
open RNotesQseries.PartI.Ch04Franklin (pentagonalSign)

noncomputable section


def qp (z : ℂ) : ℂ := Function.Periodic.qParam 1 z

private lemma qp_exp (z : ℂ) : qp z = Complex.exp (2*(Real.pi:ℂ)*I*z) := by
  simp [qp,Function.Periodic.qParam]

private lemma qp_norm (z : ℍ) : ‖qp (z:ℂ)‖ < 1 :=
  Function.Periodic.norm_qParam_lt_one (by norm_num) z.im_pos

private lemma qp_scale (e : ℕ) (z : ℂ) : qp ((e:ℂ)*z)=qp z^e := by
  rw [qp_exp,qp_exp,← Complex.exp_nsmul]
  congr 1
  simp [nsmul_eq_mul] <;> ring

private def exps (i : Fin 6) (d : ℕ) : ℤ :=
  if d=1 then ![6,-2,5,2,-1,-4] i else
  if d=2 then ![2,2,-1,2,5,8] i else
  if d=7 then ![-2,6,5,2,-1,-4] i else
  if d=14 then ![2,2,-1,2,5,8] i else
  0

private def w (i : Fin 6) : ℤ := ![1,49,-1,1,-48,-64] i

private def hexp (_ : ℕ) : ℤ := 4

private lemma div14 : (14:ℕ).divisors={1,2,7,14} := by decide

private theorem criterion (i : Fin 6) : EtaQuotientCriterion 14 (exps i) 4 := by
  refine ⟨by decide,by decide,?_,⟨2,by norm_num⟩,?_,?_,⟨(![4,9604,49/2,196,1568,12544] i : ℚ),?_⟩,?_⟩
  · apply (etaQuotientWeight_eq_iff 14 (exps i) 4).2
    rw [div14]
    fin_cases i <;> decide +kernel
  · unfold etaInfinityNumerator
    rw [div14]
    fin_cases i <;> decide +kernel
  · unfold etaZeroNumerator
    rw [div14]
    fin_cases i <;> decide +kernel
  · fin_cases i <;> norm_num [etaCharacterArgument,div14,exps,
      Finset.prod_insert,_root_.zpow_neg,zpow_ofNat,zpow_negSucc] <;> decide +kernel
  · intro c hc
    rw [div14] at hc
    simp only [Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl <;> fin_cases i <;>
      norm_num [etaQuotientCuspOrder,etaQuotientCuspWidth,div14,exps,
        Finset.sum_insert] <;> decide +kernel

private theorem hcriterion : EtaQuotientCriterion 14 hexp 8 := by
  refine ⟨by decide,by decide,?_,⟨4,by norm_num⟩,?_,?_,⟨(14:ℚ)^4,?_⟩,?_⟩
  · norm_num [etaQuotientWeight,div14,hexp,Finset.sum_insert]
  · unfold etaInfinityNumerator
    rw [div14]
    decide +kernel
  · unfold etaZeroNumerator
    rw [div14]
    decide +kernel
  · norm_num [etaCharacterArgument,div14,hexp,Finset.prod_insert,zpow_natCast,zpow_ofNat]
  · intro c hc
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro d hd
    norm_num [hexp]

private def phase (z : ℂ) : ℂ := Complex.exp ((Real.pi:ℂ)*I*z/12)

private lemma phase24 (z : ℂ) : phase z^24=qp z := by
  rw [qp_exp]
  unfold phase
  rw [← Complex.exp_nsmul]
  congr 1
  norm_num [nsmul_eq_mul] <;> ring

private lemma eta_scale (d : ℕ) (z : ℂ) :
    ModularForm.eta ((d:ℂ)*z)=phase z^d*eulerDisk643 (qp z^d) := by
  have hp : Complex.exp ((Real.pi:ℂ)*I*((d:ℂ)*z)/12)=phase z^d := by
    unfold phase
    rw [← Complex.exp_nsmul]
    congr 1
    simp [nsmul_eq_mul] <;> ring
  have hq : EtaProductPhase.q ((d:ℂ)*z)=qp z^d := by
    rw [← qp_scale]
    simp [EtaProductPhase.q,qp_exp]
  rw [EtaSTTransform.eta_eq_etaProduct,EtaProductPhase.etaProduct,hp,hq]
  rfl

private lemma eta_product_add (r s : ℕ → ℤ) (z : ℍ) :
    etaQuotient 14 r (z:ℂ)*etaQuotient 14 s (z:ℂ)=
      etaQuotient 14 (fun d => r d+s d) (z:ℂ) := by
  unfold etaQuotient
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro d hd
  rw [zpow_add₀ (ModularForm.eta_ne_zero (eta_scaled_mem_upper hd z.im_pos))]

private def Eps (d : ℕ) : PowerSeries ℂ :=
  if hd : d ≠ 0 then PowerSeries.expand d hd (qPochInfPS ℂ) else 1

private def HPS : PowerSeries ℂ := (Eps 1)^4*(Eps 2)^4*(Eps 7)^4*(Eps 14)^4

private def Hval (q : ℂ) : ℂ :=
  (eulerDisk643 (q^1))^4*(eulerDisk643 (q^2))^4*(eulerDisk643 (q^7))^4*(eulerDisk643 (q^14))^4

private def rowPS (i : Fin 6) : PowerSeries ℂ :=
  match i.val with
  | 0 => (PowerSeries.X : PowerSeries ℂ)^1*(Eps 1)^10*(Eps 2)^6*(Eps 7)^2*(Eps 14)^6
  | 1 => (PowerSeries.X : PowerSeries ℂ)^3*(Eps 1)^2*(Eps 2)^6*(Eps 7)^10*(Eps 14)^6
  | 2 => (PowerSeries.X : PowerSeries ℂ)^1*(Eps 1)^9*(Eps 2)^3*(Eps 7)^9*(Eps 14)^3
  | 3 => (PowerSeries.X : PowerSeries ℂ)^2*(Eps 1)^6*(Eps 2)^6*(Eps 7)^6*(Eps 14)^6
  | 4 => (PowerSeries.X : PowerSeries ℂ)^3*(Eps 1)^3*(Eps 2)^9*(Eps 7)^3*(Eps 14)^9
  | _ => (PowerSeries.X : PowerSeries ℂ)^4*(Eps 2)^12*(Eps 14)^12

private def rowVal (i : Fin 6) (q : ℂ) : ℂ :=
  match i.val with
  | 0 => q^1*(eulerDisk643 (q^1))^10*(eulerDisk643 (q^2))^6*(eulerDisk643 (q^7))^2*(eulerDisk643 (q^14))^6
  | 1 => q^3*(eulerDisk643 (q^1))^2*(eulerDisk643 (q^2))^6*(eulerDisk643 (q^7))^10*(eulerDisk643 (q^14))^6
  | 2 => q^1*(eulerDisk643 (q^1))^9*(eulerDisk643 (q^2))^3*(eulerDisk643 (q^7))^9*(eulerDisk643 (q^14))^3
  | 3 => q^2*(eulerDisk643 (q^1))^6*(eulerDisk643 (q^2))^6*(eulerDisk643 (q^7))^6*(eulerDisk643 (q^14))^6
  | 4 => q^3*(eulerDisk643 (q^1))^3*(eulerDisk643 (q^2))^9*(eulerDisk643 (q^7))^3*(eulerDisk643 (q^14))^9
  | _ => q^4*(eulerDisk643 (q^2))^12*(eulerDisk643 (q^14))^12

private lemma H_value (z : ℍ) :
    etaQuotient 14 hexp (z:ℂ)=qp (z:ℂ)^4*Hval (qp (z:ℂ)) := by
  unfold etaQuotient Hval
  rw [div14]
  norm_num [Finset.prod_insert,hexp,zpow_natCast,zpow_ofNat,eta_scale,← phase24]
  <;> ring

private lemma row_value (i : Fin 6) (z : ℍ) :
    etaQuotient 14 (exps i) (z:ℂ)*etaQuotient 14 hexp (z:ℂ)=
      qp (z:ℂ)^4*rowVal i (qp (z:ℂ)) := by
  rw [eta_product_add]
  unfold etaQuotient rowVal
  rw [div14]
  fin_cases i <;> norm_num [Finset.prod_insert,exps,hexp,zpow_natCast,
    zpow_ofNat,eta_scale,← phase24] <;> ring

private def Realizes (p : PowerSeries ℂ) (q a : ℂ) : Prop :=
  HasSum (fun n : ℕ => p.coeff n*q^n) a

private lemma real_mul {p r : PowerSeries ℂ} {q a b : ℂ}
    (hp : Realizes p q a) (hr : Realizes r q b) : Realizes (p*r) q (a*b) :=
  hasSum_coeff_mul643 p r q a b hp hr

private lemma real_X (q : ℂ) (n : ℕ) : Realizes (PowerSeries.X^n) q (q^n) := by
  unfold Realizes
  have h := hasSum_single (f := fun m : ℕ => ((PowerSeries.X:PowerSeries ℂ)^n).coeff m*q^m)
    n (fun m hm => by simp [PowerSeries.coeff_X_pow,hm])
  simpa [PowerSeries.coeff_X_pow] using h

private lemma real_pow {p : PowerSeries ℂ} {q a : ℂ}
    (hp : Realizes p q a) (n : ℕ) : Realizes (p^n) q (a^n) := by
  induction n with
  | zero => simpa only [pow_zero] using real_X q 0
  | succ n ih => simpa only [pow_succ] using real_mul ih hp

private lemma real_eps (d : ℕ) (hd : d ≠ 0) (q : ℂ) (hq : ‖q‖<1) :
    Realizes (Eps d) q (eulerDisk643 (q^d)) := by
  have hqd : ‖q^d‖<1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq hd
  let g : ℕ → ℕ := fun n => d*n
  have hi : Function.Injective g := fun a b h => mul_left_cancel₀ hd h
  have hout : ∀ n ∉ Set.range g, (Eps d).coeff n*q^n=0 := by
    intro n hn
    have hnd : ¬ d ∣ n := by
      rintro ⟨k,hk⟩
      exact hn ⟨k,hk.symm⟩
    simp only [Eps,dif_pos hd,PowerSeries.coeff_expand,if_neg hnd,zero_mul]
  unfold Realizes
  apply (hi.hasSum_iff hout).mp
  have h := hasSum_qPochInfPS_complex643 (q^d) hqd
  convert h using 1
  funext n
  change (Eps d).coeff (d*n)*q^(d*n)=(qPochInfPS ℂ).coeff n*(q^d)^n
  rw [Eps,dif_pos hd,PowerSeries.coeff_expand_mul,pow_mul]

private lemma real_H (q : ℂ) (hq : ‖q‖<1) :
    Realizes HPS q (Hval q) := by
  unfold HPS Hval
  have h := real_mul (real_mul (real_mul
    (real_pow (real_eps 1 (by decide) q hq) 4)
    (real_pow (real_eps 2 (by decide) q hq) 4))
    (real_pow (real_eps 7 (by decide) q hq) 4))
    (real_pow (real_eps 14 (by decide) q hq) 4)
  simpa only [pow_one] using h

private lemma real_row0 (q : ℂ) (hq : ‖q‖<1) :
    Realizes (rowPS 0) q (rowVal 0 q) := by
  have h := real_mul (real_mul (real_mul (real_mul
      (real_X q 1)
      (real_pow (real_eps 1 (by decide) q hq) 10))
      (real_pow (real_eps 2 (by decide) q hq) 6))
      (real_pow (real_eps 7 (by decide) q hq) 2))
      (real_pow (real_eps 14 (by decide) q hq) 6)
  simpa [rowPS,rowVal,pow_one] using h

private lemma real_row1 (q : ℂ) (hq : ‖q‖<1) :
    Realizes (rowPS 1) q (rowVal 1 q) := by
  have h := real_mul (real_mul (real_mul (real_mul
      (real_X q 3)
      (real_pow (real_eps 1 (by decide) q hq) 2))
      (real_pow (real_eps 2 (by decide) q hq) 6))
      (real_pow (real_eps 7 (by decide) q hq) 10))
      (real_pow (real_eps 14 (by decide) q hq) 6)
  simpa [rowPS,rowVal,pow_one] using h

private lemma real_row2 (q : ℂ) (hq : ‖q‖<1) :
    Realizes (rowPS 2) q (rowVal 2 q) := by
  have h := real_mul (real_mul (real_mul (real_mul
      (real_X q 1)
      (real_pow (real_eps 1 (by decide) q hq) 9))
      (real_pow (real_eps 2 (by decide) q hq) 3))
      (real_pow (real_eps 7 (by decide) q hq) 9))
      (real_pow (real_eps 14 (by decide) q hq) 3)
  simpa [rowPS,rowVal,pow_one] using h

private lemma real_row3 (q : ℂ) (hq : ‖q‖<1) :
    Realizes (rowPS 3) q (rowVal 3 q) := by
  have h := real_mul (real_mul (real_mul (real_mul
      (real_X q 2)
      (real_pow (real_eps 1 (by decide) q hq) 6))
      (real_pow (real_eps 2 (by decide) q hq) 6))
      (real_pow (real_eps 7 (by decide) q hq) 6))
      (real_pow (real_eps 14 (by decide) q hq) 6)
  simpa [rowPS,rowVal,pow_one] using h

private lemma real_row4 (q : ℂ) (hq : ‖q‖<1) :
    Realizes (rowPS 4) q (rowVal 4 q) := by
  have h := real_mul (real_mul (real_mul (real_mul
      (real_X q 3)
      (real_pow (real_eps 1 (by decide) q hq) 3))
      (real_pow (real_eps 2 (by decide) q hq) 9))
      (real_pow (real_eps 7 (by decide) q hq) 3))
      (real_pow (real_eps 14 (by decide) q hq) 9)
  simpa [rowPS,rowVal,pow_one] using h

private lemma real_row5 (q : ℂ) (hq : ‖q‖<1) :
    Realizes (rowPS 5) q (rowVal 5 q) := by
  have h := real_mul (real_mul
      (real_X q 4)
      (real_pow (real_eps 2 (by decide) q hq) 12))
      (real_pow (real_eps 14 (by decide) q hq) 12)
  show Realizes ((PowerSeries.X : PowerSeries ℂ)^4*(Eps 2)^12*(Eps 14)^12) q
    (q^4*(eulerDisk643 (q^2))^12*(eulerDisk643 (q^14))^12)
  exact h

private lemma real_row (i : Fin 6) (q : ℂ) (hq : ‖q‖<1) :
    Realizes (rowPS i) q (rowVal i q) := by
  fin_cases i
  · exact real_row0 q hq
  · exact real_row1 q hq
  · exact real_row2 q hq
  · exact real_row3 q hq
  · exact real_row4 q hq
  · exact real_row5 q hq

private def vec (f : ℕ → ℤ) : List ℤ := (List.range 9).map f
private def atv (a : List ℤ) (n : ℕ) : ℤ := (a[n]?).getD 0
private def vmul (a b : List ℤ) : List ℤ :=
  vec fun n => ∑ j ∈ Finset.range (n+1), atv a j*atv b (n-j)
private def vadd (a b : List ℤ) : List ℤ := vec fun n => atv a n+atv b n
private def vsub (a b : List ℤ) : List ℤ := vec fun n => atv a n-atv b n
private def vc (c : ℤ) : List ℤ := vec fun n => if n=0 then c else 0
private def vx (m : ℕ) : List ℤ := vec fun n => if n=m then 1 else 0
private def ve (d : ℕ) : List ℤ :=
  vec fun n => if d ∣ n then pentagonalSign (n/d) else 0
private def vpow (a : List ℤ) : ℕ → List ℤ
  | 0 => vc 1
  | n+1 => vmul (vpow a n) a

private def Rep (a : List ℤ) (p : PowerSeries ℂ) : Prop :=
  ∀ n ≤ 8, (atv a n:ℂ)=p.coeff n

private lemma vec_get (f : ℕ → ℤ) (n : ℕ) (hn : n≤8) :
    atv (vec f) n=f n := by
  have hh : n<9 := by omega
  simp [atv,vec,List.getElem?_map,List.getElem?_range hh]

private lemma rep_mul {a b : List ℤ} {p r : PowerSeries ℂ}
    (ha : Rep a p) (hb : Rep b r) : Rep (vmul a b) (p*r) := by
  intro n hn
  rw [vmul,vec_get _ _ hn,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j≤n := by have := Finset.mem_range.mp hj; omega
  rw [ha j (hj'.trans hn),hb (n-j) ((Nat.sub_le n j).trans hn)]

private lemma rep_add {a b : List ℤ} {p r : PowerSeries ℂ}
    (ha : Rep a p) (hb : Rep b r) : Rep (vadd a b) (p+r) := by
  intro n hn
  rw [vadd,vec_get _ _ hn,map_add]
  push_cast
  rw [ha n hn,hb n hn]

private lemma rep_sub {a b : List ℤ} {p r : PowerSeries ℂ}
    (ha : Rep a p) (hb : Rep b r) : Rep (vsub a b) (p-r) := by
  intro n hn
  rw [vsub,vec_get _ _ hn,map_sub]
  push_cast
  rw [ha n hn,hb n hn]

private lemma rep_c (c : ℤ) : Rep (vc c) (PowerSeries.C (c:ℂ)) := by
  intro n hn
  rw [vc,vec_get _ _ hn,PowerSeries.coeff_C]
  split_ifs <;> simp

private lemma rep_x (m : ℕ) : Rep (vx m) ((PowerSeries.X:PowerSeries ℂ)^m) := by
  intro n hn
  rw [vx,vec_get _ _ hn,PowerSeries.coeff_X_pow]
  split_ifs <;> simp

private lemma rep_pow {a : List ℤ} {p : PowerSeries ℂ} (ha : Rep a p) (n : ℕ) :
    Rep (vpow a n) (p^n) := by
  induction n with
  | zero => simpa [vpow] using rep_c 1
  | succ n ih => simpa only [vpow,pow_succ] using rep_mul ih ha

private lemma rep_e (d : ℕ) (hd : d ≠ 0) : Rep (ve d) (Eps d) := by
  intro n hn
  rw [ve,vec_get _ _ hn,Eps,dif_pos hd,PowerSeries.coeff_expand]
  split_ifs with h
  · rw [coeff_qPochInfPS_eq_pentagonalSign]
  · simp

private def hvec : List ℤ :=
  vmul (vmul (vmul (vpow (ve 1) 4) (vpow (ve 2) 4)) (vpow (ve 7) 4)) (vpow (ve 14) 4)

private def rowvec (i : Fin 6) : List ℤ :=
  match i.val with
  | 0 => vmul (vmul (vmul (vmul (vx 1) (vpow (ve 1) 10)) (vpow (ve 2) 6)) (vpow (ve 7) 2)) (vpow (ve 14) 6)
  | 1 => vmul (vmul (vmul (vmul (vx 3) (vpow (ve 1) 2)) (vpow (ve 2) 6)) (vpow (ve 7) 10)) (vpow (ve 14) 6)
  | 2 => vmul (vmul (vmul (vmul (vx 1) (vpow (ve 1) 9)) (vpow (ve 2) 3)) (vpow (ve 7) 9)) (vpow (ve 14) 3)
  | 3 => vmul (vmul (vmul (vmul (vx 2) (vpow (ve 1) 6)) (vpow (ve 2) 6)) (vpow (ve 7) 6)) (vpow (ve 14) 6)
  | 4 => vmul (vmul (vmul (vmul (vx 3) (vpow (ve 1) 3)) (vpow (ve 2) 9)) (vpow (ve 7) 3)) (vpow (ve 14) 9)
  | _ => vmul (vx 4) (vmul (vpow (ve 2) 12) (vpow (ve 14) 12))

private lemma rep_h : Rep hvec HPS :=
  rep_mul (rep_mul (rep_mul
    (rep_pow (rep_e 1 (by decide)) 4)
    (rep_pow (rep_e 2 (by decide)) 4))
    (rep_pow (rep_e 7 (by decide)) 4))
    (rep_pow (rep_e 14 (by decide)) 4)

private lemma rep_row0 : Rep (rowvec 0) (rowPS 0) := by
  have h := rep_mul (rep_mul (rep_mul (rep_mul
      (rep_x 1)
      (rep_pow (rep_e 1 (by decide)) 10))
      (rep_pow (rep_e 2 (by decide)) 6))
      (rep_pow (rep_e 7 (by decide)) 2))
      (rep_pow (rep_e 14 (by decide)) 6)
  simpa [rowvec,rowPS] using h

private lemma rep_row1 : Rep (rowvec 1) (rowPS 1) := by
  have h := rep_mul (rep_mul (rep_mul (rep_mul
      (rep_x 3)
      (rep_pow (rep_e 1 (by decide)) 2))
      (rep_pow (rep_e 2 (by decide)) 6))
      (rep_pow (rep_e 7 (by decide)) 10))
      (rep_pow (rep_e 14 (by decide)) 6)
  simpa [rowvec,rowPS] using h

private lemma rep_row2 : Rep (rowvec 2) (rowPS 2) := by
  have h := rep_mul (rep_mul (rep_mul (rep_mul
      (rep_x 1)
      (rep_pow (rep_e 1 (by decide)) 9))
      (rep_pow (rep_e 2 (by decide)) 3))
      (rep_pow (rep_e 7 (by decide)) 9))
      (rep_pow (rep_e 14 (by decide)) 3)
  simpa [rowvec,rowPS] using h

private lemma rep_row3 : Rep (rowvec 3) (rowPS 3) := by
  have h := rep_mul (rep_mul (rep_mul (rep_mul
      (rep_x 2)
      (rep_pow (rep_e 1 (by decide)) 6))
      (rep_pow (rep_e 2 (by decide)) 6))
      (rep_pow (rep_e 7 (by decide)) 6))
      (rep_pow (rep_e 14 (by decide)) 6)
  simpa [rowvec,rowPS] using h

private lemma rep_row4 : Rep (rowvec 4) (rowPS 4) := by
  have h := rep_mul (rep_mul (rep_mul (rep_mul
      (rep_x 3)
      (rep_pow (rep_e 1 (by decide)) 3))
      (rep_pow (rep_e 2 (by decide)) 9))
      (rep_pow (rep_e 7 (by decide)) 3))
      (rep_pow (rep_e 14 (by decide)) 9)
  simpa [rowvec,rowPS] using h

private lemma rep_row5 : Rep (rowvec 5) (rowPS 5) := by
  have h := rep_mul (rep_x 4)
      (rep_mul (rep_pow (rep_e 2 (by decide)) 12)
        (rep_pow (rep_e 14 (by decide)) 12))
  show Rep (vmul (vx 4) (vmul (vpow (ve 2) 12) (vpow (ve 14) 12)))
    ((PowerSeries.X : PowerSeries ℂ)^4*(Eps 2)^12*(Eps 14)^12)
  rw [mul_assoc]
  exact h

private lemma rep_row (i : Fin 6) : Rep (rowvec i) (rowPS i) := by
  fin_cases i
  · exact rep_row0
  · exact rep_row1
  · exact rep_row2
  · exact rep_row3
  · exact rep_row4
  · exact rep_row5

private def RHS : PowerSeries ℂ := ∑ i : Fin 6, ((w i:ℂ) • rowPS i)

private def rhsvec : List ℤ :=
  vadd (vadd (vadd (vadd (vadd
    (vmul (vc 1) (rowvec 0)) (vmul (vc 49) (rowvec 1)))
    (vmul (vc (-1)) (rowvec 2))) (vmul (vc 1) (rowvec 3)))
    (vmul (vc (-48)) (rowvec 4))) (vmul (vc (-64)) (rowvec 5))

private lemma rep_rhs : Rep rhsvec RHS := by
  have h := rep_add (rep_add (rep_add (rep_add (rep_add
    (rep_mul (rep_c 1) (rep_row 0)) (rep_mul (rep_c 49) (rep_row 1)))
    (rep_mul (rep_c (-1)) (rep_row 2))) (rep_mul (rep_c 1) (rep_row 3)))
    (rep_mul (rep_c (-48)) (rep_row 4))) (rep_mul (rep_c (-64)) (rep_row 5))
  have he : RHS = (((((PowerSeries.C ((1:ℤ):ℂ)*rowPS 0 +
      PowerSeries.C ((49:ℤ):ℂ)*rowPS 1) +
      PowerSeries.C ((-1:ℤ):ℂ)*rowPS 2) +
      PowerSeries.C ((1:ℤ):ℂ)*rowPS 3) +
      PowerSeries.C ((-48:ℤ):ℂ)*rowPS 4) +
      PowerSeries.C ((-64:ℤ):ℂ)*rowPS 5) := by
    unfold RHS
    simp only [Fin.sum_univ_six,PowerSeries.smul_eq_C_mul]
    ac_rfl
  rw [he]
  exact h

private lemma certificate : rhsvec=[0,0,0,0,0,0,0,0,0] := by
  unfold rhsvec rowvec
  decide +kernel

private lemma small_coeff (n : ℕ) (hn : n ≤ 8) :
    RHS.coeff n=0 := by
  have h := rep_rhs n hn
  rw [certificate] at h
  have hz : atv ([0,0,0,0,0,0,0,0,0] : List ℤ) n = 0 := by
    interval_cases n <;> simp [atv]
  rw [hz] at h
  simpa using h.symm

private lemma HPS_constant : HPS.coeff 0=1 := by
  simp [HPS,Eps,PowerSeries.coeff_zero_eq_constantCoeff_apply,constantCoeff_qPochInfPS]

private lemma bound14 : SturmBound 14 4=8 := by
  have hpr : Nat.primeFactors 14 = {2,7} := by
    rw [show (14:ℕ)=2*7 by norm_num,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.Prime.primeFactors (by decide : Nat.Prime 2),
      Nat.Prime.primeFactors (by decide : Nat.Prime 7)] <;> rfl
  norm_num [SturmBound,Gamma0_index,gamma0Rad,hpr,Finset.prod_insert]

private theorem etaIdentity (z : ℍ) :
    ∑ i : Fin 6, (w i:ℂ)*etaQuotient 14 (exps i) (z:ℂ) = 0 := by
  classical
  choose F hF using fun i : Fin 6 =>
    etaQuotientModularCriterion 14 (exps i) 4 (criterion i)
  obtain ⟨H,hH⟩ := etaQuotientModularCriterion 14 hexp 8 hcriterion
  let G : ModularForm (Gamma0Real 14) 4 := ∑ i : Fin 6, (w i:ℂ) • F i
  let Q := ModularForm.qExpansionAddHom (Γ := Gamma0Real 14)
    (by norm_num : (0:ℝ)<1) (gamma0_one_mem_strictPeriods 14) 4
  have hp := gamma0_one_mem_strictPeriods 14
  have hHp : UpperHalfPlane.qExpansion 1 H=(PowerSeries.X:PowerSeries ℂ)^4*HPS := by
    ext n
    symm
    refine ModularFormClass.qExpansion_coeff_unique (f := H)
      (c := fun m => ((PowerSeries.X:PowerSeries ℂ)^4*HPS).coeff m)
      (by norm_num : (0:ℝ)<1) hp ?_ n
    intro t
    rw [hH t,H_value]
    simpa only [Realizes,smul_eq_mul,qp] using
      real_mul (real_X (qp (t:ℂ)) 4) (real_H _ (qp_norm t))
  have hrow (i : Fin 6) :
      UpperHalfPlane.qExpansion 1 (F i)*UpperHalfPlane.qExpansion 1 H=
        (PowerSeries.X:PowerSeries ℂ)^4*rowPS i := by
    rw [← ModularForm.qExpansion_mul (by norm_num : (0:ℝ)<1) hp]
    ext n
    symm
    refine ModularFormClass.qExpansion_coeff_unique (f := (F i).mul H)
      (c := fun m => ((PowerSeries.X:PowerSeries ℂ)^4*rowPS i).coeff m)
      (by norm_num : (0:ℝ)<1) hp ?_ n
    intro t
    change HasSum _ (F i t*H t)
    rw [hF i t,hH t,row_value]
    simpa only [Realizes,smul_eq_mul,qp] using
      real_mul (real_X (qp (t:ℂ)) 4) (real_row i _ (qp_norm t))
  have hGexp : UpperHalfPlane.qExpansion 1 G =
      ∑ i : Fin 6, (w i:ℂ) • UpperHalfPlane.qExpansion 1 (F i) := by
    change Q G = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact ModularForm.qExpansion_smul (by norm_num : (0:ℝ)<1) hp _ (F i)
  have hG : UpperHalfPlane.qExpansion 1 G*UpperHalfPlane.qExpansion 1 H=
      (PowerSeries.X:PowerSeries ℂ)^4*RHS := by
    rw [hGexp,Finset.sum_mul]
    have hh : (∑ i : Fin 6, ((w i:ℂ) • UpperHalfPlane.qExpansion 1 (F i))*
        UpperHalfPlane.qExpansion 1 H)=
          (PowerSeries.X:PowerSeries ℂ)^4*RHS := by
      rw [RHS,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [smul_mul_assoc,hrow i,mul_smul_comm]
    rw [hh]
  rw [hHp] at hG
  have heq : (PowerSeries.X:PowerSeries ℂ)^4*(UpperHalfPlane.qExpansion 1 G*HPS)=
      PowerSeries.X^4*RHS := by
    calc
      _ = UpperHalfPlane.qExpansion 1 G*(PowerSeries.X^4*HPS) := by ring
      _ = _ := hG
  have hcancel := mul_left_cancel₀ (pow_ne_zero 4 PowerSeries.X_ne_zero) heq
  have hoH : HPS.order=0 := by
    apply le_antisymm _ bot_le
    exact PowerSeries.order_le 0 (by rw [HPS_constant]; norm_num)
  have ho : (UpperHalfPlane.qExpansion 1 G).order=RHS.order := by
    rw [← hcancel,PowerSeries.order_mul,hoH,add_zero]
  have hz : (9:ℕ∞)≤RHS.order :=
    PowerSeries.nat_le_order _ 9 (fun n hn => small_coeff n (by omega))
  have hzero : G=0 := by
    apply sturm_theorem 14 4 (by decide)
    intro n hn
    rw [bound14] at hn
    change (UpperHalfPlane.qExpansion 1 G).coeff n=0
    apply PowerSeries.coeff_of_lt_order
    rw [ho]
    exact lt_of_lt_of_le (by exact_mod_cast (show n<9 by omega)) hz
  have he := congrArg (fun g : ModularForm (Gamma0Real 14) 4 => g z) hzero
  let evalZ : ModularForm (Gamma0Real 14) 4 →+ ℂ :=
    { toFun := fun f => f z
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hsumZ : (∑ i : Fin 6, (w i:ℂ) • F i :
      ModularForm (Gamma0Real 14) 4) z =
      ∑ i : Fin 6, (w i:ℂ)*etaQuotient 14 (exps i) (z:ℂ) := by
    change evalZ (∑ i : Fin 6, (w i:ℂ) • F i) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    change (w i:ℂ)*F i z = _
    rw [hF i z]
  change (∑ i : Fin 6, (w i:ℂ) • F i : ModularForm (Gamma0Real 14) 4) z = 0 at he
  rw [hsumZ] at he
  exact he

private theorem disk_identity (q : ℂ) (hq : ‖q‖<1) (hq0 : q ≠ 0) :
    rowVal 0 q + 49*rowVal 1 q - rowVal 2 q + rowVal 3 q - 48*rowVal 4 q - 64*rowVal 5 q = 0 := by
  let z : ℍ := ⟨Function.Periodic.invQParam 1 q,
    Function.Periodic.im_invQParam_pos_of_norm_lt_one (by norm_num) hq hq0⟩
  have hz : qp (z:ℂ)=q := Function.Periodic.qParam_right_inv (by norm_num) hq0
  have h2 := congrArg (fun t : ℂ => t*etaQuotient 14 hexp (z:ℂ)) (etaIdentity z)
  simp only [zero_mul, Finset.sum_mul, mul_assoc, row_value, hz] at h2
  rw [Fin.sum_univ_six, show w 0 = 1 from rfl, show w 1 = 49 from rfl,
    show w 2 = -1 from rfl, show w 3 = 1 from rfl, show w 4 = -48 from rfl,
    show w 5 = -64 from rfl] at h2
  push_cast at h2
  have he : q^4*(rowVal 0 q + 49*rowVal 1 q - rowVal 2 q + rowVal 3 q -
      48*rowVal 4 q - 64*rowVal 5 q)=0 := by
    linear_combination h2
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 4 hq0)

private theorem euler_real {x : ℝ} (hx : |x|<1) :
    eulerDisk643 (x:ℂ)=(RNotes.PartI.Chapter02.qPochR x x:ℂ) := by
  rw [RNotes.PartI.Chapter02.Euler251Products.poch_cast x x hx]
  unfold eulerDisk643 RNotes.qPochhammerInfinity
  apply tprod_congr
  intro n
  simp [RNotes.qPochhammerFactor,pow_succ,mul_comm]

abbrev E (x : ℝ) : ℝ := RNotes.PartI.Chapter02.qPochR x x

/-- The complex Euler product agrees with the real one on the unit disk. -/
theorem eulerDisk_eq_E (x : ℝ) (hx : |x|<1) :
    eulerDisk643 (x:ℂ)=(E x:ℂ) := by
  simpa [E] using euler_real hx

/-- The cleared real Euler-product identity used in Lemma 15.8.2(a). -/
theorem degree4_euler (q : ℝ) (h0 : 0<q) (h1 : q<1) :
    q^1*(E q)^10*(E (q^2))^6*(E (q^7))^2*(E (q^14))^6 +
    49*q^3*(E q)^2*(E (q^2))^6*(E (q^7))^10*(E (q^14))^6 -
    q^1*(E q)^9*(E (q^2))^3*(E (q^7))^9*(E (q^14))^3 +
    q^2*(E q)^6*(E (q^2))^6*(E (q^7))^6*(E (q^14))^6 -
    48*q^3*(E q)^3*(E (q^2))^9*(E (q^7))^3*(E (q^14))^9 -
    64*q^4*(E (q^2))^12*(E (q^14))^12 = 0 := by
  have hq : ‖(q:ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]; exact h1
  have hq0 : (q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hE1 : eulerDisk643 ((q:ℂ)^1) = ((E q : ℝ) : ℂ) := by
    rw [pow_one]
    exact euler_real (by rw [abs_of_pos h0]; exact h1)
  have hE : ∀ d : ℕ, d ≠ 0 → eulerDisk643 ((q:ℂ)^d) = ((E (q^d) : ℝ) : ℂ) := by
    intro d hd
    rw [← Complex.ofReal_pow]
    exact euler_real (by rw [abs_of_pos (pow_pos h0 d)]; exact pow_lt_one₀ h0.le h1 hd)
  have h' :
      (q:ℂ)^1*(eulerDisk643 ((q:ℂ)^1))^10*(eulerDisk643 ((q:ℂ)^2))^6*
          (eulerDisk643 ((q:ℂ)^7))^2*(eulerDisk643 ((q:ℂ)^14))^6 +
        49*((q:ℂ)^3*(eulerDisk643 ((q:ℂ)^1))^2*(eulerDisk643 ((q:ℂ)^2))^6*
          (eulerDisk643 ((q:ℂ)^7))^10*(eulerDisk643 ((q:ℂ)^14))^6) -
        ((q:ℂ)^1*(eulerDisk643 ((q:ℂ)^1))^9*(eulerDisk643 ((q:ℂ)^2))^3*
          (eulerDisk643 ((q:ℂ)^7))^9*(eulerDisk643 ((q:ℂ)^14))^3) +
        ((q:ℂ)^2*(eulerDisk643 ((q:ℂ)^1))^6*(eulerDisk643 ((q:ℂ)^2))^6*
          (eulerDisk643 ((q:ℂ)^7))^6*(eulerDisk643 ((q:ℂ)^14))^6) -
        48*((q:ℂ)^3*(eulerDisk643 ((q:ℂ)^1))^3*(eulerDisk643 ((q:ℂ)^2))^9*
          (eulerDisk643 ((q:ℂ)^7))^3*(eulerDisk643 ((q:ℂ)^14))^9) -
        64*((q:ℂ)^4*(eulerDisk643 ((q:ℂ)^2))^12*
          (eulerDisk643 ((q:ℂ)^14))^12) = 0 :=
    disk_identity (q:ℂ) hq hq0
  rw [hE1, hE 2 (by norm_num), hE 7 (by norm_num), hE 14 (by norm_num)] at h'
  apply Complex.ofReal_injective
  push_cast
  linear_combination h'

end
end RNotes.P2M.PartI.Lemma1582AAux


