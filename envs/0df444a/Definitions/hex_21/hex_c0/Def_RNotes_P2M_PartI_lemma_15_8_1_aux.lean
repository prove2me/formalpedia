-- Prove2me | Definitions.hex_21.hex_c0.Def_RNotes_P2M_PartI_lemma_15_8_1_aux
-- name    : RNotes_P2M_PartI_lemma_15_8_1_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-11T18:12:08.228009+00:00
-- url     : https://prove2.me/theorems/21c04a93-b8e7-5142-b329-daaf09e50110
-- title:
--   Lost Notebook formalization support module P2M.PartI.lemma_15_8_1_aux
-- statement:
--   Support module `RNotes.P2M.PartI.lemma_15_8_1_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 63 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.lemma_15_8_1_aux of the rnote repository at latest.

import Mathlib
import Definitions.hex_0a.hex_4e.Def_RNotes_PartIII_Chapter06_EtaQuotientModularity
import Definitions.hex_4a.hex_a0.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_EulerTaylor
import Definitions.hex_45.hex_50.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_ProductSeries
import Definitions.hex_f5.hex_f2.Def_RNotes_PartI_Chapter02_Euler251Products

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-! A degree-three multiplier identity.  The four eta quotients are
weight four on Gamma0(24).  Clearing them by a single eta product permits
a short kernel-checked integer coefficient comparison through Sturm bound 16. -/
namespace RNotes.P2M.PartI.Lemma1581Aux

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

private def exps (i : Fin 5) (d : ℕ) : ℤ :=
  if d=1 then ![4,1,-2,5,-3] i else
  if d=2 then ![-2,1,4,-3,5] i else
  if d=7 then ![4,1,-2,-3,5] i else
  if d=14 then ![-2,1,4,5,-3] i else
  0

private def w (i : Fin 5) : ℤ := ![1,7,8,-1,-1] i

private def hexp (_ : ℕ) : ℤ := 3

private lemma div14 : (14:ℕ).divisors={1,2,7,14} := by decide

private theorem criterion (i : Fin 5) : EtaQuotientCriterion 14 (exps i) 2 := by
  refine ⟨by decide,by decide,?_,⟨1,by norm_num⟩,?_,?_,⟨(![7/4,14,112,14,14] i : ℚ),?_⟩,?_⟩
  · apply (etaQuotientWeight_eq_iff 14 (exps i) 2).2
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

private theorem hcriterion : EtaQuotientCriterion 14 hexp 6 := by
  refine ⟨by decide,by decide,?_,⟨3,by norm_num⟩,?_,?_,⟨(14:ℚ)^3,?_⟩,?_⟩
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

private def HPS : PowerSeries ℂ := (Eps 1)^3*(Eps 2)^3*(Eps 7)^3*(Eps 14)^3

private def Hval (q : ℂ) : ℂ :=
  (eulerDisk643 (q^1))^3*(eulerDisk643 (q^2))^3*(eulerDisk643 (q^7))^3*(eulerDisk643 (q^14))^3

private def rowPS (i : Fin 5) : PowerSeries ℂ :=
  ![(Eps 1)^7*(Eps 2)^1*(Eps 7)^7*(Eps 14)^1,
    (PowerSeries.X : PowerSeries ℂ)^1*(Eps 1)^4*(Eps 2)^4*(Eps 7)^4*(Eps 14)^4,
    (PowerSeries.X : PowerSeries ℂ)^2*(Eps 1)^1*(Eps 2)^7*(Eps 7)^1*(Eps 14)^7,
    (PowerSeries.X : PowerSeries ℂ)^2*(Eps 1)^8*(Eps 14)^8,
    (Eps 2)^8*(Eps 7)^8] i

private def rowVal (i : Fin 5) (q : ℂ) : ℂ :=
  ![(eulerDisk643 (q^1))^7*(eulerDisk643 (q^2))^1*(eulerDisk643 (q^7))^7*(eulerDisk643 (q^14))^1,
    q^1*(eulerDisk643 (q^1))^4*(eulerDisk643 (q^2))^4*(eulerDisk643 (q^7))^4*(eulerDisk643 (q^14))^4,
    q^2*(eulerDisk643 (q^1))^1*(eulerDisk643 (q^2))^7*(eulerDisk643 (q^7))^1*(eulerDisk643 (q^14))^7,
    q^2*(eulerDisk643 (q^1))^8*(eulerDisk643 (q^14))^8,
    (eulerDisk643 (q^2))^8*(eulerDisk643 (q^7))^8] i

private lemma H_value (z : ℍ) :
    etaQuotient 14 hexp (z:ℂ)=qp (z:ℂ)^3*Hval (qp (z:ℂ)) := by
  unfold etaQuotient Hval
  rw [div14]
  norm_num [Finset.prod_insert,hexp,zpow_natCast,zpow_ofNat,eta_scale,← phase24]
  <;> ring

private lemma row_value (i : Fin 5) (z : ℍ) :
    etaQuotient 14 (exps i) (z:ℂ)*etaQuotient 14 hexp (z:ℂ)=
      qp (z:ℂ)^3*rowVal i (qp (z:ℂ)) := by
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
    (real_pow (real_eps 1 (by decide) q hq) 3)
    (real_pow (real_eps 2 (by decide) q hq) 3))
    (real_pow (real_eps 7 (by decide) q hq) 3))
    (real_pow (real_eps 14 (by decide) q hq) 3)
  simpa only [pow_one] using h

private lemma real_row (i : Fin 5) (q : ℂ) (hq : ‖q‖<1) :
    Realizes (rowPS i) q (rowVal i q) := by
  fin_cases i
  · have h := real_mul (real_mul (real_mul
      (real_pow (real_eps 1 (by decide) q hq) 7)
      (real_pow (real_eps 2 (by decide) q hq) 1))
      (real_pow (real_eps 7 (by decide) q hq) 7))
      (real_pow (real_eps 14 (by decide) q hq) 1)
    simpa [rowPS,rowVal,pow_one] using h
  · have h := real_mul (real_mul (real_mul (real_mul
      (real_X q 1)
      (real_pow (real_eps 1 (by decide) q hq) 4))
      (real_pow (real_eps 2 (by decide) q hq) 4))
      (real_pow (real_eps 7 (by decide) q hq) 4))
      (real_pow (real_eps 14 (by decide) q hq) 4)
    simpa [rowPS,rowVal,pow_one] using h
  · have h := real_mul (real_mul (real_mul (real_mul
      (real_X q 2)
      (real_pow (real_eps 1 (by decide) q hq) 1))
      (real_pow (real_eps 2 (by decide) q hq) 7))
      (real_pow (real_eps 7 (by decide) q hq) 1))
      (real_pow (real_eps 14 (by decide) q hq) 7)
    simpa [rowPS,rowVal,pow_one] using h
  · have h := real_mul (real_mul (real_X q 2)
      (real_pow (real_eps 1 (by decide) q hq) 8))
      (real_pow (real_eps 14 (by decide) q hq) 8)
    simpa [rowPS,rowVal,pow_one] using h
  · have h := real_mul
      (real_pow (real_eps 2 (by decide) q hq) 8)
      (real_pow (real_eps 7 (by decide) q hq) 8)
    simpa [rowPS,rowVal,pow_one] using h

private def vec (f : ℕ → ℤ) : List ℤ := (List.range 5).map f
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
  ∀ n ≤ 4, (atv a n:ℂ)=p.coeff n

private lemma vec_get (f : ℕ → ℤ) (n : ℕ) (hn : n≤4) :
    atv (vec f) n=f n := by
  have hh : n<5 := by omega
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
  vmul (vmul (vmul (vpow (ve 1) 3) (vpow (ve 2) 3)) (vpow (ve 7) 3)) (vpow (ve 14) 3)

private def rowvec (i : Fin 5) : List ℤ :=
  ![vmul (vmul (vmul (vpow (ve 1) 7) (vpow (ve 2) 1)) (vpow (ve 7) 7)) (vpow (ve 14) 1),
    vmul (vmul (vmul (vmul (vx 1) (vpow (ve 1) 4)) (vpow (ve 2) 4)) (vpow (ve 7) 4)) (vpow (ve 14) 4),
    vmul (vmul (vmul (vmul (vx 2) (vpow (ve 1) 1)) (vpow (ve 2) 7)) (vpow (ve 7) 1)) (vpow (ve 14) 7),
    vmul (vmul (vx 2) (vpow (ve 1) 8)) (vpow (ve 14) 8),
    vmul (vpow (ve 2) 8) (vpow (ve 7) 8)] i

private lemma rep_h : Rep hvec HPS :=
  rep_mul (rep_mul (rep_mul
    (rep_pow (rep_e 1 (by decide)) 3)
    (rep_pow (rep_e 2 (by decide)) 3))
    (rep_pow (rep_e 7 (by decide)) 3))
    (rep_pow (rep_e 14 (by decide)) 3)

private lemma rep_row (i : Fin 5) : Rep (rowvec i) (rowPS i) := by
  fin_cases i
  · have h := rep_mul (rep_mul (rep_mul
      (rep_pow (rep_e 1 (by decide)) 7)
      (rep_pow (rep_e 2 (by decide)) 1))
      (rep_pow (rep_e 7 (by decide)) 7))
      (rep_pow (rep_e 14 (by decide)) 1)
    simpa [rowvec,rowPS] using h
  · have h := rep_mul (rep_mul (rep_mul (rep_mul
      (rep_x 1)
      (rep_pow (rep_e 1 (by decide)) 4))
      (rep_pow (rep_e 2 (by decide)) 4))
      (rep_pow (rep_e 7 (by decide)) 4))
      (rep_pow (rep_e 14 (by decide)) 4)
    simpa [rowvec,rowPS] using h
  · have h := rep_mul (rep_mul (rep_mul (rep_mul
      (rep_x 2)
      (rep_pow (rep_e 1 (by decide)) 1))
      (rep_pow (rep_e 2 (by decide)) 7))
      (rep_pow (rep_e 7 (by decide)) 1))
      (rep_pow (rep_e 14 (by decide)) 7)
    simpa [rowvec,rowPS] using h
  · have h := rep_mul (rep_mul (rep_x 2)
      (rep_pow (rep_e 1 (by decide)) 8))
      (rep_pow (rep_e 14 (by decide)) 8)
    simpa [rowvec,rowPS] using h
  · have h := rep_mul
      (rep_pow (rep_e 2 (by decide)) 8)
      (rep_pow (rep_e 7 (by decide)) 8)
    simpa [rowvec,rowPS] using h

private def RHS : PowerSeries ℂ := ∑ i : Fin 5, ((w i:ℂ) • rowPS i)

private def rhsvec : List ℤ :=
  vadd (vadd (vadd (vadd
    (vmul (vc 1) (rowvec 0)) (vmul (vc 7) (rowvec 1)))
    (vmul (vc 8) (rowvec 2))) (vmul (vc (-1)) (rowvec 3))) (vmul (vc (-1)) (rowvec 4))

private lemma rep_rhs : Rep rhsvec RHS := by
  have h := rep_add (rep_add (rep_add (rep_add
    (rep_mul (rep_c 1) (rep_row 0)) (rep_mul (rep_c 7) (rep_row 1)))
    (rep_mul (rep_c 8) (rep_row 2))) (rep_mul (rep_c (-1)) (rep_row 3)))
    (rep_mul (rep_c (-1)) (rep_row 4))
  have he : RHS = (((PowerSeries.C ((1:ℤ):ℂ)*rowPS 0 +
      PowerSeries.C ((7:ℤ):ℂ)*rowPS 1) +
      PowerSeries.C ((8:ℤ):ℂ)*rowPS 2) +
      PowerSeries.C ((-1:ℤ):ℂ)*rowPS 3) +
      PowerSeries.C ((-1:ℤ):ℂ)*rowPS 4 := by
    unfold RHS
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,PowerSeries.smul_eq_C_mul]
    change PowerSeries.C ((1:ℤ):ℂ)*rowPS 0 +
      (PowerSeries.C ((7:ℤ):ℂ)*rowPS 1 +
      (PowerSeries.C ((8:ℤ):ℂ)*rowPS 2 +
      (PowerSeries.C ((-1:ℤ):ℂ)*rowPS 3 +
        PowerSeries.C ((-1:ℤ):ℂ)*rowPS 4))) = _
    ac_rfl
  rw [he]
  exact h

private lemma certificate : rhsvec=[0,0,0,0,0] := by
  unfold rhsvec rowvec
  decide +kernel

private lemma small_coeff (n : ℕ) (hn : n ≤ 4) :
    RHS.coeff n=0 := by
  have h := rep_rhs n hn
  rw [certificate] at h
  have hz : atv ([0,0,0,0,0] : List ℤ) n = 0 := by
    interval_cases n <;> simp [atv]
  rw [hz] at h
  simpa using h.symm

private lemma HPS_constant : HPS.coeff 0=1 := by
  simp [HPS,Eps,PowerSeries.coeff_zero_eq_constantCoeff_apply,constantCoeff_qPochInfPS]

private lemma bound14 : SturmBound 14 2=4 := by
  have hpr : Nat.primeFactors 14 = {2,7} := by
    rw [show (14:ℕ)=2*7 by norm_num,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.Prime.primeFactors (by decide : Nat.Prime 2),
      Nat.Prime.primeFactors (by decide : Nat.Prime 7)] <;> rfl
  norm_num [SturmBound,Gamma0_index,gamma0Rad,hpr,Finset.prod_insert]

private theorem etaIdentity (z : ℍ) :
    ∑ i : Fin 5, (w i:ℂ)*etaQuotient 14 (exps i) (z:ℂ) = 0 := by
  classical
  choose F hF using fun i : Fin 5 =>
    etaQuotientModularCriterion 14 (exps i) 2 (criterion i)
  obtain ⟨H,hH⟩ := etaQuotientModularCriterion 14 hexp 6 hcriterion
  let G : ModularForm (Gamma0Real 14) 2 := ∑ i : Fin 5, (w i:ℂ) • F i
  let Q := ModularForm.qExpansionAddHom (Γ := Gamma0Real 14)
    (by norm_num : (0:ℝ)<1) (gamma0_one_mem_strictPeriods 14) 2
  have hp := gamma0_one_mem_strictPeriods 14
  have hHp : UpperHalfPlane.qExpansion 1 H=(PowerSeries.X:PowerSeries ℂ)^3*HPS := by
    ext n
    symm
    refine ModularFormClass.qExpansion_coeff_unique (f := H)
      (c := fun m => ((PowerSeries.X:PowerSeries ℂ)^3*HPS).coeff m)
      (by norm_num : (0:ℝ)<1) hp ?_ n
    intro t
    rw [hH t,H_value]
    simpa only [Realizes,smul_eq_mul,qp] using
      real_mul (real_X (qp (t:ℂ)) 3) (real_H _ (qp_norm t))
  have hrow (i : Fin 5) :
      UpperHalfPlane.qExpansion 1 (F i)*UpperHalfPlane.qExpansion 1 H=
        (PowerSeries.X:PowerSeries ℂ)^3*rowPS i := by
    rw [← ModularForm.qExpansion_mul (by norm_num : (0:ℝ)<1) hp]
    ext n
    symm
    refine ModularFormClass.qExpansion_coeff_unique (f := (F i).mul H)
      (c := fun m => ((PowerSeries.X:PowerSeries ℂ)^3*rowPS i).coeff m)
      (by norm_num : (0:ℝ)<1) hp ?_ n
    intro t
    change HasSum _ (F i t*H t)
    rw [hF i t,hH t,row_value]
    simpa only [Realizes,smul_eq_mul,qp] using
      real_mul (real_X (qp (t:ℂ)) 3) (real_row i _ (qp_norm t))
  have hGexp : UpperHalfPlane.qExpansion 1 G =
      ∑ i : Fin 5, (w i:ℂ) • UpperHalfPlane.qExpansion 1 (F i) := by
    change Q G = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact ModularForm.qExpansion_smul (by norm_num : (0:ℝ)<1) hp _ (F i)
  have hG : UpperHalfPlane.qExpansion 1 G*UpperHalfPlane.qExpansion 1 H=
      (PowerSeries.X:PowerSeries ℂ)^3*RHS := by
    rw [hGexp,Finset.sum_mul]
    have hh : (∑ i : Fin 5, ((w i:ℂ) • UpperHalfPlane.qExpansion 1 (F i))*
        UpperHalfPlane.qExpansion 1 H)=
          (PowerSeries.X:PowerSeries ℂ)^3*RHS := by
      rw [RHS,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [smul_mul_assoc,hrow i,mul_smul_comm]
    rw [hh]
  rw [hHp] at hG
  have heq : (PowerSeries.X:PowerSeries ℂ)^3*(UpperHalfPlane.qExpansion 1 G*HPS)=
      PowerSeries.X^3*RHS := by
    calc
      _ = UpperHalfPlane.qExpansion 1 G*(PowerSeries.X^3*HPS) := by ring
      _ = _ := hG
  have hcancel := mul_left_cancel₀ (pow_ne_zero 3 PowerSeries.X_ne_zero) heq
  have hoH : HPS.order=0 := by
    apply le_antisymm _ bot_le
    exact PowerSeries.order_le 0 (by rw [HPS_constant]; norm_num)
  have ho : (UpperHalfPlane.qExpansion 1 G).order=RHS.order := by
    rw [← hcancel,PowerSeries.order_mul,hoH,add_zero]
  have hz : (5:ℕ∞)≤RHS.order :=
    PowerSeries.nat_le_order _ 5 (fun n hn => small_coeff n (by omega))
  have hzero : G=0 := by
    apply sturm_theorem 14 2 (by decide)
    intro n hn
    rw [bound14] at hn
    change (UpperHalfPlane.qExpansion 1 G).coeff n=0
    apply PowerSeries.coeff_of_lt_order
    rw [ho]
    exact lt_of_lt_of_le (by exact_mod_cast (show n<5 by omega)) hz
  have he := congrArg (fun g : ModularForm (Gamma0Real 14) 2 => g z) hzero
  let evalZ : ModularForm (Gamma0Real 14) 2 →+ ℂ :=
    { toFun := fun f => f z
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hsumZ : (∑ i : Fin 5, (w i:ℂ) • F i :
      ModularForm (Gamma0Real 14) 2) z =
      ∑ i : Fin 5, (w i:ℂ)*etaQuotient 14 (exps i) (z:ℂ) := by
    change evalZ (∑ i : Fin 5, (w i:ℂ) • F i) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    change (w i:ℂ)*F i z = _
    rw [hF i z]
  change (∑ i : Fin 5, (w i:ℂ) • F i : ModularForm (Gamma0Real 14) 2) z = 0 at he
  rw [hsumZ] at he
  exact he

private theorem disk_identity (q : ℂ) (hq : ‖q‖<1) (hq0 : q ≠ 0) :
    rowVal 0 q + 7*rowVal 1 q + 8*rowVal 2 q - rowVal 3 q - rowVal 4 q = 0 := by
  let z : ℍ := ⟨Function.Periodic.invQParam 1 q,
    Function.Periodic.im_invQParam_pos_of_norm_lt_one (by norm_num) hq hq0⟩
  have hz : qp (z:ℂ)=q := Function.Periodic.qParam_right_inv (by norm_num) hq0
  have h2 := congrArg (fun t : ℂ => t*etaQuotient 14 hexp (z:ℂ)) (etaIdentity z)
  simp only [zero_mul, Finset.sum_mul, mul_assoc, row_value, hz] at h2
  rw [Fin.sum_univ_five, show w 0 = 1 from rfl, show w 1 = 7 from rfl,
    show w 2 = 8 from rfl, show w 3 = -1 from rfl, show w 4 = -1 from rfl] at h2
  push_cast at h2
  have he : q^3*(rowVal 0 q + 7*rowVal 1 q + 8*rowVal 2 q - rowVal 3 q - rowVal 4 q)=0 := by
    linear_combination h2
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 3 hq0)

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

/-- The cleared real Euler-product identity used in the multiplier. -/
theorem degree3_euler (q : ℝ) (h0 : 0<q) (h1 : q<1) :
    (E q)^7*(E (q^2))^1*(E (q^7))^7*(E (q^14))^1 +
    7*q^1*(E q)^4*(E (q^2))^4*(E (q^7))^4*(E (q^14))^4 +
    8*q^2*(E q)^1*(E (q^2))^7*(E (q^7))^1*(E (q^14))^7 -
    q^2*(E q)^8*(E (q^14))^8 -
    (E (q^2))^8*(E (q^7))^8 = 0 := by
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
      (eulerDisk643 ((q:ℂ)^1))^7*(eulerDisk643 ((q:ℂ)^2))^1*
          (eulerDisk643 ((q:ℂ)^7))^7*(eulerDisk643 ((q:ℂ)^14))^1 +
        7*((q:ℂ)^1*(eulerDisk643 ((q:ℂ)^1))^4*(eulerDisk643 ((q:ℂ)^2))^4*
          (eulerDisk643 ((q:ℂ)^7))^4*(eulerDisk643 ((q:ℂ)^14))^4) +
        8*((q:ℂ)^2*(eulerDisk643 ((q:ℂ)^1))^1*(eulerDisk643 ((q:ℂ)^2))^7*
          (eulerDisk643 ((q:ℂ)^7))^1*(eulerDisk643 ((q:ℂ)^14))^7) -
        (q:ℂ)^2*(eulerDisk643 ((q:ℂ)^1))^8*(eulerDisk643 ((q:ℂ)^14))^8 -
        (eulerDisk643 ((q:ℂ)^2))^8*(eulerDisk643 ((q:ℂ)^7))^8 = 0 :=
    disk_identity (q:ℂ) hq hq0
  rw [hE1, hE 2 (by norm_num), hE 7 (by norm_num), hE 14 (by norm_num)] at h'
  apply Complex.ofReal_injective
  push_cast
  linear_combination h'

end
end RNotes.P2M.PartI.Lemma1581Aux


