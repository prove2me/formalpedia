-- Prove2me | Definitions.hex_36.hex_d7.Def_RNotes_PartI_Chapter17_Entry_17_3_21_Modular
-- name    : RNotes_PartI_Chapter17_Entry_17_3_21_Modular
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:42:42.801929+00:00
-- url     : https://prove2.me/theorems/36d72ac3-694b-5ac0-bca6-97a8ecb7be04
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Entry_17_3_21_Modular
-- statement:
--   Support module `RNotes.PartI.Chapter17.Entry_17_3_21_Modular` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 85 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Entry_17_3_21_Modular of the rnote repository at 10f18208.

import Mathlib
import Definitions.hex_0a.hex_4e.Def_RNotes_PartIII_Chapter06_EtaQuotientModularity
import Definitions.hex_4a.hex_a0.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_EulerTaylor
import Definitions.hex_45.hex_50.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_ProductSeries
import Definitions.hex_f5.hex_f2.Def_RNotes_PartI_Chapter02_Euler251Products

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A degree-three multiplier identity.  The four eta quotients are
weight four on Gamma0(24).  Clearing them by a single eta product permits
a short kernel-checked integer coefficient comparison through Sturm bound 16. -/
namespace RNotes.PartI.Chapter17.Entry17321Modular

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

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def qp (z : ℂ) : ℂ := Function.Periodic.qParam 1 z

private lemma qp_exp (z : ℂ) : qp z = Complex.exp (2*(Real.pi:ℂ)*I*z) := by
  simp [qp,Function.Periodic.qParam]

private lemma qp_norm (z : ℍ) : ‖qp (z:ℂ)‖ < 1 :=
  Function.Periodic.norm_qParam_lt_one (by norm_num) z.im_pos

private lemma qp_scale (e : ℕ) (z : ℂ) : qp ((e:ℂ)*z)=qp z^e := by
  rw [qp_exp,qp_exp,← Complex.exp_nsmul]
  congr 1
  simp [nsmul_eq_mul] <;> ring

private def exps (i : Fin 4) (d : ℕ) : ℤ :=
  if d=1 then ![0,-4,4,0] i else
  if d=2 then ![4,8,-4,-4] i else
  if d=3 then ![0,4,-4,0] i else
  if d=4 then ![4,0,4,8] i else
  if d=6 then ![0,-4,8,8] i else
  if d=12 then ![0,4,0,-4] i else
  0

private def hexp (d : ℕ) : ℤ :=
  if d=1 then 4 else
  if d=2 then 4 else
  if d=3 then 4 else
  if d=6 then 8 else
  if d=12 then 4 else
  0

private lemma div24 : (24:ℕ).divisors={1,2,3,4,6,8,12,24} := by decide

private theorem criterion (i : Fin 4) : EtaQuotientCriterion 24 (exps i) 4 := by
  refine ⟨by decide,by decide,?_,⟨2,by norm_num⟩,?_,?_,⟨(![64,576,576,576] i : ℚ),?_⟩,?_⟩
  · apply (etaQuotientWeight_eq_iff 24 (exps i) 4).2
    rw [div24]
    fin_cases i <;> decide +kernel
  · unfold etaInfinityNumerator
    rw [div24]
    fin_cases i <;> decide +kernel
  · unfold etaZeroNumerator
    rw [div24]
    fin_cases i <;> decide +kernel
  · fin_cases i <;> norm_num [etaCharacterArgument,div24,exps,
      Finset.prod_insert,_root_.zpow_neg,zpow_ofNat,zpow_negSucc] <;> decide +kernel
  · intro c hc
    rw [div24] at hc
    simp only [Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> fin_cases i <;>
      norm_num [etaQuotientCuspOrder,etaQuotientCuspWidth,div24,exps,
        Finset.sum_insert] <;> decide +kernel

private theorem hcriterion : EtaQuotientCriterion 24 hexp 12 := by
  refine ⟨by decide,by decide,?_,⟨6,by norm_num⟩,?_,?_,⟨6718464,?_⟩,?_⟩
  · norm_num [etaQuotientWeight,div24,hexp,Finset.sum_insert]
  · unfold etaInfinityNumerator
    rw [div24]
    decide +kernel
  · unfold etaZeroNumerator
    rw [div24]
    decide +kernel
  · norm_num [etaCharacterArgument,div24,hexp,Finset.prod_insert,zpow_natCast,zpow_ofNat]
  · intro c hc
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro d hd
    unfold hexp
    split_ifs <;> norm_num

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
    etaQuotient 24 r (z:ℂ)*etaQuotient 24 s (z:ℂ)=
      etaQuotient 24 (fun d => r d+s d) (z:ℂ) := by
  unfold etaQuotient
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro d hd
  rw [zpow_add₀ (ModularForm.eta_ne_zero (eta_scaled_mem_upper hd z.im_pos))]

private def Eps (d : ℕ) : PowerSeries ℂ :=
  if hd : d ≠ 0 then PowerSeries.expand d hd (qPochInfPS ℂ) else 1

private def HPS : PowerSeries ℂ := (Eps 1)^4*(Eps 2)^4*(Eps 3)^4*(Eps 6)^8*(Eps 12)^4

private def Hval (q : ℂ) : ℂ := (eulerDisk643 (q^1))^4*(eulerDisk643 (q^2))^4*(eulerDisk643 (q^3))^4*(eulerDisk643 (q^6))^8*(eulerDisk643 (q^12))^4

private def rowPS (i : Fin 4) : PowerSeries ℂ :=
  ![(PowerSeries.X : PowerSeries ℂ)^1*(Eps 1)^4*(Eps 2)^8*(Eps 3)^4*(Eps 4)^4*(Eps 6)^8*(Eps 12)^4,
    (PowerSeries.X : PowerSeries ℂ)^2*(Eps 2)^12*(Eps 3)^8*(Eps 6)^4*(Eps 12)^8,
    (PowerSeries.X : PowerSeries ℂ)^2*(Eps 1)^8*(Eps 4)^4*(Eps 6)^16*(Eps 12)^4,
    (PowerSeries.X : PowerSeries ℂ)^1*(Eps 1)^4*(Eps 3)^4*(Eps 4)^8*(Eps 6)^16] i

private def rowVal (i : Fin 4) (q : ℂ) : ℂ :=
  ![q^1*(eulerDisk643 (q^1))^4*(eulerDisk643 (q^2))^8*(eulerDisk643 (q^3))^4*(eulerDisk643 (q^4))^4*(eulerDisk643 (q^6))^8*(eulerDisk643 (q^12))^4,
    q^2*(eulerDisk643 (q^2))^12*(eulerDisk643 (q^3))^8*(eulerDisk643 (q^6))^4*(eulerDisk643 (q^12))^8,
    q^2*(eulerDisk643 (q^1))^8*(eulerDisk643 (q^4))^4*(eulerDisk643 (q^6))^16*(eulerDisk643 (q^12))^4,
    q^1*(eulerDisk643 (q^1))^4*(eulerDisk643 (q^3))^4*(eulerDisk643 (q^4))^8*(eulerDisk643 (q^6))^16] i

private lemma H_value (z : ℍ) :
    etaQuotient 24 hexp (z:ℂ)=qp (z:ℂ)^5*Hval (qp (z:ℂ)) := by
  unfold etaQuotient Hval
  rw [div24]
  norm_num [Finset.prod_insert,hexp,zpow_natCast,zpow_ofNat,eta_scale,← phase24] <;> ring

private lemma row_value (i : Fin 4) (z : ℍ) :
    etaQuotient 24 (exps i) (z:ℂ)*etaQuotient 24 hexp (z:ℂ)=
      qp (z:ℂ)^5*rowVal i (qp (z:ℂ)) := by
  rw [eta_product_add]
  unfold etaQuotient rowVal
  rw [div24]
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
  have h := real_mul (real_mul (real_mul (real_mul (real_pow (real_eps 1 (by decide) q hq) 4) (real_pow (real_eps 2 (by decide) q hq) 4)) (real_pow (real_eps 3 (by decide) q hq) 4)) (real_pow (real_eps 6 (by decide) q hq) 8)) (real_pow (real_eps 12 (by decide) q hq) 4)
  simpa only [HPS,Hval,pow_one] using h

private lemma real_row (i : Fin 4) (q : ℂ) (hq : ‖q‖<1) :
    Realizes (rowPS i) q (rowVal i q) := by
  fin_cases i
  · have h := real_mul (real_mul (real_mul (real_mul (real_mul (real_mul (real_X q 1) (real_pow (real_eps 1 (by decide) q hq) 4)) (real_pow (real_eps 2 (by decide) q hq) 8)) (real_pow (real_eps 3 (by decide) q hq) 4)) (real_pow (real_eps 4 (by decide) q hq) 4)) (real_pow (real_eps 6 (by decide) q hq) 8)) (real_pow (real_eps 12 (by decide) q hq) 4)
    simpa [rowPS,rowVal,pow_one] using h
  · have h := real_mul (real_mul (real_mul (real_mul (real_X q 2) (real_pow (real_eps 2 (by decide) q hq) 12)) (real_pow (real_eps 3 (by decide) q hq) 8)) (real_pow (real_eps 6 (by decide) q hq) 4)) (real_pow (real_eps 12 (by decide) q hq) 8)
    simpa [rowPS,rowVal,pow_one] using h
  · have h := real_mul (real_mul (real_mul (real_mul (real_X q 2) (real_pow (real_eps 1 (by decide) q hq) 8)) (real_pow (real_eps 4 (by decide) q hq) 4)) (real_pow (real_eps 6 (by decide) q hq) 16)) (real_pow (real_eps 12 (by decide) q hq) 4)
    simpa [rowPS,rowVal,pow_one] using h
  · have h := real_mul (real_mul (real_mul (real_mul (real_X q 1) (real_pow (real_eps 1 (by decide) q hq) 4)) (real_pow (real_eps 3 (by decide) q hq) 4)) (real_pow (real_eps 4 (by decide) q hq) 8)) (real_pow (real_eps 6 (by decide) q hq) 16)
    simpa [rowPS,rowVal,pow_one] using h

private def vec (f : ℕ → ℤ) : List ℤ := (List.range 17).map f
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
  ∀ n ≤ 16, (atv a n:ℂ)=p.coeff n

private lemma vec_get (f : ℕ → ℤ) (n : ℕ) (hn : n≤16) :
    atv (vec f) n=f n := by
  have hh : n<17 := by omega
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

private lemma pe_1_1 : Rep [1, -1, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1, 0, 0, -1, 0] (Eps 1 ^ 1) := by
  have hh := rep_e 1 (by decide)
  rw [show ve 1 = [1, -1, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1, 0, 0, -1, 0] by decide +kernel] at hh
  simpa only [pow_one] using hh

private lemma pe_1_2 : Rep [1, -2, -1, 2, 1, 2, -2, 0, -2, -2, 1, 0, 0, 2, 3, -2, 2] (Eps 1 ^ 2) := by
  have hh := rep_mul pe_1_1 pe_1_1
  rw [show vmul [1, -1, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1, 0, 0, -1, 0] [1, -1, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1, 0, 0, -1, 0] = [1, -2, -1, 2, 1, 2, -2, 0, -2, -2, 1, 0, 0, 2, 3, -2, 2] by decide +kernel] at hh
  simpa only [← pow_add, show (1:ℕ)+1=2 by decide] using hh

private lemma pe_1_4 : Rep [1, -4, 2, 8, -5, -4, -10, 8, 9, 0, 14, -16, -10, -4, 0, -8, 14] (Eps 1 ^ 4) := by
  have hh := rep_mul pe_1_2 pe_1_2
  rw [show vmul [1, -2, -1, 2, 1, 2, -2, 0, -2, -2, 1, 0, 0, 2, 3, -2, 2] [1, -2, -1, 2, 1, 2, -2, 0, -2, -2, 1, 0, 0, 2, 3, -2, 2] = [1, -4, 2, 8, -5, -4, -10, 8, 9, 0, 14, -16, -10, -4, 0, -8, 14] by decide +kernel] at hh
  simpa only [← pow_add, show (2:ℕ)+2=4 by decide] using hh

private lemma pe_1_8 : Rep [1, -8, 20, 0, -70, 64, 56, 0, -125, -160, 308, 0, 110, 0, -520, 0, 57] (Eps 1 ^ 8) := by
  have hh := rep_mul pe_1_4 pe_1_4
  rw [show vmul [1, -4, 2, 8, -5, -4, -10, 8, 9, 0, 14, -16, -10, -4, 0, -8, 14] [1, -4, 2, 8, -5, -4, -10, 8, 9, 0, 14, -16, -10, -4, 0, -8, 14] = [1, -8, 20, 0, -70, 64, 56, 0, -125, -160, 308, 0, 110, 0, -520, 0, 57] by decide +kernel] at hh
  simpa only [← pow_add, show (4:ℕ)+4=8 by decide] using hh

private lemma pe_2_1 : Rep [1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0] (Eps 2 ^ 1) := by
  have hh := rep_e 2 (by decide)
  rw [show ve 2 = [1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0] by decide +kernel] at hh
  simpa only [pow_one] using hh

private lemma pe_2_2 : Rep [1, 0, -2, 0, -1, 0, 2, 0, 1, 0, 2, 0, -2, 0, 0, 0, -2] (Eps 2 ^ 2) := by
  have hh := rep_mul pe_2_1 pe_2_1
  rw [show vmul [1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0] [1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0] = [1, 0, -2, 0, -1, 0, 2, 0, 1, 0, 2, 0, -2, 0, 0, 0, -2] by decide +kernel] at hh
  simpa only [← pow_add, show (1:ℕ)+1=2 by decide] using hh

private lemma pe_2_4 : Rep [1, 0, -4, 0, 2, 0, 8, 0, -5, 0, -4, 0, -10, 0, 8, 0, 9] (Eps 2 ^ 4) := by
  have hh := rep_mul pe_2_2 pe_2_2
  rw [show vmul [1, 0, -2, 0, -1, 0, 2, 0, 1, 0, 2, 0, -2, 0, 0, 0, -2] [1, 0, -2, 0, -1, 0, 2, 0, 1, 0, 2, 0, -2, 0, 0, 0, -2] = [1, 0, -4, 0, 2, 0, 8, 0, -5, 0, -4, 0, -10, 0, 8, 0, 9] by decide +kernel] at hh
  simpa only [← pow_add, show (2:ℕ)+2=4 by decide] using hh

private lemma pe_2_8 : Rep [1, 0, -8, 0, 20, 0, 0, 0, -70, 0, 64, 0, 56, 0, 0, 0, -125] (Eps 2 ^ 8) := by
  have hh := rep_mul pe_2_4 pe_2_4
  rw [show vmul [1, 0, -4, 0, 2, 0, 8, 0, -5, 0, -4, 0, -10, 0, 8, 0, 9] [1, 0, -4, 0, 2, 0, 8, 0, -5, 0, -4, 0, -10, 0, 8, 0, 9] = [1, 0, -8, 0, 20, 0, 0, 0, -70, 0, 64, 0, 56, 0, 0, 0, -125] by decide +kernel] at hh
  simpa only [← pow_add, show (4:ℕ)+4=8 by decide] using hh

private lemma pe_2_3 : Rep [1, 0, -3, 0, 0, 0, 5, 0, 0, 0, 0, 0, -7, 0, 0, 0, 0] (Eps 2 ^ 3) := by
  have hh := rep_mul pe_2_1 pe_2_2
  rw [show vmul [1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0] [1, 0, -2, 0, -1, 0, 2, 0, 1, 0, 2, 0, -2, 0, 0, 0, -2] = [1, 0, -3, 0, 0, 0, 5, 0, 0, 0, 0, 0, -7, 0, 0, 0, 0] by decide +kernel] at hh
  simpa only [← pow_add, show (1:ℕ)+2=3 by decide] using hh

private lemma pe_2_6 : Rep [1, 0, -6, 0, 9, 0, 10, 0, -30, 0, 0, 0, 11, 0, 42, 0, 0] (Eps 2 ^ 6) := by
  have hh := rep_mul pe_2_3 pe_2_3
  rw [show vmul [1, 0, -3, 0, 0, 0, 5, 0, 0, 0, 0, 0, -7, 0, 0, 0, 0] [1, 0, -3, 0, 0, 0, 5, 0, 0, 0, 0, 0, -7, 0, 0, 0, 0] = [1, 0, -6, 0, 9, 0, 10, 0, -30, 0, 0, 0, 11, 0, 42, 0, 0] by decide +kernel] at hh
  simpa only [← pow_add, show (3:ℕ)+3=6 by decide] using hh

private lemma pe_2_12 : Rep [1, 0, -12, 0, 54, 0, -88, 0, -99, 0, 540, 0, -418, 0, -648, 0, 594] (Eps 2 ^ 12) := by
  have hh := rep_mul pe_2_6 pe_2_6
  rw [show vmul [1, 0, -6, 0, 9, 0, 10, 0, -30, 0, 0, 0, 11, 0, 42, 0, 0] [1, 0, -6, 0, 9, 0, 10, 0, -30, 0, 0, 0, 11, 0, 42, 0, 0] = [1, 0, -12, 0, 54, 0, -88, 0, -99, 0, 540, 0, -418, 0, -648, 0, 594] by decide +kernel] at hh
  simpa only [← pow_add, show (6:ℕ)+6=12 by decide] using hh

private lemma pe_3_1 : Rep [1, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] (Eps 3 ^ 1) := by
  have hh := rep_e 3 (by decide)
  rw [show ve 3 = [1, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] by decide +kernel] at hh
  simpa only [pow_one] using hh

private lemma pe_3_2 : Rep [1, 0, 0, -2, 0, 0, -1, 0, 0, 2, 0, 0, 1, 0, 0, 2, 0] (Eps 3 ^ 2) := by
  have hh := rep_mul pe_3_1 pe_3_1
  rw [show vmul [1, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] [1, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] = [1, 0, 0, -2, 0, 0, -1, 0, 0, 2, 0, 0, 1, 0, 0, 2, 0] by decide +kernel] at hh
  simpa only [← pow_add, show (1:ℕ)+1=2 by decide] using hh

private lemma pe_3_4 : Rep [1, 0, 0, -4, 0, 0, 2, 0, 0, 8, 0, 0, -5, 0, 0, -4, 0] (Eps 3 ^ 4) := by
  have hh := rep_mul pe_3_2 pe_3_2
  rw [show vmul [1, 0, 0, -2, 0, 0, -1, 0, 0, 2, 0, 0, 1, 0, 0, 2, 0] [1, 0, 0, -2, 0, 0, -1, 0, 0, 2, 0, 0, 1, 0, 0, 2, 0] = [1, 0, 0, -4, 0, 0, 2, 0, 0, 8, 0, 0, -5, 0, 0, -4, 0] by decide +kernel] at hh
  simpa only [← pow_add, show (2:ℕ)+2=4 by decide] using hh

private lemma pe_3_8 : Rep [1, 0, 0, -8, 0, 0, 20, 0, 0, 0, 0, 0, -70, 0, 0, 64, 0] (Eps 3 ^ 8) := by
  have hh := rep_mul pe_3_4 pe_3_4
  rw [show vmul [1, 0, 0, -4, 0, 0, 2, 0, 0, 8, 0, 0, -5, 0, 0, -4, 0] [1, 0, 0, -4, 0, 0, 2, 0, 0, 8, 0, 0, -5, 0, 0, -4, 0] = [1, 0, 0, -8, 0, 0, 20, 0, 0, 0, 0, 0, -70, 0, 0, 64, 0] by decide +kernel] at hh
  simpa only [← pow_add, show (4:ℕ)+4=8 by decide] using hh

private lemma pe_4_1 : Rep [1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0] (Eps 4 ^ 1) := by
  have hh := rep_e 4 (by decide)
  rw [show ve 4 = [1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0] by decide +kernel] at hh
  simpa only [pow_one] using hh

private lemma pe_4_2 : Rep [1, 0, 0, 0, -2, 0, 0, 0, -1, 0, 0, 0, 2, 0, 0, 0, 1] (Eps 4 ^ 2) := by
  have hh := rep_mul pe_4_1 pe_4_1
  rw [show vmul [1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0] [1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0] = [1, 0, 0, 0, -2, 0, 0, 0, -1, 0, 0, 0, 2, 0, 0, 0, 1] by decide +kernel] at hh
  simpa only [← pow_add, show (1:ℕ)+1=2 by decide] using hh

private lemma pe_4_4 : Rep [1, 0, 0, 0, -4, 0, 0, 0, 2, 0, 0, 0, 8, 0, 0, 0, -5] (Eps 4 ^ 4) := by
  have hh := rep_mul pe_4_2 pe_4_2
  rw [show vmul [1, 0, 0, 0, -2, 0, 0, 0, -1, 0, 0, 0, 2, 0, 0, 0, 1] [1, 0, 0, 0, -2, 0, 0, 0, -1, 0, 0, 0, 2, 0, 0, 0, 1] = [1, 0, 0, 0, -4, 0, 0, 0, 2, 0, 0, 0, 8, 0, 0, 0, -5] by decide +kernel] at hh
  simpa only [← pow_add, show (2:ℕ)+2=4 by decide] using hh

private lemma pe_4_8 : Rep [1, 0, 0, 0, -8, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, -70] (Eps 4 ^ 8) := by
  have hh := rep_mul pe_4_4 pe_4_4
  rw [show vmul [1, 0, 0, 0, -4, 0, 0, 0, 2, 0, 0, 0, 8, 0, 0, 0, -5] [1, 0, 0, 0, -4, 0, 0, 0, 2, 0, 0, 0, 8, 0, 0, 0, -5] = [1, 0, 0, 0, -8, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, -70] by decide +kernel] at hh
  simpa only [← pow_add, show (4:ℕ)+4=8 by decide] using hh

private lemma pe_6_1 : Rep [1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0] (Eps 6 ^ 1) := by
  have hh := rep_e 6 (by decide)
  rw [show ve 6 = [1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0] by decide +kernel] at hh
  simpa only [pow_one] using hh

private lemma pe_6_2 : Rep [1, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0] (Eps 6 ^ 2) := by
  have hh := rep_mul pe_6_1 pe_6_1
  rw [show vmul [1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0] [1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0] = [1, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0] by decide +kernel] at hh
  simpa only [← pow_add, show (1:ℕ)+1=2 by decide] using hh

private lemma pe_6_4 : Rep [1, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0] (Eps 6 ^ 4) := by
  have hh := rep_mul pe_6_2 pe_6_2
  rw [show vmul [1, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0] [1, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0] = [1, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0] by decide +kernel] at hh
  simpa only [← pow_add, show (2:ℕ)+2=4 by decide] using hh

private lemma pe_6_8 : Rep [1, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0] (Eps 6 ^ 8) := by
  have hh := rep_mul pe_6_4 pe_6_4
  rw [show vmul [1, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0] [1, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0] = [1, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0] by decide +kernel] at hh
  simpa only [← pow_add, show (4:ℕ)+4=8 by decide] using hh

private lemma pe_6_16 : Rep [1, 0, 0, 0, 0, 0, -16, 0, 0, 0, 0, 0, 104, 0, 0, 0, 0] (Eps 6 ^ 16) := by
  have hh := rep_mul pe_6_8 pe_6_8
  rw [show vmul [1, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0] [1, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0] = [1, 0, 0, 0, 0, 0, -16, 0, 0, 0, 0, 0, 104, 0, 0, 0, 0] by decide +kernel] at hh
  simpa only [← pow_add, show (8:ℕ)+8=16 by decide] using hh

private lemma pe_12_1 : Rep [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0] (Eps 12 ^ 1) := by
  have hh := rep_e 12 (by decide)
  rw [show ve 12 = [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0] by decide +kernel] at hh
  simpa only [pow_one] using hh

private lemma pe_12_2 : Rep [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0] (Eps 12 ^ 2) := by
  have hh := rep_mul pe_12_1 pe_12_1
  rw [show vmul [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0] [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0] = [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0] by decide +kernel] at hh
  simpa only [← pow_add, show (1:ℕ)+1=2 by decide] using hh

private lemma pe_12_4 : Rep [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0] (Eps 12 ^ 4) := by
  have hh := rep_mul pe_12_2 pe_12_2
  rw [show vmul [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0] [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0] = [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0] by decide +kernel] at hh
  simpa only [← pow_add, show (2:ℕ)+2=4 by decide] using hh

private lemma pe_12_8 : Rep [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0] (Eps 12 ^ 8) := by
  have hh := rep_mul pe_12_4 pe_12_4
  rw [show vmul [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0] [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0] = [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0] by decide +kernel] at hh
  simpa only [← pow_add, show (4:ℕ)+4=8 by decide] using hh

private lemma rep_row0 : Rep [0, 1, -4, -6, 36, 11, -108, -72, 84, 489, 144, -916, -540, -927, 1904, 3048, -1836] (rowPS 0) := by
  have hh0 := rep_x 1
  rw [show vx 1 = [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] by decide +kernel] at hh0
  have hh1 := rep_mul hh0 pe_1_4
  rw [show vmul [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, -4, 2, 8, -5, -4, -10, 8, 9, 0, 14, -16, -10, -4, 0, -8, 14] = [0, 1, -4, 2, 8, -5, -4, -10, 8, 9, 0, 14, -16, -10, -4, 0, -8] by decide +kernel] at hh1
  have hh2 := rep_mul hh1 pe_2_8
  rw [show vmul [0, 1, -4, 2, 8, -5, -4, -10, 8, 9, 0, 14, -16, -10, -4, 0, -8] [1, 0, -8, 0, 20, 0, 0, 0, -70, 0, 64, 0, 56, 0, 0, 0, -125] = [0, 1, -4, -6, 40, -1, -148, 70, 200, -81, 136, -334, -672, 592, 692, 852, -664] by decide +kernel] at hh2
  have hh3 := rep_mul hh2 pe_3_4
  rw [show vmul [0, 1, -4, -6, 40, -1, -148, 70, 200, -81, 136, -334, -672, 592, 692, 852, -664] [1, 0, 0, -4, 0, 0, 2, 0, 0, 8, 0, 0, -5, 0, 0, -4, 0] = [0, 1, -4, -6, 36, 15, -124, -88, 196, 499, -56, -1168, -692, 503, 2440, 2224, -2404] by decide +kernel] at hh3
  have hh4 := rep_mul hh3 pe_4_4
  rw [show vmul [0, 1, -4, -6, 36, 15, -124, -88, 196, 499, -56, -1168, -692, 503, 2440, 2224, -2404] [1, 0, 0, 0, -4, 0, 0, 0, 2, 0, 0, 0, 8, 0, 0, 0, -5] = [0, 1, -4, -6, 36, 11, -108, -64, 52, 441, 432, -828, -1404, -1455, 2384, 6672, 1044] by decide +kernel] at hh4
  have hh5 := rep_mul hh4 pe_6_8
  rw [show vmul [0, 1, -4, -6, 36, 11, -108, -64, 52, 441, 432, -828, -1404, -1455, 2384, 6672, 1044] [1, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0] = [0, 1, -4, -6, 36, 11, -108, -72, 84, 489, 144, -916, -540, -923, 1888, 3024, -1692] by decide +kernel] at hh5
  have hh6 := rep_mul hh5 pe_12_4
  rw [show vmul [0, 1, -4, -6, 36, 11, -108, -72, 84, 489, 144, -916, -540, -923, 1888, 3024, -1692] [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0] = [0, 1, -4, -6, 36, 11, -108, -72, 84, 489, 144, -916, -540, -927, 1904, 3048, -1836] by decide +kernel] at hh6
  simpa [rowPS] using hh6

private lemma rep_row1 : Rep [0, 0, 1, 0, -12, -8, 54, 96, -72, -432, -291, 736, 1404, 408, -1982, -2592, -360] (rowPS 1) := by
  have hh0 := rep_x 2
  rw [show vx 2 = [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] by decide +kernel] at hh0
  have hh1 := rep_mul hh0 pe_2_12
  rw [show vmul [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, 0, -12, 0, 54, 0, -88, 0, -99, 0, 540, 0, -418, 0, -648, 0, 594] = [0, 0, 1, 0, -12, 0, 54, 0, -88, 0, -99, 0, 540, 0, -418, 0, -648] by decide +kernel] at hh1
  have hh2 := rep_mul hh1 pe_3_8
  rw [show vmul [0, 0, 1, 0, -12, 0, 54, 0, -88, 0, -99, 0, 540, 0, -418, 0, -648] [1, 0, 0, -8, 0, 0, 20, 0, 0, 0, 0, 0, -70, 0, 0, 64, 0] = [0, 0, 1, 0, -12, -8, 54, 96, -68, -432, -339, 704, 1620, 792, -2248, -4320, -1788] by decide +kernel] at hh2
  have hh3 := rep_mul hh2 pe_6_4
  rw [show vmul [0, 0, 1, 0, -12, -8, 54, 96, -68, -432, -339, 704, 1620, 792, -2248, -4320, -1788] [1, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0] = [0, 0, 1, 0, -12, -8, 54, 96, -72, -432, -291, 736, 1404, 408, -1974, -2592, -456] by decide +kernel] at hh3
  have hh4 := rep_mul hh3 pe_12_8
  rw [show vmul [0, 0, 1, 0, -12, -8, 54, 96, -72, -432, -291, 736, 1404, 408, -1974, -2592, -456] [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0] = [0, 0, 1, 0, -12, -8, 54, 96, -72, -432, -291, 736, 1404, 408, -1982, -2592, -360] by decide +kernel] at hh4
  simpa [rowPS] using hh4

private lemma rep_row2 : Rep [0, 0, 1, -8, 20, 0, -74, 96, -40, 128, -163, -432, 1308, -1536, 962, -96, -1992] (rowPS 2) := by
  have hh0 := rep_x 2
  rw [show vx 2 = [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] by decide +kernel] at hh0
  have hh1 := rep_mul hh0 pe_1_8
  rw [show vmul [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, -8, 20, 0, -70, 64, 56, 0, -125, -160, 308, 0, 110, 0, -520, 0, 57] = [0, 0, 1, -8, 20, 0, -70, 64, 56, 0, -125, -160, 308, 0, 110, 0, -520] by decide +kernel] at hh1
  have hh2 := rep_mul hh1 pe_4_4
  rw [show vmul [0, 0, 1, -8, 20, 0, -70, 64, 56, 0, -125, -160, 308, 0, 110, 0, -520] [1, 0, 0, 0, -4, 0, 0, 0, 2, 0, 0, 0, 8, 0, 0, 0, -5] = [0, 0, 1, -8, 20, 0, -74, 96, -24, 0, 157, -432, 124, 0, 478, 704, -1480] by decide +kernel] at hh2
  have hh3 := rep_mul hh2 pe_6_16
  rw [show vmul [0, 0, 1, -8, 20, 0, -74, 96, -24, 0, 157, -432, 124, 0, 478, 704, -1480] [1, 0, 0, 0, 0, 0, -16, 0, 0, 0, 0, 0, 104, 0, 0, 0, 0] = [0, 0, 1, -8, 20, 0, -74, 96, -40, 128, -163, -432, 1308, -1536, 966, -128, -1912] by decide +kernel] at hh3
  have hh4 := rep_mul hh3 pe_12_4
  rw [show vmul [0, 0, 1, -8, 20, 0, -74, 96, -40, 128, -163, -432, 1308, -1536, 966, -128, -1912] [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0] = [0, 0, 1, -8, 20, 0, -74, 96, -40, 128, -163, -432, 1308, -1536, 962, -96, -1992] by decide +kernel] at hh4
  simpa [rowPS] using hh4

private lemma rep_row3 : Rep [0, 1, -4, 2, 4, 3, 20, -72, 52, -71, 16, 252, -444, 1017, -1040, 552, -204] (rowPS 3) := by
  have hh0 := rep_x 1
  rw [show vx 1 = [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] by decide +kernel] at hh0
  have hh1 := rep_mul hh0 pe_1_4
  rw [show vmul [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [1, -4, 2, 8, -5, -4, -10, 8, 9, 0, 14, -16, -10, -4, 0, -8, 14] = [0, 1, -4, 2, 8, -5, -4, -10, 8, 9, 0, 14, -16, -10, -4, 0, -8] by decide +kernel] at hh1
  have hh2 := rep_mul hh1 pe_3_4
  rw [show vmul [0, 1, -4, 2, 8, -5, -4, -10, 8, 9, 0, 14, -16, -10, -4, 0, -8] [1, 0, 0, -4, 0, 0, 2, 0, 0, 8, 0, 0, -5, 0, 0, -4, 0] = [0, 1, -4, 2, 4, 11, -12, -40, 20, 29, 64, -60, -44, 29, -64, 40, -92] by decide +kernel] at hh2
  have hh3 := rep_mul hh2 pe_4_8
  rw [show vmul [0, 1, -4, 2, 4, 11, -12, -40, 20, 29, 64, -60, -44, 29, -64, 40, -92] [1, 0, 0, 0, -8, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, -70] = [0, 1, -4, 2, 4, 3, 20, -56, -12, -39, 80, 300, -124, 17, -816, -280, 660] by decide +kernel] at hh3
  have hh4 := rep_mul hh3 pe_6_16
  rw [show vmul [0, 1, -4, 2, 4, 3, 20, -56, -12, -39, 80, 300, -124, 17, -816, -280, 660] [1, 0, 0, 0, 0, 0, -16, 0, 0, 0, 0, 0, 104, 0, 0, 0, 0] = [0, 1, -4, 2, 4, 3, 20, -72, 52, -71, 16, 252, -444, 1017, -1040, 552, -204] by decide +kernel] at hh4
  simpa [rowPS] using hh4

private lemma small_coeff (n : ℕ) (hn : n ≤ 16) :
    (rowPS 0+rowPS 1-rowPS 2-rowPS 3).coeff n=0 := by
  rw [map_sub,map_sub,map_add,← rep_row0 n hn,← rep_row1 n hn,
    ← rep_row2 n hn,← rep_row3 n hn]
  interval_cases n <;> norm_num [atv]

private lemma HPS_constant : HPS.coeff 0=1 := by
  simp [HPS,Eps,PowerSeries.coeff_zero_eq_constantCoeff_apply,constantCoeff_qPochInfPS]

private lemma bound24 : SturmBound 24 4=16 := by
  have hp : (24:ℕ).primeFactors={2,3} := by
    rw [show (24:ℕ)=2^3*3 by decide,
      Nat.primeFactors_mul (by norm_num : (2:ℕ)^3 ≠ 0)
        (by norm_num : (3:ℕ) ≠ 0),
      Nat.primeFactors_pow 2 (by decide : (3:ℕ) ≠ 0),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 2),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 3)] <;> decide
  norm_num [SturmBound,Gamma0_index,gamma0Rad,hp,Finset.prod_insert]

private theorem etaIdentity (z : ℍ) :
    etaQuotient 24 (exps 0) (z:ℂ)+etaQuotient 24 (exps 1) (z:ℂ)-
      etaQuotient 24 (exps 2) (z:ℂ)-etaQuotient 24 (exps 3) (z:ℂ)=0 := by
  classical
  choose F hF using fun i : Fin 4 =>
    etaQuotientModularCriterion 24 (exps i) 4 (criterion i)
  obtain ⟨H,hH⟩ := etaQuotientModularCriterion 24 hexp 12 hcriterion
  let G : ModularForm (Gamma0Real 24) 4 := F 0+F 1-F 2-F 3
  let Q := ModularForm.qExpansionAddHom (Γ := Gamma0Real 24)
    (by norm_num : (0:ℝ)<1) (gamma0_one_mem_strictPeriods 24) 4
  have hp := gamma0_one_mem_strictPeriods 24
  have hHp : UpperHalfPlane.qExpansion 1 H=(PowerSeries.X:PowerSeries ℂ)^5*HPS := by
    ext n
    symm
    refine ModularFormClass.qExpansion_coeff_unique (f := H)
      (c := fun m => ((PowerSeries.X:PowerSeries ℂ)^5*HPS).coeff m)
      (by norm_num : (0:ℝ)<1) hp ?_ n
    intro t
    rw [hH t,H_value]
    simpa only [Realizes,smul_eq_mul,qp] using
      real_mul (real_X (qp (t:ℂ)) 5) (real_H _ (qp_norm t))
  have hrow (i : Fin 4) :
      UpperHalfPlane.qExpansion 1 (F i)*UpperHalfPlane.qExpansion 1 H=
        (PowerSeries.X:PowerSeries ℂ)^5*rowPS i := by
    rw [← ModularForm.qExpansion_mul (by norm_num : (0:ℝ)<1) hp]
    ext n
    symm
    refine ModularFormClass.qExpansion_coeff_unique (f := (F i).mul H)
      (c := fun m => ((PowerSeries.X:PowerSeries ℂ)^5*rowPS i).coeff m)
      (by norm_num : (0:ℝ)<1) hp ?_ n
    intro t
    change HasSum _ (F i t*H t)
    rw [hF i t,hH t,row_value]
    simpa only [Realizes,smul_eq_mul,qp] using
      real_mul (real_X (qp (t:ℂ)) 5) (real_row i _ (qp_norm t))
  have hGexp : UpperHalfPlane.qExpansion 1 G=
      UpperHalfPlane.qExpansion 1 (F 0)+UpperHalfPlane.qExpansion 1 (F 1)-
      UpperHalfPlane.qExpansion 1 (F 2)-UpperHalfPlane.qExpansion 1 (F 3) := by
    change Q (F 0+F 1-F 2-F 3)=Q (F 0)+Q (F 1)-Q (F 2)-Q (F 3)
    simp only [map_sub,map_add]
  have hG : UpperHalfPlane.qExpansion 1 G*UpperHalfPlane.qExpansion 1 H=
      (PowerSeries.X:PowerSeries ℂ)^5*(rowPS 0+rowPS 1-rowPS 2-rowPS 3) := by
    rw [hGexp,sub_mul,sub_mul,add_mul,hrow 0,hrow 1,hrow 2,hrow 3]
    ring
  rw [hHp] at hG
  have heq : (PowerSeries.X:PowerSeries ℂ)^5*(UpperHalfPlane.qExpansion 1 G*HPS)=
      PowerSeries.X^5*(rowPS 0+rowPS 1-rowPS 2-rowPS 3) := by
    calc
      _ = UpperHalfPlane.qExpansion 1 G*(PowerSeries.X^5*HPS) := by ring
      _ = _ := hG
  have hcancel := mul_left_cancel₀ (pow_ne_zero 5 PowerSeries.X_ne_zero) heq
  have hoH : HPS.order=0 := by
    apply le_antisymm _ bot_le
    exact PowerSeries.order_le 0 (by rw [HPS_constant]; norm_num)
  have ho : (UpperHalfPlane.qExpansion 1 G).order=
      (rowPS 0+rowPS 1-rowPS 2-rowPS 3).order := by
    rw [← hcancel,PowerSeries.order_mul,hoH,add_zero]
  have hz : (17:ℕ∞)≤(rowPS 0+rowPS 1-rowPS 2-rowPS 3).order :=
    PowerSeries.nat_le_order _ 17 (fun n hn => small_coeff n (by omega))
  have hzero : G=0 := by
    apply sturm_theorem 24 4 (by decide)
    intro n hn
    rw [bound24] at hn
    change (UpperHalfPlane.qExpansion 1 G).coeff n=0
    apply PowerSeries.coeff_of_lt_order
    rw [ho]
    exact lt_of_lt_of_le (by exact_mod_cast (show n<17 by omega)) hz
  have hh := congrArg (fun g : ModularForm (Gamma0Real 24) 4 => g z) hzero
  change F 0 z+F 1 z-F 2 z-F 3 z=0 at hh
  rw [hF 0 z,hF 1 z,hF 2 z,hF 3 z] at hh
  exact hh

private theorem disk_identity (q : ℂ) (hq : ‖q‖<1) (hq0 : q ≠ 0) :
    rowVal 0 q+rowVal 1 q-rowVal 2 q-rowVal 3 q=0 := by
  let z : ℍ := ⟨Function.Periodic.invQParam 1 q,
    Function.Periodic.im_invQParam_pos_of_norm_lt_one (by norm_num) hq hq0⟩
  have hz : qp (z:ℂ)=q := Function.Periodic.qParam_right_inv (by norm_num) hq0
  have h := congrArg (fun t : ℂ => t*etaQuotient 24 hexp (z:ℂ)) (etaIdentity z)
  simp only [sub_mul,add_mul,zero_mul] at h
  rw [row_value 0 z,row_value 1 z,row_value 2 z,row_value 3 z,hz] at h
  have he : q^5*(rowVal 0 q+rowVal 1 q-rowVal 2 q-rowVal 3 q)=0 := by
    linear_combination h
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 5 hq0)

private theorem euler_real {x : ℝ} (hx : |x|<1) :
    eulerDisk643 (x:ℂ)=(RNotes.PartI.Chapter02.qPochR x x:ℂ) := by
  rw [RNotes.PartI.Chapter02.Euler251Products.poch_cast x x hx]
  unfold eulerDisk643 RNotes.qPochhammerInfinity
  apply tprod_congr
  intro n
  simp [RNotes.qPochhammerFactor,pow_succ,mul_comm]

abbrev E (x : ℝ) : ℝ := RNotes.PartI.Chapter02.qPochR x x

/-- The cleared real Euler-product identity used in the multiplier. -/
theorem degree3_euler (q : ℝ) (h0 : 0<q) (h1 : q<1) :
    q^1*(E q)^4*(E (q^2))^8*(E (q^3))^4*(E (q^4))^4*(E (q^6))^8*(E (q^12))^4+
    q^2*(E (q^2))^12*(E (q^3))^8*(E (q^6))^4*(E (q^12))^8-
    q^2*(E q)^8*(E (q^4))^4*(E (q^6))^16*(E (q^12))^4-
    q^1*(E q)^4*(E (q^3))^4*(E (q^4))^8*(E (q^6))^16=0 := by
  have hq : ‖(q:ℂ)‖<1 := by
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos h0] using h1
  have hq0 : (q:ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have h := disk_identity (q:ℂ) hq hq0
  have hd (d : ℕ) (hd : d≠0) :
      eulerDisk643 ((q:ℂ)^d)=(E (q^d):ℂ) := by
    simpa only [Complex.ofReal_pow] using
      euler_real (RNotes.PartI.Chapter02.Euler251Products.pow_abs_lt q h0 h1 d hd)
  change (q:ℂ)^1*(eulerDisk643 ((q:ℂ)^1))^4*(eulerDisk643 ((q:ℂ)^2))^8*(eulerDisk643 ((q:ℂ)^3))^4*(eulerDisk643 ((q:ℂ)^4))^4*(eulerDisk643 ((q:ℂ)^6))^8*(eulerDisk643 ((q:ℂ)^12))^4+
    (q:ℂ)^2*(eulerDisk643 ((q:ℂ)^2))^12*(eulerDisk643 ((q:ℂ)^3))^8*(eulerDisk643 ((q:ℂ)^6))^4*(eulerDisk643 ((q:ℂ)^12))^8-
    (q:ℂ)^2*(eulerDisk643 ((q:ℂ)^1))^8*(eulerDisk643 ((q:ℂ)^4))^4*(eulerDisk643 ((q:ℂ)^6))^16*(eulerDisk643 ((q:ℂ)^12))^4-
    (q:ℂ)^1*(eulerDisk643 ((q:ℂ)^1))^4*(eulerDisk643 ((q:ℂ)^3))^4*(eulerDisk643 ((q:ℂ)^4))^8*(eulerDisk643 ((q:ℂ)^6))^16=0 at h
  simp only [pow_one] at h ⊢
  have hE1 : eulerDisk643 (q:ℂ)=(E q:ℂ) :=
    euler_real (by simpa [abs_of_pos h0] using h1)
  rw [hE1,hd 2 (by decide),hd 3 (by decide),hd 4 (by decide),
    hd 6 (by decide),hd 12 (by decide)] at h
  exact_mod_cast h

end
end RNotes.PartI.Chapter17.Entry17321Modular


