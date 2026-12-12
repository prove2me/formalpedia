-- Prove2me | Definitions.hex_ff.hex_b6.Def_RNotes_P2M_PartI_theorem_3_4_2_aux
-- name    : RNotes_P2M_PartI_theorem_3_4_2_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-12T00:24:02.00554+00:00
-- url     : https://prove2.me/theorems/ffb62494-dbbf-5998-9331-157d759b360d
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_3_4_2_aux
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_3_4_2_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 85 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_3_4_2_aux of the rnote repository at 12bfabdb0fb03d6ef858d2752b63abff3c6822fa.

import Mathlib
import Definitions.hex_0a.hex_4e.Def_RNotes_PartIII_Chapter06_EtaQuotientModularity
import Definitions.hex_4a.hex_a0.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_EulerTaylor
import Definitions.hex_45.hex_50.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_ProductSeries
import Definitions.hex_f5.hex_f2.Def_RNotes_PartI_Chapter02_Euler251Products

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-! A degree-three multiplier identity at level 60.  The six eta quotients are
weight four on Gamma0(60); clearing them by a single eta product permits a
kernel-checked integer coefficient comparison through Sturm bound 48. -/
namespace RNotes.P2M.PartI.Theorem342Aux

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
  if d=1 then ![-6,-2,0,-2,-6,-8] i else
  if d=2 then ![15,5,0,5,15,20] i else
  if d=3 then ![-6,-2,-8,-6,-2,0] i else
  if d=4 then ![-6,-2,0,-2,-6,-8] i else
  if d=5 then ![-2,-6,-8,-6,-2,0] i else
  if d=6 then ![15,5,20,15,5,0] i else
  if d=10 then ![5,15,20,15,5,0] i else
  if d=12 then ![-6,-2,-8,-6,-2,0] i else
  if d=15 then ![-2,-6,0,-2,-6,-8] i else
  if d=20 then ![-2,-6,-8,-6,-2,0] i else
  if d=30 then ![5,15,0,5,15,20] i else
  if d=60 then ![-2,-6,0,-2,-6,-8] i else
  0

private def w (i : Fin 6) : ℤ := ![1,5,-1,-3,-3,1] i

private def hexp (d : ℕ) : ℤ :=
  if d=1 then 8 else
  if d=2 then 0 else
  if d=3 then 8 else
  if d=4 then 8 else
  if d=5 then 8 else
  if d=6 then 0 else
  if d=10 then 0 else
  if d=12 then 8 else
  if d=15 then 8 else
  if d=20 then 8 else
  if d=30 then 0 else
  if d=60 then 8 else
  0

private lemma div60 : (60:ℕ).divisors={1,2,3,4,5,6,10,12,15,20,30,60} := by decide

private theorem criterion (i : Fin 6) : EtaQuotientCriterion 60 (exps i) 4 := by
  refine ⟨by decide,by decide,?_,⟨2,by norm_num⟩,?_,?_,?_,?_⟩
  · apply (etaQuotientWeight_eq_iff 60 (exps i) 4).2
    fin_cases i <;> decide +kernel
  · unfold etaInfinityNumerator
    fin_cases i <;> decide +kernel
  · unfold etaZeroNumerator
    fin_cases i <;> decide +kernel
  · refine ⟨(![720,18000,3600,3600,3600,3600] i : ℚ),?_⟩
    fin_cases i <;> decide +kernel
  · intro c hc
    rw [div60] at hc
    simp only [Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      fin_cases i <;> decide +kernel

private lemma hexp_nonneg_of_mem {d : ℕ} (hd : d ∈ (60:ℕ).divisors) : 0 ≤ hexp d := by
  rw [div60] at hd
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    decide +kernel

private theorem hcriterion : EtaQuotientCriterion 60 hexp 32 := by
  refine ⟨by decide,by decide,?_,⟨16,by norm_num⟩,?_,?_,?_,?_⟩
  · apply (etaQuotientWeight_eq_iff 60 hexp 32).2
    decide +kernel
  · unfold etaInfinityNumerator
    decide +kernel
  · unfold etaZeroNumerator
    decide +kernel
  · refine ⟨(28211099074560000000000000000:ℚ),?_⟩
    decide +kernel
  · intro c hc
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro d hd
    exact hexp_nonneg_of_mem hd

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
    etaQuotient 60 r (z:ℂ)*etaQuotient 60 s (z:ℂ)=
      etaQuotient 60 (fun d => r d+s d) (z:ℂ) := by
  unfold etaQuotient
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro d hd
  rw [zpow_add₀ (ModularForm.eta_ne_zero (eta_scaled_mem_upper hd z.im_pos))]

private def Eps (d : ℕ) : PowerSeries ℂ :=
  if hd : d ≠ 0 then PowerSeries.expand d hd (qPochInfPS ℂ) else 1

private def HPS : PowerSeries ℂ :=
  (Eps 1)^8*(Eps 3)^8*(Eps 4)^8*(Eps 5)^8*(Eps 12)^8*(Eps 15)^8*(Eps 20)^8*(Eps 60)^8

private def Hval (q : ℂ) : ℂ :=
  (eulerDisk643 (q^1))^8*(eulerDisk643 (q^3))^8*(eulerDisk643 (q^4))^8*
  (eulerDisk643 (q^5))^8*(eulerDisk643 (q^12))^8*(eulerDisk643 (q^15))^8*
  (eulerDisk643 (q^20))^8*(eulerDisk643 (q^60))^8

/-! The six rows of the multiplier, as lists of `(divisor, exponent)` pairs. -/
private def factors (i : Fin 6) : List (ℕ × ℕ) :=
  ![[ (1,2),(2,15),(3,2),(4,2),(5,6),(6,15),(10,5),(12,2),(15,6),(20,6),(30,5),(60,6)],
    [ (1,6),(2,5),(3,6),(4,6),(5,2),(6,5),(10,15),(12,6),(15,2),(20,2),(30,15),(60,2)],
    [ (1,8),(4,8),(6,20),(10,20),(15,8),(60,8)],
    [ (1,6),(2,5),(3,2),(4,6),(5,2),(6,15),(10,15),(12,2),(15,6),(20,2),(30,5),(60,6)],
    [ (1,2),(2,15),(3,6),(4,2),(5,6),(6,5),(10,5),(12,6),(15,2),(20,6),(30,15),(60,2)],
    [ (2,20),(3,8),(5,8),(12,8),(20,8),(30,20)]] i

private lemma factors_ne (i : Fin 6) : ∀ de ∈ factors i, de.1 ≠ 0 := by
  have h : (factors i).all (fun de : ℕ × ℕ => decide (de.1 ≠ 0)) = true := by
    fin_cases i <;> decide +kernel
  intro de hd
  exact of_decide_eq_true (List.all_eq_true.mp h de hd)

private def psProd : List (ℕ × ℕ) → PowerSeries ℂ
  | [] => 1
  | (d,e)::l => (Eps d)^e * psProd l

private def valProd (q : ℂ) : List (ℕ × ℕ) → ℂ
  | [] => 1
  | (d,e)::l => (eulerDisk643 (q^d))^e * valProd q l

private def rowPS (i : Fin 6) : PowerSeries ℂ := psProd (factors i)

private def rowVal (i : Fin 6) (q : ℂ) : ℂ := valProd q (factors i)

private lemma rowVal_zero (q : ℂ) :
    rowVal 0 q = (eulerDisk643 (q^1))^2*(eulerDisk643 (q^2))^15*(eulerDisk643 (q^3))^2*(eulerDisk643 (q^4))^2*(eulerDisk643 (q^5))^6*(eulerDisk643 (q^6))^15*(eulerDisk643 (q^10))^5*(eulerDisk643 (q^12))^2*(eulerDisk643 (q^15))^6*(eulerDisk643 (q^20))^6*(eulerDisk643 (q^30))^5*(eulerDisk643 (q^60))^6 := by
  change valProd q [(1,2),(2,15),(3,2),(4,2),(5,6),(6,15),(10,5),(12,2),(15,6),(20,6),(30,5),(60,6)] = _
  simp only [valProd]
  ring

private lemma rowVal_one (q : ℂ) :
    rowVal 1 q = (eulerDisk643 (q^1))^6*(eulerDisk643 (q^2))^5*(eulerDisk643 (q^3))^6*(eulerDisk643 (q^4))^6*(eulerDisk643 (q^5))^2*(eulerDisk643 (q^6))^5*(eulerDisk643 (q^10))^15*(eulerDisk643 (q^12))^6*(eulerDisk643 (q^15))^2*(eulerDisk643 (q^20))^2*(eulerDisk643 (q^30))^15*(eulerDisk643 (q^60))^2 := by
  change valProd q [(1,6),(2,5),(3,6),(4,6),(5,2),(6,5),(10,15),(12,6),(15,2),(20,2),(30,15),(60,2)] = _
  simp only [valProd]
  ring

private lemma rowVal_two (q : ℂ) :
    rowVal 2 q = (eulerDisk643 (q^1))^8*(eulerDisk643 (q^4))^8*(eulerDisk643 (q^6))^20*(eulerDisk643 (q^10))^20*(eulerDisk643 (q^15))^8*(eulerDisk643 (q^60))^8 := by
  change valProd q [(1,8),(4,8),(6,20),(10,20),(15,8),(60,8)] = _
  simp only [valProd]
  ring

private lemma rowVal_three (q : ℂ) :
    rowVal 3 q = (eulerDisk643 (q^1))^6*(eulerDisk643 (q^2))^5*(eulerDisk643 (q^3))^2*(eulerDisk643 (q^4))^6*(eulerDisk643 (q^5))^2*(eulerDisk643 (q^6))^15*(eulerDisk643 (q^10))^15*(eulerDisk643 (q^12))^2*(eulerDisk643 (q^15))^6*(eulerDisk643 (q^20))^2*(eulerDisk643 (q^30))^5*(eulerDisk643 (q^60))^6 := by
  change valProd q [(1,6),(2,5),(3,2),(4,6),(5,2),(6,15),(10,15),(12,2),(15,6),(20,2),(30,5),(60,6)] = _
  simp only [valProd]
  ring

private lemma rowVal_four (q : ℂ) :
    rowVal 4 q = (eulerDisk643 (q^1))^2*(eulerDisk643 (q^2))^15*(eulerDisk643 (q^3))^6*(eulerDisk643 (q^4))^2*(eulerDisk643 (q^5))^6*(eulerDisk643 (q^6))^5*(eulerDisk643 (q^10))^5*(eulerDisk643 (q^12))^6*(eulerDisk643 (q^15))^2*(eulerDisk643 (q^20))^6*(eulerDisk643 (q^30))^15*(eulerDisk643 (q^60))^2 := by
  change valProd q [(1,2),(2,15),(3,6),(4,2),(5,6),(6,5),(10,5),(12,6),(15,2),(20,6),(30,15),(60,2)] = _
  simp only [valProd]
  ring

private lemma rowVal_five (q : ℂ) :
    rowVal 5 q = (eulerDisk643 (q^2))^20*(eulerDisk643 (q^3))^8*(eulerDisk643 (q^5))^8*(eulerDisk643 (q^12))^8*(eulerDisk643 (q^20))^8*(eulerDisk643 (q^30))^20 := by
  change valProd q [(2,20),(3,8),(5,8),(12,8),(20,8),(30,20)] = _
  simp only [valProd]
  ring

private lemma H_value (z : ℍ) :
    etaQuotient 60 hexp (z:ℂ)=qp (z:ℂ)^40*Hval (qp (z:ℂ)) := by
  unfold etaQuotient Hval
  rw [div60]
  norm_num [Finset.prod_insert,hexp,zpow_natCast,zpow_ofNat,eta_scale,← phase24]
  <;> ring

private lemma row_value (i : Fin 6) (z : ℍ) :
    etaQuotient 60 (exps i) (z:ℂ)*etaQuotient 60 hexp (z:ℂ)=
      qp (z:ℂ)^40*rowVal i (qp (z:ℂ)) := by
  rw [eta_product_add]
  unfold etaQuotient
  rw [div60]
  fin_cases i
  · show _ = qp (z:ℂ)^40*rowVal 0 (qp (z:ℂ))
    rw [rowVal_zero]
    norm_num [Finset.prod_insert,exps,hexp,zpow_natCast,zpow_ofNat,eta_scale,← phase24]
    ring
  · show _ = qp (z:ℂ)^40*rowVal 1 (qp (z:ℂ))
    rw [rowVal_one]
    norm_num [Finset.prod_insert,exps,hexp,zpow_natCast,zpow_ofNat,eta_scale,← phase24]
    ring
  · show _ = qp (z:ℂ)^40*rowVal 2 (qp (z:ℂ))
    rw [rowVal_two]
    norm_num [Finset.prod_insert,exps,hexp,zpow_natCast,zpow_ofNat,eta_scale,← phase24]
    ring
  · show _ = qp (z:ℂ)^40*rowVal 3 (qp (z:ℂ))
    rw [rowVal_three]
    norm_num [Finset.prod_insert,exps,hexp,zpow_natCast,zpow_ofNat,eta_scale,← phase24]
    ring
  · show _ = qp (z:ℂ)^40*rowVal 4 (qp (z:ℂ))
    rw [rowVal_four]
    norm_num [Finset.prod_insert,exps,hexp,zpow_natCast,zpow_ofNat,eta_scale,← phase24]
    ring
  · show _ = qp (z:ℂ)^40*rowVal 5 (qp (z:ℂ))
    rw [rowVal_five]
    norm_num [Finset.prod_insert,exps,hexp,zpow_natCast,zpow_ofNat,eta_scale,← phase24]
    ring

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
  have h := real_mul (real_mul (real_mul (real_mul (real_mul (real_mul (real_mul
    (real_pow (real_eps 1 (by decide) q hq) 8)
    (real_pow (real_eps 3 (by decide) q hq) 8))
    (real_pow (real_eps 4 (by decide) q hq) 8))
    (real_pow (real_eps 5 (by decide) q hq) 8))
    (real_pow (real_eps 12 (by decide) q hq) 8))
    (real_pow (real_eps 15 (by decide) q hq) 8))
    (real_pow (real_eps 20 (by decide) q hq) 8))
    (real_pow (real_eps 60 (by decide) q hq) 8)
  simpa only [pow_one] using h

private lemma real_prod (q : ℂ) (hq : ‖q‖<1) : ∀ l : List (ℕ × ℕ),
    (∀ de ∈ l, de.1 ≠ 0) → Realizes (psProd l) q (valProd q l)
  | [], _ => by
      have h := hasSum_single (f := fun m : ℕ => (1:PowerSeries ℂ).coeff m*q^m) 0
        (fun m hm => by simp [PowerSeries.coeff_one, hm])
      simpa [Realizes, psProd, valProd, PowerSeries.coeff_one] using h
  | (d,e)::l, hl => by
      have hd : d ≠ 0 := hl (d,e) (by simp)
      have hl' : ∀ de ∈ l, de.1 ≠ 0 := fun de hd' => hl de (List.mem_cons_of_mem _ hd')
      have h1 : Realizes ((Eps d)^e) q ((eulerDisk643 (q^d))^e) :=
        real_pow (real_eps d hd q hq) e
      have h2 : Realizes (psProd l) q (valProd q l) := real_prod q hq l hl'
      simpa [psProd, valProd] using real_mul h1 h2

private lemma real_row (i : Fin 6) (q : ℂ) (hq : ‖q‖<1) :
    Realizes (rowPS i) q (rowVal i q) :=
  real_prod q hq (factors i) (factors_ne i)

private def vec (f : ℕ → ℤ) : List ℤ := (List.range 49).map f
private def atv (a : List ℤ) (n : ℕ) : ℤ := (a[n]?).getD 0
private def vmul (a b : List ℤ) : List ℤ :=
  (List.range 49).map fun n =>
    (List.range (n+1)).foldl (fun acc j => acc + atv a j * atv b (n-j)) 0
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
  ∀ n ≤ 48, (atv a n:ℂ)=p.coeff n

private lemma vec_get (f : ℕ → ℤ) (n : ℕ) (hn : n≤48) :
    atv (vec f) n=f n := by
  have hh : n<49 := by omega
  simp [atv,vec,List.getElem?_map,List.getElem?_range hh]

private lemma foldl_range (f : ℕ → ℤ) (n : ℕ) :
    (List.range (n+1)).foldl (fun acc j => acc + f j) 0 =
      ∑ j ∈ Finset.range (n+1), f j := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.foldl_append, ih]
      simp [List.foldl_cons, Finset.sum_range_succ]

private lemma atv_vmul (a b : List ℤ) (n : ℕ) (hn : n ≤ 48) :
    atv (vmul a b) n = ∑ j ∈ Finset.range (n+1), atv a j*atv b (n-j) := by
  have hh : n<49 := by omega
  simp only [vmul,atv,vec,List.getElem?_map,List.getElem?_range hh,List.getElem_map,
    Option.map_some,Option.getD_some]
  rw [foldl_range]

private lemma rep_mul {a b : List ℤ} {p r : PowerSeries ℂ}
    (ha : Rep a p) (hb : Rep b r) : Rep (vmul a b) (p*r) := by
  intro n hn
  rw [atv_vmul _ _ n hn,PowerSeries.coeff_mul,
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

private def rowvecList : List (ℕ × ℕ) → List ℤ
  | [] => vc 1
  | (d,e)::l => vmul (vpow (ve d) e) (rowvecList l)

private def rowvec (i : Fin 6) : List ℤ := rowvecList (factors i)

private lemma rep_prod : ∀ l : List (ℕ × ℕ),
    (∀ de ∈ l, de.1 ≠ 0) → Rep (rowvecList l) (psProd l)
  | [], _ => by simpa [rowvecList, psProd] using rep_c 1
  | (d,e)::l, hl => by
      have hd : d ≠ 0 := hl (d,e) (by simp)
      have hl' : ∀ de ∈ l, de.1 ≠ 0 := fun de hd' => hl de (List.mem_cons_of_mem _ hd')
      simpa [rowvecList, psProd] using
        rep_mul (rep_pow (rep_e d hd) e) (rep_prod l hl')

private lemma rep_row (i : Fin 6) : Rep (rowvec i) (rowPS i) :=
  rep_prod (factors i) (factors_ne i)

/-- The six coefficient vectors of the rows, through `q^48`. -/
private def rowLit (i : Fin 6) : List ℤ :=
  ![[1, -2, -16, 30, 108, -178, -388, 496, 739, -592, -516, 858, -240, -5682, -1360, 13334, 4613, 3180, 13720, -30946, -68976, -53414, 40648, 110842, 149933, 409742, 122144, -725628, -963816, -1002610, -675056, 920086, 3962226, 5690264, 2516232, -2524466, -8835456, -18718416, -18709828, 2222554, 25947968, 46358882, 59453352, 35175614, -38392788, -137047506, -162234556, -117050328, -20172941],
    [1, -6, 4, 34, -40, -70, -32, 216, 511, -536, -804, -1066, 384, 4810, 1676, 1250, -10699, -14932, 1516, 4754, 51852, 30886, 924, -75098, -179927, -52270, 38300, 390660, 385060, 185426, -408616, -1160374, -833670, -533440, 2009480, 2348610, 2796300, -406776, -5626064, -5012914, -6897424, 6482918, 9328212, 16298506, 6888468, -16352470, -21594168, -40220616, 9643091],
    [1, -8, 20, 0, -78, 128, -124, 160, 55, -832, 1800, -2400, 1560, 1200, -6004, 14072, -19309, 16320, -4820, -27856, 69066, -100592, 120340, -80120, 2831, 126536, -341932, 453120, -573330, 648800, -431888, 210856, 567480, -1739920, 2953800, -4958192, 5659530, -5055120, 2752940, 4473928, -12913318, 22885640, -32267700, 33383120, -29782308, 12938064, 19013276, -54024480, 103721065],
    [1, -6, 4, 38, -64, -54, 108, 32, 247, -528, -100, 698, -1884, 2434, -528, 782, 5141, -12756, 8044, -18002, 528, 39118, -24472, 71418, -50955, -16374, -59284, -189756, 165440, -6238, 447264, 84326, 201990, -503920, -980456, -134618, -1602312, 2903472, -294020, 4369938, 671332, -5405970, 2733540, -15136426, 8652204, -6146798, 14346068, 15024720, -10141077],
    [1, -2, -16, 26, 116, -114, -496, 40, 1259, 1288, -1140, -3722, -3412, -1274, 8556, 21722, 13813, -15636, -57624, -81758, -45492, 87458, 318652, 363126, 31569, -525674, -1149344, -1262396, -203972, 2131438, 4360184, 4073034, 349110, -6538104, -13700440, -13801078, -1152460, 19518600, 37207328, 38295654, 9292492, -46046886, -99193768, -98326062, -25321404, 94879862, 218757608, 235540368, 76787867],
    [1, 0, -20, -8, 170, 152, -740, -1200, 1279, 4720, 2616, -7000, -16008, -13688, 11060, 62000, 86435, 2624, -174860, -319960, -256110, 178120, 957612, 1488160, 694375, -1648000, -4281460, -5131008, -1650410, 7099880, 16708592, 17564720, 2426904, -25889056, -53652520, -55983864, -7750830, 82963392, 160333012, 155312720, 25517306, -210246400, -427742796, -423672488, -75839460, 497947112, 988529700, 1015824192, 275618921]] i

private lemma rowvec_eq_zero : rowvec 0 = rowLit 0 := by decide +kernel
private lemma rowvec_eq_one : rowvec 1 = rowLit 1 := by decide +kernel
private lemma rowvec_eq_two : rowvec 2 = rowLit 2 := by decide +kernel
private lemma rowvec_eq_three : rowvec 3 = rowLit 3 := by decide +kernel
private lemma rowvec_eq_four : rowvec 4 = rowLit 4 := by decide +kernel
private lemma rowvec_eq_five : rowvec 5 = rowLit 5 := by decide +kernel
private lemma rowvec_eq (i : Fin 6) : rowvec i = rowLit i := by
  fin_cases i
  · exact rowvec_eq_zero
  · exact rowvec_eq_one
  · exact rowvec_eq_two
  · exact rowvec_eq_three
  · exact rowvec_eq_four
  · exact rowvec_eq_five

private lemma rep_rowLit (i : Fin 6) : Rep (rowLit i) (rowPS i) := by
  rw [← rowvec_eq i]
  exact rep_row i

private def RHS : PowerSeries ℂ := ∑ i : Fin 6, ((w i:ℂ) • rowPS i)

private lemma small_coeff (n : ℕ) (hn : n ≤ 48) :
    RHS.coeff n=0 := by
  have hcoeff : ∀ i : Fin 6, (rowPS i).coeff n = ((rowLit i)[n]?.getD 0 : ℂ) := by
    intro i
    have h := rep_rowLit i n hn
    unfold Rep at h
    simpa [atv] using h.symm
  have hsumZ : (∑ i : Fin 6, w i * ((rowLit i)[n]?.getD 0)) = 0 := by
    interval_cases n <;> decide +kernel
  have hsum : (∑ i : Fin 6, (w i:ℂ) * ((rowLit i)[n]?.getD 0 : ℂ)) = 0 := by
    have h := congrArg (fun z : ℤ => (z:ℂ)) hsumZ
    push_cast at h
    simpa using h
  have hcoeff_sum : RHS.coeff n = ∑ i : Fin 6, (w i:ℂ) * (rowPS i).coeff n := by
    rw [RHS, Fin.sum_univ_six]
    simp only [map_add, PowerSeries.coeff_smul, smul_eq_mul, Fin.sum_univ_six]
  rw [hcoeff_sum]
  calc (∑ i : Fin 6, (w i:ℂ) * (rowPS i).coeff n)
      = ∑ i : Fin 6, (w i:ℂ) * ((rowLit i)[n]?.getD 0 : ℂ) := by
          apply Finset.sum_congr rfl; intro i hi; rw [hcoeff i]
    _ = 0 := hsum

private lemma HPS_constant : HPS.coeff 0=1 := by
  simp [HPS,Eps,PowerSeries.coeff_zero_eq_constantCoeff_apply,constantCoeff_qPochInfPS]

private lemma bound60 : SturmBound 60 4=48 := by
  decide +kernel

private theorem etaIdentity (z : ℍ) :
    ∑ i : Fin 6, (w i:ℂ)*etaQuotient 60 (exps i) (z:ℂ) = 0 := by
  classical
  choose F hF using fun i : Fin 6 =>
    etaQuotientModularCriterion 60 (exps i) 4 (criterion i)
  obtain ⟨H,hH⟩ := etaQuotientModularCriterion 60 hexp 32 hcriterion
  let G : ModularForm (Gamma0Real 60) 4 := ∑ i : Fin 6, (w i:ℂ) • F i
  let Q := ModularForm.qExpansionAddHom (Γ := Gamma0Real 60)
    (by norm_num : (0:ℝ)<1) (gamma0_one_mem_strictPeriods 60) 4
  have hp := gamma0_one_mem_strictPeriods 60
  have hHp : UpperHalfPlane.qExpansion 1 H=(PowerSeries.X:PowerSeries ℂ)^40*HPS := by
    ext n
    symm
    refine ModularFormClass.qExpansion_coeff_unique (f := H)
      (c := fun m => ((PowerSeries.X:PowerSeries ℂ)^40*HPS).coeff m)
      (by norm_num : (0:ℝ)<1) hp ?_ n
    intro t
    rw [hH t,H_value]
    simpa only [Realizes,smul_eq_mul,qp] using
      real_mul (real_X (qp (t:ℂ)) 40) (real_H _ (qp_norm t))
  have hrow (i : Fin 6) :
      UpperHalfPlane.qExpansion 1 (F i)*UpperHalfPlane.qExpansion 1 H=
        (PowerSeries.X:PowerSeries ℂ)^40*rowPS i := by
    rw [← ModularForm.qExpansion_mul (by norm_num : (0:ℝ)<1) hp]
    ext n
    symm
    refine ModularFormClass.qExpansion_coeff_unique (f := (F i).mul H)
      (c := fun m => ((PowerSeries.X:PowerSeries ℂ)^40*rowPS i).coeff m)
      (by norm_num : (0:ℝ)<1) hp ?_ n
    intro t
    change HasSum _ (F i t*H t)
    rw [hF i t,hH t,row_value]
    simpa only [Realizes,smul_eq_mul,qp] using
      real_mul (real_X (qp (t:ℂ)) 40) (real_row i _ (qp_norm t))
  have hGexp : UpperHalfPlane.qExpansion 1 G =
      ∑ i : Fin 6, (w i:ℂ) • UpperHalfPlane.qExpansion 1 (F i) := by
    change Q G = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact ModularForm.qExpansion_smul (by norm_num : (0:ℝ)<1) hp _ (F i)
  have hG : UpperHalfPlane.qExpansion 1 G*UpperHalfPlane.qExpansion 1 H=
      (PowerSeries.X:PowerSeries ℂ)^40*RHS := by
    rw [hGexp,Finset.sum_mul]
    have hh : (∑ i : Fin 6, ((w i:ℂ) • UpperHalfPlane.qExpansion 1 (F i))*
        UpperHalfPlane.qExpansion 1 H)=
          (PowerSeries.X:PowerSeries ℂ)^40*RHS := by
      rw [RHS,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [smul_mul_assoc,hrow i,mul_smul_comm]
    rw [hh]
  rw [hHp] at hG
  have heq : (PowerSeries.X:PowerSeries ℂ)^40*(UpperHalfPlane.qExpansion 1 G*HPS)=
      PowerSeries.X^40*RHS := by
    calc
      _ = UpperHalfPlane.qExpansion 1 G*(PowerSeries.X^40*HPS) := by ring
      _ = _ := hG
  have hcancel := mul_left_cancel₀ (pow_ne_zero 40 PowerSeries.X_ne_zero) heq
  have hoH : HPS.order=0 := by
    apply le_antisymm _ bot_le
    exact PowerSeries.order_le 0 (by rw [HPS_constant]; norm_num)
  have ho : (UpperHalfPlane.qExpansion 1 G).order=RHS.order := by
    rw [← hcancel,PowerSeries.order_mul,hoH,add_zero]
  have hz : (49:ℕ∞)≤RHS.order :=
    PowerSeries.nat_le_order _ 49 (fun n hn => small_coeff n (by omega))
  have hzero : G=0 := by
    apply sturm_theorem 60 4 (by decide)
    intro n hn
    rw [bound60] at hn
    change (UpperHalfPlane.qExpansion 1 G).coeff n=0
    apply PowerSeries.coeff_of_lt_order
    rw [ho]
    exact lt_of_lt_of_le (by exact_mod_cast (show n<49 by omega)) hz
  have he := congrArg (fun g : ModularForm (Gamma0Real 60) 4 => g z) hzero
  let evalZ : ModularForm (Gamma0Real 60) 4 →+ ℂ :=
    { toFun := fun f => f z
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hsumZ : (∑ i : Fin 6, (w i:ℂ) • F i :
      ModularForm (Gamma0Real 60) 4) z =
      ∑ i : Fin 6, (w i:ℂ)*etaQuotient 60 (exps i) (z:ℂ) := by
    change evalZ (∑ i : Fin 6, (w i:ℂ) • F i) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    change (w i:ℂ)*F i z = _
    rw [hF i z]
  change (∑ i : Fin 6, (w i:ℂ) • F i : ModularForm (Gamma0Real 60) 4) z = 0 at he
  rw [hsumZ] at he
  exact he

private theorem disk_identity (q : ℂ) (hq : ‖q‖<1) (hq0 : q ≠ 0) :
    rowVal 0 q + 5*rowVal 1 q - rowVal 2 q - 3*rowVal 3 q - 3*rowVal 4 q + rowVal 5 q = 0 := by
  let z : ℍ := ⟨Function.Periodic.invQParam 1 q,
    Function.Periodic.im_invQParam_pos_of_norm_lt_one (by norm_num) hq hq0⟩
  have hz : qp (z:ℂ)=q := Function.Periodic.qParam_right_inv (by norm_num) hq0
  have h2 := congrArg (fun t : ℂ => t*etaQuotient 60 hexp (z:ℂ)) (etaIdentity z)
  simp only [zero_mul, Finset.sum_mul, mul_assoc, row_value, hz] at h2
  rw [Fin.sum_univ_six, show w 0 = 1 from rfl, show w 1 = 5 from rfl,
    show w 2 = -1 from rfl, show w 3 = -3 from rfl, show w 4 = -3 from rfl,
    show w 5 = 1 from rfl] at h2
  push_cast at h2
  have he : q^40*(rowVal 0 q + 5*rowVal 1 q - rowVal 2 q - 3*rowVal 3 q - 3*rowVal 4 q + rowVal 5 q)=0 := by
    linear_combination h2
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 40 hq0)

private lemma euler_real {x : ℝ} (hx : |x|<1) :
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

private def Eprod (q : ℝ) : List (ℕ × ℕ) → ℝ
  | [] => 1
  | (d,e)::l => (E (q^d))^e * Eprod q l

private lemma valProd_eq_Eprod (q : ℝ) (h0 : 0<q) (h1 : q<1) : ∀ l : List (ℕ × ℕ),
    (∀ de ∈ l, de.1 ≠ 0) → valProd (q:ℂ) l = (Eprod q l : ℂ)
  | [], _ => by simp [valProd, Eprod]
  | (d,e)::l, hl => by
      have hd : d ≠ 0 := hl (d,e) (by simp)
      have hl' : ∀ de ∈ l, de.1 ≠ 0 := fun de hd' => hl de (List.mem_cons_of_mem _ hd')
      have hdE : eulerDisk643 ((q:ℂ)^d)=(E (q^d):ℂ) := by
        simpa only [Complex.ofReal_pow] using
          euler_real (RNotes.PartI.Chapter02.Euler251Products.pow_abs_lt q h0 h1 d hd)
      rw [valProd, Eprod, hdE, valProd_eq_Eprod q h0 h1 l hl']
      push_cast
      ring

/-- The cleared real Euler-product identity used in the multiplier. -/
theorem degree3_euler (q : ℝ) (h0 : 0<q) (h1 : q<1) :
    (E q)^2*(E (q^2))^15*(E (q^3))^2*(E (q^4))^2*(E (q^5))^6*(E (q^6))^15*(E (q^10))^5*(E (q^12))^2*(E (q^15))^6*(E (q^20))^6*(E (q^30))^5*(E (q^60))^6 +
    5*((E q)^6*(E (q^2))^5*(E (q^3))^6*(E (q^4))^6*(E (q^5))^2*(E (q^6))^5*(E (q^10))^15*(E (q^12))^6*(E (q^15))^2*(E (q^20))^2*(E (q^30))^15*(E (q^60))^2) -
    (E q)^8*(E (q^4))^8*(E (q^6))^20*(E (q^10))^20*(E (q^15))^8*(E (q^60))^8 -
    3*((E q)^6*(E (q^2))^5*(E (q^3))^2*(E (q^4))^6*(E (q^5))^2*(E (q^6))^15*(E (q^10))^15*(E (q^12))^2*(E (q^15))^6*(E (q^20))^2*(E (q^30))^5*(E (q^60))^6) -
    3*((E q)^2*(E (q^2))^15*(E (q^3))^6*(E (q^4))^2*(E (q^5))^6*(E (q^6))^5*(E (q^10))^5*(E (q^12))^6*(E (q^15))^2*(E (q^20))^6*(E (q^30))^15*(E (q^60))^2) +
    (E (q^2))^20*(E (q^3))^8*(E (q^5))^8*(E (q^12))^8*(E (q^20))^8*(E (q^30))^20 = 0 := by
  have hq : ‖(q:ℂ)‖<1 := by
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos h0] using h1
  have hq0 : (q:ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have h := disk_identity (q:ℂ) hq hq0
  rw [rowVal_zero (q:ℂ), rowVal_one (q:ℂ), rowVal_two (q:ℂ), rowVal_three (q:ℂ),
    rowVal_four (q:ℂ), rowVal_five (q:ℂ)] at h
  have hd (d : ℕ) (hd : d ≠ 0) : eulerDisk643 ((q:ℂ)^d)=(E (q^d):ℂ) := by
    rw [← Complex.ofReal_pow]
    exact eulerDisk_eq_E (q^d) (by
      rw [abs_of_pos (pow_pos h0 d)]
      exact pow_lt_one₀ h0.le h1 hd)
  have hqE : eulerDisk643 (q:ℂ) = (E q:ℂ) :=
    eulerDisk_eq_E q (by simpa [abs_of_pos h0] using h1)
  simp only [pow_one] at h ⊢
  rw [hqE, hd 2 (by decide), hd 3 (by decide), hd 4 (by decide), hd 5 (by decide),
    hd 6 (by decide), hd 10 (by decide), hd 12 (by decide), hd 15 (by decide),
    hd 20 (by decide), hd 30 (by decide), hd 60 (by decide)] at h
  exact_mod_cast h

end
end RNotes.P2M.PartI.Theorem342Aux


