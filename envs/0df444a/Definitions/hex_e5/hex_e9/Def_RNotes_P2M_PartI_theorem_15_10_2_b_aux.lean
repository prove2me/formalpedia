-- Prove2me | Definitions.hex_e5.hex_e9.Def_RNotes_P2M_PartI_theorem_15_10_2_b_aux
-- name    : RNotes_P2M_PartI_theorem_15_10_2_b_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T09:13:40.387316+00:00
-- url     : https://prove2.me/theorems/e5e9c9bb-f319-52cd-b9c0-2f3bc1656503
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_15_10_2_b_aux
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_15_10_2_b_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 87 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_15_10_2_b_aux of the rnote repository at d8d674d3.

import Definitions.hex_d7.hex_68.Def_RNotes_PartI_Chapter15_Entry_15_8_1_Modular_r3
import Definitions.hex_64.hex_7d.Def_RNotes_PartI_Chapter15_Entry_15_8_1_r3
import Definitions.hex_9a.hex_7e.Def_RNotes_PartI_Chapter02_ProductDerivative
import Definitions.hex_9d.hex_08.Def_RNotes_PartI_Chapter02_T1RRAnalytic
import Definitions.hex_0a.hex_4e.Def_RNotes_PartIII_Chapter06_EtaQuotientModularity
import Definitions.hex_54.hex_5d.Def_RamanujanLostNotebook_PartI_ch15_ch15Elliptic
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_c9.hex_9e.Def_RamanujanLostNotebook_PartI_ch15_ch15V6
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

noncomputable section
open Complex Filter Matrix Matrix.SpecialLinearGroup
open UpperHalfPlane hiding I
open scoped Topology BigOperators MatrixGroups ModularForm Manifold
open RNotes.PartIII.Chapter06
open RNotes.PartIII.Chapter06.EtaQuotientModularity
open RNotes.PartI.Chapter02.ProductDerivative
open RNotes.PartI.Chapter15.Entry1581Modular
open RNotes.PartI.Chapter15.Entry_15_8_1
open RNotes.PartIII.Chapter06.Entry_6_4_3_Period

namespace RamanujanLostNotebook.PartI

lemma test_import_1510 : (1:ℝ) = 1 := rfl

end RamanujanLostNotebook.PartI


/-! Level-six weight-two form `D = (-S1 + S2 - S3 + S6)/4`. -/

def S1 : ℍ → ℂ := scaledE2 1 (by decide)
def S2 : ℍ → ℂ := scaledE2 2 (by decide)
def S3 : ℍ → ℂ := scaledE2 3 (by decide)
def S6 : ℍ → ℂ := scaledE2 6 (by decide)

def Dfun6 (z : ℍ) : ℂ := (-S1 z + S2 z - S3 z + S6 z)/4

lemma scaled_at_level6 (e : ℕ) (he : 0 < e) (hed : e ∣ 6)
    (γ : SL(2,ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 6) (z : ℍ) :
    (scaledE2 e he ∣[(2:ℤ)] γ) z = scaledE2 e he z - anomaly γ z := by
  have h6 : (6:ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (CongruenceSubgroup.Gamma0_mem.1 hγ)
  have hd : (e:ℤ) ∣ γ 1 0 := dvd_trans (by exact_mod_cast hed) h6
  obtain ⟨c,hc⟩ := hd
  have hdet : γ 0 0*γ 1 1-γ 0 1*γ 1 0=1 := by
    simpa only [Matrix.det_fin_two] using γ.property
  let γ' : SL(2,ℤ) := ⟨!![γ 0 0,(e:ℤ)*γ 0 1;c,γ 1 1],by
    rw [Matrix.det_fin_two_of]
    rw [hc] at hdet
    linear_combination hdet⟩
  have h := factor_transform_easy e he γ γ' (e:ℤ) 1 0
    (by exact_mod_cast he) (by norm_num) (by ring)
    (by change γ 0 0*(e:ℤ)=(e:ℤ)*γ 0 0; ring)
    (by change c*(e:ℤ)=γ 1 0; rw [hc]; ring)
    (by change γ 0 0*0+((e:ℤ)*γ 0 1)*1=(e:ℤ)*γ 0 1; ring)
    (by change c*0+γ 1 1*1=γ 1 1; ring) z
  simpa [scaledE2,scaleH] using h

lemma Dfun6_holo : MDiff Dfun6 := by
  have h1 : MDiff S1 := scaledE2_holo 1 (by decide)
  have h2 : MDiff S2 := scaledE2_holo 2 (by decide)
  have h3 : MDiff S3 := scaledE2_holo 3 (by decide)
  have h6 : MDiff S6 := scaledE2_holo 6 (by decide)
  have hh : MDiff (-S1 + S2 - S3 + S6) := ((h1.neg.add h2).sub h3).add h6
  have heq : Dfun6 = (fun _ : ℍ => (4:ℂ)⁻¹) * (-S1 + S2 - S3 + S6) := by
    funext z
    simp only [Dfun6,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.neg_apply]
    ring
  rw [heq]
  exact mdifferentiable_const.mul hh

lemma Dslash_point6 (γ : SL(2,ℤ)) (z : ℍ) :
    (Dfun6 ∣[(2:ℤ)] γ) z =
      ((-(S1 ∣[(2:ℤ)] γ)) z + (S2 ∣[(2:ℤ)] γ) z -
       (S3 ∣[(2:ℤ)] γ) z + (S6 ∣[(2:ℤ)] γ) z)/4 := by
  simp only [ModularForm.SL_slash_apply,Dfun6,Pi.neg_apply]
  ring

lemma neg_slash6 (f : ℍ → ℂ) (γ : SL(2,ℤ)) :
    (-f ∣[(2:ℤ)] γ) = -(f ∣[(2:ℤ)] γ) := by
  funext z
  simp [ModularForm.SL_slash_apply]

lemma Dfun6_slash :
    ∀ γ ∈ Gamma0Real 6, Dfun6 ∣[(2:ℤ)] γ = Dfun6 := by
  intro γ hγ
  rcases hγ with ⟨ell6,hg,rfl⟩
  funext z
  change (Dfun6 ∣[(2:ℤ)] ell6) z = Dfun6 z
  have e1 : (S1 ∣[(2:ℤ)] ell6) z = S1 z - anomaly ell6 z :=
    scaled_at_level6 1 (by decide) (by decide) ell6 hg z
  have e2 : (S2 ∣[(2:ℤ)] ell6) z = S2 z - anomaly ell6 z :=
    scaled_at_level6 2 (by decide) (by decide) ell6 hg z
  have e3 : (S3 ∣[(2:ℤ)] ell6) z = S3 z - anomaly ell6 z :=
    scaled_at_level6 3 (by decide) (by decide) ell6 hg z
  have e6 : (S6 ∣[(2:ℤ)] ell6) z = S6 z - anomaly ell6 z :=
    scaled_at_level6 6 (by decide) (by decide) ell6 hg z
  rw [Dslash_point6, neg_slash6, Pi.neg_apply, e1, e2, e3, e6]
  unfold Dfun6
  ring

lemma Dfun6_bdd {c : OnePoint ℝ} (hc : IsCusp c (Gamma0Real 6)) :
    c.IsBoundedAt Dfun6 2 := by
  have hle : Gamma0Real 6 ≤ 𝒮ℒ := by
    intro ell6 hg
    rcases hg with ⟨γ,hγ,rfl⟩
    exact ⟨γ,rfl⟩
  apply (OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono hle)).mpr
  intro γ hγ
  let E1 := fun z => (S1 ∣[(2:ℤ)] γ) z+anomaly γ z
  let E2 := fun z => (S2 ∣[(2:ℤ)] γ) z+anomaly γ z
  let E3 := fun z => (S3 ∣[(2:ℤ)] γ) z+anomaly γ z
  let E6 := fun z => (S6 ∣[(2:ℤ)] γ) z+anomaly γ z
  have h : Dfun6 ∣[(2:ℤ)] γ=(1/4:ℂ) • (-E1+E2-E3+E6) := by
    funext z
    rw [Dslash_point6]
    simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,E1,E2,E3,E6,Pi.neg_apply]
    ring
  rw [h]
  have h1 : BoundedAtFilter atImInfty E1 := corrected_scaled_bdd 1 (by decide) γ
  have h2 : BoundedAtFilter atImInfty E2 := corrected_scaled_bdd 2 (by decide) γ
  have h3 : BoundedAtFilter atImInfty E3 := corrected_scaled_bdd 3 (by decide) γ
  have h6 : BoundedAtFilter atImInfty E6 := corrected_scaled_bdd 6 (by decide) γ
  have hh : BoundedAtFilter atImInfty (-E1+E2-E3+E6) :=
    ((h1.neg.add h2).sub h3).add h6
  exact BoundedAtFilter.smul _ hh

def Dform6 : ModularForm (Gamma0Real 6) 2 where
  toSlashInvariantForm := {toFun := Dfun6, slash_action_eq' := Dfun6_slash}
  holo' := Dfun6_holo
  bdd_at_cusps' := fun hc => Dfun6_bdd hc
def exps6 (j : Fin 3) (d : ℕ) : ℤ :=
  if j = 1 then 2 else if d % 2 = 1 then (if j = 0 then 8 else -4) else (if j = 0 then -4 else 8)

lemma div6 : (6:ℕ).divisors = {1,2,3,6} := by decide

theorem criterion6 (j : Fin 3) : EtaQuotientCriterion 6 (exps6 j) 4 := by
  refine ⟨by decide,by decide,?_,⟨2,by norm_num⟩,?_,?_,?_,?_⟩
  · apply (etaQuotientWeight_eq_iff 6 (exps6 j) 4).2
    rw [div6]
    fin_cases j <;> decide +kernel
  · unfold etaInfinityNumerator
    rw [div6]
    fin_cases j <;> decide +kernel
  · unfold etaZeroNumerator
    rw [div6]
    fin_cases j <;> decide +kernel
  · fin_cases j
    · refine ⟨9/16, ?_⟩
      unfold etaCharacterArgument
      rw [div6]
      norm_num [exps6,Finset.prod_insert,_root_.zpow_neg,zpow_ofNat,zpow_negSucc]
    · refine ⟨36, ?_⟩
      unfold etaCharacterArgument
      rw [div6]
      norm_num [exps6,Finset.prod_insert,_root_.zpow_neg,zpow_ofNat,zpow_negSucc]
    · refine ⟨2304, ?_⟩
      unfold etaCharacterArgument
      rw [div6]
      norm_num [exps6,Finset.prod_insert,_root_.zpow_neg,zpow_ofNat,zpow_negSucc]
  · intro c hc
    rw [div6] at hc
    simp only [Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl <;> fin_cases j <;>
      norm_num [etaQuotientCuspOrder,etaQuotientCuspWidth,div6,exps6,
        Finset.sum_insert] <;> decide +kernel

/-! Value of the level-six eta quotients at the nome. -/



def Rval6 (j : Fin 3) (q : ℂ) : ℂ :=
  q^j.val * ∏ d ∈ (6:ℕ).divisors, (eulerDisk643 (q^d))^(exps6 j d)

lemma mul_zpow_of_ne_zero {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (n : ℤ) :
    (a*b)^n = a^n * b^n := mul_zpow a b n

lemma Rfun6_eq (j : Fin 3) (z : ℍ) :
    etaQuotient 6 (exps6 j) (z:ℂ) = Rval6 j (qp (z:ℂ)) := by
  have hp : phase (z:ℂ) ≠ 0 := by
    unfold phase; exact Complex.exp_ne_zero _
  have hsplit : etaQuotient 6 (exps6 j) (z:ℂ) =
      (∏ d ∈ (6:ℕ).divisors, phase (z:ℂ) ^ ((d:ℤ) * exps6 j d)) *
        ∏ d ∈ (6:ℕ).divisors, eulerDisk643 (qp (z:ℂ) ^ d) ^ exps6 j d := by
    unfold etaQuotient
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun d hd => ?_
    rw [eta_scale, mul_zpow, _root_.zpow_mul, zpow_natCast]
  have hphase : ∏ d ∈ (6:ℕ).divisors, phase (z:ℂ) ^ ((d:ℤ) * exps6 j d)
      = qp (z:ℂ) ^ j.val := by
    rw [div6,
      Finset.prod_insert (show (1:ℕ) ∉ ({2,3,6} : Finset ℕ) by decide),
      Finset.prod_insert (show (2:ℕ) ∉ ({3,6} : Finset ℕ) by decide),
      Finset.prod_insert (show (3:ℕ) ∉ ({6} : Finset ℕ) by decide),
      Finset.prod_singleton,
      ← zpow_add₀ hp, ← zpow_add₀ hp, ← zpow_add₀ hp,
      ← phase24, ← pow_mul, ← zpow_natCast]
    congr 1
    fin_cases j <;> decide
  rw [hsplit, hphase]
  unfold Rval6
  rfl

/-! Power series for the level-six forms. -/

def DPS6 : PowerSeries ℂ :=
  (1/4:ℂ) • (-E2ps 1 + PowerSeries.C 2*E2ps 2 - PowerSeries.C 3*E2ps 3 + PowerSeries.C 6*E2ps 6)

def C6 : PowerSeries ℂ := Eps 1 * Eps 2 * Eps 3 * Eps 6

def HPS6 : PowerSeries ℂ := C6^4

def rowPS6 (j : Fin 3) : PowerSeries ℂ :=
  match j with
  | 0 => (Eps 1 * Eps 3)^12
  | 1 => PowerSeries.X * C6^6
  | 2 => PowerSeries.X^2 * (Eps 2 * Eps 6)^12

def w6 (j : Fin 3) : ℤ := ![1,20,64] j

def RHS6 : PowerSeries ℂ := rowPS6 0 + PowerSeries.C 20 * rowPS6 1 + PowerSeries.C 64 * rowPS6 2

lemma real_D6 (z : ℍ) : Realizes DPS6 (qp (z:ℂ)) (Dfun6 z) := by
  have h1 := real_E2 1 (by decide) z
  have h2 := real_E2 2 (by decide) z
  have h3 := real_E2 3 (by decide) z
  have h6 := real_E2 6 (by decide) z
  unfold Realizes at *
  have h := (((h1.neg.add (h2.mul_left (2:ℂ))).sub (h3.mul_left (3:ℂ))).add
    (h6.mul_left (6:ℂ))).mul_left (1/4:ℂ)
  have he : (1/4:ℂ)*(-EisensteinSeries.E2 (scaleH 1 (by decide) z) +
      2*EisensteinSeries.E2 (scaleH 2 (by decide) z) -
      3*EisensteinSeries.E2 (scaleH 3 (by decide) z) +
      6*EisensteinSeries.E2 (scaleH 6 (by decide) z)) = Dfun6 z := by
    unfold Dfun6 S1 S2 S3 S6 scaledE2
    norm_num <;> ring
  rw [← he]
  refine h.congr_fun ?_
  intro n
  simp only [DPS6,PowerSeries.coeff_smul,map_add,map_sub,smul_eq_mul]
  simp [PowerSeries.coeff_C_mul] <;> ring

def hexp6 (_ : ℕ) : ℤ := 4

def Hval6 (q : ℂ) : ℂ := ∏ d ∈ (6:ℕ).divisors, (eulerDisk643 (q^d))^4

lemma Hfun6_eq (z : ℍ) :
    etaQuotient 6 hexp6 (z:ℂ) = (qp (z:ℂ))^2 * Hval6 (qp (z:ℂ)) := by
  unfold Hval6 etaQuotient
  rw [div6]
  norm_num [Finset.prod_insert,hexp6,zpow_natCast,eta_scale,← phase24]
  <;> ring

def rowVal6 (j : Fin 3) (q : ℂ) : ℂ :=
  match j with
  | 0 => (eulerDisk643 q * eulerDisk643 (q^3))^12
  | 1 => q * (eulerDisk643 q * eulerDisk643 (q^2) * eulerDisk643 (q^3) * eulerDisk643 (q^6))^6
  | 2 => q^2 * (eulerDisk643 (q^2) * eulerDisk643 (q^6))^12

lemma real_row6 (j : Fin 3) (q : ℂ) (hq : ‖q‖<1) :
    Realizes (rowPS6 j) q (rowVal6 j q) := by
  have h1 := real_eps 1 (by decide) q hq
  have h2 := real_eps 2 (by decide) q hq
  have h3 := real_eps 3 (by decide) q hq
  have h6 := real_eps 6 (by decide) q hq
  fin_cases j
  · unfold rowPS6 rowVal6
    have h := real_pow (real_mul h1 h3) 12
    simpa only [pow_one] using h
  · unfold rowPS6 rowVal6 C6
    have h := real_mul (real_X q 1)
      (real_pow (real_mul (real_mul (real_mul h1 h2) h3) h6) 6)
    simpa only [pow_one] using h
  · unfold rowPS6 rowVal6
    have h := real_mul (real_X q 2) (real_pow (real_mul h2 h6) 12)
    simpa only [pow_one] using h

lemma Rval6_mul_Hval6 (j : Fin 3) (q : ℂ) (hq : ‖q‖<1) :
    Rval6 j q * Hval6 q = rowVal6 j q := by
  have hqpow : ∀ d ∈ (6:ℕ).divisors, ‖q^d‖ < 1 := fun d hd => by
    rw [norm_pow]
    refine pow_lt_one₀ (norm_nonneg _) hq ?_
    have := Nat.pos_of_mem_divisors hd
    omega
  have hd : ∀ d ∈ (6:ℕ).divisors, eulerDisk643 (q^d) ≠ 0 :=
    fun d hd => eulerDisk_ne_zero643 (hqpow d hd)
  have h1 : eulerDisk643 q ≠ 0 := by simpa using hd 1 (by decide)
  have h2 : eulerDisk643 (q^2) ≠ 0 := by simpa using hd 2 (by decide)
  have h3 : eulerDisk643 (q^3) ≠ 0 := by simpa using hd 3 (by decide)
  have h6 : eulerDisk643 (q^6) ≠ 0 := by simpa using hd 6 (by decide)
  unfold Rval6 Hval6 rowVal6
  rw [div6]
  fin_cases j <;> norm_num [exps6, hexp6] <;> field_simp [h1, h2, h3, h6]

/-! Coefficient certificate for the level-six identity. -/

def hvec6 : List ℤ := vpow (vmul (vmul (vmul (ve 1) (ve 2)) (ve 3)) (ve 6)) 4

def rowvec6 (j : Fin 3) : List ℤ :=
  match j with
  | 0 => vpow (vmul (ve 1) (ve 3)) 12
  | 1 => vmul (vx 1) (vpow (vmul (vmul (vmul (ve 1) (ve 2)) (ve 3)) (ve 6)) 6)
  | 2 => vmul (vx 2) (vpow (vmul (ve 2) (ve 6)) 12)

def dvec6 : List ℤ := [1,6,6,42,6,36,42,48,6]

def lhsvec6 : List ℤ := vmul (vmul dvec6 dvec6) hvec6

def rhsvec6 : List ℤ :=
  vadd (vadd (rowvec6 0) (vmul (vc 20) (rowvec6 1))) (vmul (vc 64) (rowvec6 2))

theorem certificate6 : lhsvec6 = rhsvec6 := by
  have hh : hvec6 = [1, -4, -2, 20, 5, -36, -76, 60, 230] := by decide +kernel
  have h0 : rowvec6 0 = [1, -12, 54, -100, 45, -108, 692, -108, -2970] := by decide +kernel
  have h1 : rowvec6 1 = [0, 1, -6, 3, 40, -39, -132, 9, 504] := by decide +kernel
  have h2 : rowvec6 2 = [0, 0, 1, 0, -12, 0, 54, 0, -100] := by decide +kernel
  unfold lhsvec6 rhsvec6
  rw [hh,h0,h1,h2]
  decide +kernel

lemma rep_d6 : Rep dvec6 DPS6 := by
  intro n hn
  interval_cases n <;>
    norm_num [dvec6,atv,DPS6,E2ps,Ecoeff,PowerSeries.coeff_smul,
      PowerSeries.coeff_mk,PowerSeries.coeff_C_mul,
      ArithmeticFunction.sigma_one_apply,
      show (1:ℕ).divisors={1} by decide,
      show (2:ℕ).divisors={1,2} by decide,
      show (3:ℕ).divisors={1,3} by decide,
      show (4:ℕ).divisors={1,2,4} by decide,
      show (6:ℕ).divisors={1,2,3,6} by decide,
      show (8:ℕ).divisors={1,2,4,8} by decide,
      Finset.sum_insert]

lemma rep_h6 : Rep hvec6 HPS6 :=
  rep_pow (rep_mul (rep_mul (rep_mul (rep_e 1 (by decide)) (rep_e 2 (by decide)))
    (rep_e 3 (by decide))) (rep_e 6 (by decide))) 4

lemma rep_row6 (j : Fin 3) : Rep (rowvec6 j) (rowPS6 j) := by
  fin_cases j
  · exact rep_pow (rep_mul (rep_e 1 (by decide)) (rep_e 3 (by decide))) 12
  · exact rep_mul (by simpa only [pow_one] using rep_x 1)
      (rep_pow (rep_mul (rep_mul (rep_mul (rep_e 1 (by decide)) (rep_e 2 (by decide)))
        (rep_e 3 (by decide))) (rep_e 6 (by decide))) 6)
  · exact rep_mul (by simpa only [pow_one] using rep_x 2)
      (rep_pow (rep_mul (rep_e 2 (by decide)) (rep_e 6 (by decide))) 12)

lemma rep_lhs6 : Rep lhsvec6 (DPS6*DPS6*HPS6) :=
  rep_mul (rep_mul rep_d6 rep_d6) rep_h6

lemma rep_rhs6 : Rep rhsvec6 RHS6 := by
  have h := rep_add (rep_add (rep_row6 0) (rep_mul (rep_c 20) (rep_row6 1)))
    (rep_mul (rep_c 64) (rep_row6 2))
  simpa [rhsvec6, RHS6] using h

lemma small_coeff6 (n : ℕ) (hn : n ≤ 8) :
    (DPS6*DPS6*HPS6-RHS6).coeff n=0 := by
  have h := rep_lhs6 n hn
  rw [certificate6] at h
  rw [rep_rhs6 n hn] at h
  rw [map_sub,← h,sub_self]

/-! The level-six weight-eight denominator form. -/

theorem criterionH6 : EtaQuotientCriterion 6 hexp6 8 := by
  refine ⟨by decide,by decide,?_,⟨4,by norm_num⟩,?_,?_,⟨1296,?_⟩,?_⟩
  · apply (etaQuotientWeight_eq_iff 6 hexp6 8).2
    rw [div6]; norm_num [hexp6, Finset.sum_insert]
  · unfold etaInfinityNumerator
    rw [div6]; norm_num [hexp6, Finset.sum_insert]
  · unfold etaZeroNumerator
    rw [div6]; norm_num [hexp6, Finset.sum_insert]
  · unfold etaCharacterArgument
    rw [div6]; norm_num [hexp6, Finset.prod_insert, zpow_ofNat]
  · intro c hc
    rw [div6] at hc
    simp only [Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl <;>
      norm_num [etaQuotientCuspOrder,etaQuotientCuspWidth,div6,hexp6,Finset.sum_insert]

lemma real_HPS6 (q : ℂ) (hq : ‖q‖<1) : Realizes HPS6 q (Hval6 q) := by
  unfold HPS6 Hval6 C6
  rw [div6]
  norm_num [Finset.prod_insert]
  have h := real_pow (real_mul (real_mul (real_mul
    (real_eps 1 (by decide) q hq) (real_eps 2 (by decide) q hq))
    (real_eps 3 (by decide) q hq)) (real_eps 6 (by decide) q hq)) 4
  simpa only [mul_pow, pow_one, mul_assoc] using h

lemma row_value6 (j : Fin 3) (z : ℍ) :
    etaQuotient 6 (exps6 j) (z:ℂ)*etaQuotient 6 hexp6 (z:ℂ)=
      qp (z:ℂ)^2*rowVal6 j (qp (z:ℂ)) := by
  rw [Rfun6_eq j z, Hfun6_eq z]
  calc
    Rval6 j (qp (z:ℂ)) * (qp (z:ℂ)^2 * Hval6 (qp (z:ℂ)))
        = qp (z:ℂ)^2 * (Rval6 j (qp (z:ℂ)) * Hval6 (qp (z:ℂ))) := by ring
    _ = qp (z:ℂ)^2 * rowVal6 j (qp (z:ℂ)) := by
      rw [Rval6_mul_Hval6 j (qp (z:ℂ)) (qp_norm z)]

lemma HPS6_constant : HPS6.coeff 0=1 := by
  simp [HPS6,C6,Eps,PowerSeries.coeff_zero_eq_constantCoeff_apply,
    RNotesQseries.PartIV.Ch19.constantCoeff_qPochInfPS]

theorem differential_eta6 (z : ℍ) :
    Dfun6 z^2=∑ j : Fin 3, (w6 j:ℂ)*etaQuotient 6 (exps6 j) (z:ℂ) := by
  classical
  choose F hF using fun j : Fin 3 =>
    etaQuotientModularCriterion 6 (exps6 j) 4 (criterion6 j)
  obtain ⟨H,hH⟩ := etaQuotientModularCriterion 6 hexp6 8 criterionH6
  let S : ModularForm (Gamma0Real 6) 4 :=
    ModularForm.mcast (by norm_num : (2:ℤ)+2=4) (Dform6.mul Dform6)
  let G : ModularForm (Gamma0Real 6) 4 :=
    S-∑ j : Fin 3, (w6 j:ℂ) • F j
  let Q := ModularForm.qExpansionAddHom (Γ := Gamma0Real 6)
    (by norm_num : (0:ℝ)<1) (gamma0_one_mem_strictPeriods 6) 4
  have hp := gamma0_one_mem_strictPeriods 6
  have hD : UpperHalfPlane.qExpansion 1 Dform6=DPS6 := by
    ext n
    symm
    refine ModularFormClass.qExpansion_coeff_unique (f := Dform6)
      (c := fun m => DPS6.coeff m) (by norm_num : (0:ℝ)<1) hp ?_ n
    intro t
    have ht : Dform6 t = Dfun6 t := rfl
    rw [ht]
    simpa only [Realizes,smul_eq_mul,qp] using real_D6 t
  have hHp : UpperHalfPlane.qExpansion 1 H=(PowerSeries.X:PowerSeries ℂ)^2*HPS6 := by
    ext n
    symm
    refine ModularFormClass.qExpansion_coeff_unique (f := H)
      (c := fun m => ((PowerSeries.X:PowerSeries ℂ)^2*HPS6).coeff m)
      (by norm_num : (0:ℝ)<1) hp ?_ n
    intro t
    rw [hH t,Hfun6_eq]
    simpa only [Realizes,smul_eq_mul,qp] using
      real_mul (real_X (qp (t:ℂ)) 2) (real_HPS6 _ (qp_norm t))
  have hrow (j : Fin 3) :
      UpperHalfPlane.qExpansion 1 (F j)*UpperHalfPlane.qExpansion 1 H=
        (PowerSeries.X:PowerSeries ℂ)^2*rowPS6 j := by
    rw [← ModularForm.qExpansion_mul (by norm_num : (0:ℝ)<1) hp]
    ext n
    symm
    refine ModularFormClass.qExpansion_coeff_unique (f := (F j).mul H)
      (c := fun m => ((PowerSeries.X:PowerSeries ℂ)^2*rowPS6 j).coeff m)
      (by norm_num : (0:ℝ)<1) hp ?_ n
    intro t
    change HasSum _ (F j t*H t)
    rw [hF j t,hH t,row_value6]
    simpa only [Realizes,smul_eq_mul,qp] using
      real_mul (real_X (qp (t:ℂ)) 2) (real_row6 j (qp (t:ℂ)) (qp_norm t))
  have hsum : UpperHalfPlane.qExpansion 1 (∑ j : Fin 3, (w6 j:ℂ) • F j :
      ModularForm (Gamma0Real 6) 4)=∑ j : Fin 3, (w6 j:ℂ) • UpperHalfPlane.qExpansion 1 (F j) := by
    change Q (∑ j : Fin 3, (w6 j:ℂ) • F j)=_
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    exact ModularForm.qExpansion_smul (by norm_num : (0:ℝ)<1) hp _ (F j)
  have hS : UpperHalfPlane.qExpansion 1 S=DPS6*DPS6 := by
    change UpperHalfPlane.qExpansion 1 (Dform6.mul Dform6)=_
    rw [ModularForm.qExpansion_mul (by norm_num : (0:ℝ)<1) hp,hD]
  have hGexp : UpperHalfPlane.qExpansion 1 G =
      DPS6*DPS6-(∑ j : Fin 3, ((w6 j:ℂ) • UpperHalfPlane.qExpansion 1 (F j))) := by
    change Q (S-∑ j : Fin 3, (w6 j:ℂ) • F j)=_
    rw [map_sub]
    change UpperHalfPlane.qExpansion 1 S -
      UpperHalfPlane.qExpansion 1 (∑ j : Fin 3, (w6 j:ℂ) • F j :
        ModularForm (Gamma0Real 6) 4)=_
    rw [hS,hsum]
  have hG : UpperHalfPlane.qExpansion 1 G*UpperHalfPlane.qExpansion 1 H=
      (PowerSeries.X:PowerSeries ℂ)^2*(DPS6*DPS6*HPS6-RHS6) := by
    rw [hGexp,sub_mul,Finset.sum_mul]
    have hh : (∑ j : Fin 3, ((w6 j:ℂ) • UpperHalfPlane.qExpansion 1 (F j))*
        UpperHalfPlane.qExpansion 1 H)=
          (PowerSeries.X:PowerSeries ℂ)^2*RHS6 := by
      rw [Fin.sum_univ_three]
      have h0 : w6 0 = 1 := by decide
      have h1 : w6 1 = 20 := by decide
      have h2 : w6 2 = 64 := by decide
      rw [h0, h1, h2]
      simp only [Int.cast_one, Int.cast_ofNat, one_smul, one_mul, smul_mul_assoc,
        PowerSeries.smul_eq_C_mul, mul_assoc]
      rw [hrow 0, hrow 1, hrow 2]
      rw [RHS6]
      ring
    rw [hh,hHp]
    ring
  rw [hHp] at hG
  have heq : (PowerSeries.X:PowerSeries ℂ)^2*(UpperHalfPlane.qExpansion 1 G*HPS6)=
      PowerSeries.X^2*(DPS6*DPS6*HPS6-RHS6) := by
    calc
      _ = UpperHalfPlane.qExpansion 1 G*(PowerSeries.X^2*HPS6) := by ring
      _ = _ := hG
  have hcancel := mul_left_cancel₀ (pow_ne_zero 2 PowerSeries.X_ne_zero) heq
  have hoH : HPS6.order=0 := by
    apply le_antisymm _ bot_le
    exact PowerSeries.order_le 0 (by rw [HPS6_constant]; norm_num)
  have ho : (UpperHalfPlane.qExpansion 1 G).order=(DPS6*DPS6*HPS6-RHS6).order := by
    rw [← hcancel,PowerSeries.order_mul,hoH,add_zero]
  have hz : (9:ℕ∞)≤(DPS6*DPS6*HPS6-RHS6).order :=
    PowerSeries.nat_le_order _ 9 (fun n hn => small_coeff6 n (by omega))
  have hzero : G=0 := by
    apply sturm_theorem 6 4 (by decide)
    intro n hn
    have hb : SturmBound 6 4=4 := by
      have hpr : Nat.primeFactors 6 = {2,3} := by
        rw [show (6:ℕ)=2*3 by norm_num,
          Nat.primeFactors_mul (by norm_num) (by norm_num),
          Nat.Prime.primeFactors (by decide : Nat.Prime 2),
          Nat.Prime.primeFactors (by decide : Nat.Prime 3)] <;> rfl
      norm_num [SturmBound,Gamma0_index,gamma0Rad,hpr,Finset.prod_insert]
    rw [hb] at hn
    change (UpperHalfPlane.qExpansion 1 G).coeff n=0
    apply PowerSeries.coeff_of_lt_order
    rw [ho]
    exact lt_of_lt_of_le (by exact_mod_cast (show n<9 by omega)) hz
  have he := congrArg (fun ell6 : ModularForm (Gamma0Real 6) 4 => ell6 z) hzero
  let evalZ : ModularForm (Gamma0Real 6) 4 →+ ℂ :=
    { toFun := fun f => f z
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hsumZ : (∑ j : Fin 3, (w6 j:ℂ) • F j :
      ModularForm (Gamma0Real 6) 4) z =
      ∑ j : Fin 3, (w6 j:ℂ)*etaQuotient 6 (exps6 j) (z:ℂ) := by
    change evalZ (∑ j : Fin 3, (w6 j:ℂ) • F j) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    change (w6 j:ℂ)*F j z = _
    rw [hF j z]
  change Dfun6 z*Dfun6 z -
    (∑ j : Fin 3, (w6 j:ℂ) • F j : ModularForm (Gamma0Real 6) 4) z = 0 at he
  rw [hsumZ] at he
  simpa only [pow_two] using sub_eq_zero.mp he

/-! Real analysis for the level-six integral. -/

namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter15.Entry_15_8_1

def E6 (x : ℝ) : ℝ := RNotes.PartI.Chapter02.qPochR x x

lemma ch15F_eq_f (x : ℝ) : ch15F x = RNotes.PartI.Chapter15.f x := rfl

lemma ch15F_eq_E6 (x : ℝ) (hx : |x| < 1) : ch15F x = E6 x := by
  rw [ch15F_eq_f]
  exact RNotes.PartI.Chapter15.Entry_15_8_1.f_eq_real hx

lemma E6_pos (x : ℝ) (hx : |x| < 1) : 0 < E6 x :=
  RNotes.PartI.Chapter02.qPochR_pos x x hx hx

lemma ch15F_pos (x : ℝ) (hx : |x| < 1) : 0 < ch15F x := by
  rw [ch15F_eq_E6 x hx]
  exact E6_pos x hx

def P6 (t : ℝ) : ℝ := ch15F t * ch15F (t^2) * ch15F (t^3) * ch15F (t^6)

def v6 (t : ℝ) : ℝ := ch15V6 t

def L6 (d : ℕ) (t : ℝ) : ℝ :=
  t * (RNotes.PartI.Chapter02.ProductDerivative.movingLambertSum d d (t:ℂ)).re

def D6 (t : ℝ) : ℝ := 1 + 6*(L6 1 t - L6 2 t + L6 3 t - L6 6 t)

lemma abs_pow_lt_one {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (d : ℕ) (hd : 0 < d) :
    |t ^ d| < 1 := by
  rw [abs_pow]
  exact pow_lt_one₀ (abs_nonneg _) (by simpa [abs_of_pos ht] using ht1) (by omega)

lemma P6_pos {t : ℝ} (ht : 0 < t) (ht1 : t < 1) : 0 < P6 t := by
  have h1 := ch15F_pos t (by simpa [abs_of_pos ht] using ht1)
  have h2 := ch15F_pos (t^2) (abs_pow_lt_one ht ht1 2 (by norm_num))
  have h3 := ch15F_pos (t^3) (abs_pow_lt_one ht ht1 3 (by norm_num))
  have h6 := ch15F_pos (t^6) (abs_pow_lt_one ht ht1 6 (by norm_num))
  unfold P6
  exact mul_pos (mul_pos (mul_pos h1 h2) h3) h6

lemma v6_pos {t : ℝ} (ht : 0 < t) (ht1 : t < 1) : 0 < v6 t := by
  unfold v6 ch15V6
  have h1 := ch15F_pos t (by simpa [abs_of_pos ht] using ht1)
  have h2 := ch15F_pos (t^2) (abs_pow_lt_one ht ht1 2 (by norm_num))
  have h3 := ch15F_pos (t^3) (abs_pow_lt_one ht ht1 3 (by norm_num))
  have h6 := ch15F_pos (t^6) (abs_pow_lt_one ht ht1 6 (by norm_num))
  exact mul_pos ht (pow_pos (div_pos (mul_pos h2 h6) (mul_pos h1 h3)) 6)

lemma disk_cast_ch15F (x : ℝ) (hx : |x| < 1) :
    eulerDisk643 (x:ℂ) = (ch15F x : ℂ) := by
  rw [RNotes.PartI.Chapter15.Entry_15_8_1.disk_cast hx,
    RNotes.PartI.Chapter15.Entry_15_8_1.f_eq_real hx,
    ch15F_eq_E6 x hx]
  rfl

lemma Rval6_real (j : Fin 3) (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    Rval6 j (t:ℂ) = (t:ℂ)^j.val *
      ∏ d ∈ (6:ℕ).divisors, (ch15F (t^d) : ℂ)^(exps6 j d) := by
  unfold Rval6
  congr 1
  refine Finset.prod_congr rfl ?_
  intro d hd
  have htpow : (t:ℂ)^d = ((t^d : ℝ) : ℂ) := by norm_cast
  rw [htpow]
  rw [disk_cast_ch15F (t^d) (abs_pow_lt_one ht ht1 d (Nat.pos_of_mem_divisors hd))]

lemma Rval6_zero (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    Rval6 0 (t:ℂ) = (t * P6 t^2 / v6 t : ℝ) := by
  rw [Rval6_real 0 t ht ht1]
  have hprod : (∏ d ∈ (6:ℕ).divisors, (ch15F (t^d) : ℂ)^(exps6 0 d)) =
      (ch15F t : ℂ)^8 * ((ch15F (t^2) : ℂ)^4)⁻¹ *
        (ch15F (t^3) : ℂ)^8 * ((ch15F (t^6) : ℂ)^4)⁻¹ := by
    rw [div6]
    norm_num [exps6, Finset.prod_insert]
    try ring
  have ha : ch15F t ≠ 0 := (ch15F_pos t (by simpa [abs_of_pos ht] using ht1)).ne'
  have hb : ch15F (t^2) ≠ 0 := (ch15F_pos (t^2) (abs_pow_lt_one ht ht1 2 (by norm_num))).ne'
  have hc : ch15F (t^3) ≠ 0 := (ch15F_pos (t^3) (abs_pow_lt_one ht ht1 3 (by norm_num))).ne'
  have hd : ch15F (t^6) ≠ 0 := (ch15F_pos (t^6) (abs_pow_lt_one ht ht1 6 (by norm_num))).ne'
  have key : t * P6 t ^ 2 / v6 t =
      ch15F t ^ 8 * (ch15F (t^2) ^ 4)⁻¹ * ch15F (t^3) ^ 8 * (ch15F (t^6) ^ 4)⁻¹ := by
    unfold P6 v6 ch15V6
    field_simp
  rw [hprod, key]
  simp

lemma Rval6_one (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    Rval6 1 (t:ℂ) = (t * P6 t^2 : ℝ) := by
  rw [Rval6_real 1 t ht ht1]
  have hprod : (∏ d ∈ (6:ℕ).divisors, (ch15F (t^d) : ℂ)^(exps6 1 d)) =
      (ch15F t : ℂ)^2 * (ch15F (t^2) : ℂ)^2 *
        (ch15F (t^3) : ℂ)^2 * (ch15F (t^6) : ℂ)^2 := by
    rw [div6]
    norm_num [exps6, Finset.prod_insert]
    try ring
  have key : t * P6 t^2 =
      t * (ch15F t ^ 2 * ch15F (t^2) ^ 2 * ch15F (t^3) ^ 2 * ch15F (t^6) ^ 2) := by
    unfold P6
    ring
  rw [hprod, key]
  simp

lemma Rval6_two (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    Rval6 2 (t:ℂ) = (t * P6 t^2 * v6 t : ℝ) := by
  rw [Rval6_real 2 t ht ht1]
  have hprod : (∏ d ∈ (6:ℕ).divisors, (ch15F (t^d) : ℂ)^(exps6 2 d)) =
      ((ch15F t : ℂ)^4)⁻¹ * (ch15F (t^2) : ℂ)^8 *
        ((ch15F (t^3) : ℂ)^4)⁻¹ * (ch15F (t^6) : ℂ)^8 := by
    have e1 : exps6 2 1 = -4 := by decide
    have e2 : exps6 2 2 = 8 := by decide
    have e3 : exps6 2 3 = -4 := by decide
    have e6 : exps6 2 6 = 8 := by decide
    rw [div6, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton, e1, e2, e3, e6]
    simp only [_root_.zpow_neg, zpow_ofNat]
    ring
  have ha : ch15F t ≠ 0 := (ch15F_pos t (by simpa [abs_of_pos ht] using ht1)).ne'
  have hb : ch15F (t^2) ≠ 0 := (ch15F_pos (t^2) (abs_pow_lt_one ht ht1 2 (by norm_num))).ne'
  have hc : ch15F (t^3) ≠ 0 := (ch15F_pos (t^3) (abs_pow_lt_one ht ht1 3 (by norm_num))).ne'
  have hd : ch15F (t^6) ≠ 0 := (ch15F_pos (t^6) (abs_pow_lt_one ht ht1 6 (by norm_num))).ne'
  have key : t * P6 t^2 * v6 t =
      t^2 * (ch15F t ^ 4)⁻¹ * ch15F (t^2) ^ 8 * (ch15F (t^3) ^ 4)⁻¹ * ch15F (t^6) ^ 8 := by
    unfold P6 v6 ch15V6
    field_simp
  rw [hprod, key]
  rw [show ((2 : Fin 3) : ℕ) = 2 from rfl]
  push_cast
  ring

noncomputable def z6 (t : ℝ) (ht : 0 < t) (ht1 : t < 1) : ℍ :=
  ⟨Function.Periodic.invQParam 1 (t:ℂ),
    Function.Periodic.im_invQParam_pos_of_norm_lt_one (by norm_num)
      (by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] using ht1)
      (by exact_mod_cast ht.ne')⟩

lemma qp_z6 (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    qp (z6 t ht ht1 : ℂ) = (t:ℂ) :=
  Function.Periodic.qParam_right_inv (by norm_num) (by exact_mod_cast ht.ne')

lemma movingLambertTerm_im_zero (d n : ℕ) (t : ℝ) :
    (movingLambertTerm d d (t:ℂ) n).im = 0 := by
  have h : movingLambertTerm d d (t:ℂ) n =
      ((((d + d*n : ℕ) : ℝ) * t^(d+d*n-1) / (1 - t^(d+d*n)) : ℝ) : ℂ) := by
    unfold movingLambertTerm
    push_cast <;> ring
  rw [h]
  exact Complex.ofReal_im _

lemma movingLambertSum_im_zero (d : ℕ) (hd : 0 < d) (t : ℝ) (ht : |t| < 1) :
    (movingLambertSum d d (t:ℂ)).im = 0 := by
  rw [movingLambertSum]
  rw [Complex.im_tsum (movingLambertTerm_summable d d (by omega) (by omega)
    (by simpa [Complex.norm_real, Real.norm_eq_abs] using ht))]
  simp [movingLambertTerm_im_zero]

lemma Dfun6_real (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    Dfun6 (z6 t ht ht1) = (D6 t : ℂ) := by
  have htabs : |t| < 1 := by simpa [abs_of_pos ht] using ht1
  have h1 := movingLambertSum_im_zero 1 (by norm_num) t htabs
  have h2 := movingLambertSum_im_zero 2 (by norm_num) t htabs
  have h3 := movingLambertSum_im_zero 3 (by norm_num) t htabs
  have h6 := movingLambertSum_im_zero 6 (by norm_num) t htabs
  have e : ∀ d : ℕ, (movingLambertSum d d (t:ℂ)).im = 0 →
      movingLambertSum d d (t:ℂ) = ((movingLambertSum d d (t:ℂ)).re : ℂ) :=
    fun d h => Complex.ext rfl (by simp [h])
  simp only [Dfun6, S1, S2, S3, S6, D6, L6]
  rw [log_scaled 1 (by decide) (z6 t ht ht1),
      log_scaled 2 (by decide) (z6 t ht ht1),
      log_scaled 3 (by decide) (z6 t ht ht1),
      log_scaled 6 (by decide) (z6 t ht ht1)]
  rw [qp_z6 t ht ht1]
  push_cast
  rw [← e 1 h1, ← e 2 h2, ← e 3 h3, ← e 6 h6]
  ring

lemma D6_sq (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    D6 t^2 = t * P6 t^2 / v6 t * (1+4*v6 t)*(1+16*v6 t) := by
  have h := differential_eta6 (z6 t ht ht1)
  rw [Dfun6_real t ht ht1] at h
  simp_rw [Rfun6_eq] at h
  rw [qp_z6 t ht ht1] at h
  rw [Fin.sum_univ_three] at h
  have h0 : w6 0 = 1 := by decide
  have h1 : w6 1 = 20 := by decide
  have h2 : w6 2 = 64 := by decide
  rw [h0, h1, h2] at h
  rw [Rval6_zero t ht ht1, Rval6_one t ht ht1, Rval6_two t ht ht1] at h
  have hv : v6 t ≠ 0 := (v6_pos ht ht1).ne'
  have key : t * P6 t^2 / v6 t * (1+4*v6 t)*(1+16*v6 t) =
      t * P6 t^2 / v6 t + 20 * (t * P6 t^2) + 64 * (t * P6 t^2 * v6 t) := by
    field_simp [hv]
    ring
  have h' : D6 t ^ 2 = 1 * (t * P6 t ^ 2 / v6 t) + 20 * (t * P6 t ^ 2)
      + 64 * (t * P6 t ^ 2 * v6 t) := by
    exact_mod_cast h
  rw [key, h', one_mul]

def M6 (d : ℕ) (t : ℝ) : ℝ := (movingLambertSum d d (t:ℂ)).re

lemma v6_hasDerivAt {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    HasDerivAt v6 (v6 t * D6 t / t) t := by
  have ha : |t| < 1 := by simpa [abs_of_pos ht] using ht1
  have h1 : HasDerivAt ch15F (-ch15F t * M6 1 t) t := by
    have h := moving_real_deriv 1 (by decide) ha
    simp only [pow_one] at h
    simpa only [← ch15F_eq_f, M6, RNotes.PartI.Chapter15.Entry_15_8_1.M] using h
  have h2 : HasDerivAt (fun y => ch15F (y^2)) (-ch15F (t^2) * M6 2 t) t := by
    have h := moving_real_deriv 2 (by decide) ha
    simpa only [← ch15F_eq_f, M6, RNotes.PartI.Chapter15.Entry_15_8_1.M] using h
  have h3 : HasDerivAt (fun y => ch15F (y^3)) (-ch15F (t^3) * M6 3 t) t := by
    have h := moving_real_deriv 3 (by decide) ha
    simpa only [← ch15F_eq_f, M6, RNotes.PartI.Chapter15.Entry_15_8_1.M] using h
  have h6 : HasDerivAt (fun y => ch15F (y^6)) (-ch15F (t^6) * M6 6 t) t := by
    have h := moving_real_deriv 6 (by decide) ha
    simpa only [← ch15F_eq_f, M6, RNotes.PartI.Chapter15.Entry_15_8_1.M] using h
  have h1n := (ch15F_pos t (by simpa [abs_of_pos ht] using ht1)).ne'
  have h3n := (ch15F_pos (t^3) (abs_pow_lt_one ht ht1 3 (by norm_num))).ne'
  have hh := (hasDerivAt_id t).mul (((h2.mul h6).div (h1.mul h3)
    (mul_ne_zero h1n h3n)).pow 6)
  convert hh using 1 <;> try rfl
  simp only [v6, ch15V6, D6, L6, M6, Pi.mul_apply, Pi.div_apply, Pi.pow_apply, id_eq]
  norm_num <;> field_simp [ht.ne', h1n, h3n] <;> ring

def pairTerm (d : ℕ) (t : ℝ) (n : ℕ) : ℝ :=
  (d*(n+1) : ℝ) * t^(d*(n+1)) / (1 + t^(d*(n+1)))

lemma term_sub_term (t : ℝ) (m : ℕ) (ht : 0 < t) (ht1 : t < 1) (hm : 0 < m) :
    term t m - term t (2*m) = (m : ℝ) * t^m / (1 + t^m) := by
  have htpos : 0 < t^m := pow_pos ht _
  have htlt : t^m < 1 := pow_lt_one₀ ht.le ht1 hm.ne'
  have h1 : 1 - t^m ≠ 0 := by linarith
  have h3 : 1 + t^m ≠ 0 := by positivity
  have h2 : 1 - (t^m)^2 ≠ 0 := by
    have : (t^m)^2 < 1 := by nlinarith [htpos, htlt]
    linarith
  unfold term
  rw [show 2*m = m*2 by ring, pow_mul]
  push_cast
  field_simp [h1, h2, h3]
  ring

lemma L_sub_L2_hasSum (d : ℕ) (hd : 0 < d) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    HasSum (fun n : ℕ => pairTerm d t n) (t * M6 d t - t * M6 (2*d) t) := by
  have ha : |t| < 1 := by simpa [abs_of_pos ht] using ht1
  have h1 := weighted_hasSum d hd ha
  have h2 := weighted_hasSum (2*d) (Nat.mul_pos (by norm_num) hd) ha
  have hsub : HasSum (fun n => term t (d*(n+1)) - term t ((2*d)*(n+1)))
      (t * M6 d t - t * M6 (2*d) t) := by
    simpa only [M6, RNotes.PartI.Chapter15.Entry_15_8_1.M] using h1.sub h2
  have hcongr : (fun n => term t (d*(n+1)) - term t ((2*d)*(n+1))) =
      fun n => pairTerm d t n := by
    funext n
    rw [show (2*d)*(n+1) = 2*(d*(n+1)) by ring]
    unfold pairTerm
    exact_mod_cast term_sub_term t (d*(n+1)) ht ht1 (Nat.mul_pos hd (Nat.succ_pos n))
  rwa [hcongr] at hsub

lemma D6_gt_one {t : ℝ} (ht : 0 < t) (ht1 : t < 1) : 1 < D6 t := by
  have h1 := L_sub_L2_hasSum 1 (by norm_num) ht ht1
  have h3 := L_sub_L2_hasSum 3 (by norm_num) ht ht1
  have hpos1 : 0 < ∑' n : ℕ, pairTerm 1 t n :=
    h1.summable.tsum_pos (fun n => by unfold pairTerm; positivity) 0 (by unfold pairTerm; positivity)
  have hpos3 : 0 < ∑' n : ℕ, pairTerm 3 t n :=
    h3.summable.tsum_pos (fun n => by unfold pairTerm; positivity) 0 (by unfold pairTerm; positivity)
  have e1 : t * M6 1 t - t * M6 2 t = ∑' n : ℕ, pairTerm 1 t n := by
    simpa only [show (2*1:ℕ) = 2 from rfl] using h1.tsum_eq.symm
  have e3 : t * M6 3 t - t * M6 6 t = ∑' n : ℕ, pairTerm 3 t n := by
    simpa only [show (2*3:ℕ) = 6 from rfl] using h3.tsum_eq.symm
  unfold D6 L6
  change 1 < 1 + 6 * (t * M6 1 t - t * M6 2 t + t * M6 3 t - t * M6 6 t)
  nlinarith [e1, e3, hpos1, hpos3]

lemma v6_hasDerivAt_radical {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    HasDerivAt v6 (P6 t / Real.sqrt t * Real.sqrt (v6 t * (1+4*v6 t) * (1+16*v6 t))) t := by
  have h := v6_hasDerivAt ht ht1
  convert h using 1
  have hv : 0 < v6 t := v6_pos ht ht1
  have hD : 0 < D6 t := by linarith [D6_gt_one ht ht1]
  have hP : 0 < P6 t := P6_pos ht ht1
  have hsq : (P6 t / Real.sqrt t * Real.sqrt (v6 t * (1+4*v6 t) * (1+16*v6 t)))^2
      = (v6 t * D6 t / t)^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [div_pow, Real.sq_sqrt ht.le]
    rw [div_pow, mul_pow]
    rw [D6_sq t ht ht1]
    field_simp [ht.ne', hv.ne']
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h' | h'
  · exact h'
  · have h1 : 0 < P6 t / Real.sqrt t * Real.sqrt (v6 t * (1+4*v6 t) * (1+16*v6 t)) := by positivity
    have h2 : 0 < v6 t * D6 t / t := by positivity
    linarith

noncomputable def ell6 (φ : ℝ) : ℝ := 1 / Real.sqrt (1 - (3/4) * Real.sin φ ^ 2)

noncomputable def th6 (t : ℝ) : ℝ := Real.arctan (4 * Real.sqrt (v6 t))

noncomputable def G6 (t : ℝ) : ℝ := (1 / 2 : ℝ) * ∫ φ in (0:ℝ)..th6 t, ell6 φ

lemma e6_rad_pos (x : ℝ) : 0 < 1 - (3 / 4 : ℝ) * Real.sin x ^ 2 := by
  nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.cos x)]

lemma g_cont : Continuous ell6 := by
  unfold ell6
  exact continuous_const.div
    (Real.continuous_sqrt.comp
      (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))))
    (fun x => (Real.sqrt_pos.2 (e6_rad_pos x)).ne')

lemma v6_continuousAt {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : ContinuousAt v6 t := by
  have hcont (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) : ContinuousAt ch15F s := by
    have hn : ‖(s : ℂ)‖ < 1 := by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0] using hs1
    exact (RNotes.PartI.Chapter02.ProductDerivative.hasDerivAt_fm hn).real_of_complex.continuousAt
  have hp (n : ℕ) (hn : 0 < n) : ContinuousAt (fun y : ℝ => ch15F (y ^ n)) t :=
    ContinuousAt.comp' (f := fun y : ℝ => y ^ n) (x := t)
      (hcont (t ^ n) (pow_nonneg ht0 _) (pow_lt_one₀ ht0 ht1 hn.ne'))
      (continuousAt_id.pow n)
  have ha : |t| < 1 := by rwa [abs_of_nonneg ht0]
  have h1n := (ch15F_pos t ha).ne'
  have h3n := (ch15F_pos (t ^ 3)
    (by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) ha (by norm_num))).ne'
  unfold v6 ch15V6
  exact continuousAt_id.mul ((((hp 2 (by norm_num)).mul (hp 6 (by norm_num))).div
    ((hcont t ht0 ht1).mul (hp 3 (by norm_num))) (mul_ne_zero h1n h3n)).pow 6)

lemma G6_contOn {q : ℝ} (hq1 : q < 1) : ContinuousOn G6 (Set.Icc 0 q) := by
  intro t ht
  have hv := v6_continuousAt ht.1 (ht.2.trans_lt hq1)
  have hth : ContinuousAt th6 t := by
    unfold th6
    exact Real.continuous_arctan.continuousAt.comp
      (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp hv))
  have hΦ : ContinuousAt (fun u => ∫ φ in (0:ℝ)..u, ell6 φ) (th6 t) :=
    (g_cont.integral_hasStrictDerivAt 0 (th6 t)).hasDerivAt.continuousAt
  unfold G6
  exact (continuousAt_const.mul (hΦ.comp hth)).continuousWithinAt

lemma G6_deriv {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    HasDerivAt G6 (P6 t / Real.sqrt t) t := by
  have hv := v6_pos ht ht1
  have hd := v6_hasDerivAt_radical ht ht1
  have hth : HasDerivAt th6 _ t := ((hd.sqrt hv.ne').const_mul 4).arctan
  have hΦ := (g_cont.integral_hasStrictDerivAt 0 (th6 t)).hasDerivAt
  have hG := (hΦ.comp t hth).const_mul (1 / 2 : ℝ)
  have ha2 : Real.sqrt (v6 t) ^ 2 = v6 t := Real.sq_sqrt hv.le
  have hb2 : Real.sqrt (1 + 4 * v6 t) ^ 2 = 1 + 4 * v6 t := Real.sq_sqrt (by positivity)
  have hc2 : Real.sqrt (1 + 16 * v6 t) ^ 2 = 1 + 16 * v6 t := Real.sq_sqrt (by positivity)
  have hapos : 0 < Real.sqrt (v6 t) := Real.sqrt_pos.2 hv
  have hbpos : 0 < Real.sqrt (1 + 4 * v6 t) := Real.sqrt_pos.2 (by positivity)
  have hcpos : 0 < Real.sqrt (1 + 16 * v6 t) := Real.sqrt_pos.2 (by positivity)
  have hspos : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hsin : Real.sin (th6 t) ^ 2 = 16 * v6 t / (1 + 16 * v6 t) := by
    unfold th6
    rw [Real.sin_arctan, div_pow,
      Real.sq_sqrt (show (0:ℝ) ≤ 1 + (4 * Real.sqrt (v6 t)) ^ 2 by positivity),
      mul_pow, ha2]
    norm_num
  have hell : ell6 (th6 t) = Real.sqrt (1 + 16 * v6 t) / Real.sqrt (1 + 4 * v6 t) := by
    unfold ell6
    rw [hsin]
    have e : 1 - (3 / 4 : ℝ) * (16 * v6 t / (1 + 16 * v6 t)) =
        (Real.sqrt (1 + 4 * v6 t) / Real.sqrt (1 + 16 * v6 t)) ^ 2 := by
      rw [div_pow, hb2, hc2]
      field_simp <;> ring
    rw [e, Real.sqrt_sq (div_pos hbpos hcpos).le, one_div_div]
  have hrad : Real.sqrt (v6 t * (1 + 4 * v6 t) * (1 + 16 * v6 t)) =
      Real.sqrt (v6 t) * Real.sqrt (1 + 4 * v6 t) * Real.sqrt (1 + 16 * v6 t) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hv.le]
  convert hG using 1 <;> try rfl
  rw [hell, hrad, mul_pow, ha2,
    show (1:ℝ) + 4 ^ 2 * v6 t = Real.sqrt (1 + 16 * v6 t) ^ 2 by rw [hc2]; norm_num]
  field_simp [hapos.ne', hbpos.ne', hcpos.ne', hspos.ne']
  ring

end RamanujanLostNotebook.PartI


