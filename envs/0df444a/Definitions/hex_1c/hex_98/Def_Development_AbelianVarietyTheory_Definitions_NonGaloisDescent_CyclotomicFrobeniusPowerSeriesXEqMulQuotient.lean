-- Prove2me | Definitions.hex_1c.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CyclotomicFrobeniusPowerSeriesXEqMulQuotient
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CyclotomicFrobeniusPowerSeriesXEqMulQuotient
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T07:57:20.664416+00:00
-- url     : https://prove2.me/theorems/1c9813b5-4e72-570e-bffa-16fd8c1b9163
-- title:
--   Cyclotomic Frobenius Power Series XEq Mul Quotient
-- statement:
--   Definitions and structural lemmas for Cyclotomic Frobenius Power Series XEq Mul Quotient, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/CyclotomicFrobeniusPowerSeriesXEqMulQuotient.lean

import Mathlib
import Definitions.hex_24.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsLogAExtends
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffEqMkRootT
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Theorems.hex_de.hex_c7.Thm_GlobalTheory_AdicMaps_padicMap_alg
import Theorems.hex_8a.hex_b5.Thm_PadicMapAlgebra_Bridge_AdicMaps_padicMap_alg
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_3c.hex_12.Thm_SpanPowerIntegral_Bridge_RingBasics_SpanPowerIntegralLemmas_mem_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open PowerSeries Formalism Formalism.BasicNotions
namespace GlobalTheory.Fon
section Series
theorem ps_hom_ext {R B : Type} [CommRing R] [CommRing B] {f g : R⟦X⟧ →+* B}
    (hC : ∀ r, f (C r) = g (C r)) (hX : f X = g X) (hsep : ∀ b : B, (∀ n, f X ^ n ∣ b) → b = 0) :
    f = g := by
  have hp : ∀ p : Polynomial R, f p = g p := fun p => by
    induction p using Polynomial.induction_on with
    | C a => simpa using hC a
    | add p q hp hq => simp [hp, hq]
    | monomial n a _ => simp [hC, hX]
  ext1 a
  rw [← sub_eq_zero]
  refine hsep _ fun n => ?_
  rw [a.eq_X_pow_mul_shift_add_trunc n, map_add, map_add, hp, map_mul, map_mul, map_pow, map_pow, ← hX]
  exact ⟨_, by rw [add_sub_add_right_eq_sub, ← mul_sub]⟩
theorem eq_zero_of_pow_dvd {R : Type} [CommRing R] {a : R⟦X⟧} (ha : constantCoeff a = 0) (b : R⟦X⟧)
    (h : ∀ n, a ^ n ∣ b) : b = 0 := by
  ext n
  have : (X : R⟦X⟧) ^ (n + 1) ∣ b := (pow_dvd_pow_of_dvd (X_dvd_iff.2 ha) _).trans (h _)
  simpa using X_pow_dvd_iff.1 this n n.lt_succ_self
variable (l : ℕ) (R : Type) [CommRing R]
def phi0 : R⟦X⟧ →ₐ[R] R⟦X⟧ :=
  substAlgHom (HasSubst.of_constantCoeff_zero' (a := (1 + X : R⟦X⟧) ^ l - 1) (by simp))
@[simp] theorem cyclotomicFrobeniusPowerSeries_X : phi0 l R X = (1 + X) ^ l - 1 := substAlgHom_X _
@[simp] theorem cyclotomicFrobeniusPowerSeries_C (r : R) : phi0 l R (C r) = C r := (phi0 l R).commutes r
def qq : R⟦X⟧ := ∑ k ∈ Finset.range l, (1 + X) ^ k
def Xs (s : ℕ) : R⟦X⟧ := (1 + X) ^ (l ^ (s - 1)) - 1
def Qs (s : ℕ) : R⟦X⟧ := ∑ k ∈ Finset.range l, (1 + Xs l R s) ^ k
def es (s : ℕ) : ℕ := l ^ (s - 1) * (l - 1)
variable {R} in

def phiS (Fr : R →+* R) : R⟦X⟧ →+* R⟦X⟧ := (phi0 l R : R⟦X⟧ →+* R⟦X⟧).comp (PowerSeries.map Fr)
@[simp] theorem phiS_X (Fr : R →+* R) : phiS l Fr X = (1 + X) ^ l - 1 := by simp [phiS]
@[simp] theorem phiS_C (Fr : R →+* R) (r : R) : phiS l Fr (C r) = C (Fr r) := by simp [phiS]
variable {l} [Fact l.Prime] [Algebra ℤ_[l] R]
def gam (c : ℤ_[l]) : R⟦X⟧ →ₐ[R] R⟦X⟧ :=
  substAlgHom (HasSubst.of_constantCoeff_zero' (a := binomialSeries R c - 1) (by simp))
@[simp] theorem gam_X (c : ℤ_[l]) : gam R c X = binomialSeries R c - 1 := substAlgHom_X _
@[simp] theorem gam_C (c : ℤ_[l]) (r : R) : gam R c (C r) = C r := (gam R c).commutes r
variable {R} in

theorem map_binomialSeries {R' : Type} [CommRing R'] [Algebra ℤ_[l] R'] (h : R →+* R')
    (hh : ∀ z : ℤ_[l], h (algebraMap _ _ z) = algebraMap _ _ z) (c : ℤ_[l]) :
    PowerSeries.map h (binomialSeries R c) = binomialSeries R' c := by
  ext n
  simp [← Algebra.algebraMap_eq_smul_one, hh]
variable {R} in

theorem map_gam {R' : Type} [CommRing R'] [Algebra ℤ_[l] R'] (h : R →+* R')
    (hh : ∀ z : ℤ_[l], h (algebraMap _ _ z) = algebraMap _ _ z) (c : ℤ_[l]) (a : R⟦X⟧) :
    PowerSeries.map h (gam R c a) = gam R' c (PowerSeries.map h a) := by
  refine RingHom.congr_fun (ps_hom_ext (f := (PowerSeries.map h).comp (gam R c : R⟦X⟧ →+* R⟦X⟧))
    (g := (gam R' c : R'⟦X⟧ →+* R'⟦X⟧).comp (PowerSeries.map h)) (by simp) ?_ ?_) a
  · simp [map_binomialSeries h hh]
  · exact eq_zero_of_pow_dvd (by simp [map_binomialSeries h hh])
theorem coeff_ode (f : ℤ_[l]⟦X⟧) (n : ℕ) :
    coeff n ((1 + X) * d⁄dX ℤ_[l] f) = coeff (n + 1) f * (n + 1) + coeff n f * n := by
  rw [add_mul, one_mul, map_add, coeff_derivative]
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative]; simp
theorem ode_binomial (c : ℤ_[l]) :
    (1 + X) * d⁄dX ℤ_[l] (binomialSeries ℤ_[l] c) = C c * binomialSeries ℤ_[l] c := by
  ext n
  rw [coeff_ode, coeff_C_mul]
  simp only [binomialSeries_coeff, smul_eq_mul, mul_one]
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose c (n + 1)
  rw [descPochhammer_succ_right, Polynomial.smeval_mul, Ring.descPochhammer_eq_factorial_smul_choose] at h1
  simp only [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero,
    nsmul_eq_mul, mul_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h1
  have h0 : (n.factorial : ℤ_[l]) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  apply mul_left_cancel₀ h0
  linear_combination -h1
theorem ode_unique (c : ℤ_[l]) {f g : ℤ_[l]⟦X⟧} (hf : (1 + X) * d⁄dX ℤ_[l] f = C c * f)
    (hg : (1 + X) * d⁄dX ℤ_[l] g = C c * g) (h0 : constantCoeff f = constantCoeff g) : f = g := by
  ext n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have h1 := congrArg (coeff n) hf
    have h2 := congrArg (coeff n) hg
    rw [coeff_ode, coeff_C_mul] at h1 h2
    have h3 : ((n : ℤ_[l]) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    apply mul_right_cancel₀ h3
    rw [ih] at h1
    linear_combination h1 - h2
theorem gam_binomialSeries (c c' : ℤ_[l]) :
    gam R c (binomialSeries R c') = binomialSeries R (c * c') := by
  have key : gam ℤ_[l] c (binomialSeries ℤ_[l] c') = binomialSeries ℤ_[l] (c * c') := by
    have hs : HasSubst (binomialSeries ℤ_[l] c - 1) := HasSubst.of_constantCoeff_zero' (by simp)
    have e : ∀ f, gam ℤ_[l] c f = subst (binomialSeries ℤ_[l] c - 1) f := fun f =>
      congrFun (coe_substAlgHom hs) f
    refine ode_unique (c * c') ?_ (ode_binomial _) ?_
    · have h1 := congrArg (gam ℤ_[l] c) (ode_binomial c')
      rw [map_mul, map_mul, map_add, map_one, gam_X, gam_C] at h1
      have h2 := ode_binomial c
      have h3 : d⁄dX ℤ_[l] (gam ℤ_[l] c (binomialSeries ℤ_[l] c')) =
          gam ℤ_[l] c (d⁄dX ℤ_[l] (binomialSeries ℤ_[l] c')) * d⁄dX ℤ_[l] (binomialSeries ℤ_[l] c) := by
        rw [e, e, derivative_subst hs]; simp
      rw [h3, map_mul]
      linear_combination (gam ℤ_[l] c (d⁄dX ℤ_[l] (binomialSeries ℤ_[l] c'))) * h2 + C c * h1
    · obtain ⟨b, hb⟩ : (X : ℤ_[l]⟦X⟧) ∣ binomialSeries ℤ_[l] c' - 1 := X_dvd_iff.2 (by simp)
      rw [sub_eq_iff_eq_add.1 hb]
      simp
  have h := congrArg (PowerSeries.map (algebraMap ℤ_[l] R)) key
  rwa [map_gam _ (fun _ => rfl), map_binomialSeries _ (fun _ => rfl),
    map_binomialSeries _ (fun _ => rfl)] at h
variable {R} in

theorem algHom_ext_X {f g : R⟦X⟧ →ₐ[R] R⟦X⟧} (h : f X = g X) (h0 : constantCoeff (f X) = 0) : f = g :=
  AlgHom.coe_ringHom_injective (ps_hom_ext
    (fun r => (f.commutes r).trans (g.commutes r).symm) h (eq_zero_of_pow_dvd h0))
def gamHom : ℤ_[l] →* (R⟦X⟧ →ₐ[R] R⟦X⟧) where
  toFun := gam R
  map_one' := algHom_ext_X (by
    have := binomialSeries_nat (R := ℤ_[l]) (A := R) 1
    simp_all) (by simp)
  map_mul' c c' := algHom_ext_X (by simp [gam_binomialSeries]) (by simp)
theorem gam_mul (c c' : ℤ_[l]) (a : R⟦X⟧) : gam R (c * c') a = gam R c (gam R c' a) :=
  congrArg (fun f => f a) ((gamHom R).map_mul c c')
@[simp] theorem gam_one (a : R⟦X⟧) : gam R (1 : ℤ_[l]) a = a :=
  congrArg (fun f => f a) (gamHom (l := l) R).map_one
def gamAut : ℤ_[l]ˣ →* (R⟦X⟧ ≃ₐ[R] R⟦X⟧) :=
  (AlgEquiv.algHomUnitsEquiv R R⟦X⟧).toMonoidHom.comp (Units.map (gamHom R))
@[simp] theorem gamAut_apply (c : ℤ_[l]ˣ) (a : R⟦X⟧) : gamAut R c a = gam R (c : ℤ_[l]) a := rfl
def vser (c : ℤ_[l]) : R⟦X⟧ := PowerSeries.mk fun k => Ring.choose c (k + 1) • (1 : R)
theorem gam_X_eq (c : ℤ_[l]) : gam R c X = X * vser R c := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [vser, coeff_succ_X_mul, coeff_one]
theorem constantCoeff_vser (c : ℤ_[l]) : constantCoeff (vser R c) = algebraMap ℤ_[l] R c := by
  simp [vser, ← coeff_zero_eq_constantCoeff_apply, Algebra.algebraMap_eq_smul_one]
theorem isUnit_vser (c : ℤ_[l]ˣ) : IsUnit (vser R (c : ℤ_[l])) :=
  isUnit_iff_constantCoeff.2 (by rw [constantCoeff_vser]; exact c.isUnit.map _)
end Series
section Complete
variable (l : ℕ)
abbrev LComplete (B : Type) [CommRing B] : Prop := IsAdicComplete (Ideal.span {(l : B)}) B
variable {l}
theorem eq_zero_of_l_pow_dvd {B : Type} [CommRing B] [IsHausdorff (Ideal.span {(l : B)}) B] (b : B)
    (h : ∀ k, (l : B) ^ k ∣ b) : b = 0 :=
  IsHausdorff.haus (I := Ideal.span {(l : B)}) inferInstance b fun k => by
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact h k
theorem isUnit_of_l_dvd {B : Type} [CommRing B] [LComplete l B] {u x : B} (hu : IsUnit u)
    (h : (l : B) ∣ x - u) : IsUnit x := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have h1 := Ideal.mem_jacobson_bot.1
    (IsAdicComplete.le_jacobson_bot (Ideal.span {(l : B)}) (Ideal.mem_span_singleton.2 h)) v
  have h2 : (x - u) * v + 1 = x * v := by linear_combination -hv
  rw [h2] at h1
  exact isUnit_of_mul_isUnit_left h1
variable (l) (R : Type) [CommRing R]
def completedLocalizedPowerSeriesRing : Type := AdicCompletion (Ideal.span {(l : Localization.Away (X : R⟦X⟧))}) (Localization.Away (X : R⟦X⟧))
instance : CommRing (completedLocalizedPowerSeriesRing l R) := inferInstanceAs (CommRing (AdicCompletion (Ideal.span {(l : Localization.Away (X : R⟦X⟧))}) (Localization.Away (X : R⟦X⟧))))
instance algEE1 {Z : Type} [CommRing Z] [Algebra Z R⟦X⟧] : Algebra Z (completedLocalizedPowerSeriesRing l R) :=
  inferInstanceAs (Algebra Z (AdicCompletion (Ideal.span {(l : Localization.Away (X : R⟦X⟧))}) (Localization.Away (X : R⟦X⟧))))
def ofLoc : Localization.Away (X : R⟦X⟧) →+* completedLocalizedPowerSeriesRing l R :=
  algebraMap _ (AdicCompletion (Ideal.span {(l : Localization.Away (X : R⟦X⟧))}) (Localization.Away (X : R⟦X⟧)))
abbrev ιE : R⟦X⟧ →+* completedLocalizedPowerSeriesRing l R := algebraMap _ _
instance towEE1 {Z : Type} [CommRing Z] [Algebra Z R⟦X⟧] : IsScalarTower Z R⟦X⟧ (completedLocalizedPowerSeriesRing l R) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
instance towEE1' {Z : Type} [CommRing Z] [Algebra Z R] : IsScalarTower Z R (completedLocalizedPowerSeriesRing l R) :=
  IsScalarTower.of_algebraMap_eq fun z => by
    rw [IsScalarTower.algebraMap_apply Z R⟦X⟧ (completedLocalizedPowerSeriesRing l R), IsScalarTower.algebraMap_apply R R⟦X⟧ (completedLocalizedPowerSeriesRing l R),
      IsScalarTower.algebraMap_apply Z R R⟦X⟧]
theorem algebraMap_completedLocalization (r : R) : algebraMap R (completedLocalizedPowerSeriesRing l R) r = ιE l R (C r) := rfl
theorem isUnit_ιE_X : IsUnit (ιE l R X) :=
  (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (X : R⟦X⟧)) X).map (ofLoc l R)
theorem mem_iff' (S : Type) [CommRing S] (k : ℕ) (x : AdicCompletion (Ideal.span {(l : S)}) S) : (l : AdicCompletion (Ideal.span {(l : S)}) S) ^ k ∣ x ↔
    AdicCompletion.eval (Ideal.span {(l : S)}) S k x = 0 := by
  rw [← LinearMap.mem_ker, ← AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _),
    Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, trivial, by rw [Algebra.smul_def, map_pow, map_natCast]⟩
  · rintro ⟨z, -, rfl⟩
    exact ⟨z, by rw [Algebra.smul_def, map_pow, map_natCast]⟩
theorem mem_iff (k : ℕ) (x : completedLocalizedPowerSeriesRing l R) : (l : completedLocalizedPowerSeriesRing l R) ^ k ∣ x ↔
    AdicCompletion.eval (Ideal.span {(l : Localization.Away (X : R⟦X⟧))}) _ k x = 0 :=
  mem_iff' l _ k x
instance instLAdicCompleteCompletedLocalizedPowerSeries : LComplete l (completedLocalizedPowerSeriesRing l R) := by
  have h := (IsAdicComplete.map_algebraMap_iff (S := AdicCompletion (Ideal.span {(l : Localization.Away (X : R⟦X⟧))}) (Localization.Away (X : R⟦X⟧)))
    (Ideal.span {(l : Localization.Away (X : R⟦X⟧))}) (AdicCompletion (Ideal.span {(l : Localization.Away (X : R⟦X⟧))}) (Localization.Away (X : R⟦X⟧)))).2
    (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _))
  rwa [Ideal.map_span, Set.image_singleton, map_natCast] at h
variable {l R}
theorem exists_loc (x : completedLocalizedPowerSeriesRing l R) (k : ℕ) : ∃ y, (l : completedLocalizedPowerSeriesRing l R) ^ k ∣ x - ofLoc l R y := by
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _
    (AdicCompletion.eval (Ideal.span {(l : Localization.Away (X : R⟦X⟧))}) _ k x)
  refine ⟨y, (mem_iff l R k _).2 ?_⟩
  erw [map_sub, ← hy]
  exact sub_self _
theorem prime_pow_dvd_of_dvd_completedLocalization (a : R⟦X⟧) (k : ℕ) (h : (l : completedLocalizedPowerSeriesRing l R) ^ k ∣ ιE l R a) : (l : R⟦X⟧) ^ k ∣ a := by
  have h1 : algebraMap _ (Localization.Away (X : R⟦X⟧)) a ∈
      (Ideal.span {(l : Localization.Away (X : R⟦X⟧))}) ^ k • (⊤ : Submodule _ _) :=
    (Submodule.Quotient.mk_eq_zero _).1 ((mem_iff l R k _).1 h)
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h1
  obtain ⟨y, hy⟩ := h1
  obtain ⟨⟨b, _, m, rfl⟩, h2⟩ := IsLocalization.surj (Submonoid.powers (X : R⟦X⟧)) y
  have h3 : a * X ^ m = (l : R⟦X⟧) ^ k * b := by
    apply IsLocalization.injective (M := Submonoid.powers (X : R⟦X⟧)) (Localization.Away (X : R⟦X⟧))
      (Submonoid.powers_le.2 (MvPowerSeries.X_mem_nonzeroDivisors (i := ())))
    rw [map_mul, map_mul, hy, mul_assoc, map_pow _ (l : R⟦X⟧), map_natCast]
    exact congrArg _ h2
  have hc : (l : R⟦X⟧) ^ k = C ((l : R) ^ k) := by simp
  refine ⟨PowerSeries.mk fun n => coeff (n + m) b, ?_⟩
  ext n
  rw [hc, coeff_C_mul, coeff_mk, ← coeff_C_mul, ← hc, ← h3, coeff_mul_X_pow]
theorem ιE_injective [IsHausdorff (Ideal.span {(l : R)}) R] : Function.Injective (ιE l R) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  ext n
  refine eq_zero_of_l_pow_dvd (l := l) _ fun k => ?_
  obtain ⟨b, rfl⟩ := prime_pow_dvd_of_dvd_completedLocalization (l := l) a k (by rw [ha]; exact dvd_zero _)
  have hc : (l : R⟦X⟧) ^ k = C ((l : R) ^ k) := by simp
  exact ⟨_, by rw [hc, coeff_C_mul]⟩
theorem completedLocalizedPowerSeries_ringHom_ext {B : Type} [CommRing B] [IsHausdorff (Ideal.span {(l : B)}) B]
    {f g : completedLocalizedPowerSeriesRing l R →+* B} (h : ∀ a, f (ιE l R a) = g (ιE l R a)) : f = g := by
  have h1 : f.comp (ofLoc l R) = g.comp (ofLoc l R) :=
    IsLocalization.ringHom_ext (Submonoid.powers (X : R⟦X⟧)) (RingHom.ext h)
  ext x
  rw [← sub_eq_zero]
  refine eq_zero_of_l_pow_dvd (l := l) _ fun k => ?_
  obtain ⟨y, z, hz⟩ := exists_loc x k
  have h2 : f (ofLoc l R y) = g (ofLoc l R y) := RingHom.congr_fun h1 y
  rw [sub_eq_iff_eq_add.1 hz]
  exact ⟨f z - g z, by simp [h2, mul_sub]⟩
def liftE {B : Type} [CommRing B] [LComplete l B] (f : R⟦X⟧ →+* B) (hf : IsUnit (f X)) :
    completedLocalizedPowerSeriesRing l R →+* B :=
  ((AdicCompletion.ofAlgEquiv (Ideal.span {(l : B)})).symm : _ →+* B).comp
    (GlobalTheory.AdicMaps.padicMap l (IsLocalization.Away.lift (S := Localization.Away (X : R⟦X⟧)) X hf))
@[simp] theorem liftE_ιE {B : Type} [CommRing B] [LComplete l B] (f : R⟦X⟧ →+* B) (hf : IsUnit (f X))
    (a : R⟦X⟧) : liftE (l := l) f hf (ιE l R a) = f a := by
  have h := GlobalTheory.AdicMaps.padicMap_alg l (IsLocalization.Away.lift (S := Localization.Away (X : R⟦X⟧)) X hf)
    (algebraMap _ _ a)
  rw [IsLocalization.Away.lift_eq] at h
  exact (congrArg (AdicCompletion.ofAlgEquiv (Ideal.span {(l : B)})).symm h).trans
    ((AdicCompletion.ofAlgEquiv (Ideal.span {(l : B)})).symm.commutes _)
def mapE {R' : Type} [CommRing R'] (h : R →+* R') : completedLocalizedPowerSeriesRing l R →+* completedLocalizedPowerSeriesRing l R' :=
  liftE ((ιE l R').comp (PowerSeries.map h)) (by simpa using isUnit_ιE_X l R')
@[simp] theorem mapE_ιE {R' : Type} [CommRing R'] (h : R →+* R') (a : R⟦X⟧) :
    mapE h (ιE l R a) = ιE l R' (PowerSeries.map h a) := liftE_ιE _ _ _
variable [Fact l.Prime]
variable (l R) in

theorem isUnit_ιE_phi : IsUnit (ιE l R ((1 + X) ^ l - 1)) := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq (Fact.out : l.Prime) (1 : R⟦X⟧) X
  refine isUnit_of_l_dvd (l := l) ((isUnit_ιE_X l R).pow l) ⟨ιE l R (X * r), ?_⟩
  rw [hr]; simp; ring
def phiES (Fr : R →+* R) : completedLocalizedPowerSeriesRing l R →+* completedLocalizedPowerSeriesRing l R :=
  liftE ((ιE l R).comp (phiS l Fr)) (by rw [RingHom.comp_apply, phiS_X]; exact isUnit_ιE_phi l R)
@[simp] theorem phiES_ιE (Fr : R →+* R) (a : R⟦X⟧) : phiES Fr (ιE l R a) = ιE l R (phiS l Fr a) :=
  liftE_ιE _ _ _
variable (l R) in

def completedLocalizedLinearFrobenius : completedLocalizedPowerSeriesRing l R →ₐ[R] completedLocalizedPowerSeriesRing l R where
  toRingHom := phiES (RingHom.id R)
  commutes' r := by simp [algebraMap_completedLocalization]
@[simp] theorem completedLocalizedLinearFrobenius_comp (a : R⟦X⟧) : completedLocalizedLinearFrobenius l R (ιE l R a) = ιE l R (phi0 l R a) :=
  (phiES_ιE (RingHom.id R) a).trans (by simp [phiS])
variable [Algebra ℤ_[l] R]
variable (R) in

def completedLocalizedGammaAction (c : ℤ_[l]ˣ) : completedLocalizedPowerSeriesRing l R →ₐ[R] completedLocalizedPowerSeriesRing l R where
  toRingHom := liftE ((ιE l R).comp (gam R (c : ℤ_[l]) : R⟦X⟧ →+* R⟦X⟧)) (by
    change IsUnit (ιE l R (gam R (c : ℤ_[l]) X))
    rw [gam_X_eq, map_mul]
    exact (isUnit_ιE_X l R).mul ((isUnit_vser R c).map _))
  commutes' r := by simp [algebraMap_completedLocalization]
@[simp] theorem completedLocalizedGammaAction_comp (c : ℤ_[l]ˣ) (a : R⟦X⟧) :
    completedLocalizedGammaAction R c (ιE l R a) = ιE l R (gam R (c : ℤ_[l]) a) := liftE_ιE _ _ _
variable (R) in

def completedLocalizedGammaActionHom : ℤ_[l]ˣ →* (completedLocalizedPowerSeriesRing l R →ₐ[R] completedLocalizedPowerSeriesRing l R) where
  toFun := completedLocalizedGammaAction R
  map_one' := AlgHom.coe_ringHom_injective (completedLocalizedPowerSeries_ringHom_ext fun a => by simp)
  map_mul' c c' := AlgHom.coe_ringHom_injective (completedLocalizedPowerSeries_ringHom_ext fun a => by simp [gam_mul])
end Complete
section Letters
variable (l : ℕ) (O : Type) [CommRing O] (n : ℕ)
def phiA : LetA O n →ₐ[O] LetA O n := letφ (phi0 l O)
abbrev EE : Type := ZMod n → completedLocalizedPowerSeriesRing l O
instance algEE : Algebra (LetA O n) (EE l O n) := Pi.instAlgebraForall _ _
instance towEE : IsScalarTower O (LetA O n) (EE l O n) := IsScalarTower.of_algebraMap_eq fun _ => rfl
theorem pi_dvd {ι : Type} {B : Type} [CommRing B] {x y : ι → B} : x ∣ y ↔ ∀ i, x i ∣ y i :=
  ⟨fun ⟨z, h⟩ i => ⟨z i, congrFun h i⟩, fun h => by
    choose z hz using h
    exact ⟨z, funext hz⟩⟩
instance lComplete_EE : LComplete l (EE l O n) where
  haus' x hx := funext fun i => eq_zero_of_l_pow_dvd (l := l) _ fun k => by
    have := hx k
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
    exact pi_dvd.1 this i
  prec' x hx := by
    have h := fun i => IsPrecomplete.prec (I := Ideal.span {(l : completedLocalizedPowerSeriesRing l O)}) inferInstance
      (f := fun k => x k i) (fun {a b} hab => by
        have := hx hab
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
          Ideal.mem_span_singleton] at this ⊢
        exact pi_dvd.1 this i)
    choose L hL using h
    refine ⟨L, fun k => ?_⟩
    simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at hL ⊢
    exact pi_dvd.2 fun i => hL i k
variable [Fact l.Prime]
def phiEE : EE l O n →ₐ[O] EE l O n :=
  AlgHom.pi fun i => (completedLocalizedLinearFrobenius l O).comp (Pi.evalAlgHom O (fun _ : ZMod n => completedLocalizedPowerSeriesRing l O) (i - 1))
variable {l} [Algebra ℤ_[l] O]
def gamA (c : ℤ_[l]) : LetA O n →ₐ[O] LetA O n := letγ (gam O c)
def gamEE : ℤ_[l]ˣ →* (EE l O n →ₐ[O] EE l O n) where
  toFun c := AlgHom.pi fun i => (completedLocalizedGammaAction O c).comp (Pi.evalAlgHom O (fun _ : ZMod n => completedLocalizedPowerSeriesRing l O) i)
  map_one' := AlgHom.ext fun x => funext fun i =>
    congrArg (fun f => f (x i)) (completedLocalizedGammaActionHom (l := l) O).map_one
  map_mul' c c' := AlgHom.ext fun x => funext fun i =>
    congrArg (fun f => f (x i)) ((completedLocalizedGammaActionHom O).map_mul c c')
end Letters
example : phi0 2 ℤ X = X ^ 2 + 2 * X := by rw [cyclotomicFrobeniusPowerSeries_X]; ring
example : Qs 2 ℤ 2 = X ^ 2 + 2 * X + 2 := by simp [Qs, Xs, Finset.sum_range_succ]; ring
example (l : ℕ) [Fact l.Prime] : (1 + gam ℤ_[l] (-1 : ℤ_[l]) X) * (1 + X) = 1 := by
  have h := binomialSeries_nat (R := ℤ_[l]) (A := ℤ_[l]) 1
  rw [pow_one] at h
  rw [gam_X, add_sub_cancel, ← h, ← binomialSeries_add]
  simp
example (l : ℕ) [Fact l.Prime] : (l : completedLocalizedPowerSeriesRing l ℤ_[l]) ≠ 0 := by
  have : IsHausdorff (Ideal.span {(l : ℤ_[l])}) ℤ_[l] := by
    rw [← PadicInt.maximalIdeal_eq_span_p]; infer_instance
  rw [← map_natCast (ιE l ℤ_[l]), map_ne_zero_iff _ ιE_injective]
  rw [← map_natCast (C : ℤ_[l] →+* _), map_ne_zero_iff _ C_injective]
  exact_mod_cast (Fact.out : l.Prime).ne_zero
end GlobalTheory.Fon


