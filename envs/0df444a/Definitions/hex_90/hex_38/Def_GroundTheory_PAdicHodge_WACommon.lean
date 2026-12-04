-- Prove2me | Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
-- name    : GroundTheory_PAdicHodge_WACommon
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T08:53:45.898288+00:00
-- url     : https://prove2.me/theorems/9038aaeb-6ccc-5f9f-809a-30f5a06de832
-- title:
--   WACommon
-- statement:
--   Definitions and structural lemmas for WACommon, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WACommon.lean

import Mathlib
import Definitions.hex_ff.hex_5f.Def_GroundTheory_PAdicHodge_BCrisNewtonLift
import Definitions.hex_cd.hex_c4.Def_GroundTheory_PAdicHodge_PhiGammaBase
import Definitions.hex_c4.hex_36.Def_GroundTheory_PAdicHodge_SlopeDescentFixed
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Definitions.hex_a6.hex_85.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialUnits
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_42.hex_1c.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_mul
import Theorems.hex_af.hex_b0.Thm_GroundTheory_PAdicHodge_ExtRobba_gammaTeichFrob_a
import Theorems.hex_90.hex_33.Thm_GroundTheory_PAdicHodge_FrobeniusLift_coe_phiBounded
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_ee.hex_32.Thm_GroundTheory_PAdicHodge_PhiGamma_gal_smul_natCast
import Theorems.hex_d5.hex_13.Thm_GroundTheory_PAdicHodge_PhiGamma_norm_galTilt
import Theorems.hex_08.hex_83.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_pow
import Theorems.hex_4c.hex_d8.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_zpow
import Theorems.hex_92.hex_d1.Thm_GroundTheory_PAdicHodge_PhiModule_coe_restrict_apply
import Theorems.hex_ac.hex_48.Thm_GroundTheory_PAdicHodge_PhiModule_quot_mk
import Theorems.hex_d3.hex_89.Thm_GroundTheory_PAdicHodge_Robba_IsGaussScaling_pow
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_41.hex_52.Thm_GroundTheory_PAdicHodge_TeichLift_Econ_le_Edag
import Theorems.hex_83.hex_4f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRad
import Theorems.hex_f2.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRadRoot
import Theorems.hex_a8.hex_35.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_pow_succ
import Theorems.hex_32.hex_08.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_pow_zero
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_b7.hex_0e.Thm_GroundTheory_PAdicHodge_TeichLift_convAll_algebraMap_of_mem_int
import Theorems.hex_a9.hex_8a.Thm_GroundTheory_PAdicHodge_TeichLift_convAll_zero
import Theorems.hex_59.hex_a1.Thm_GroundTheory_PAdicHodge_WittVector_frobeniusEquiv_coeff
import Theorems.hex_18.hex_a8.Thm_GroundTheory_PAdicHodge_cohenBasis_apply
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
import Theorems.hex_b4.hex_89.Thm_P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.ExtRobba.gammaTeichFrob_a
attribute [local simp] GroundTheory.PAdicHodge.FrobeniusLift.coe_phiBounded
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.coe_restrict_apply
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.quot_mk
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRad
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRadRoot
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] GroundTheory.PAdicHodge.cohenBasis_apply
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
attribute [local simp] P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
namespace GroundTheory.PAdicHodge
namespace WittTilt
open _root_.WittVector
section Frob
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "K♭" => Tilt K NormedField.valuation (normInteger K) normInteger_integers p
theorem incl_frobeniusEquiv (x : AInf K p) :
    incl K p (WittVector.frobeniusEquiv p 𝒪♭ x) = WittVector.frobeniusEquiv p K♭ (incl K p x) := by
  ext n
  rw [incl_coeff, WittVector.frobeniusEquiv_coeff, WittVector.frobeniusEquiv_coeff, incl_coeff,
    map_pow]
theorem incl_frobeniusEquiv_symm (x : AInf K p) :
    incl K p ((WittVector.frobeniusEquiv p 𝒪♭).symm x) =
      (WittVector.frobeniusEquiv p K♭).symm (incl K p x) := by
  apply (WittVector.frobeniusEquiv p K♭).injective
  rw [RingEquiv.apply_symm_apply, ← incl_frobeniusEquiv, RingEquiv.apply_symm_apply]
variable (K p) in

def frob : (teichLift K p).TeichFrob where
  φ := WittVector.frobeniusEquiv p K♭
  a := 1
  red_φ x := by
    show (WittVector.frobeniusEquiv p K♭ x).coeff 0 = x.coeff 0 ^ p ^ 1
    rw [WittVector.frobeniusEquiv_coeff, pow_one]
  u := 1
  φ_π := by
    rw [mul_one]
    exact map_natCast (WittVector.frobeniusEquiv p K♭) p
  u_mem_int := one_mem _
  norm_red_u := by
    show ‖(1 : WittVector p K♭).coeff 0‖ = 1
    rw [WittVector.one_coeff_zero, norm_one]
  map_int := by
    rintro _ ⟨y, rfl⟩
    exact ⟨_, incl_frobeniusEquiv y⟩
  symm_map_int := by
    rintro _ ⟨y, rfl⟩
    exact ⟨_, incl_frobeniusEquiv_symm y⟩
@[simp] theorem frob_a : (frob K p).a = 1 := rfl
@[simp] theorem frob_u : (frob K p).u = 1 := rfl
end Frob
section Galois
open PhiGamma
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
def galTiltEquiv (σ : Gal(PadicAlgCl p/K)) : Cb p ≃+* Cb p :=
  RingEquiv.ofRingHom (galTilt σ) (galTilt σ⁻¹)
    (RingHom.ext fun x => by
      rw [RingHom.comp_apply, ← galTilt_mul, mul_inv_cancel, galTilt_one, RingHom.id_apply])
    (RingHom.ext fun x => by
      rw [RingHom.comp_apply, ← galTilt_mul, inv_mul_cancel, galTilt_one, RingHom.id_apply])
def galWEquiv (σ : Gal(PadicAlgCl p/K)) : WC p ≃+* WC p :=
  RingEquiv.ofRingHom (galW σ) (galW σ⁻¹)
    (RingHom.ext fun x => by
      rw [RingHom.comp_apply, ← galW_mul, mul_inv_cancel, galW_one, RingHom.id_apply])
    (RingHom.ext fun x => by
      rw [RingHom.comp_apply, ← galW_mul, inv_mul_cancel, galW_one, RingHom.id_apply])
def galIso (σ : Gal(PadicAlgCl p/K)) : (teichLift ℂ_[p] p).TeichIso where
  ψ := galWEquiv σ
  g := galTiltEquiv σ
  red_ψ x := galW_coeff σ x 0
  ψ_π := gal_smul_natCast σ p
  norm_g c := norm_galTilt σ c
end Galois
section Unramified
open PhiGamma EigenWitt
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝓣" => teichLift ℂ_[p] p
local notation "W̄" => WittVector p (Fpbar p)
variable (p) in

abbrev WFrac : Type := FractionRing (WittVector p (Fpbar p))
variable (p) in

def wittFpbarToWC : W̄ →+* WC p := (incl ℂ_[p] p).comp wittToAInf
theorem wittFpbarToWC_mem_int (w : W̄) : wittFpbarToWC p w ∈ (𝓣).int := ⟨_, rfl⟩
theorem exists_eq_zpow_mul (x : WFrac p) (hx : x ≠ 0) :
    ∃ (n : ℤ) (u : W̄ˣ), x = (algebraMap W̄ (WFrac p) p) ^ n * algebraMap W̄ (WFrac p) u := by
  obtain ⟨a, s, -, rfl⟩ := IsFractionRing.div_surjective (A := W̄) x
  have ha : a ≠ 0 := by rintro rfl; simp at hx
  have hs : s ≠ 0 := by rintro rfl; simp at hx
  obtain ⟨m, ua, rfl⟩ := WittVector.exists_eq_pow_p_mul' a ha
  obtain ⟨k, us, rfl⟩ := WittVector.exists_eq_pow_p_mul' s hs
  refine ⟨(m : ℤ) - k, ua * us⁻¹, ?_⟩
  have hp0 : algebraMap W̄ (WFrac p) p ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W̄ (WFrac p))).2 (WittVector.irreducible p).ne_zero
  have hus : algebraMap W̄ (WFrac p) (us : W̄) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W̄ (WFrac p))).2 us.ne_zero
  rw [zpow_sub₀ hp0, zpow_natCast, zpow_natCast, Units.val_mul, map_mul, map_mul, map_mul, map_pow,
    map_pow]
  have : algebraMap W̄ (WFrac p) ((us⁻¹ : W̄ˣ) : W̄) = (algebraMap W̄ (WFrac p) (us : W̄))⁻¹ :=
    map_units_inv _ us
  rw [this]
  field_simp
theorem isUnit_wittFpbar_to_B (y : nonZeroDivisors W̄) :
    IsUnit ((algebraMap (WC p) (𝓣).B).comp (wittFpbarToWC p) y) := by
  obtain ⟨m, u, hu⟩ := WittVector.exists_eq_pow_p_mul' (y : W̄) (nonZeroDivisors.coe_ne_zero y)
  have hf : (algebraMap (WC p) (𝓣).B).comp (wittFpbarToWC p) (p : W̄) =
      algebraMap (WC p) (𝓣).B (𝓣).π := by
    rw [RingHom.comp_apply, map_natCast]; rfl
  rw [hu, map_mul, map_pow, hf]
  exact IsUnit.mul (IsUnit.pow _ (IsLocalization.Away.algebraMap_isUnit (𝓣).π)) (u.isUnit.map _)
variable (p) in

def wittFpbarToB : WFrac p →+* (𝓣).B :=
  IsLocalization.lift (M := nonZeroDivisors W̄) (isUnit_wittFpbar_to_B (p := p))
theorem wittFpbarToB_algebraMap (w : W̄) :
    wittFpbarToB p (algebraMap W̄ (WFrac p) w) = algebraMap (WC p) (𝓣).B (wittFpbarToWC p w) :=
  IsLocalization.lift_eq _ w
theorem wittFpbarToB_p : wittFpbarToB p (algebraMap W̄ (WFrac p) p) = (𝓣).πB := by
  rw [wittFpbarToB_algebraMap, map_natCast]; rfl
end Unramified
section Tilde
open PhiGamma EigenWitt
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "W̄" => WittVector p (Fpbar p)
theorem convAll_piB_zpow (n : ℤ) : (𝓣).ConvAll ((((𝓣).piB ^ n : ((𝓣).B)ˣ)) : (𝓣).B) := by
  have hpow : ∀ (b : (𝓣).B), (𝓣).ConvAll b → ∀ k : ℕ, (𝓣).ConvAll (b ^ k) := by
    intro b hb k
    induction k with
    | zero => rw [pow_zero]; simpa using (TeichLift.convAll_π_pow (T := 𝓣) 0)
    | succ k ih => rw [pow_succ]; exact ih.mul hb
  rcases n with k | k
  · rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, TeichLift.piB_val]
    exact TeichLift.convAll_π_pow k
  · rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    have : (((𝓣).piB⁻¹ : ((𝓣).B)ˣ) : (𝓣).B) = IsLocalization.Away.invSelf (𝓣).π :=
      Units.inv_eq_of_mul_eq_one_right (by rw [TeichLift.piB_val]; exact IsLocalization.Away.mul_invSelf _)
    rw [this]
    exact hpow _ TeichLift.convAll_invSelf _
theorem wittFpbarToB_zpow_mul (n : ℤ) (w : W̄) :
    wittFpbarToB p ((algebraMap W̄ (WFrac p) p) ^ n * algebraMap W̄ (WFrac p) w) =
      (((𝓣).piB ^ n : ((𝓣).B)ˣ) : (𝓣).B) * algebraMap (WC p) (𝓣).B (wittFpbarToWC p w) := by
  have hP : IsUnit (algebraMap W̄ (WFrac p) p) :=
    ((map_ne_zero_iff _ (IsFractionRing.injective W̄ (WFrac p))).2
      (WittVector.irreducible p).ne_zero).isUnit
  have e1 : (algebraMap W̄ (WFrac p) p) ^ n = ((hP.unit ^ n : (WFrac p)ˣ) : WFrac p) := by
    rw [Units.val_zpow_eq_zpow_val, IsUnit.unit_spec]
  have e2 : Units.map (wittFpbarToB p : WFrac p →* (𝓣).B) hP.unit = (𝓣).piB := by
    ext
    rw [Units.coe_map, IsUnit.unit_spec, MonoidHom.coe_coe, wittFpbarToB_p, TeichLift.piB_val]
  rw [map_mul, e1, wittFpbarToB_algebraMap, ← e2, ← map_zpow, Units.coe_map, MonoidHom.coe_coe]
theorem convAll_wittFpbarToB (x : WFrac p) : (𝓣).ConvAll (wittFpbarToB p x) := by
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact TeichLift.convAll_zero
  obtain ⟨n, u, rfl⟩ := exists_eq_zpow_mul x hx
  rw [wittFpbarToB_zpow_mul]
  exact (convAll_piB_zpow n).mul
    (TeichLift.convAll_algebraMap_of_mem_int (wittFpbarToWC_mem_int (u : W̄)))
theorem wittFpbarToB_mem_Edag (x : WFrac p) : wittFpbarToB p x ∈ (𝓣).Edag :=
  (𝓣).Econ_le_Edag ⟨1 / 2, by norm_num, by norm_num⟩ (convAll_wittFpbarToB x _ (by norm_num) (by norm_num))
variable (p) in

def wittFpbarToEdag : WFrac p →+* (𝓣).Edag :=
  (wittFpbarToB p).codRestrict _ wittFpbarToB_mem_Edag
variable (p) in

def wittFpbarToTilde : WFrac p →+* (𝓣).RobbaTilde := (𝓣).edagToTilde.comp (wittFpbarToEdag p)
theorem isUnit_frobenius_fractionField (y : nonZeroDivisors W̄) :
    IsUnit ((algebraMap W̄ (WFrac p)).comp WittVector.frobenius (y : W̄)) := by
  refine Ne.isUnit ((map_ne_zero_iff _ (IsFractionRing.injective W̄ (WFrac p))).2 fun h => ?_)
  apply nonZeroDivisors.coe_ne_zero y
  apply (WittVector.frobeniusEquiv p (Fpbar p)).injective
  rw [map_zero]
  exact h
variable (p) in

def frobFrac : WFrac p →+* WFrac p :=
  IsLocalization.lift (M := nonZeroDivisors W̄) (isUnit_frobenius_fractionField (p := p))
theorem padicIntToWittFpbar_injective : Function.Injective (padicIntToWittFpbar (p := p)) :=
  (WittVector.map_injective _ (ZMod.castHom (dvd_refl p) (Fpbar p)).injective).comp
    (WittVector.equiv p).symm.injective
theorem isUnit_padicInt_to_wittFraction (y : nonZeroDivisors ℤ_[p]) :
    IsUnit ((algebraMap W̄ (WFrac p)).comp padicIntToWittFpbar (y : ℤ_[p])) :=
  Ne.isUnit ((map_ne_zero_iff _ (IsFractionRing.injective W̄ (WFrac p))).2
    ((map_ne_zero_iff _ padicIntToWittFpbar_injective).2 (nonZeroDivisors.coe_ne_zero y)))
variable (p) in

def padicToWFrac : ℚ_[p] →+* WFrac p :=
  IsLocalization.lift (M := nonZeroDivisors ℤ_[p]) (S := ℚ_[p]) (isUnit_padicInt_to_wittFraction (p := p))
variable (p) in

def padicToTilde : ℚ_[p] →+* (𝓣).RobbaTilde := (wittFpbarToTilde p).comp (padicToWFrac p)
end Tilde
section Fixed
open PhiGamma EigenWitt Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "W̄" => WittVector p (Fpbar p)
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
end Fixed
end WittTilt
end GroundTheory.PAdicHodge


