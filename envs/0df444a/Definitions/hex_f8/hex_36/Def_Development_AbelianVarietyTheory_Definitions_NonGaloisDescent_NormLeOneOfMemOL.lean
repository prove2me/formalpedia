-- Prove2me | Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T22:43:16.765857+00:00
-- url     : https://prove2.me/theorems/f83664dc-cabd-51f0-a064-11fd6a1bd6e5
-- title:
--   Norm Le One Of Mem OL
-- statement:
--   Definitions and structural lemmas for Norm Le One Of Mem OL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NormLeOneOfMemOL.lean

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_7a.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InvertibleSpanSingleton
import Definitions.hex_15.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NilpotentOfNotIsUnit
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_2d.hex_f1.Thm_GlobalTheory_MemLoc_CrisUnique_unique
import Theorems.hex_42.hex_37.Thm_GlobalTheory_MemLoc_exists_zeta_eps
import Theorems.hex_13.hex_1c.Thm_GlobalTheory_MemLoc_ker_theta_eq_span_xi
import Theorems.hex_d4.hex_d2.Thm_GlobalTheory_Per_AinfComplete_main
import Theorems.hex_25.hex_df.Thm_GlobalTheory_PrincipalCompletion_complete
import Theorems.hex_07.hex_81.Thm_GlobalTheory_RingBasics_mem_OC
import Theorems.hex_94.hex_d8.Thm_GlobalTheory_RingIface_sigA_coeff
import Theorems.hex_a4.hex_a0.Thm_GlobalTheory_RingIface_sigO_coe
import Theorems.hex_ad.hex_9c.Thm_IntegralActionCoe_Bridge_sigO_coe
import Theorems.hex_12.hex_3b.Thm_IntegralComplexMem_Bridge_RingBasics_mem_OC
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_9a.hex_57.Thm_P2M_FrobeniusComplexCoe_Bridge_RingBasics__C_coe_e56a5bd41671
import Theorems.hex_61.hex_4c.Thm_P2M_FrobeniusTiltMul_Bridge_RingBasics__F_mul_abae509d5d1b
import Theorems.hex_98.hex_a5.Thm_P2M_FrobeniusTiltOne_Bridge_RingBasics__F_one_e4ceeab537eb
import Theorems.hex_d4.hex_7a.Thm_P2M_GlobalTheory_Prism_Delta_map___of_map___51a3f1233256
import Theorems.hex_1d.hex_69.Thm_P2M_GlobalTheory_RingBasics__C_coe_8a27c7944a94
import Theorems.hex_78.hex_a0.Thm_P2M_GlobalTheory_RingBasics__F_mul_190536e81fac
import Theorems.hex_84.hex_a5.Thm_P2M_GlobalTheory_RingBasics__F_one_34abc0347d99
import Theorems.hex_60.hex_1b.Thm_P2M_GlobalTheory_RingBasics____A_824f057020de
import Theorems.hex_68.hex_1d.Thm_P2M_ThetaFrobeniusA_Bridge_RingBasics____A_de3a67032ae3
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext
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
import Theorems.hex_8a.hex_9c.Thm_SigmaCoeffA_Bridge_sigA_coeff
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open scoped Formalism.Per
namespace GlobalTheory.Prism
variable {l : ℕ} [hl : Fact l.Prime]
variable (l) in

def galTilt : GQ l →* (OCb l ≃+* OCb l) where
  toFun g := RingEquiv.ofRingHom (Per.σF g) (Per.σF g⁻¹)
    (RingHom.ext fun x => by
      rw [RingHom.comp_apply, ← GlobalTheory.RingBasics.σF_mul, mul_inv_cancel, GlobalTheory.RingBasics.σF_one]; rfl)
    (RingHom.ext fun x => by
      rw [RingHom.comp_apply, ← GlobalTheory.RingBasics.σF_mul, inv_mul_cancel, GlobalTheory.RingBasics.σF_one]; rfl)
  map_one' := RingEquiv.ext fun x => GlobalTheory.RingBasics.σF_one x
  map_mul' g h := RingEquiv.ext fun x => GlobalTheory.RingBasics.σF_mul g h x
variable (l) in

def galW : GQ l →* (WCb l ≃ₐ[ℤ_[l]] WCb l) where
  toFun g := mapAlgEquivW l (autCb l (galTilt l g))
  map_one' := by
    ext x n
    simp [mapAlgEquivW, mapEquivW, WittVector.map_coeff, autCb_one]
  map_mul' g h := by
    ext x n
    simp [mapAlgEquivW, mapEquivW, WittVector.map_coeff, autCb_mul]
theorem galW_inclW (g : GQ l) (a : Ainf l) : galW l g (inclW l a) = inclW l (Per.σA g a) :=
  WittVector.ext fun n => (autCb_alg l (galTilt l g) (a.coeff n)).trans
    (congrArg (algebraMap (OCb l) (Cb l)) (GlobalTheory.RingIface.sigA_coeff l g a n).symm)
theorem frobW_inclW (a : Ainf l) : frobW l (inclW l a) = inclW l (WittVector.frobenius a) := by
  rw [WittVector.frobenius_eq_map_frobenius]
  exact WittVector.ext fun n => (map_pow (algebraMap (OCb l) (Cb l)) (a.coeff n) l).symm
theorem ainf_torsionFree (x : Ainf l) (h : (l : Ainf l) * x = 0) : x = 0 :=
  WittVector.eq_zero_of_p_mul_eq_zero x (by rw [mul_comm, h])
theorem frobenius_eq_pow_add (a : Ainf l) : ∃ b, WittVector.frobenius a = a ^ l + (l : Ainf l) * b := by
  have h : WittVector.frobenius a - a ^ l ∈ RingHom.ker (WittVector.constantCoeff (p := l) (R := OCb l)) := by
    rw [RingHom.mem_ker, map_sub, map_pow, WittVector.constantCoeff_apply,
      WittVector.coeff_frobenius_charP, WittVector.constantCoeff_apply, sub_self]
  rw [WittVector.ker_constantCoeff, Ideal.mem_span_singleton] at h
  obtain ⟨b, hb⟩ := h
  exact ⟨b, by linear_combination hb⟩
variable (l) in

def ainfDelta : Delta l (Ainf l) :=
  Delta.ofLift l WittVector.frobenius ainf_torsionFree frobenius_eq_pow_add
variable (l) in

theorem theta_onto : Function.Surjective (Per.θ l) := by
  refine surjective_fontaineTheta fun x => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : ℂ_[l]) hl.out.pos
  have hy1 : y ∈ 𝓞_ℂ_[l] := by
    have := (GlobalTheory.RingBasics.mem_OC _).1 x.2
    rw [← hy, norm_pow] at this
    exact (GlobalTheory.RingBasics.mem_OC _).2 ((pow_le_one_iff_of_nonneg (norm_nonneg _) hl.out.ne_zero).1 this)
  refine ⟨Ideal.Quotient.mk _ ⟨y, hy1⟩, ?_⟩
  rw [frobenius_def, ← map_pow]
  exact congrArg _ (Subtype.ext hy)
variable (l) in

theorem exists_generator : ∃ ξ : Ainf l, RingHom.ker (Per.θ l) = Ideal.span {ξ} ∧ ξ ≠ 0 ∧
    Per.θ l (WittVector.frobenius ξ) = (l : OC l) := by
  obtain ⟨ζ, e, h0, -, h1, hr⟩ := GlobalTheory.MemLoc.exists_zeta_eps l
  have he : e.untilt = 1 := Subtype.ext (by
    have := hr 0
    rw [h0, map_one] at this
    exact this)
  have hE : GlobalTheory.MemLoc.IsEps e := ⟨he, fun hh => h1 (by
    apply (algebraMap (Om l) ℂ_[l]).injective
    rw [← hr 1, map_one]
    exact congrArg Subtype.val hh)⟩
  have h : Per.θ l (WittVector.frobenius (GlobalTheory.MemLoc.xi e)) = (l : OC l) := by
    have h2 : Per.θ l (WittVector.frobenius (Per.tm ((frobeniusEquiv (Per.Fl l) l).symm e))) = 1 := by
      rw [WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller, frobenius_def,
        frobeniusEquiv_symm_pow_p, WittVector.fontaineTheta_teichmuller, he]
    simp only [GlobalTheory.MemLoc.xi, map_sum, map_pow, h2]
    simp
  refine ⟨GlobalTheory.MemLoc.xi e, GlobalTheory.MemLoc.ker_theta_eq_span_xi hE, fun h0 => ?_, h⟩
  rw [h0, map_zero, map_zero] at h
  exact (Nat.cast_ne_zero.2 hl.out.ne_zero) h.symm
variable (l) in

def ainfQuot : (Ainf l ⧸ RingHom.ker (Per.θ l)) ≃+* OC l :=
  RingHom.quotientKerEquivOfSurjective (theta_onto l)
variable (l) in

def ainfC : Obj l (OC l) where
  A := Ainf l
  D := ainfDelta l
  I := RingHom.ker (Per.θ l)
  inv := by
    obtain ⟨ξ, h, h0, -⟩ := exists_generator l
    rw [h]
    exact invertible_span_singleton (mem_nonZeroDivisors_of_ne_zero h0)
  complete := by
    obtain ⟨ξ, h, -, -⟩ := exists_generator l
    have h1 : Per.θ l ξ = 0 := by
      rw [← RingHom.mem_ker, h]; exact Ideal.mem_span_singleton_self ξ
    rw [h, ← Ideal.span_insert]
    exact (GlobalTheory.Per.AinfComplete.main l ξ fun hu => (hu.map (Per.θ l)).ne_zero h1).1
  l_mem := by
    obtain ⟨ξ, h, -, h1⟩ := exists_generator l
    have e : (l : Ainf l) = ((l : Ainf l) - WittVector.frobenius ξ) + WittVector.frobenius ξ := by ring
    rw [e]
    refine Submodule.add_mem_sup ?_ (Ideal.mem_map_of_mem (ainfDelta l).φ ?_)
    · rw [RingHom.mem_ker, map_sub, h1, map_natCast, sub_self]
    · rw [h]; exact Ideal.mem_span_singleton_self ξ
  bdd := ⟨0, fun x ⟨m, hm⟩ => by
    have h := congrArg (ainfQuot l) hm
    rw [map_mul, map_pow, map_natCast, map_zero] at h
    have h2 := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 hl.out.ne_zero))
    rw [pow_zero, one_mul]
    exact (ainfQuot l).injective (h2.trans (map_zero _).symm)⟩
  str := (ainfQuot l).symm.toRingHom
theorem norm_le_one_of_mem_OL (K : FinExt l) (x : ↥(OL K)) : ‖((x : ↥K.1) : Om l)‖ ≤ 1 := by
  have h : IsIntegral ℤ_[l] ((x : ↥K.1) : Om l) :=
    (isIntegral_algHom_iff (K.1.val.restrictScalars ℤ_[l]) K.1.val.toRingHom.injective).2 x.2
  rw [← PadicAlgCl.spectralNorm_eq, spectralNorm,
    spectralValue_le_one_iff (minpoly.monic (Algebra.IsIntegral.isIntegral _))]
  intro n
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[l] h, Polynomial.coeff_map]
  exact ((minpoly ℤ_[l] _).coeff n).2
def intToOC (K : FinExt l) : ↥(OL K) →+* OC l :=
  ((algebraMap (Om l) ℂ_[l]).comp (K.1.val.toRingHom.comp (OL K).val.toRingHom)).codRestrict _ fun x =>
    (GlobalTheory.RingBasics.mem_OC _).2 ((PadicComplex.norm_extends l _).trans_le (norm_le_one_of_mem_OL K x))
def ainfObj (K : FinExt l) : Obj l ↥(OL K) := (ainfC l).restrict (intToOC K)
structure IsAinf (K : FinExt l) (P : Obj l ↥(OL K)) (e : P.A ≃+* Ainf l) : Prop where
  e_φ : ∀ a, e (P.D.φ a) = WittVector.frobenius (e a)
  e_I : ∀ a, a ∈ P.I ↔ Per.θ l (e a) = 0
  e_str : ∀ (x : ↥(OL K)) (a : P.A), Ideal.Quotient.mk P.I a = P.str x →
    ((Per.θ l (e a) : OC l) : ℂ_[l]) = (((x : ↥K.1) : Om l) : ℂ_[l])
def ainfId (K : FinExt l) : (ainfObj K).A ≃+* Ainf l := RingEquiv.refl (Ainf l)
theorem isAinf_ainfObj (K : FinExt l) : IsAinf K (ainfObj K) (ainfId K) where
  e_φ _ := rfl
  e_I _ := Iff.rfl
  e_str x a h := by
    have h1 : ainfQuot l (Ideal.Quotient.mk _ a) = ainfQuot l ((ainfQuot l).symm (intToOC K x)) :=
      congrArg (ainfQuot l) h
    rw [RingEquiv.apply_symm_apply] at h1
    exact congrArg Subtype.val h1
namespace IsAinf
variable {K : FinExt l} {P : Obj l ↥(OL K)} {e : P.A ≃+* Ainf l}
theorem mk_eq_str_iff (H : IsAinf K P e) (x : ↥(OL K)) (a : P.A) :
    Ideal.Quotient.mk P.I a = P.str x ↔ Per.θ l (e a) = intToOC K x := by
  refine ⟨fun h => Subtype.ext (H.e_str x a h), fun h => ?_⟩
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (P.str x)
  rw [← hb, Ideal.Quotient.eq, H.e_I, map_sub, map_sub, h, sub_eq_zero]
  exact (Subtype.ext (H.e_str x b hb)).symm
def galHom (H : IsAinf K P e) (g : ↥(GK K)) : Hom P P where
  f := e.symm.toRingHom.comp ((Per.σA (g : GQ l)).comp e.toRingHom)
  f_δ := P.D.map_δ_of_map_φ P.D
    (fun x hx => e.injective (by
      rw [map_zero]; apply ainf_torsionFree; rw [← map_natCast e, ← map_mul, hx, map_zero]))
    _ fun a => e.injective (by
      change e (e.symm (Per.σA (g : GQ l) (e (P.D.φ a)))) = e (P.D.φ (e.symm (Per.σA (g : GQ l) (e a))))
      rw [H.e_φ, H.e_φ, e.apply_symm_apply, e.apply_symm_apply, WittVector.frobenius_eq_map_frobenius]
      exact WittVector.ext fun n => ((GlobalTheory.RingIface.sigA_coeff l (g : GQ l) _ n).trans
        (map_pow (Per.σF (g : GQ l)) ((e a).coeff n) l)).trans
        (congrArg (· ^ l) (GlobalTheory.RingIface.sigA_coeff l (g : GQ l) (e a) n).symm))
  f_I a ha := by
    rw [H.e_I] at ha ⊢
    change Per.θ l (e (e.symm (Per.σA (g : GQ l) (e a)))) = 0
    rw [e.apply_symm_apply, GlobalTheory.RingBasics.θ_σA, ha, map_zero]
  f_str x a h := by
    rw [H.mk_eq_str_iff] at h ⊢
    change Per.θ l (e (e.symm (Per.σA (g : GQ l) (e a)))) = _
    rw [e.apply_symm_apply, GlobalTheory.RingBasics.θ_σA, h]
    apply Subtype.ext
    refine (GlobalTheory.RingIface.sigO_coe l (g : GQ l) _).trans ?_
    change Per.σC (g : GQ l) (((x : ↥K.1) : Om l) : ℂ_[l]) = (((x : ↥K.1) : Om l) : ℂ_[l])
    rw [GlobalTheory.RingBasics.σC_coe, (IntermediateField.mem_fixingSubgroup_iff _ _).1 g.2 _ (x : ↥K.1).2]
theorem e_galHom (H : IsAinf K P e) (g : ↥(GK K)) (a : P.A) :
    e ((H.galHom g).f a) = Per.σA (g : GQ l) (e a) := e.apply_symm_apply _
end IsAinf
def ainfHom (K : FinExt l) (g : ↥(GK K)) : Hom (ainfObj K) (ainfObj K) := (isAinf_ainfObj K).galHom g
structure Realises (K : FinExt l) (E : FCrys l ↥(OL K)) (P : Obj l ↥(OL K))
    (e : P.A ≃+* Ainf l) (T : Type) [AddCommGroup T] [Module ℤ_[l] T]
    (ρ : ↥(GK K) → (T →ₗ[ℤ_[l]] T))
    (j : E.M P →ₛₗ[(inclW l).comp e.toRingHom] (WCb l ⊗[ℤ_[l]] T)) : Prop where
  ainf : IsAinf K P e
  bc : SemiBC j
  j_φ : ∀ (d : ↥P.I), (d : P.A) ≠ 0 → ∀ (x m : E.M P) (k : ℕ), IsFrac (d : P.A) (E.Φ P d x) m k →
    inclW l (e d) ^ k • TensorProduct.map (frobW l).toLinearMap LinearMap.id (j x) = j m
  j_act : ∀ (g : ↥(GK K)) (x : E.M P),
    j (E.tr (ainf.galHom g) x) = TensorProduct.map (galW l (g : GQ l)).toLinearMap (ρ g) (j x)
def IsRealisation (K : FinExt l) (E : FCrys l ↥(OL K)) (T : Type) [AddCommGroup T] [Module ℤ_[l] T]
    (ρ : ↥(GK K) → (T →ₗ[ℤ_[l]] T)) : Prop :=
  ∃ j, Realises K E (ainfObj K) (ainfId K) T ρ j
theorem SemiBC.hom_ext {A B M N Q : Type} [CommRing A] [CommRing B] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module B N] [AddCommGroup Q] [Module B Q] {f : A →+* B} {u : M →ₛₗ[f] N}
    (h : SemiBC u) {w w' : N →ₗ[B] Q} (hw : ∀ x, w (u x) = w' (u x)) : w = w' :=
  (h Q (w'.comp u)).unique hw fun _ => rfl
theorem SemiBC.comp_equiv {A B M N N' : Type} [CommRing A] [CommRing B] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module B N] [AddCommGroup N'] [Module B N'] {f : A →+* B} {u : M →ₛₗ[f] N}
    (h : SemiBC u) (s : N ≃ₗ[B] N') : SemiBC (s.toLinearMap.comp u) := by
  intro Q _ _ v
  obtain ⟨w, hw, hu⟩ := h Q v
  refine ⟨w.comp s.symm.toLinearMap, fun x => by simp [hw], fun w' hw' => ?_⟩
  rw [← hu (w'.comp s.toLinearMap) hw']
  ext y; simp
theorem eq_of_isFrac {A : Type} [CommRing A] [IsDomain A] {d : A} (hd : d ≠ 0) (y m : A) (k : ℕ)
    (h : IsFrac d (algebraMap A (Localization.Away d) y) m k) : m = d ^ k * y := by
  have h' : LocalizedModule.mk y (1 : Submonoid.powers d) = _ := h
  rw [LocalizedModule.mk_eq] at h'
  obtain ⟨⟨_, a, rfl⟩, ha⟩ := h'
  have h1 : d ^ a * (d ^ k * y) = d ^ a * m := by simpa [Submonoid.smul_def] using ha
  exact (mul_left_cancel₀ (pow_ne_zero _ hd) h1).symm
instance faithfullyFlat_WCb : Module.FaithfullyFlat ℤ_[l] (WCb l) := by
  have hi : Function.Injective (algebraMap ℤ_[l] (WCb l)) :=
    (WittVector.map_injective _ (ZMod.castHom_injective (Cb l))).comp (WittVector.equiv l).symm.injective
  have : Module.IsTorsionFree ℤ_[l] (WCb l) := by
    rw [Module.isTorsionFree_iff_algebraMap_injective]; exact hi
  rw [Module.FaithfullyFlat.iff_flat_and_proper_ideal]
  refine ⟨inferInstance, fun I hI h => ?_⟩
  have h1 : I • (⊤ : Submodule ℤ_[l] (WCb l)) ≤
      (RingHom.ker (WittVector.constantCoeff (p := l) (R := Cb l))).restrictScalars ℤ_[l] := by
    refine Submodule.smul_le.2 fun r hr y _ => ?_
    have h2 := IsLocalRing.le_maximalIdeal hI hr
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h2
    obtain ⟨c, rfl⟩ := h2
    rw [Submodule.restrictScalars_mem, RingHom.mem_ker, Algebra.smul_def, map_mul, map_mul, map_natCast,
      map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, zero_mul]
  have h3 := h1 (h.ge (Submodule.mem_top (x := (1 : WCb l))))
  rw [Submodule.restrictScalars_mem, RingHom.mem_ker, map_one] at h3
  exact one_ne_zero h3
theorem one_tmul_injective (T : Type) [AddCommGroup T] [Module ℤ_[l] T] :
    Function.Injective fun t : T => (1 : WCb l) ⊗ₜ[ℤ_[l]] t :=
  Module.FaithfullyFlat.tensorProduct_mk_injective (A := ℤ_[l]) (B := WCb l) T
namespace Realises
variable {K : FinExt l} {E : FCrys l ↥(OL K)} {P : Obj l ↥(OL K)} {e : P.A ≃+* Ainf l}
  {T : Type} [AddCommGroup T] [Module ℤ_[l] T] {ρ ρ' : ↥(GK K) → (T →ₗ[ℤ_[l]] T)}
  {j : E.M P →ₛₗ[(inclW l).comp e.toRingHom] (WCb l ⊗[ℤ_[l]] T)}
theorem end_ext (bc : SemiBC j) (s : WCb l ≃ₐ[ℤ_[l]] WCb l) {r r' : T →ₗ[ℤ_[l]] T}
    (h : ∀ x, TensorProduct.map s.toLinearMap r (j x) = TensorProduct.map s.toLinearMap r' (j x)) :
    r = r' := by
  have key : ∀ (r : T →ₗ[ℤ_[l]] T) (y : WCb l ⊗[ℤ_[l]] T),
      TensorProduct.map s.symm.toLinearMap LinearMap.id (TensorProduct.map s.toLinearMap r y) =
        r.baseChange (WCb l) y := fun r y => by
    induction y with
    | zero => simp
    | tmul a t => simp
    | add y z hy hz => simp only [map_add, hy, hz]
  have h1 : r.baseChange (WCb l) = r'.baseChange (WCb l) :=
    bc.hom_ext fun x => by rw [← key, ← key, h]
  ext t
  apply one_tmul_injective (l := l) T
  simpa using LinearMap.congr_fun h1 (1 ⊗ₜ t)
theorem ρ_unique (H : Realises K E P e T ρ j) (H' : Realises K E P e T ρ' j) : ρ = ρ' :=
  funext fun g => end_ext H.bc (galW l (g : GQ l)) fun x => (H.j_act g x).symm.trans (H'.j_act g x)
end Realises
def unitMap {K : FinExt l} (P : Obj l ↥(OL K)) (e : P.A ≃+* Ainf l) :
    (FCrys.unit l ↥(OL K)).M P →ₛₗ[(inclW l).comp e.toRingHom] (WCb l ⊗[ℤ_[l]] ℤ_[l]) :=
  (TensorProduct.AlgebraTensorModule.rid ℤ_[l] (WCb l) (WCb l)).symm.toLinearMap.comp
    ((inclW l).comp e.toRingHom).toSemilinearMap
theorem IsAinf.realises_unit {K : FinExt l} {P : Obj l ↥(OL K)} {e : P.A ≃+* Ainf l} (H : IsAinf K P e) :
    Realises K (FCrys.unit l ↥(OL K)) P e ℤ_[l] (fun _ => LinearMap.id) (unitMap P e) where
  ainf := H
  bc := (semiBC_self _).comp_equiv _
  j_φ d hd x m k h := by
    have : IsDomain P.A := e.toMulEquiv.isDomain
    have key : ∀ x m : P.A, m = (d : P.A) ^ k * P.D.φ x →
        inclW l (e d) ^ k • TensorProduct.map (frobW l).toLinearMap LinearMap.id
          (inclW l (e x) ⊗ₜ[ℤ_[l]] (1 : ℤ_[l])) = inclW l (e m) ⊗ₜ[ℤ_[l]] (1 : ℤ_[l]) := by
      rintro x _ rfl
      have h3 : inclW l (e ((d : P.A) ^ k * P.D.φ x)) =
          inclW l (e d) ^ k * inclW l (WittVector.frobenius (e x)) := by
        rw [← H.e_φ]
        exact (map_mul ((inclW l).comp e.toRingHom) _ _).trans
          (congrArg (· * inclW l (e (P.D.φ x))) (map_pow ((inclW l).comp e.toRingHom) _ _))
      have h4 := h3.trans (congrArg (inclW l (e d) ^ k * ·) (frobW_inclW (e x)).symm)
      refine Eq.trans ?_ (congrArg (fun y : WCb l => y ⊗ₜ[ℤ_[l]] (1 : ℤ_[l])) h4.symm)
      rw [TensorProduct.map_tmul, TensorProduct.smul_tmul', smul_eq_mul, AlgHom.toLinearMap_apply,
        LinearMap.id_apply]
    exact key x m (eq_of_isFrac hd _ _ k h)
  j_act g x :=
    congrArg (fun y : WCb l => y ⊗ₜ[ℤ_[l]] (1 : ℤ_[l]))
      ((congrArg (inclW l) (H.e_galHom g x)).trans (galW_inclW _ _).symm)
example (K : FinExt l) : unitMap (ainfObj K) (ainfId K) (1 : Ainf l) ≠ 0 := fun h => by
  have h1 : (1 : WCb l) ⊗ₜ[ℤ_[l]] (1 : ℤ_[l]) = (1 : WCb l) ⊗ₜ[ℤ_[l]] (0 : ℤ_[l]) := by
    rw [TensorProduct.tmul_zero]
    exact (congrArg (fun y : WCb l => y ⊗ₜ[ℤ_[l]] (1 : ℤ_[l])) (map_one (inclW l)).symm).trans h
  exact one_ne_zero (one_tmul_injective (l := l) ℤ_[l] h1)
example (K : FinExt l) (ρ : ↥(GK K) → (ℤ_[l] →ₗ[ℤ_[l]] ℤ_[l]))
    (H : Realises K (FCrys.unit l ↥(OL K)) (ainfObj K) (ainfId K) ℤ_[l] ρ (unitMap _ _)) (g : ↥(GK K)) :
    ρ g = LinearMap.id :=
  congrFun (H.ρ_unique (isAinf_ainfObj K).realises_unit) g
example (K : FinExt l) (ρ : ↥(GK K) → (PUnit →ₗ[ℤ_[l]] PUnit)) :
    ¬ IsRealisation K (FCrys.unit l ↥(OL K)) PUnit ρ := by
  rintro ⟨j, H⟩
  obtain ⟨w, hw, -⟩ := H.bc (WCb l) ((inclW l).comp (ainfId K).toRingHom).toSemilinearMap
  have h := hw (1 : Ainf l)
  have h0 : ∀ y, w y = 0 := fun y => by rw [Subsingleton.elim y 0, map_zero]
  exact zero_ne_one (((h0 _).symm.trans h).trans (map_one (inclW l)))
example (K : FinExt l) : ((l : ℕ) : Ainf l) ∉ (ainfObj K).I := fun h => by
  have h1 : Per.θ l ((l : ℕ) : Ainf l) = 0 := h
  rw [map_natCast] at h1
  exact (Nat.cast_ne_zero.2 hl.out.ne_zero) h1
end GlobalTheory.Prism


