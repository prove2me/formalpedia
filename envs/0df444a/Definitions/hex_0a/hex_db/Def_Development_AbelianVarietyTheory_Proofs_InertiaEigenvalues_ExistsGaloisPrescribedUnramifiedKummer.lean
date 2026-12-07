-- Prove2me | Definitions.hex_0a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisPrescribedUnramifiedKummer
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisPrescribedUnramifiedKummer
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T11:15:49.733753+00:00
-- url     : https://prove2.me/theorems/0adb73f7-ab0a-52c9-8999-f1d376049600
-- title:
--   Exists Galois Prescribed Unramified Kummer
-- statement:
--   Definitions and structural lemmas for Exists Galois Prescribed Unramified Kummer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGaloisPrescribedUnramifiedKummer.lean

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c0.hex_74.Thm_GlobalTheory_BKReal_exists_gen
import Theorems.hex_89.hex_23.Thm_GlobalTheory_BKReal_intToOC_thetaW
import Theorems.hex_0d.hex_81.Thm_GlobalTheory_BKReal_sigma_pow_teich
import Theorems.hex_1c.hex_e6.Thm_GlobalTheory_BKReal_span_teich
import Theorems.hex_b4.hex_c1.Thm_GlobalTheory_BKReal_wA_teich
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_06.hex_46.Thm_GlobalTheory_BK_Raises_pow_mem
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_00.hex_16.Thm_GlobalTheory_Decompl_Near_add
import Theorems.hex_d4.hex_f6.Thm_GlobalTheory_Decompl_Near_mul
import Theorems.hex_cc.hex_a4.Thm_GlobalTheory_Decompl_Near_pow_mul
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_2b.hex_c0.Thm_GlobalTheory_ExpImage_Lifts_add
import Theorems.hex_b9.hex_eb.Thm_GlobalTheory_ExpImage_Lifts_frob
import Theorems.hex_81.hex_4a.Thm_GlobalTheory_ExpImage_Lifts_mul
import Theorems.hex_67.hex_cd.Thm_GlobalTheory_ExpImage_Solv_add
import Theorems.hex_b6.hex_88.Thm_GlobalTheory_ExpImage_Solv_mul
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero
import Theorems.hex_79.hex_d3.Thm_GlobalTheory_FrobInj_pow_mem
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_30.hex_61.Thm_GlobalTheory_MemLoc_IsTiltOf_untilt_eq
import Theorems.hex_5c.hex_7c.Thm_GlobalTheory_MemLoc_ULaws_iota_injective
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_d7.hex_85.Thm_GlobalTheory_UnramIdem_exists_gen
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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.Decompl.crd_tmul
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
namespace GlobalTheory.TameFrob
open GlobalTheory.BKReal Polynomial IntermediateField
variable (l : ℕ) [hl : Fact l.Prime] (a : ℕ) [NeZero a]
theorem finite_Wq : Module.Finite ℤ_[l] (Wq l a) := by
  classical
  have := Fintype.ofFinite (Fq l a)
  exact ⟨⟨Finset.univ.image (WittVector.teichmuller l), by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, span_teich]⟩⟩
def iotaO : Wq l a →+* Om l :=
  (algebraMap ↥(unrExt l a).1 (Om l)).comp
    ((algebraMap ↥(OL (unrExt l a)) ↥(unrExt l a).1).comp (thetaW a (unrExt l a)).toRingHom)
theorem iotaO_algebraMap (u : ℤ_[l]) :
    iotaO l a (algebraMap ℤ_[l] (Wq l a) u) = algebraMap ℚ_[l] (Om l) u := by
  simp only [iotaO, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
  rfl
theorem iotaO_teich {z : Fq l a} {ω : Om l} (hz : IsTiltOf ω (l ^ a - 1) (Fq.val l a z)) :
    iotaO l a (WittVector.teichmuller l z) = ω := by
  apply (algebraMap (Om l) ℂ_[l]).injective
  have h := congrArg (fun y : OC l => (y : ℂ_[l]))
    (intToOC_thetaW a (unrExt l a) (WittVector.teichmuller l z))
  rw [wA_teich, WittVector.fontaineTheta_teichmuller] at h
  exact h.trans (GlobalTheory.MemLoc.IsTiltOf.untilt_eq hz)
theorem iotaO_mem (w : Wq l a) : iotaO l a w ∈ Kunr l a :=
  ((thetaW a (unrExt l a) w : ↥(unrExt l a).1)).2
theorem iotaO_injective : Function.Injective (iotaO l a) := by
  have := finite_Wq l a
  have hc : Function.Injective ((iotaO l a).comp (algebraMap ℤ_[l] (Wq l a))) := fun u v h => by
    simp only [RingHom.comp_apply, iotaO_algebraMap] at h
    exact Subtype.val_injective ((algebraMap ℚ_[l] (Om l)).injective h)
  refine (RingHom.injective_iff_ker_eq_bot _).2 (Ideal.eq_bot_of_comap_eq_bot (R := ℤ_[l]) ?_)
  rw [RingHom.comap_ker]
  exact (RingHom.injective_iff_ker_eq_bot _).1 hc
def iota : Wq l a →+* ↥(Kunr l a) := (iotaO l a).codRestrict (Kunr l a) (iotaO_mem l a)
@[simp] theorem coe_iota (w : Wq l a) : ((iota l a w : ↥(Kunr l a)) : Om l) = iotaO l a w := rfl
theorem iota_injective : Function.Injective (iota l a) := fun x y h =>
  iotaO_injective l a (by rw [← coe_iota, h, coe_iota])
theorem exists_gen' : ∃ (z : Fq l a) (ω : Om l), IsPrimitiveRoot ω (l ^ a - 1) ∧
    iotaO l a (WittVector.teichmuller l z) = ω := by
  obtain ⟨z, ω, hω, hz, -⟩ := exists_gen l a
  exact ⟨z, ω, hω, iotaO_teich l a hz⟩
theorem Kunr_le_adjoin {ω : Om l} (hω : IsPrimitiveRoot ω (l ^ a - 1)) : Kunr l a ≤ ℚ_[l]⟮ω⟯ := by
  refine IntermediateField.adjoin_le_iff.2 fun x hx => ?_
  have hx : x ^ l ^ a = x := hx
  rcases eq_or_ne x 0 with rfl | h0
  · exact zero_mem _
  have h1 := one_lt_pow_l l a
  haveI : NeZero (l ^ a - 1) := ⟨by omega⟩
  have h2 : x ^ (l ^ a - 1) = 1 := mul_right_cancel₀ h0 (by rw [← pow_succ, Nat.sub_add_cancel h1.le, hx, one_mul])
  obtain ⟨k, -, rfl⟩ := hω.eq_pow_of_pow_eq_one h2
  exact pow_mem (mem_adjoin_simple_self _ _) k
theorem exists_frac (y : ↥(Kunr l a)) : ∃ w s : Wq l a, s ≠ 0 ∧ (y : Om l) * iotaO l a s = iotaO l a w := by
  obtain ⟨z, ω, hω, hzω⟩ := exists_gen' l a
  have hy : (y : Om l) ∈ (ℚ_[l]⟮ω⟯).toSubalgebra := Kunr_le_adjoin l a hω y.2
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic ω)] at hy
  refine (?_ : ∀ x ∈ Algebra.adjoin ℚ_[l] {ω}, ∃ w s : Wq l a, s ≠ 0 ∧ x * iotaO l a s = iotaO l a w) _ hy
  have hci : Function.Injective ((iotaO l a).comp (algebraMap ℤ_[l] (Wq l a))) := fun u v h => by
    simp only [RingHom.comp_apply, iotaO_algebraMap] at h
    exact Subtype.val_injective ((algebraMap ℚ_[l] (Om l)).injective h)
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    exact ⟨WittVector.teichmuller l z, 1, one_ne_zero, by rw [map_one, mul_one, hx, hzω]⟩
  | algebraMap r =>
    obtain ⟨⟨u, v⟩, huv⟩ := IsLocalization.surj (nonZeroDivisors ℤ_[l]) r
    refine ⟨algebraMap ℤ_[l] (Wq l a) u, algebraMap ℤ_[l] (Wq l a) v, fun h => ?_, ?_⟩
    · have h1 : ((iotaO l a).comp (algebraMap ℤ_[l] (Wq l a))) v = ((iotaO l a).comp (algebraMap ℤ_[l] (Wq l a))) 0 := by
        simp only [RingHom.comp_apply, h, map_zero]
      exact nonZeroDivisors.coe_ne_zero v (hci h1)
    · rw [iotaO_algebraMap, iotaO_algebraMap, ← map_mul]
      exact congrArg (algebraMap ℚ_[l] (Om l)) huv
  | add x y _ _ hx hy =>
    obtain ⟨w1, s1, hs1, h1⟩ := hx
    obtain ⟨w2, s2, hs2, h2⟩ := hy
    refine ⟨w1 * s2 + w2 * s1, s1 * s2, mul_ne_zero hs1 hs2, ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ← h1, ← h2]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨w1, s1, hs1, h1⟩ := hx
    obtain ⟨w2, s2, hs2, h2⟩ := hy
    refine ⟨w1 * w2, s1 * s2, mul_ne_zero hs1 hs2, ?_⟩
    rw [map_mul, map_mul, ← h1, ← h2]
    ring
def algK : Algebra (Wq l a) ↥(Kunr l a) := (iota l a).toAlgebra
attribute [local instance] algK
theorem algebraMap_K (w : Wq l a) : algebraMap (Wq l a) ↥(Kunr l a) w = iota l a w := rfl
theorem isFractionRing : IsFractionRing (Wq l a) ↥(Kunr l a) where
  map_units s := by
    refine IsUnit.mk0 _ fun h => nonZeroDivisors.coe_ne_zero s (iota_injective l a ?_)
    rw [← algebraMap_K, h, map_zero]
  surj y := by
    obtain ⟨w, s, hs, h⟩ := exists_frac l a y
    exact ⟨⟨w, ⟨s, mem_nonZeroDivisors_of_ne_zero hs⟩⟩, Subtype.ext (by simpa [algebraMap_K] using h)⟩
  exists_of_eq h := ⟨1, by rw [iota_injective l a h]⟩
end GlobalTheory.TameFrob
namespace GlobalTheory.TameFrob
open GlobalTheory.BKReal Polynomial IntermediateField
variable (l : ℕ) [hl : Fact l.Prime] (a : ℕ) [NeZero a]
attribute [local instance] algK isFractionRing
def frobRing : ↥(Kunr l a) →+* Om l :=
  IsFractionRing.lift (g := (iotaO l a).comp (sigma l a).toRingEquiv.toRingHom)
    ((iotaO_injective l a).comp (sigma l a).injective)
theorem frobRing_iota (w : Wq l a) : frobRing l a (iota l a w) = iotaO l a (sigma l a w) :=
  IsFractionRing.lift_algebraMap _ w
def frob : ↥(Kunr l a) →ₐ[ℚ_[l]] Om l where
  toRingHom := frobRing l a
  commutes' r := by
    have h : (frobRing l a).comp (algebraMap ℚ_[l] ↥(Kunr l a)) = algebraMap ℚ_[l] (Om l) := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[l]) (RingHom.ext fun u => ?_)
      have h1 : algebraMap ℚ_[l] ↥(Kunr l a) (algebraMap ℤ_[l] ℚ_[l] u) =
          iota l a (algebraMap ℤ_[l] (Wq l a) u) :=
        Subtype.ext (by rw [coe_iota, iotaO_algebraMap]; rfl)
      simp only [RingHom.comp_apply]
      rw [h1, frobRing_iota, AlgEquiv.commutes, iotaO_algebraMap]
      rfl
    exact RingHom.congr_fun h r
theorem frob_root (x : ↥(Kunr l a)) (hx : (x : Om l) ^ l ^ a = x) : frob l a x = (x : Om l) ^ l := by
  obtain ⟨z, ω, hω, hzω⟩ := exists_gen' l a
  rcases eq_or_ne (x : Om l) 0 with h0 | h0
  · rw [show x = 0 from Subtype.ext h0, map_zero, ZeroMemClass.coe_zero, zero_pow hl.out.ne_zero]
  have h1 := one_lt_pow_l l a
  haveI : NeZero (l ^ a - 1) := ⟨by omega⟩
  have h2 : (x : Om l) ^ (l ^ a - 1) = 1 :=
    mul_right_cancel₀ h0 (by rw [← pow_succ, Nat.sub_add_cancel h1.le, hx, one_mul])
  obtain ⟨k, -, hk⟩ := hω.eq_pow_of_pow_eq_one h2
  have hx' : x = iota l a (WittVector.teichmuller l z) ^ k := Subtype.ext (by
    rw [SubmonoidClass.coe_pow, coe_iota, hzω, hk])
  have hs : sigma l a (WittVector.teichmuller l z) = WittVector.teichmuller l z ^ l := by
    simpa using sigma_pow_teich l a 1 z
  rw [hx', map_pow]
  change frobRing l a _ ^ k = _
  rw [frobRing_iota, hs, map_pow, SubmonoidClass.coe_pow, coe_iota, hzω, ← pow_mul, ← pow_mul, mul_comm]
theorem exists_frob : ∃ F : GQ l, ∀ x : Om l, x ^ l ^ a = x → F x = x ^ l := by
  let φ : Om l →ₐ[ℚ_[l]] Om l := (frob l a).liftNormal (Om l)
  refine ⟨AlgEquiv.ofBijective φ φ.normal_bijective, fun x hx => ?_⟩
  have hm : x ∈ Kunr l a := IntermediateField.subset_adjoin _ _ hx
  have h := AlgHom.liftNormal_commutes (frob l a) (Om l) ⟨x, hm⟩
  rw [AlgEquiv.ofBijective_apply]
  exact h.trans (frob_root l a ⟨x, hm⟩ hx)
theorem irreducible_X_pow_add_prime_over_witt (e : ℕ) [NeZero e] : Irreducible (Polynomial.X ^ e + Polynomial.C (l : Wq l a)) := by
  have hP : (Ideal.span {(l : Wq l a)}).IsPrime := by
    rw [← WittVector.ker_constantCoeff]; exact RingHom.ker_isPrime _
  have hmon : (Polynomial.X ^ e + Polynomial.C (l : Wq l a)).Monic := monic_X_pow_add_C _ (NeZero.ne e)
  have hdeg : (Polynomial.X ^ e + Polynomial.C (l : Wq l a)).natDegree = e := natDegree_X_pow_add_C
  have hl0 : (l : Wq l a) ≠ 0 := fun h => by
    have := congrArg (iotaO l a) h
    rw [map_natCast, map_zero] at this
    exact hl.out.ne_zero (by exact_mod_cast this)
  refine Polynomial.IsEisensteinAt.irreducible ⟨?_, ?_, ?_⟩ hP hmon.isPrimitive (by rw [hdeg]; exact Nat.pos_of_ne_zero (NeZero.ne e))
  · rw [hmon.leadingCoeff]
    exact fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h)
  · intro n hn
    rw [hdeg] at hn
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg hn.ne, zero_add, Polynomial.coeff_C]
    split_ifs
    · exact Ideal.mem_span_singleton_self _
    · exact zero_mem _
  · rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (NeZero.ne e).symm, zero_add, Polynomial.coeff_C_zero, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    rintro ⟨c, hc⟩
    have h1 : (l : Wq l a) * (1 - l * c) = 0 := by linear_combination hc
    have h2 : (l : Wq l a) * c = 1 := by
      have := (mul_eq_zero.1 h1).resolve_left hl0
      linear_combination -this
    have h3 := congrArg WittVector.constantCoeff h2
    rw [map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, map_one] at h3
    exact zero_ne_one h3
theorem irreducible_K (e : ℕ) [NeZero e] : Irreducible (Polynomial.X ^ e + Polynomial.C (l : ↥(Kunr l a))) := by
  have hmon : (Polynomial.X ^ e + Polynomial.C (l : Wq l a)).Monic := monic_X_pow_add_C _ (NeZero.ne e)
  have h := (hmon.irreducible_iff_irreducible_map_fraction_map (K := ↥(Kunr l a))).1 (irreducible_X_pow_add_prime_over_witt l a e)
  simpa [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C] using h
end GlobalTheory.TameFrob
namespace GlobalTheory.TameFrob
open GlobalTheory.BKReal IntermediateField
theorem exists_cover : ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (ϖ : PiSys l e), e + 1 = l ^ a →
    ∀ (m : ZMod a) (ζ : Om l), ζ ^ e = 1 →
      ∃ g : GQ l, (∀ x : Om l, x ^ l ^ a = x → g x = x ^ l ^ m.val) ∧ g (ϖ.seq 0) = ζ * ϖ.seq 0 := by
  intro l hl a e _ _ ϖ _ m ζ hζ
  obtain ⟨F, hF⟩ := exists_frob l a
  have hroot : ∀ (n : ℕ) (x : Om l), x ^ l ^ a = x → (x ^ l ^ n) ^ l ^ a = x ^ l ^ n := fun n x hx => by
    rw [← pow_mul, mul_comm, pow_mul, hx]
  have hG : ∀ (n : ℕ) (x : Om l), x ^ l ^ a = x → (F ^ n) x = x ^ l ^ n := by
    intro n
    induction n with
    | zero => intro x _; simp
    | succ n ih =>
      intro x hx
      rw [pow_succ', AlgEquiv.mul_apply, ih x hx, hF _ (hroot n x hx), ← pow_mul, ← pow_succ]
  set G₁ := F ^ m.val
  set π := ϖ.seq 0
  have hirr := irreducible_K l a e
  have hmon : (Polynomial.X ^ e + Polynomial.C (l : ↥(Kunr l a))).Monic :=
    Polynomial.monic_X_pow_add_C _ (NeZero.ne e)
  have hmin : ∀ y : Om l, y ^ e = -(l : Om l) →
      minpoly (↥(Kunr l a)) y = Polynomial.X ^ e + Polynomial.C (l : ↥(Kunr l a)) := fun y hy =>
    (minpoly.eq_of_irreducible_of_monic hirr (by simp [hy]) hmon).symm
  have h1 : (G₁ π) ^ e = -(l : Om l) := by
    rw [← map_pow, ϖ.seq_zero, map_neg, map_natCast]
  have h2 : (ζ * π) ^ e = -(l : Om l) := by
    rw [mul_pow, hζ, one_mul, ϖ.seq_zero]
  have ho : ζ * π ∈ MulAction.orbit Gal(Om l/↥(Kunr l a)) (G₁ π) :=
    (Normal.minpoly_eq_iff_mem_orbit (Om l)).1 ((hmin _ h2).trans (hmin _ h1).symm)
  obtain ⟨τ, hτ⟩ := MulAction.mem_orbit_iff.1 ho
  refine ⟨τ.restrictScalars ℚ_[l] * G₁, fun x hx => ?_, ?_⟩
  · rw [AlgEquiv.mul_apply, hG _ x hx, AlgEquiv.restrictScalars_apply]
    have hm : x ^ l ^ m.val ∈ Kunr l a := IntermediateField.subset_adjoin _ _ (hroot _ x hx)
    exact τ.commutes ⟨_, hm⟩
  · rw [AlgEquiv.mul_apply, AlgEquiv.restrictScalars_apply]
    exact hτ
example : ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (ϖ : PiSys l e), e + 1 = l ^ a → ∀ (m : ZMod a) (ζ : Om l), ζ ^ e = 1 → ∃ g : GQ l, (∀ x : Om l, x ^ l ^ a = x → g x = x ^ l ^ m.val) ∧ g (ϖ.seq 0) = ζ * ϖ.seq 0 := exists_cover
end GlobalTheory.TameFrob


