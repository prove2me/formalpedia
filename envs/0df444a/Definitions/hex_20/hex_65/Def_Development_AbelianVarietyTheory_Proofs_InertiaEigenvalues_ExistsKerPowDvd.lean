-- Prove2me | Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T12:13:27.283608+00:00
-- url     : https://prove2.me/theorems/2065f815-2822-534c-a1ca-33639ea3eacb
-- title:
--   Exists Ker Pow Dvd
-- statement:
--   Definitions and structural lemmas for Exists Ker Pow Dvd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsKerPowDvd.lean

import Mathlib
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_d4.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffMapEqZero
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_db.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueIsEval
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ee.hex_49.Thm_GlobalTheory_AinfK_exists_ker_pow_le
import Theorems.hex_08.hex_f8.Thm_GlobalTheory_AinfK_ker_thetaK
import Theorems.hex_f4.hex_eb.Thm_GlobalTheory_AinfK_thetaK_eta
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_90.hex_38.Thm_GlobalTheory_CrisMaps_phiA_extends
import Theorems.hex_79.hex_27.Thm_GlobalTheory_CrisMaps_sigA_extends
import Theorems.hex_00.hex_16.Thm_GlobalTheory_Decompl_Near_add
import Theorems.hex_d4.hex_f6.Thm_GlobalTheory_Decompl_Near_mul
import Theorems.hex_cc.hex_a4.Thm_GlobalTheory_Decompl_Near_pow_mul
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_95.hex_88.Thm_GlobalTheory_DiscEval_IsEval_add
import Theorems.hex_fd.hex_80.Thm_GlobalTheory_DiscEval_Tends_add
import Theorems.hex_9e.hex_84.Thm_GlobalTheory_DiscEval_existsUnique_isEval
import Theorems.hex_a4.hex_e9.Thm_GlobalTheory_DiscEval_exists_pos_pow
import Theorems.hex_93.hex_c3.Thm_GlobalTheory_DiscEval_onDisc_of_log
import Theorems.hex_65.hex_a9.Thm_GlobalTheory_DiscEval_pow_div_dvd
import Theorems.hex_2b.hex_c0.Thm_GlobalTheory_ExpImage_Lifts_add
import Theorems.hex_81.hex_4a.Thm_GlobalTheory_ExpImage_Lifts_mul
import Theorems.hex_67.hex_cd.Thm_GlobalTheory_ExpImage_Solv_add
import Theorems.hex_b6.hex_88.Thm_GlobalTheory_ExpImage_Solv_mul
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero
import Theorems.hex_01.hex_68.Thm_GlobalTheory_HWL_TensorWitt_complete_tensor
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_26.hex_55.Thm_GlobalTheory_LTLog_pow_log_mul_coeff_mem
import Theorems.hex_67.hex_47.Thm_GlobalTheory_MemLoc_FundOnto_untilt_surjective
import Theorems.hex_dc.hex_12.Thm_GlobalTheory_MemLoc_TFil_isUnit_l
import Theorems.hex_db.hex_fb.Thm_GlobalTheory_MemLoc_acris_basic
import Theorems.hex_db.hex_c4.Thm_GlobalTheory_MemLoc_exists_dividedPower_mem_Acris0
import Theorems.hex_e5.hex_af.Thm_GlobalTheory_MemLoc_plusLift_alg
import Theorems.hex_d4.hex_cd.Thm_GlobalTheory_MemLoc_plus_ext
import Theorems.hex_b4.hex_b5.Thm_GlobalTheory_RingBasics_isUnit_l
import Theorems.hex_12.hex_46.Thm_GlobalTheory_RingIface_tower
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_6f.hex_95.Thm_P2M_Formalism_BasicNotions_Examples__LB_OL_resFinite_1895d1dcc471
import Theorems.hex_82.hex_0b.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_tower
import Theorems.hex_19.hex_3c.Thm_PrimeIsUnit_Bridge_RingBasics_isUnit_l
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
import Theorems.hex_96.hex_94.Thm_ScalarTowerAlt_Bridge_tower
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
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.BKReal GlobalTheory.Prism IsLocalRing Formalism.BasicNotions.Examples₂.LB GlobalTheory.MemLoc GlobalTheory.AinfK GlobalTheory.DiscEval
open GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per TensorProduct
namespace GlobalTheory.AcrisK
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)
variable (l) in

abbrev aC : Ainf l →+* Per.Acris l := algebraMap (Per.Ainf l) (Per.Acris l)
scoped instance algWC : Algebra (W0 K) (Per.Acris l) := ((aC l).comp (wA l (fK K)).toRingHom).toAlgebra
def CK : Type := Per.Acris l ⊗[W0 K] ↥(OL K)
instance : CommRing (CK K) := inferInstanceAs (CommRing (Per.Acris l ⊗[W0 K] ↥(OL K)))
instance : Algebra (Per.Acris l) (CK K) :=
  inferInstanceAs (Algebra (Per.Acris l) (Per.Acris l ⊗[W0 K] ↥(OL K)))
instance : Algebra ↥(OL K) (CK K) :=
  (Algebra.TensorProduct.includeRight : ↥(OL K) →ₐ[W0 K] Per.Acris l ⊗[W0 K] ↥(OL K)).toRingHom.toAlgebra
instance : Module.Free (Per.Acris l) (CK K) :=
  inferInstanceAs (Module.Free (Per.Acris l) (Per.Acris l ⊗[W0 K] ↥(OL K)))
instance : Module.Finite (Per.Acris l) (CK K) :=
  inferInstanceAs (Module.Finite (Per.Acris l) (Per.Acris l ⊗[W0 K] ↥(OL K)))
abbrev inC : Per.Acris l →+* CK K := algebraMap (Per.Acris l) (CK K)
abbrev inI : ↥(OL K) →+* CK K := algebraMap ↥(OL K) (CK K)
theorem tmul_eq (a : Per.Acris l) (c : ↥(OL K)) : (show CK K from a ⊗ₜ[W0 K] c) = inC K a * inI K c := by
  change a ⊗ₜ[W0 K] c = (a ⊗ₜ[W0 K] (1 : ↥(OL K))) * ((1 : Per.Acris l) ⊗ₜ[W0 K] c)
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
theorem inC_wA (w : W0 K) : inC K (aC l (wA l (fK K) w)) = inI K (thetaW (fK K) K w) :=
  ((Algebra.TensorProduct.includeRight : ↥(OL K) →ₐ[W0 K] Per.Acris l ⊗[W0 K] ↥(OL K)).commutes w).symm
variable {K} in

@[elab_as_elim] theorem induction_on {p : CK K → Prop} (x : CK K) (mul : ∀ a c, p (inC K a * inI K c))
    (add : ∀ x y, p x → p y → p (x + y)) : p x :=
  TensorProduct.induction_on (motive := p) x (by
    have := mul 0 0; rwa [map_zero, zero_mul] at this) (fun a c => by
    have := mul a c; rwa [← tmul_eq] at this) add
variable {K} in

theorem ringHom_ext {S : Type*} [CommRing S] {u v : CK K →+* S} (hA : ∀ a, u (inC K a) = v (inC K a))
    (hO : ∀ c, u (inI K c) = v (inI K c)) : u = v :=
  RingHom.ext fun x => induction_on x (fun a c => by rw [map_mul, map_mul, hA, hO])
    fun x y hx hy => by rw [map_add, map_add, hx, hy]
section Lift
variable {K} {S : Type*} [CommRing S] (u : Per.Acris l →+* S) (v : ↥(OL K) →+* S)
  (h : ∀ w : W0 K, u (aC l (wA l (fK K) w)) = v (thetaW (fK K) K w))
def lift : CK K →+* S :=
  letI : Algebra (W0 K) S := (u.comp ((aC l).comp (wA l (fK K)).toRingHom)).toAlgebra
  (Algebra.TensorProduct.productMap (R := W0 K) { toRingHom := u, commutes' := fun _ => rfl }
    { toRingHom := v, commutes' := fun w => (h w).symm }).toRingHom
@[simp] theorem lift_inC (a : Per.Acris l) : lift u v h (inC K a) = u a := by
  change u a * v 1 = u a
  rw [map_one, mul_one]
@[simp] theorem lift_inI (c : ↥(OL K)) : lift u v h (inI K c) = v c := by
  change u 1 * v c = v c
  rw [map_one, one_mul]
end Lift
def ofA : AK K →+* CK K := AinfK.lift ((inC K).comp (aC l)) (inI K) (inC_wA K)
theorem ofA_inA (a : Ainf l) : ofA K (inA K a) = inC K (aC l a) := lift_inA _ _ _ a
instance complete_l : IsAdicComplete (Ideal.span {(l : CK K)}) (CK K) := by
  have h := GlobalTheory.HWL.TensorWitt.complete_tensor (Module.Free.chooseBasis (W0 K) ↥(OL K)) (l : Per.Acris l)
    (h := (acris_basic l).1)
  let e : ↥(OL K) ⊗[W0 K] Per.Acris l ≃+* CK K :=
    (Algebra.TensorProduct.comm (W0 K) ↥(OL K) (Per.Acris l)).toRingEquiv
  rw [← IsAdicComplete.congr_ringEquiv _ e, Ideal.map_span, Set.image_singleton] at h
  have e1 : e ((1 : ↥(OL K)) ⊗ₜ[W0 K] (l : Per.Acris l)) = (l : CK K) := map_natCast (inC K) l
  rwa [e1] at h
variable {K} in

theorem eq_zero_of_l_mul {x : CK K} (h : (l : CK K) * x = 0) : x = 0 := by
  rw [← map_natCast (inC K), ← Algebra.smul_def] at h
  refine (Module.Free.chooseBasis (Per.Acris l) (CK K)).repr.injective (Finsupp.ext fun i => ?_)
  have h1 := congrArg (fun y => (Module.Free.chooseBasis (Per.Acris l) (CK K)).repr y i) h
  simp only [map_smul, map_zero, Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] at h1 ⊢
  exact (acris_basic l).2.1 _ h1
theorem phiA_pow_aC (n : ℕ) (a : Ainf l) : (phiA l ^ n) (aC l a) = aC l ((Per.φA l ^ n) a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', RingHom.coe_mul, RingHom.coe_mul, Function.comp_apply, Function.comp_apply, ih]
    exact (GlobalTheory.CrisMaps.phiA_extends l).alg _
def frobC : CK K →+* CK K :=
  lift ((inC K).comp (phiA l ^ fK K)) (inI K) fun w => by
    rw [RingHom.comp_apply, phiA_pow_aC, iter_wA, inC_wA]
variable {K}
theorem sigA_aC (g : GQ l) (a : Ainf l) : sigA g (aC l a) = aC l (Per.σA g a) := (GlobalTheory.CrisMaps.sigA_extends g).alg a
def galC (g : ↥(GK K)) : CK K →+* CK K :=
  lift ((inC K).comp (sigA (g : GQ l))) (inI K) fun w => by
    rw [RingHom.comp_apply, sigA_aC, σA_wA, inC_wA]
theorem l_dvd_pow {x : Ainf l} (hx : Per.θ l x = 0) : (l : Per.Acris l) ∣ aC l x ^ l := by
  obtain ⟨g, hg, e⟩ := exists_dividedPower_mem_Acris0 l x hx l
  have e' : ((l.factorial : ℕ) : Per.Acris0 l) * ⟨g, hg⟩ = algebraMap (Per.Ainf l) (Per.Acris0 l) x ^ l :=
    Subtype.ext (by simpa using e)
  have e2 := congrArg (algebraMap (Per.Acris0 l) (Per.Acris l)) e'
  rw [map_mul, map_natCast, map_pow] at e2
  rw [← GlobalTheory.RingIface.tower l x] at e2
  change _ = aC l x ^ l at e2
  rw [← e2]
  exact (Nat.cast_dvd_cast (Nat.dvd_factorial hl.out.pos le_rfl)).mul_right _
variable (K) in

theorem exists_ker_pow_dvd : ∃ M : ℕ, 0 < M ∧ ∀ (k : ℕ), ∀ z ∈ RingHom.ker (thetaK K) ^ k,
    (l : CK K) ^ (k / M) ∣ ofA K z := by
  obtain ⟨π, hπ⟩ := exists_unif (K := K)
  obtain ⟨p, hp⟩ := GlobalTheory.MemLoc.FundOnto.untilt_surjective l (intToOC K π)
  obtain ⟨N, hN⟩ := exists_ker_pow_le K
  have h1 : Ideal.span {(l : AK K)} ⊔ (RingHom.ker (Per.θ l)).map (inA K) ≤
      (Ideal.span {(l : CK K)}).radical.comap (ofA K) := by
    refine sup_le ?_ (Ideal.map_le_iff_le_comap.2 fun x hx => ⟨l, ?_⟩)
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
      exact Ideal.le_radical (Ideal.mem_span_singleton_self _)
    · rw [ofA_inA, ← map_pow, Ideal.mem_span_singleton, ← map_natCast (inC K)]
      exact map_dvd _ (l_dvd_pow hx)
  obtain ⟨m, hm⟩ := h1 (hN (Ideal.pow_mem_pow (thetaK_eta hp) N))
  rw [map_pow, ← pow_mul, Ideal.mem_span_singleton] at hm
  obtain ⟨M, hM, h2⟩ := exists_pos_pow ⟨_, hm⟩
  refine ⟨M, hM, fun k z hz => ?_⟩
  rw [ker_thetaK hπ hp, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hz
  refine (pow_div_dvd h2 k).trans ?_
  rw [← map_pow]
  exact map_dvd _ hz
theorem exists_l_dvd_pow {x : AK K} (hx : thetaK K x = 0) : ∃ M : ℕ, (l : CK K) ∣ ofA K x ^ M := by
  obtain ⟨M, hM, h⟩ := exists_ker_pow_dvd K
  refine ⟨M, ?_⟩
  have := h M _ (Ideal.pow_mem_pow hx M)
  rwa [Nat.div_self hM, pow_one, map_pow] at this
variable (K)
def BK : Type := Localization.Away (l : CK K)
instance : CommRing (BK K) := inferInstanceAs (CommRing (Localization.Away (l : CK K)))
instance : Algebra (CK K) (BK K) := inferInstanceAs (Algebra (CK K) (Localization.Away (l : CK K)))
instance : IsLocalization.Away (l : CK K) (BK K) :=
  inferInstanceAs (IsLocalization.Away _ (Localization.Away (l : CK K)))
abbrev toB : CK K →+* BK K := algebraMap (CK K) (BK K)
theorem isUnit_l : IsUnit (l : BK K) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := BK K) (l : CK K)
  rwa [map_natCast] at h
theorem toB_injective : Function.Injective (toB K) :=
  IsLocalization.injective (M := Submonoid.powers (l : CK K)) (BK K) (Submonoid.powers_le.2
    (mem_nonZeroDivisors_iff_left.2 fun _ h => eq_zero_of_l_mul h))
variable {K} in

theorem isUnit_map {S : Type*} [CommRing S] (hS : IsUnit (l : S)) (v : ↥(OL K) →+* S)
    (c : nonZeroDivisors ↥(OL K)) : IsUnit (v c) := by
  obtain ⟨π, hπ⟩ := exists_unif (K := K)
  obtain ⟨n, h⟩ := IsDiscreteValuationRing.associated_pow_irreducible (nonZeroDivisors.coe_ne_zero c) hπ
  have h1 := map_dvd v (h.dvd.trans (pow_dvd_pow_of_dvd (dvd_of_not_isUnit hπ (l_mem_max K)) n))
  rw [map_pow, map_natCast] at h1
  exact isUnit_of_dvd_unit h1 (hS.pow n)
abbrev oK : ↥(OL K) →+* ↥K.1 := algebraMap ↥(OL K) ↥K.1
def inK : ↥K.1 →+* BK K :=
  IsLocalization.lift (M := nonZeroDivisors ↥(OL K)) (g := (toB K).comp (inI K)) (isUnit_map (isUnit_l K) _)
theorem inK_oK (c : ↥(OL K)) : inK K (oK K c) = toB K (inI K c) := IsLocalization.lift_eq _ c
def inP : BcrisP l →+* BK K := plusLift ((toB K).comp (inC K)) (isUnit_l K)
theorem inP_algebraMap (a : Per.Acris l) : inP K (algebraMap _ _ a) = toB K (inC K a) := plusLift_alg _ _ a
variable {K}
theorem ringHom_extB {S : Type*} [CommRing S] {u v : BK K →+* S} (h : ∀ z, u (toB K z) = v (toB K z)) : u = v :=
  IsLocalization.ringHom_ext (Submonoid.powers (l : CK K)) (RingHom.ext h)
theorem ringHom_extK {S : Type*} [CommRing S] {u v : ↥K.1 →+* S} (h : ∀ c, u (oK K c) = v (oK K c)) : u = v :=
  IsLocalization.ringHom_ext (nonZeroDivisors ↥(OL K)) (RingHom.ext h)
def awayLift {S : Type*} [CommRing S] (f : CK K →+* S) (h : IsUnit (l : S)) : BK K →+* S :=
  IsLocalization.Away.lift (l : CK K) (g := f) (by rwa [map_natCast])
theorem awayLift_toB {S : Type*} [CommRing S] (f : CK K →+* S) (h : IsUnit (l : S)) (z : CK K) :
    awayLift f h (toB K z) = f z := IsLocalization.Away.lift_eq _ _ z
section LiftB
variable {S : Type*} [CommRing S] (u : Per.Acris l →+* S) (v : ↥K.1 →+* S)
  (h : ∀ w : W0 K, u (aC l (wA l (fK K) w)) = v (oK K (thetaW (fK K) K w)))
include v in
theorem isUnit_l_of : IsUnit (l : S) := by
  have : IsUnit (l : ↥K.1) := (Nat.cast_ne_zero.2 hl.out.ne_zero : (l : ↥K.1) ≠ 0).isUnit
  simpa using this.map v
def liftB : BK K →+* S := awayLift (lift u (v.comp (oK K)) h) (isUnit_l_of v)
theorem liftB_toB (z : CK K) : liftB u v h (toB K z) = lift u (v.comp (oK K)) h z := awayLift_toB _ _ z
theorem liftB_inC (a : Per.Acris l) : liftB u v h (toB K (inC K a)) = u a := by rw [liftB_toB, lift_inC]
theorem liftB_inK (c : ↥K.1) : liftB u v h (inK K c) = v c :=
  RingHom.congr_fun (ringHom_extK (u := (liftB u v h).comp (inK K)) (v := v) fun c => by
    rw [RingHom.comp_apply, inK_oK, liftB_toB, lift_inI, RingHom.comp_apply]) c
end LiftB
variable (K) in

def frobB : BK K →+* BK K := awayLift ((toB K).comp (frobC K)) (isUnit_l K)
def galB (g : ↥(GK K)) : BK K →+* BK K := awayLift ((toB K).comp (galC g)) (isUnit_l K)
variable (K)
scoped instance algWP : Algebra (W0 K) (BcrisP l) :=
  ((algebraMap (Per.Acris l) (BcrisP l)).comp ((aC l).comp (wA l (fK K)).toRingHom)).toAlgebra
scoped instance algWK : Algebra (W0 K) ↥K.1 := ((oK K).comp (thetaW (fK K) K).toRingHom).toAlgebra
abbrev PK : Type := BcrisP l ⊗[W0 K] ↥K.1
def toPK : BK K →+* PK K :=
  liftB ((Algebra.TensorProduct.includeLeftRingHom : BcrisP l →+* PK K).comp (algebraMap (Per.Acris l) (BcrisP l)))
    (Algebra.TensorProduct.includeRight : ↥K.1 →ₐ[W0 K] PK K).toRingHom fun w =>
      ((Algebra.TensorProduct.includeRight : ↥K.1 →ₐ[W0 K] PK K).commutes w).symm
theorem toPK_inP (b : BcrisP l) : toPK K (inP K b) = b ⊗ₜ[W0 K] (1 : ↥K.1) :=
  RingHom.congr_fun (plus_ext (f := (toPK K).comp (inP K))
    (f' := (Algebra.TensorProduct.includeLeftRingHom : BcrisP l →+* PK K)) fun a => by
      rw [RingHom.comp_apply, inP_algebraMap, toPK, liftB_inC, RingHom.comp_apply]) b
theorem toPK_inK (c : ↥K.1) : toPK K (inK K c) = (1 : BcrisP l) ⊗ₜ[W0 K] c := liftB_inK _ _ _ c
def ofPK : PK K →+* BK K :=
  letI : Algebra (W0 K) (BK K) := ((inP K).comp (algebraMap (W0 K) (BcrisP l))).toAlgebra
  (Algebra.TensorProduct.productMap (R := W0 K) { toRingHom := inP K, commutes' := fun _ => rfl }
    { toRingHom := inK K
      commutes' := fun w => ((inK_oK K _).trans (congrArg (toB K) (inC_wA K w).symm)).trans (inP_algebraMap K _).symm
    }).toRingHom
theorem ofPK_tmul (b : BcrisP l) (c : ↥K.1) : ofPK K (b ⊗ₜ[W0 K] c) = inP K b * inK K c := rfl
def equivPK : BK K ≃+* PK K :=
  RingEquiv.ofRingHom (toPK K) (ofPK K)
    (RingHom.ext fun x => by
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul b c =>
        rw [RingHom.comp_apply, ofPK_tmul, map_mul, toPK_inP, toPK_inK, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, one_mul, RingHom.id_apply]
      | add x y hx hy => simp only [map_add, hx, hy])
    (ringHom_extB fun z => induction_on z (fun a c => by
      rw [map_mul, ← inP_algebraMap, ← inK_oK, RingHom.comp_apply, map_mul, toPK_inP, toPK_inK, map_mul, ofPK_tmul,
        ofPK_tmul, map_one, map_one, mul_one, one_mul, RingHom.id_apply])
      fun x y hx hy => by simp only [map_add, hx, hy])
variable {K}
def Ev (L : PowerSeries ↥K.1) (x : AK K) (y : BK K) : Prop := IsEval l (toB K) (inK K) L (toB K (ofA K x)) y
theorem existsUnique_ev {L : PowerSeries ↥K.1} (hL : OnDisc l (oK K) L) {x : AK K} (hx : thetaK K x = 0) :
    ∃! y, Ev L x y :=
  existsUnique_isEval (toB_injective K) (isUnit_l K) (fun c => (inK_oK K c).symm) hL (exists_l_dvd_pow hx)
section Log
variable {π : ↥(OL K)} (hπ : Irreducible π) {f : PowerSeries ↥(OL K)} (hf : IsLubinTateSeries π f)
theorem onDisc_log : OnDisc l (oK K) (LTLog.log ↥K.1 hπ hf) :=
  have := OL_resFinite K
  onDisc_of_log (dvd_of_not_isUnit hπ (l_mem_max K)) Finite.one_lt_card (LTLog.pow_log_mul_coeff_mem ↥K.1 hπ hf)
def ltLog (x : AK K) (hx : thetaK K x = 0) : BK K := (existsUnique_ev (onDisc_log hπ hf) hx).exists.choose
end Log
end GlobalTheory.AcrisK


