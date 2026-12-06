-- Prove2me | Definitions.hex_fe.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSqZeroPointOfCotangentLinearMap
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSqZeroPointOfCotangentLinearMap
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:53:53.139081+00:00
-- url     : https://prove2.me/theorems/fe42950d-db47-5dae-94b6-da9747e177f5
-- title:
--   Exists Sq Zero Point Of Cotangent Linear Map
-- statement:
--   Definitions and structural lemmas for Exists Sq Zero Point Of Cotangent Linear Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSqZeroPointOfCotangentLinearMap.lean

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_35.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HopfLaurent
import Definitions.hex_f0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactZeroSec
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoToBidualOfLocalFrames
import Definitions.hex_c7.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSurjective
import Definitions.hex_9e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MulEqZeroOfAppEqZero
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_DeRham_IsLieImage_sub_mem
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_e2.hex_cc.Thm_GlobalTheory_KS_DerMorK_deformHom_base
import Theorems.hex_e8.hex_70.Thm_GlobalTheory_KS_DerMorK_hom_ext_appLE
import Theorems.hex_2b.hex_7b.Thm_GlobalTheory_KS_DerMorK_res_app
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_5e.hex_ce.Thm_GlobalTheory_PDivGroup_rigExtMap_id
import Theorems.hex_0a.hex_70.Thm_GlobalTheory_PDivGroup_rigExtMap_mk
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_ProjSpace_resG_appLE
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_31.hex_96.Thm_GlobalTheory_QCoh_Qcqs_app_res
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_5d.hex_0c.Thm_GlobalTheory_SS_Model_le_refl
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_68.hex_f2.Thm_GlobalTheory_SquareZero_mul_eq_zero_of_app_eq_zero
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_id
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_mk
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.pointOfPrime_primeIdealOf
attribute [local simp] GlobalTheory.QCoh.primeIdealOf_pointOfPrime
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.QCoh.sectionsBaseLinear_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinearEquiv_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinear_add
attribute [local simp] GlobalTheory.QCoh.stalkLinear_zero
attribute [local simp] GlobalTheory.QCoh.structureRingHom_id
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap resG)
open GlobalTheory.LieVB GlobalTheory.Conormal
open GlobalTheory.LB (resG_resG resG_self)
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.SqZeroPt
section
variable (O : Type) [CommRing O] (M : Type) [AddCommGroup M] [Module O M] [Module Oᵐᵒᵖ M]
  [IsCentralScalar O M]
theorem sec_zeroSec_base (x : (TM O M).left) :
    (sec (zeroSec O M)).base ((TM O M).hom.base x) = x := by
  change (Spec.map _).base ((Spec.map _).base x) = x
  rw [Spec.map_base, Spec.map_base]
  revert x
  intro (x : PrimeSpectrum (TrivSqZeroExt O M))
  change PrimeSpectrum.comap (TrivSqZeroExt.fstHom O O M).toRingHom
    (PrimeSpectrum.comap (algebraMap O (TrivSqZeroExt O M)) x) = x
  refine PrimeSpectrum.ext (Ideal.ext fun r => ?_)
  simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
  have hsq : (TrivSqZeroExt.inr r.snd : TrivSqZeroExt O M) ∈ x.asIdeal :=
    x.isPrime.mem_of_pow_mem 2 (by rw [pow_two, TrivSqZeroExt.inr_mul_inr]; exact x.asIdeal.zero_mem)
  have e : r = algebraMap O (TrivSqZeroExt O M) r.fst + TrivSqZeroExt.inr r.snd := by
    ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
  change algebraMap O (TrivSqZeroExt O M) r.fst ∈ x.asIdeal ↔ r ∈ x.asIdeal
  constructor
  · intro h
    rw [e]
    exact x.asIdeal.add_mem h hsq
  · intro h
    have : algebraMap O (TrivSqZeroExt O M) r.fst = r - TrivSqZeroExt.inr r.snd := by
      rw [eq_sub_iff_add_eq, ← e]
    rw [this]
    exact x.asIdeal.sub_mem h hsq
theorem le_of_le_zeroSec {V : (Sp O).Opens} {W : (TM O M).left.Opens}
    (h : V ≤ sec (zeroSec O M) ⁻¹ᵁ W) : (TM O M).hom ⁻¹ᵁ V ≤ W := fun x hx => by
  have := h hx
  rwa [Scheme.Hom.mem_preimage, sec_zeroSec_base] at this
theorem mul_eq_zero_of_zeroSec (U : (TM O M).left.Opens) (x y : Γ((TM O M).left, U))
    (hx : (sec (zeroSec O M)).app U x = 0) (hy : (sec (zeroSec O M)).app U y = 0) : x * y = 0 := by
  refine GlobalTheory.SquareZero.mul_eq_zero_of_app_eq_zero (TrivSqZeroExt O M) O
    (TrivSqZeroExt.fstHom O O M).toRingHom (fun a => ⟨TrivSqZeroExt.inl a, by simp⟩) ?_
    (TM O M).left (Sp O) (𝟙 _) (𝟙 _) (sec (zeroSec O M)) (IsPullback.of_vert_isIso ⟨by simp; rfl⟩) U x y hx hy
  rw [eq_bot_iff, pow_two]
  refine Ideal.mul_le.2 fun a ha b hb => ?_
  have ha' : a.fst = 0 := ha
  have hb' : b.fst = 0 := hb
  rw [Ideal.mem_bot]
  ext <;> simp [ha', hb']
end
section Main
variable (O : Type) [CommRing O] (M : Type) [AddCommGroup M] [Module O M] [Module Oᵐᵒᵖ M]
  [IsCentralScalar O M]
abbrev pushO : (Sp O).Modules :=
  (Scheme.Modules.pushforward (TM O M).hom).obj (GlobalTheory.structureModule (TM O M).left)
variable {O M}
theorem pushO_smul (V : (Sp O).Opens) (r : Γ(Sp O, V)) (s : Γ(pushO O M, V)) :
    r • s = ((TM O M).hom.app V r * (show Γ((TM O M).left, (TM O M).hom ⁻¹ᵁ V) from s) :
      Γ((TM O M).left, (TM O M).hom ⁻¹ᵁ V)) := rfl
def toFn {V : (Sp O).Opens} (s : Γ(pushO O M, V)) : Γ((TM O M).left, (TM O M).hom ⁻¹ᵁ V) := s
theorem toFn_add {V : (Sp O).Opens} (s t : Γ(pushO O M, V)) : toFn (s + t) = toFn s + toFn t := rfl
theorem toFn_zero {V : (Sp O).Opens} : toFn (0 : Γ(pushO O M, V)) = 0 := rfl
theorem toFn_smul {V : (Sp O).Opens} (r : Γ(Sp O, V)) (s : Γ(pushO O M, V)) :
    toFn (r • s) = (TM O M).hom.app V r * toFn s := rfl
def ofFn {V : (Sp O).Opens} (x : Γ((TM O M).left, (TM O M).hom ⁻¹ᵁ V)) : Γ(pushO O M, V) := x
theorem ofFn_add {V : (Sp O).Opens} (x y : Γ((TM O M).left, (TM O M).hom ⁻¹ᵁ V)) :
    ofFn (x + y) = ofFn x + ofFn y := rfl
theorem toFn_resM {V V' : (Sp O).Opens} (k : V' ≤ V) (s : Γ(pushO O M, V)) :
    toFn (GlobalTheory.Twist.resM (pushO O M) k s) = resG (TM O M).left ((TM O M).hom.preimage_mono k) (toFn s) :=
  rfl
theorem le_zeroSec_pre (V : (Sp O).Opens) : V ≤ sec (zeroSec O M) ⁻¹ᵁ (TM O M).hom ⁻¹ᵁ V :=
  (le_preimage_iff (sec_hom (zeroSec O M))).2 le_rfl
theorem app_zeroSec_eq (V : (Sp O).Opens) (x : Γ((TM O M).left, (TM O M).hom ⁻¹ᵁ V)) :
    (sec (zeroSec O M)).app _ x = resG (Sp O) ((le_preimage_iff (sec_hom (zeroSec O M))).1 le_rfl)
      ((sec (zeroSec O M)).appLE _ V (le_zeroSec_pre V) x) := by
  rw [GlobalTheory.DualPull.resG_appLE, Scheme.Hom.app_eq_appLE]
def toBase : pushO O M ⟶ GlobalTheory.structureModule (Sp O) :=
  GlobalTheory.LB.homOfLinear (fun V =>
    { toFun := fun s => (sec (zeroSec O M)).appLE _ V (le_zeroSec_pre V) s
      map_add' := fun s t => map_add _ _ _
      map_smul' := fun r s => by
        rw [pushO_smul]
        change (sec (zeroSec O M)).appLE _ V _ ((TM O M).hom.app V r *
          (show Γ((TM O M).left, (TM O M).hom ⁻¹ᵁ V) from s)) = r * _
        rw [map_mul, Scheme.Hom.app_eq_appLE, appLE_base (sec_hom (zeroSec O M)) _ _ le_rfl,
          resG_self] })
    fun {V W} h s => by
      revert s
      intro (s : Γ((TM O M).left, (TM O M).hom ⁻¹ᵁ V))
      change (sec (zeroSec O M)).appLE _ W _ (resG (TM O M).left ((TM O M).hom.preimage_mono h) s) =
        resG (Sp O) h ((sec (zeroSec O M)).appLE _ V _ s)
      rw [GlobalTheory.DualPull.appLE_resG, GlobalTheory.DualPull.resG_appLE]
end Main
section Deform
variable {O : Type} [CommRing O] {M : Type} [AddCommGroup M] [Module O M] [Module Oᵐᵒᵖ M]
  [IsCentralScalar O M] {A : Over (Sp O)} [GrpObj A]
  (D : Der A.hom (unitSec A) (pushO O M))
variable (O M A) in

def VanD (D : Der A.hom (unitSec A) (pushO O M)) : Prop :=
  ∀ (W : A.left.Opens) (V : (Sp O).Opens) (h : V ≤ unitSec A ⁻¹ᵁ W) (f : Γ(A.left, W)),
    (toBase (O := O) (M := M)).app V (D.app h f) = 0
variable (hD : VanD O M A D)
include hD
theorem der_mul_der {W : A.left.Opens} {V : (Sp O).Opens} (h : V ≤ unitSec A ⁻¹ᵁ W)
    (f g : Γ(A.left, W)) :
    toFn (D.app h f) * toFn (D.app h g) = 0 :=
  mul_eq_zero_of_zeroSec O M _ _ _ (by rw [app_zeroSec_eq]; exact (congrArg _ (hD _ _ h f)).trans (map_zero _))
    (by rw [app_zeroSec_eq]; exact (congrArg _ (hD _ _ h g)).trans (map_zero _))
def psiM (W : A.left.Opens) : Γ(A.left, W) →+* Γ((TM O M).left, (TM O M).hom ⁻¹ᵁ unitSec A ⁻¹ᵁ W) where
  toFun f := (TM O M).hom.appLE _ _ le_rfl ((unitSec A).appLE W _ le_rfl f) +
    toFn (D.app le_rfl f)
  map_one' := by
    have : D.app (le_refl (unitSec A ⁻¹ᵁ W)) 1 = 0 := by
      simpa using D.app_base (U := ⊤) le_rfl le_top 1
    simp only [map_one, this, toFn_zero, add_zero]
  map_mul' f g := by
    have e := D.app_mul le_rfl f g
    have hm := der_mul_der D hD le_rfl f g
    replace e := congrArg toFn e
    rw [toFn_add, toFn_smul, toFn_smul] at e
    simp only [map_mul]
    rw [e, Scheme.Hom.app_eq_appLE]
    linear_combination -hm
  map_zero' := by simp only [map_zero, toFn_zero, add_zero]
  map_add' f g := by
    simp only [map_add, toFn_add]
    abel
theorem psiM_apply (W : A.left.Opens) (f : Γ(A.left, W)) : psiM D hD W f =
    (TM O M).hom.appLE _ _ le_rfl ((unitSec A).appLE W _ le_rfl f) +
      toFn (D.app le_rfl f) := rfl
theorem psiM_nat (W W' : A.left.Opens) (h : W' ≤ W) (f : Γ(A.left, W)) :
    psiM D hD W' (resG A.left h f) =
      resG (TM O M).left ((TM O M).hom.preimage_mono ((unitSec A).preimage_mono h)) (psiM D hD W f) := by
  rw [psiM_apply, psiM_apply, map_add, D.app_res, ← D.res_app le_rfl ((unitSec A).preimage_mono h),
    toFn_resM, GlobalTheory.DualPull.resG_appLE, GlobalTheory.DualPull.appLE_resG (unitSec A),
    ← GlobalTheory.DualPull.resG_appLE (unitSec A) ((unitSec A).preimage_mono h) le_rfl,
    GlobalTheory.DualPull.appLE_resG (TM O M).hom]
def deformM : (TM O M).left ⟶ A.left :=
  GlobalTheory.KS.DerMorK.deformHom ((TM O M).hom ≫ unitSec A) (psiM D hD) (psiM_nat D hD) fun W f => by
    have h : (((TM O M).hom ≫ unitSec A).app W).hom f =
        (TM O M).hom.appLE _ _ le_rfl ((unitSec A).appLE W _ le_rfl f) := by
      rw [Scheme.Hom.appLE_eq_app, Scheme.Hom.appLE_eq_app]; rfl
    rw [h]
    have e2 : ∀ a b : Γ((TM O M).left, (TM O M).hom ⁻¹ᵁ unitSec A ⁻¹ᵁ W), (a + b - a) ^ 2 = b * b :=
      fun a b => by ring
    exact ⟨2, (e2 ((TM O M).hom.appLE _ _ le_rfl ((unitSec A).appLE W _ le_rfl f))
      (toFn (D.app le_rfl f))).trans (der_mul_der D hD le_rfl f f)⟩
theorem deformM_base : (deformM D hD).base = ((TM O M).hom ≫ unitSec A).base :=
  GlobalTheory.KS.DerMorK.deformHom_base _ _ _ _
theorem deformM_preimage (W : A.left.Opens) :
    deformM D hD ⁻¹ᵁ W = (TM O M).hom ⁻¹ᵁ unitSec A ⁻¹ᵁ W := rfl
theorem deformM_appLE' (W : A.left.Opens) {U : (TM O M).left.Opens}
    (k : U ≤ deformM D hD ⁻¹ᵁ W) (f : Γ(A.left, W)) :
    (deformM D hD).appLE W U k f = resG (TM O M).left (k.trans (deformM_preimage D hD W).le) (psiM D hD W f) := rfl
attribute [local irreducible] deformM
theorem deformM_comp : deformM D hD ≫ A.hom = (TM O M).hom := by
  have he : unitSec A ≫ A.hom = 𝟙 _ := sec_hom η[A]
  have h₀ : (TM O M).hom ≫ unitSec A ≫ A.hom = (TM O M).hom := by rw [he, Category.comp_id]
  have hb : (deformM D hD ≫ A.hom).base = (TM O M).hom.base := by
    rw [Scheme.Hom.comp_base, deformM_base, ← Scheme.Hom.comp_base, Category.assoc, h₀]
  refine GlobalTheory.KS.DerMorK.hom_ext_appLE hb fun U k => ?_
  ext a
  have k' : (TM O M).hom ⁻¹ᵁ U ≤ (TM O M).hom ⁻¹ᵁ unitSec A ⁻¹ᵁ A.hom ⁻¹ᵁ U :=
    (le_preimage_of_comp h₀).2 le_rfl
  have e1 := (deformM_preimage D hD (A.hom ⁻¹ᵁ U)).ge
  refine (appLE_appLE (f := deformM D hD) rfl le_rfl (k'.trans e1) k a).symm.trans ?_
  rw [deformM_appLE', psiM_apply, D.app_base, toFn_zero, add_zero,
    appLE_base he _ _ ((le_preimage_iff he).1 le_rfl), GlobalTheory.DualPull.appLE_resG,
    GlobalTheory.DualPull.resG_appLE, Scheme.Hom.appLE_eq_app]
theorem zeroSec_psiM {W : A.left.Opens} (k : unitSec A ⁻¹ᵁ W ≤
      sec (zeroSec O M) ⁻¹ᵁ (TM O M).hom ⁻¹ᵁ unitSec A ⁻¹ᵁ W) (f : Γ(A.left, W)) :
    (sec (zeroSec O M)).appLE _ _ k (psiM D hD W f) = (unitSec A).appLE W _ le_rfl f := by
  rw [psiM_apply, map_add, appLE_base (sec_hom (zeroSec O M)) _ _ le_rfl, resG_self]
  have h0 : (sec (zeroSec O M)).appLE _ _ k (toFn (D.app (le_refl (unitSec A ⁻¹ᵁ W)) f)) = 0 :=
    hD _ _ le_rfl f
  rw [h0, add_zero]
theorem zeroSec_deformM : sec (zeroSec O M) ≫ deformM D hD = unitSec A := by
  have hz : sec (zeroSec O M) ≫ (TM O M).hom = 𝟙 _ := sec_hom (zeroSec O M)
  have h₀ : sec (zeroSec O M) ≫ (TM O M).hom ≫ unitSec A = unitSec A := by rw [reassoc_of% hz]
  have hb : (sec (zeroSec O M) ≫ deformM D hD).base = (unitSec A).base := by
    rw [Scheme.Hom.comp_base, deformM_base, ← Scheme.Hom.comp_base, h₀]
  refine GlobalTheory.KS.DerMorK.hom_ext_appLE hb fun W k => ?_
  ext f
  have k' : unitSec A ⁻¹ᵁ W ≤ sec (zeroSec O M) ⁻¹ᵁ (TM O M).hom ⁻¹ᵁ unitSec A ⁻¹ᵁ W :=
    (le_preimage_of_comp h₀).2 le_rfl
  refine (appLE_appLE (f := sec (zeroSec O M)) (g := deformM D hD)
    (V := (TM O M).hom ⁻¹ᵁ unitSec A ⁻¹ᵁ W) rfl (deformM_preimage D hD W).ge k' k f).symm.trans ?_
  rw [deformM_appLE', resG_self, zeroSec_psiM, Scheme.Hom.appLE_eq_app]
def ptM : TM O M ⟶ A := Over.homMk (deformM D hD) (deformM_comp D hD)
theorem zeroSec_ptM : zeroSec O M ≫ ptM D hD = η[A] := by
  ext1
  simp only [Over.comp_left]
  exact zeroSec_deformM D hD
end Deform
section Center
variable {O : Type} [CommRing O] {M : Type} [AddCommGroup M] [Module O M] [Module Oᵐᵒᵖ M]
  [IsCentralScalar O M]
def centerFn {W : (TM O M).left.Opens} {V : (Sp O).Opens} (h : V ≤ sec (zeroSec O M) ⁻¹ᵁ W)
    (b : Γ((TM O M).left, W)) : Γ((TM O M).left, (TM O M).hom ⁻¹ᵁ V) :=
  resG (TM O M).left (le_of_le_zeroSec O M h) b -
    (TM O M).hom.appLE _ _ ((TM O M).hom.preimage_mono h) ((sec (zeroSec O M)).appLE W _ le_rfl b)
theorem centerFn_van {W : (TM O M).left.Opens} {V : (Sp O).Opens}
    (h : V ≤ sec (zeroSec O M) ⁻¹ᵁ W) (b : Γ((TM O M).left, W)) :
    (sec (zeroSec O M)).appLE _ V (le_zeroSec_pre V) (centerFn h b) = 0 := by
  rw [centerFn, map_sub, GlobalTheory.DualPull.appLE_resG, appLE_base (sec_hom (zeroSec O M)) _ _ h,
    GlobalTheory.DualPull.resG_appLE, sub_self]
theorem centerFn_app_zero {W : (TM O M).left.Opens} {V : (Sp O).Opens}
    (h : V ≤ sec (zeroSec O M) ⁻¹ᵁ W) (b : Γ((TM O M).left, W)) :
    (sec (zeroSec O M)).app _ (centerFn h b) = 0 := by
  rw [app_zeroSec_eq, centerFn_van, map_zero]
variable (O M) in

def centerDer : Der (TM O M).hom (sec (zeroSec O M)) (pushO O M) where
  app {W V} h := AddMonoidHom.mk' (fun b => ofFn (centerFn h b)) fun a b => by
    rw [← ofFn_add]
    congr 1
    simp only [centerFn, map_add]
    abel
  res_app {W V V'} h h' b := by
    change ofFn (resG (TM O M).left _ (centerFn h b)) = ofFn (centerFn (h'.trans h) b)
    congr 1
  app_res {W W' V} h k b := by
    change ofFn (centerFn h (resG (TM O M).left k b)) =
      ofFn (centerFn (h.trans ((sec (zeroSec O M)).preimage_mono k)) b)
    congr 1
  app_mul {W V} h b c := by
    have hm := mul_eq_zero_of_zeroSec O M _ _ _ (centerFn_app_zero h b) (centerFn_app_zero h c)
    have hp (x : Γ((TM O M).left, W)) : (TM O M).hom.app V ((sec (zeroSec O M)).appLE W V h x) =
        (TM O M).hom.appLE _ _ ((TM O M).hom.preimage_mono h)
          ((sec (zeroSec O M)).appLE W _ le_rfl x) := by
      rw [← GlobalTheory.DualPull.resG_appLE (sec (zeroSec O M)) h le_rfl, Scheme.Hom.app_eq_appLE,
        GlobalTheory.DualPull.appLE_resG]
    change ofFn (centerFn h (b * c)) = ofFn ((TM O M).hom.app V ((sec (zeroSec O M)).appLE W V h b) *
      centerFn h c + (TM O M).hom.app V ((sec (zeroSec O M)).appLE W V h c) * centerFn h b)
    congr 1
    rw [hp, hp]
    simp only [centerFn, map_mul] at hm ⊢
    linear_combination hm
  app_base {W V U} h k a := by
    change ofFn (centerFn h _) = ofFn 0
    congr 1
    rw [centerFn, GlobalTheory.DualPull.resG_appLE,
      appLE_base (sec_hom (zeroSec O M)) le_rfl k
        ((le_preimage_iff (sec_hom (zeroSec O M))).1 ((sec (zeroSec O M)).preimage_mono k)),
      GlobalTheory.DualPull.appLE_resG, sub_self]
variable (O M) in

def rhoM : conormal (sec (zeroSec O M)) ⟶ pushO O M := (centerDer O M).lift
end Center
section Main2
attribute [local irreducible] deformM
variable {O : Type} [CommRing O] {M : Type} [AddCommGroup M] [Module O M] [Module Oᵐᵒᵖ M]
  [IsCentralScalar O M] {A : Over (Sp O)} [GrpObj A]
end Main2
end GlobalTheory.SqZeroPt


