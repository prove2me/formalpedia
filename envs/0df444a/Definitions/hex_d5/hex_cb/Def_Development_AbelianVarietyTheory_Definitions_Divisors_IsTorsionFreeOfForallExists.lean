-- Prove2me | Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T09:04:29.101486+00:00
-- url     : https://prove2.me/theorems/d5cbe817-ba9b-54ad-8724-d7d19581ffae
-- title:
--   Is Torsion Free Of Forall Exists
-- statement:
--   Definitions and structural lemmas for Is Torsion Free Of Forall Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsTorsionFreeOfForallExists.lean

import Mathlib
import Definitions.hex_33.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsQuasicoherentEigenQuot
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_04.hex_c0.Thm_GlobalTheory_CechPic_cls_dual
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_f6.hex_5f.Thm_GlobalTheory_FiniteCoh_biprod
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_d6.hex_93.Thm_GlobalTheory_LB_nonempty_iso_of_lbIso
import Theorems.hex_95.hex_e4.Thm_GlobalTheory_ProjCoh_chi_sheafO
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_1b.hex_bc.Thm_GlobalTheory_ProjSpace_On_isLB
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5d.hex_fe.Thm_GlobalTheory_QCoh_IsFlatOver_biprod
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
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
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_c6.hex_de.Thm_GlobalTheory_Twist_exists_sec_of_cover
import Theorems.hex_41.hex_06.Thm_GlobalTheory_Twist_nonempty_iso_of_lbIso
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_VB_IsVB_biprod
import Theorems.hex_e1.hex_2c.Thm_GlobalTheory_VB_IsVB_finrank_stalk
import Theorems.hex_48.hex_3e.Thm_GlobalTheory_VB_IsVB_isFiniteQC
import Theorems.hex_97.hex_c0.Thm_GlobalTheory_VB_IsVB_isQuasicoherent
import Theorems.hex_13.hex_53.Thm_GlobalTheory_VB_IsVB_lbIso_det_dual
import Theorems.hex_93.hex_fa.Thm_GlobalTheory_VB_IsVB_lbIso_det_pullback
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist
import Theorems.hex_6b.hex_19.Thm_GlobalTheory_VB_Sub_isQuasicoherent
import Theorems.hex_73.hex_e1.Thm_GlobalTheory_VB_cls_pull_frob
import Theorems.hex_a1.hex_1a.Thm_GlobalTheory_VB_isVB_structureModule
import Theorems.hex_49.hex_30.Thm_GlobalTheory_VB_isVB_toMod
import Theorems.hex_53.hex_e3.Thm_GlobalTheory_VB_lbIso_det_toMod
import Theorems.hex_34.hex_16.Thm_GlobalTheory_VB_natCast_eq_zero
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_ae.hex_1b.Thm_GlobalTheory_interNum_eq_zero_of_cls_eq_zero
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
import Theorems.hex_bf.hex_0c.Thm_P2M_GlobalTheory_ProjSpace_chart__str_475cb27b7b18
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
import Theorems.hex_7b.hex_1d.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_triv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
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
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.interNumOn_id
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


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self val_res homOfLinear homOfLinear_app isoOfLinear toMod fun_ext_of_cover exists_fun_of_cover)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM sec_ext_of_cover exists_sec_of_cover germ_resM)
open GlobalTheory.QCoh (IsFiniteQC appLinear appLinear_apply stalkLinear freeModule)
namespace GlobalTheory.VB
variable {X Y : Scheme.{0}} {F G H : X.Modules} {U V W : X.Opens} {r s : ℕ}
structure IsCohSub (i : G ⟶ F) : Prop where

  mono : Mono i

  isFiniteQC : IsFiniteQC G
structure IsSubbundle (i : G ⟶ F) : Prop where

  mono : Mono i

  isVB_cokernel : ∃ s, IsVB (cokernel i) s
section Integral
variable [IsIntegral X]
theorem genericPoint_mem {x : X} (hx : x ∈ V) : genericPoint X ∈ V :=
  (genericPoint_specializes x).mem_open V.isOpen hx
variable (F) in

abbrev genStalk : Type := (F.presheaf.stalk (genericPoint X) :)
variable (F) in

def genRank : ℕ := Module.finrank X.functionField (genStalk F)
theorem genRank_congr (φ : F ≅ G) : genRank F = genRank G :=
  (QCoh.stalkLinearEquiv φ _).finrank_eq
theorem IsVB.genRank_eq (h : IsVB F r) : genRank F = r := h.finrank_stalk _
def Sub.ofGeneric (N : Submodule X.functionField (genStalk F)) : Sub F where
  sec V :=
    { carrier := {s | ∀ h : genericPoint X ∈ V, F.presheaf.germ V _ h s ∈ N}
      add_mem' := fun hs ht h => by rw [map_add]; exact add_mem (hs h) (ht h)
      zero_mem' := fun h => by rw [map_zero]; exact zero_mem _
      smul_mem' := fun a s hs h => by rw [QCoh.germ_smul]; exact N.smul_mem _ (hs h) }
  res_mem h s hs hx := by rw [germ_resM]; exact hs (h hx)
  mem_of_local H hx := by
    obtain ⟨W, h, hxW, hs⟩ := H _ hx
    have := hs hxW
    rwa [germ_resM] at this
instance Sub.isQuasicoherent_ofGeneric [F.IsQuasicoherent]
    (N : Submodule X.functionField (genStalk F)) : (Sub.ofGeneric N).toMod.IsQuasicoherent := by
  refine Sub.isQuasicoherent _ fun U _ f t ht => ⟨1, ?_⟩
  by_cases hf : f = 0
  · rw [hf, pow_one, zero_smul]; exact zero_mem _
  · obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty _).1 (mt (basicOpen_eq_bot_iff f).1 hf)
    refine Submodule.smul_mem _ _ fun h => ?_
    have := ht (genericPoint_mem hx)
    rwa [germ_resM] at this
variable (F) in

def IsTorsionFree : Prop :=
  ∀ (V : X.Opens) (h : genericPoint X ∈ V) (s : Γ(F, V)), F.presheaf.germ V _ h s = 0 → s = 0
theorem IsTorsionFree.of_mono (h : IsTorsionFree F) (i : G ⟶ F) [Mono i] : IsTorsionFree G :=
  fun V hV s hs => QCoh.injective_app_of_mono i V <| (h V hV _ (by
    rw [← QCoh.stalkLinear_germ, hs, map_zero])).trans (map_zero _).symm
def satSub (i : G ⟶ F) : Sub F := Sub.ofGeneric (LinearMap.range (stalkLinear i (genericPoint X)))
def sat (i : G ⟶ F) : X.Modules := (satSub i).toMod
def satι (i : G ⟶ F) : sat i ⟶ F := (satSub i).incl
instance mono_satι (i : G ⟶ F) : Mono (satι i) := (satSub i).mono_incl
def toSat (i : G ⟶ F) : G ⟶ sat i :=
  (satSub i).lift i fun _ s h => ⟨_, QCoh.stalkLinear_germ i _ h s⟩
@[reassoc (attr := simp)] theorem toSat_ι (i : G ⟶ F) : toSat i ≫ satι i = i := rfl
instance mono_toSat (i : G ⟶ F) [Mono i] : Mono (toSat i) := mono_of_mono_fac (toSat_ι i)
instance isQuasicoherent_sat (i : G ⟶ F) [F.IsQuasicoherent] : (sat i).IsQuasicoherent :=
  Sub.isQuasicoherent_ofGeneric _
instance isFiniteQC_sat [IsLocallyNoetherian X] (i : G ⟶ F) [IsFiniteQC F] : IsFiniteQC (sat i) :=
  .of_mono (satι i)
def IsSaturated (i : G ⟶ F) : Prop := IsTorsionFree (cokernel i)
variable (F) in

def torsionSub : Sub F := Sub.ofGeneric ⊥
end Integral
section Curves
variable (k : Type) [Field k] (C : Scheme.{0}) [Algebra k Γ(C, ⊤)]
structure IsProperCurve : Prop where

  isIntegral : IsIntegral C

  dim_eq : topologicalKrullDim C = 1

  isProper : IsProper (strHom k C)
structure IsProjCurve : Prop where

  isIntegral : IsIntegral C

  dim_eq : topologicalKrullDim C = 1

  isProjOver : IsProjOver (strHom k C)
structure IsSmoothProjCurve : Prop extends IsProjCurve k C where

  smooth : Smooth (strHom k C)
variable {k C}
end Curves
section Degree
variable (k : Type) [Field k] [Algebra k Γ(X, ⊤)]
def degOfRank (F : X.Modules) (r : ℕ) : ℤ := chi k F - r * chi k (structureModule X)
theorem degOfRank_congr (φ : F ≅ G) : degOfRank k F r = degOfRank k G r := by
  rw [degOfRank, degOfRank, chi_congr k φ]
variable [IsIntegral X]
def deg (F : X.Modules) : ℤ := degOfRank k F (genRank F)
theorem deg_def : deg k F = chi k F - genRank F * chi k (structureModule X) := rfl
theorem deg_congr (φ : F ≅ G) : deg k F = deg k G := by
  rw [deg, deg, genRank_congr φ, degOfRank_congr k φ]
@[simp] theorem deg_structureModule : deg k (structureModule X) = 0 := by
  rw [deg_def, (isVB_structureModule X).genRank_eq]; simp
variable {k}
namespace IsProjCurve
variable (hC : IsProjCurve k X)
include hC
end IsProjCurve
variable (k) in

def degLB (L : LB X) : ℤ := deg k (toMod L)
variable {L M N : LB X}
theorem degLB_eq (hL : L.IsLB) : degLB k L = chi k (toMod L) - chi k (structureModule X) := by
  rw [degLB, deg_def, (isVB_toMod hL).genRank_eq]; simp
theorem degLB_congr (hL : L.IsLB) (hM : M.IsLB) (h : LBIso L M) : degLB k L = degLB k M :=
  (LB.nonempty_iso_of_lbIso hL hM h).elim (deg_congr k)
theorem IsVB.degLB_det_one (h : IsVB F 1) : degLB k (det F 1) = deg k F :=
  (deg_congr k h.isoDet).symm
theorem IsProjCurve.degLB_eq_interNum (hC : IsProjCurve k X) (hL : L.IsLB) :
    degLB k L = interNum k (structureModule X) ![L] := by
  obtain ⟨_, A, hA⟩ := isProper_and_exists_isAmpleLB_of_isProjOver hC.isProjOver
  have hd := CechPic.isLB_dual hL
  have e₁ := interNum_one_of_cls_eq_add (k := k) hA hC.dim_eq (LB.isLB_triv X) hd hL
    (CechPic.cls_dual_add hL).symm
  have e₂ : interNum k (structureModule X) ![LB.triv X] = 0 :=
    interNum_eq_zero_of_cls_eq_zero k _ (isLB_vecOne (LB.isLB_triv X)) 0 rfl
  have e₃ : interNum k (structureModule X) ![CechPic.dual L] =
      chi k (structureModule X) - chi k (twist (structureModule X) L) :=
    (interNum_cons_of_cls_eq_neg k _ (P := ![]) hd isEmptyElim hL
      (by rw [CechPic.cls_dual hL, neg_neg])).trans
      (congrArg₂ (· - ·) (interNum_of_isEmpty k _ _) (interNum_of_isEmpty k _ _))
  rw [degLB_eq hL, ← chi_congr k (Twist.unitTwistIso L)]
  change chi k (twist (structureModule X) L) - _ = _
  omega
theorem IsProjCurve.degLB_of_cls_eq_add (hC : IsProjCurve k X) (hN : N.IsLB) (hL : L.IsLB)
    (hM : M.IsLB) (e : CechPic.cls N hN = CechPic.cls L hL + CechPic.cls M hM) :
    degLB k N = degLB k L + degLB k M := by
  obtain ⟨_, A, hA⟩ := isProper_and_exists_isAmpleLB_of_isProjOver hC.isProjOver
  rw [hC.degLB_eq_interNum hN, hC.degLB_eq_interNum hL, hC.degLB_eq_interNum hM]
  exact interNum_one_of_cls_eq_add hA hC.dim_eq hN hL hM e
def IsProjCurve.degPic (hC : IsProjCurve k X) : CechPic.Pic X →+ ℤ :=
  AddMonoidHom.mk' (Quotient.lift (fun L => degLB k L.1) fun L M h => degLB_congr L.2 M.2 h)
    fun a b => by
      obtain ⟨L, hL, rfl⟩ := CechPic.cls_surj a
      obtain ⟨M, hM, rfl⟩ := CechPic.cls_surj b
      exact hC.degLB_of_cls_eq_add (CechPic.isLB_tens hL hM) hL hM rfl
@[simp] theorem IsProjCurve.degPic_cls (hC : IsProjCurve k X) (hL : L.IsLB) :
    hC.degPic (CechPic.cls L hL) = degLB k L := rfl
omit [IsIntegral X] in

theorem nonempty_pullback_toMod_iso (hL : L.IsLB) (f : Y ⟶ X) :
    Nonempty ((Scheme.Modules.pullback f).obj (toMod L) ≅ toMod (L.pull f)) := by
  have h := isVB_toMod hL
  have h₁ := (h.pullback f).isLB_det
  have h₂ := Semi.LB.isLB_pull hL f
  have h₃ := Semi.LB.isLB_pull h.isLB_det f
  have e : CechPic.cls _ h₁ = CechPic.cls _ h₂ := by
    rw [← (CechPic.cls_eq_iff h₃ h₁).2 (h.lbIso_det_pullback f), CechPic.cls_pull h.isLB_det,
      CechPic.cls_pull hL, (CechPic.cls_eq_iff hL h.isLB_det).2 (lbIso_det_toMod hL)]
  obtain ⟨φ⟩ := LB.nonempty_iso_of_lbIso h₁ h₂ ((CechPic.cls_eq_iff _ _).1 e)
  exact ⟨(h.pullback f).isoDet ≪≫ φ⟩
theorem IsProjCurve.deg_frobPull_of_rank_one (hC : IsProjCurve k X) (p : ℕ) [Fact p.Prime]
    (hp : (p : Γ(X, ⊤)) = 0) (h : IsVB F 1) : deg k ((frobPull p hp).obj F) = p * deg k F := by
  obtain ⟨φ⟩ := nonempty_pullback_toMod_iso h.isLB_det (frob X p hp)
  rw [deg_congr k ((frobPull p hp).mapIso h.isoDet ≪≫ φ), ← h.degLB_det_one,
    ← hC.degPic_cls h.isLB_det, ← nsmul_eq_mul, ← map_nsmul,
    ← cls_pull_frob p hp h.isLB_det (Semi.LB.isLB_pull h.isLB_det _)]
  rfl
theorem IsProjCurve.deg_dual_of_rank_one (hC : IsProjCurve k X) (h : IsVB F 1) :
    deg k (dual F) = -deg k F := by
  rw [← h.degLB_det_one, ← h.dual.degLB_det_one, ← hC.degPic_cls h.isLB_det, ← map_neg,
    ← CechPic.cls_dual h.isLB_det (CechPic.isLB_dual h.isLB_det), hC.degPic_cls]
  exact (degLB_congr (CechPic.isLB_dual h.isLB_det) h.dual.isLB_det h.lbIso_det_dual).symm
variable (k) in

def subDegs (F : X.Modules) : Set ℤ :=
  {d | ∃ (G : X.Modules) (i : G ⟶ F), IsCohSub i ∧ deg k G = d}
variable (k) in

def IsMaxSubDeg (F : X.Modules) (P : ℤ) : Prop := IsGreatest (subDegs k F) P
namespace IsMaxSubDeg
variable {P Q : ℤ}
end IsMaxSubDeg
end Degree
section Line
open ProjSpace ProjCoh
attribute [local instance] MvPolynomial.gradedAlgebra
variable (k : Type) [Field k]
theorem isSmoothProjCurve_line : IsSmoothProjCurve k (PSpace k 1) := by
  have e := strHom_eq (algebraMap_top_eq k 1)
  refine ⟨⟨inferInstance, topologicalKrullDim_eq k 1, e ▸ isProjOver_str k 1⟩, e ▸ ?_⟩
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth.{0}) (Q := @RingHom.Smooth)
  refine IsZariskiLocalAtSource.of_openCover (P := @Smooth.{0}) (chartCover k 1)
    fun (i : Fin (1 + 1)) => ?_
  change Smooth (chartι k 1 i ≫ _)
  rw [chartι_str]
  refine (HasRingHomProperty.Spec_iff (P := @Smooth)).2 ?_
  exact RingHom.smooth_algebraMap.2
    (⟨inferInstance, inferInstance⟩ : Algebra.Smooth k (MvPolynomial {j // j ≠ i} k))
theorem isVB_sheafO (n : ℤ) : IsVB (sheafO k 1 n) 1 :=
  (isVB_structureModule _).twist (On_isLB k 1 n)
theorem deg_sheafO (n : ℤ) : deg k (sheafO k 1 n) = n := by
  rw [deg_def, (isVB_sheafO k n).genRank_eq, chi_sheafO,
    chi_congr k (Twist.twistZZeroIso (structureModule _) (O1_isLB k 1)), chi_sheafO]
  simp
example : deg k (dual (sheafO k 1 1)) = -1 := by
  rw [(isSmoothProjCurve_line k).toIsProjCurve.deg_dual_of_rank_one (isVB_sheafO k 1), deg_sheafO]
example [Fact (Nat.Prime 3)] [CharP k 3] :
    deg k ((frobPull 3 (natCast_eq_zero (PSpace k 1) 3 k)).obj (sheafO k 1 2)) = 6 := by
  rw [(isSmoothProjCurve_line k).toIsProjCurve.deg_frobPull_of_rank_one 3 _ (isVB_sheafO k 2),
    deg_sheafO]
  rfl
end Line
section Prod
variable (F G) in

def prodAct : ℤ × ℤ →+* End (F ⊞ G) where
  toFun a := biprod.map (a.1 • 𝟙 F) (a.2 • 𝟙 G)
  map_one' := by
    change _ = 𝟙 _
    refine biprod.hom_ext _ _ ?_ ?_ <;> simp
  map_mul' a b := by
    change _ = biprod.map _ _ ≫ biprod.map _ _
    refine biprod.hom_ext _ _ ?_ ?_ <;> simp [smul_smul, mul_comm]
  map_zero' := by
    change _ = (0 : F ⊞ G ⟶ F ⊞ G)
    refine biprod.hom_ext _ _ ?_ ?_ <;> simp
  map_add' a b := by
    change _ = (biprod.map _ _ + biprod.map _ _ : F ⊞ G ⟶ F ⊞ G)
    refine biprod.hom_ext _ _ ?_ ?_ <;> simp [add_smul]
end Prod
end GlobalTheory.VB


