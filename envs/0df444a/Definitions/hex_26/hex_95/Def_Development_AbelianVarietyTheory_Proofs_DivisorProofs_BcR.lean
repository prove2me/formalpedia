-- Prove2me | Definitions.hex_26.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcR
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcR
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T05:51:32.178917+00:00
-- url     : https://prove2.me/theorems/2695e089-8212-5513-83b9-b0e01b65de50
-- title:
--   Bc R
-- statement:
--   Definitions and structural lemmas for Bc R, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BcR.lean

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_fb.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LineBundleKernelFlatOfFiniteNoetherianLocal
import Definitions.hex_88.hex_52.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FlatOfIsFiniteOfFlatLocalizationMaximal
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_b4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfQuasiAffine
import Definitions.hex_5b.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjRestrictSnd
import Definitions.hex_97.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjBySmoothIsProperGeometricallyIntegral
import Definitions.hex_31.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TheoremOfCubeProjectiveAbelianSchemeAffineBase
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_c0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditionalStatement
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_e7.hex_44.Thm_GlobalTheory_AllClasses_IsIsometryTower_twist
import Theorems.hex_a6.hex_f6.Thm_GlobalTheory_AllClasses_Occurs_twist
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_20.hex_58.Thm_GlobalTheory_BiextTriv_IsNormGen_twist
import Theorems.hex_57.hex_5b.Thm_GlobalTheory_CommonField_HomOf_up
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_dd.hex_8f.Thm_GlobalTheory_EvenTriv_Compat_twist
import Theorems.hex_19.hex_2e.Thm_GlobalTheory_Ex_OneGen_ThG_up
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_1a.hex_16.Thm_GlobalTheory_TateIsoFieldExt_up
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.TwistFlat
section Defs
variable {R : Type} [CommRing R] (A : Over (Sp R)) {T : Over (Sp R)} {V : Type} [CommRing V] (φ : Sp V ⟶ T.left)
abbrev bc : Over (Sp V) := (Over.pullback (φ ≫ T.hom)).obj A
abbrev bcR : Over (Sp R) := Over.mk ((bc A φ).hom ≫ φ ≫ T.hom)
def pa : bcR A φ ⟶ A := Over.homMk (pullback.fst A.hom (φ ≫ T.hom)) (by
  show pullback.fst A.hom (φ ≫ T.hom) ≫ A.hom = pullback.snd A.hom (φ ≫ T.hom) ≫ φ ≫ T.hom
  exact pullback.condition)
def pt : bcR A φ ⟶ T := Over.homMk ((bc A φ).hom ≫ φ) (Category.assoc _ _ _)
def twist (N : LB (A ⊗ T).left) : LB (bcR A φ).left := N.pull (lift (pa A φ) (pt A φ)).left
abbrev ker {H : Over (Sp R)} (h : H ⟶ A ⊗ T) : Over (Sp V) := Over.mk (pullback.snd (h ≫ snd A T).left φ)
def kerι {H : Over (Sp R)} (h : H ⟶ A ⊗ T) : ker A φ h ⟶ bc A φ :=
  Over.homMk (pullback.lift (pullback.fst (h ≫ snd A T).left φ ≫ (h ≫ fst A T).left) (pullback.snd _ _) (by
    have w : (h ≫ fst A T).left ≫ A.hom = (h ≫ snd A T).left ≫ T.hom := by rw [Over.w, Over.w]
    rw [Category.assoc, w, pullback.condition_assoc])) (pullback.lift_snd _ _ _)
variable {A}
abbrev up (Y : Over (Sp V)) : Over (Sp R) := Over.mk (Y.hom ≫ φ ≫ T.hom)
def upa {Y : Over (Sp V)} (x : Y ⟶ bc A φ) : up φ Y ⟶ A :=
  Over.homMk (x.left ≫ pullback.fst A.hom (φ ≫ T.hom)) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ φ ≫ T.hom) (Over.w x))
def upt (Y : Over (Sp V)) : up φ Y ⟶ T := Over.homMk (Y.hom ≫ φ) (Category.assoc _ _ _)
end Defs
end GlobalTheory.TwistFlat


