-- Prove2me | solution 1 for GlobalTheory.moduli_finite_surjective_over_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:00:14.840242+00:00
-- url     : https://prove2.me/submissions/2c8abd58-3eee-4188-be3e-43576ca39a81

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_5e.hex_b6.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ArcFamSt
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_9f.hex_a6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabMapCubical
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_77.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeSubsetOfGeom
import Definitions.hex_a9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsCoprimeZpow
import Definitions.hex_ac.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SpMapComp
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_79.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModelCoefficientSubringDedekindCompatibleEmbed
import Definitions.hex_31.hex_37.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FullObjOfObj
import Definitions.hex_fb.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyReducedOfPerfectField
import Definitions.hex_a2.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSimilitudeOfAutModLevelIdealStatement
import Definitions.hex_5a.hex_82.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliFiniteSurjectiveOverGenericFamily
import Theorems.hex_e0.hex_61.Thm_GlobalTheory_ModFam_fullObj_pull
import Theorems.hex_11.hex_8c.Thm_GlobalTheory_ModFam_exists_sabPull
import Theorems.hex_78.hex_b5.Thm_GlobalTheory_ModFam_exists_cancel
import Theorems.hex_ef.hex_6d.Thm_GlobalTheory_ModFam_sec_cancel
import Theorems.hex_a7.hex_bb.Thm_GlobalTheory_ModFam_isFinite_of_full
import Theorems.hex_54.hex_9b.Thm_GlobalTheory_ModFam_exists_isLev
import Theorems.hex_74.hex_39.Thm_GlobalTheory_BaseRing_isDedFrac_RZ
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_92.hex_1e.Thm_GlobalTheory_FinEt_exists_algClosed_point
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_b2.hex_99.Thm_GlobalTheory_Models_fullObj_of_obj
import Theorems.hex_69.hex_d3.Thm_GlobalTheory_ObjComp_sec_cancel
import Theorems.hex_4a.hex_6d.Thm_GlobalTheory_ObjPull_secPull_left
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_42.hex_6c.Thm_GlobalTheory_isReduced_isNormalScheme_isLocallyNoetherian_of_smooth_over_field
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_79.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_cancel
import Theorems.hex_76.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubComp
import Theorems.hex_6d.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabComp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models GlobalTheory.ZM
open GlobalTheory.ModFam
namespace GlobalTheory
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (n N : ℕ) (MM : Scheme.{0}) (sM : MM ⟶ Sp (RZ H n N)) (tM : SAB H MM) (lev : D.La → (𝟙_ (Over MM) ⟶ tM.G)) (l : Level H) (Xo : Moduli D l) (β : RZ H n N →+* KA l), l.A = N → n.Prime → Odd n → (∃ j, 1 ≤ j ∧ N = n ^ j) → N.Coprime l.M → IsInc (RZ H n N).subtype (KA l).val.toRingHom β → FamCore D sM tM lev → ∃ (a : Xo.X ⟶ MM) (ν : SABMap Xo.univ.t tM a) (h : a ≫ sM = Xo.s ≫ spMap β), (∀ x, (Xo.univ.etaA x).left ≫ ν.φ = a ≫ (lev x).left) ∧ IsFinite (pullback.lift a _ h) ∧ Surjective (pullback.lift a _ h) := by
  intro _ _ E _ _ _ H D n N MM sM tM lev l Xo β hA hn _ ⟨j, _, hj⟩ hc hβ F
  subst hA
  have := Xo.smooth
  have hsm : Smooth Xo.s := SmoothOfRelativeDimension.smooth D.dim Xo.s
  obtain ⟨hred, -, hnoe⟩ := isReduced_isNormalScheme_isLocallyNoetherian_of_smooth_over_field _ _ _ hsm
  have hfl : Flat (spMap β) := by
    obtain ⟨-, -, hfr⟩ := (GlobalTheory.BaseRing.isDedFrac_RZ E H l n j hn.pos hj.dvd).2.2 β hβ
    letI := β.toAlgebra
    exact Flat.SpecMap_iff.2 (IsLocalization.flat (KA l) (nonZeroDivisors (RZ H n l.A)))
  obtain ⟨a, ⟨h, ν, hν⟩, -⟩ := F.rep Xo.X (Xo.s ≫ spMap β) Xo.univ.t Xo.univ.etaA hred hnoe inferInstance
    (fullObj_of_obj Xo.s Xo.univ β hβ)
  refine ⟨a, ν, h, hν, ?_, ⟨fun y => ?_⟩⟩
  · obtain ⟨tY, ⟨m⟩⟩ := exists_sabPull (pullback.fst sM (spMap β)) tM
    have oY : FullObj D (pullback.snd sM (spMap β) ≫ spMap β) tY _ :=
      (pullback.condition (f := sM) (g := spMap β)) ▸ fullObj_pull F.obj m
    obtain ⟨q, hq⟩ := exists_cancel (pullback.lift_fst a _ h) m ν
    have : IsSeparated sM := by
      obtain ⟨N, i, hi, -, rfl⟩ := F.qproj
      have : IsSeparated (PSpace.str (RZ H n l.A) N) := by
        unfold PSpace.str
        infer_instance
      infer_instance
    refine isFinite_of_full hc hβ Xo oY _ (pullback.lift_snd _ _ _) q fun x => sec_cancel m q _ _ ?_
    rw [← hq, hν]
    exact ((congrArg (_ ≫ ·) (GlobalTheory.ObjPull.secPull_left m.cart _)).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (pullback.lift_fst _ _ _)))).symm
  · obtain ⟨k, _, _, z, hz⟩ := GlobalTheory.FinEt.exists_algClosed_point _ y
    have : CharZero k :=
      (RingHom.charZero_iff (Spec.preimage (z ≫ pullback.snd sM (spMap β))).hom.injective).1 inferInstance
    obtain ⟨t, ⟨m⟩⟩ := exists_sabPull (z ≫ pullback.fst sM (spMap β)) tM
    have e : (z ≫ pullback.fst sM (spMap β)) ≫ sM = (z ≫ pullback.snd sM (spMap β)) ≫ spMap β := by
      rw [Category.assoc, Category.assoc, pullback.condition]
    have o : FullObj D ((z ≫ pullback.snd sM (spMap β)) ≫ spMap β) t _ := e ▸ fullObj_pull F.obj m
    obtain ⟨χ, hχ⟩ := exists_isLev o l
    obtain ⟨f, ⟨hf, ⟨p⟩⟩, -⟩ := Xo.rep (Sp k) _ inferInstance (objOfFull hc hβ o hχ)
    obtain ⟨r, hr⟩ := sabComp pullCubComp E H _ _ _ _ _ _ _ _ ν p.toSABMap
    have e₁ : f ≫ a = z ≫ pullback.fst sM (spMap β) :=
      (F.rep (Sp k) _ t _ inferInstance inferInstance inferInstance o).unique
        ⟨by rw [Category.assoc, h, ← Category.assoc, hf], r, fun x => by
          refine (congrArg _ hr).trans (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (p.etaA x))).trans ?_)
          rw [Category.assoc, Category.assoc]
          exact congrArg _ (hν x)⟩
        ⟨e, m, fun x => GlobalTheory.ObjPull.secPull_left m.cart _⟩
    have e₂ : f ≫ pullback.lift a _ h = z := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, e₁]
      · rw [Category.assoc, pullback.lift_snd, hf]
    obtain ⟨u, hu⟩ : y ∈ Set.range z := by rw [hz]; rfl
    exact ⟨f u, by rw [← Scheme.Hom.comp_apply, e₂, hu]⟩
end GlobalTheory
