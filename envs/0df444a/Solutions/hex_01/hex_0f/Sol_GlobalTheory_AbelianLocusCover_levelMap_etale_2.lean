-- Prove2me | solution 2 for GlobalTheory.AbelianLocusCover.levelMap_etale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T21:38:27.879763+00:00
-- url     : https://prove2.me/submissions/9a0dbebc-cc75-497c-880e-eb330b8f67f6

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_13.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjective
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_66.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoStalkMapOfFlatOfSurjectiveOnStalks
import Definitions.hex_fd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPartDenseProOpen
import Definitions.hex_a5.hex_22.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MapToUniversalObjectUnique
import Definitions.hex_30.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelDescentCoefficientField
import Definitions.hex_60.hex_22.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EtaleAndSurjectiveOfDensePartMonoFiniteEtale
import Definitions.hex_ee.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianLocusFiniteEtale
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_39.hex_a7.Thm_GlobalTheory_LevUniq_map_to_univ_unique
import Theorems.hex_13.hex_2c.Thm_GlobalTheory_LevelCover_sab_comp
import Theorems.hex_04.hex_c2.Thm_GlobalTheory_LevelMapField_exists_levelMap
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
open GlobalTheory GlobalTheory.AbelianLocusCover
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
namespace GlobalTheory.AbelianLocusCover
theorem _root_.solution (hL : Out.Laws) (hL₂ : Out.Laws2) (hL₃ : Out.Laws3) (Xo : ∀ l : Level H, Moduli D l)
    (hN : ToroidalLevelCompatibility (H := H) (D := D)) {l l₁ : Level H} (hd : l.Dvd l₁) (c : Coeff l) (c₁ : Coeff l₁) (hc : c.F ≤ c₁.F)
    (o : Obj D l (baseKA l)
      (pullback.fst (Xo l).s (spMap (IntermediateField.inclusion c.le).toRingHom) ≫ (Xo l).s))
    (m0 : ObjMap o (Xo l).univ (pullback.fst _ _))
    (o₁ : Obj D l₁ (baseKA l₁)
      (pullback.fst (Xo l₁).s (spMap (IntermediateField.inclusion c₁.le).toRingHom) ≫ (Xo l₁).s))
    (m₁ : ObjMap o₁ (Xo l₁).univ (pullback.fst _ _)) [IsReduced ((Xo l₁).XF c₁)]
    (r : (Xo l₁).XF c₁ ⟶ (Xo l).XF c) (ν : SABMap o₁.t o.t r) (hν : LevComp o₁ o r ν)
    (hr : r ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spMap (IntermediateField.inclusion hc).toRingHom) :
    Etale (pullback.lift r _ hr) ∧ Surjective (pullback.lift r _ hr) := by
  obtain ⟨k, r', ν', hr', hk, hν', -, het, hsur⟩ :=
    LevelMapField.exists_levelMap hL hL₂ hL₃ E H D Xo hN l l₁ c₁ o₁ m₁ hd
  have ek : k = (IntermediateField.inclusion hc).toRingHom.comp (IntermediateField.inclusion c.le).toRingHom :=
    RingHom.ext fun x => Subtype.ext (hk x)
  subst ek
  obtain ⟨v, hv⟩ := LevelCover.sab_comp ν m0.toSABMap rfl
  have hr'' : (r ≫ pullback.fst _ _) ≫ (Xo l).s = r' ≫ (Xo l).s := by
    rw [hr', Category.assoc, pullback.condition, ← Category.assoc, hr, spMap_comp, Category.assoc]
  have e : r ≫ pullback.fst _ _ = r' :=
    (LevUniq.map_to_univ_unique hL hL₂ hL₃ E H D l l₁ (Xo l) _ _ _ _ o₁ _ _ v ν' inferInstance hr''
      ⟨fun a => by rw [hv, ← Category.assoc, hν.1 a, Category.assoc, m0.eta a, Category.assoc],
        fun a => by rw [hv, ← Category.assoc, hν.2 a, Category.assoc, m0.etaA a, Category.assoc]⟩ hν').1
  have P := (IsPullback.of_hasPullback (pullback.snd (Xo l).s (spMap (IntermediateField.inclusion c.le).toRingHom))
    (spMap (IntermediateField.inclusion hc).toRingHom)).paste_horiz (IsPullback.of_hasPullback _ _)
  rw [← spMap_comp] at P
  have e' : pullback.lift r _ hr = pullback.lift r' _ hr' ≫ P.isoPullback.inv := by
    rw [Iso.eq_comp_inv]
    apply pullback.hom_ext
    · rw [Category.assoc, P.isoPullback_hom_fst, pullback.lift_fst, pullback.lift_fst_assoc, e]
    · rw [Category.assoc, P.isoPullback_hom_snd, pullback.lift_snd, pullback.lift_snd]
  rw [e']
  exact ⟨inferInstance, inferInstance⟩
end GlobalTheory.AbelianLocusCover
