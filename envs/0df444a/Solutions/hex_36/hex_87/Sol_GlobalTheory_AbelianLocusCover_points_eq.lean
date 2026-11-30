-- Prove2me | solution 1 for GlobalTheory.AbelianLocusCover.points_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:34:31.997527+00:00
-- url     : https://prove2.me/submissions/19b47968-8043-4794-abb6-748b5f8a4df1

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
import Theorems.hex_40.hex_76.Thm_GlobalTheory_AbelianLocusCover_sec_of_coprime
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_e4.hex_9b.Thm_GlobalTheory_LevelCover_sab_cancel
import Theorems.hex_13.hex_2c.Thm_GlobalTheory_LevelCover_sab_comp
import Theorems.hex_73.hex_c4.Thm_GlobalTheory_LevelCover_sec_cancel
import Theorems.hex_12.hex_b1.Thm_GlobalTheory_LevelCover_sec_pow
import Theorems.hex_69.hex_d3.Thm_GlobalTheory_ObjComp_sec_cancel
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_26.hex_f2.Thm_GlobalTheory_obj_pull
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
theorem _root_.solution {l : Level H} (Xo : Moduli D l) (c : Coeff l)
    (o : Obj D l (baseKA l) (pullback.fst Xo.s (spMap (IntermediateField.inclusion c.le).toRingHom) ≫ Xo.s))
    (m0 : ObjMap o Xo.univ (pullback.fst _ _)) {X T : Scheme.{0}} [IsReduced T] {t : SAB H X} {f : Xo.XF c ⟶ X}
    (ν : SABMap o.t t f) (y y' : T ⟶ Xo.XF c) (e : y ≫ f = y' ≫ f)
    (e₂ : y ≫ pullback.snd _ _ = y' ≫ pullback.snd _ _) {k k' : ℕ} (hk : k.Coprime k')
    (h₀ : ∀ a, y ≫ (o.eta a).left ≫ ν.φ = y' ≫ (o.eta a).left ≫ ν.φ)
    (h₁ : ∀ a, y ≫ (o.etaA a ^ k).left ≫ ν.φ = y' ≫ (o.etaA a ^ k).left ≫ ν.φ)
    (h₂ : ∀ a, y ≫ (o.etaA a ^ k').left ≫ ν.φ = y' ≫ (o.etaA a ^ k').left ≫ ν.φ) : y = y' := by
  obtain ⟨o', ⟨m⟩⟩ := obj_pull E H D l (KA l) (KA l) (baseKA l) (baseKA l) (RingHom.id _) _ T _
    ((y ≫ pullback.fst _ _) ≫ Xo.s) y rfl rfl
    ((Category.assoc _ _ _).symm.trans ((Category.comp_id _).symm.trans
      (congrArg (((y ≫ pullback.fst _ _) ≫ Xo.s) ≫ ·) (Spec.map_id _).symm))) o
  obtain ⟨n, hn⟩ := LevelCover.sab_comp m.toSABMap ν rfl
  obtain ⟨m', hm'⟩ := LevelCover.sab_cancel ν n y' e.symm
  have key : ∀ (x : 𝟙_ (Over T) ⟶ o'.t.G) (z : 𝟙_ (Over (Xo.XF c)) ⟶ o.t.G),
      x.left ≫ m.toSABMap.φ = y ≫ z.left → y ≫ z.left ≫ ν.φ = y' ≫ z.left ≫ ν.φ →
      x.left ≫ m'.φ = y' ≫ z.left := fun x z hx hz =>
    LevelCover.sec_cancel m' ν x z (by rw [hm', hn, ← Category.assoc, hx, Category.assoc, hz])
  have a₁ : ∀ a, (o'.eta a).left ≫ m'.φ = y' ≫ (o.eta a).left := fun a => key _ _ (m.eta a) (h₀ a)
  have a₂ : ∀ a, (o'.etaA a).left ≫ m'.φ = y' ≫ (o.etaA a).left := fun a =>
    sec_of_coprime m' _ _ hk (key _ _ (LevelCover.sec_pow m.toSABMap _ _ (m.etaA a) k) (h₁ a))
      (key _ _ (LevelCover.sec_pow m.toSABMap _ _ (m.etaA a) k') (h₂ a))
  have comp : ∀ (g : T ⟶ Xo.XF c), ObjMap o' o g → Nonempty (ObjMap o' Xo.univ (g ≫ pullback.fst _ _)) := by
    intro g u
    obtain ⟨v, hv⟩ := LevelCover.sab_comp u.toSABMap m0.toSABMap rfl
    refine ⟨⟨v, fun a => ?_, fun a => ?_⟩⟩
    · show _ ≫ v.φ = _
      rw [hv, ← Category.assoc, u.eta a, Category.assoc, m0.eta a, Category.assoc]
    · show _ ≫ v.φ = _
      rw [hv, ← Category.assoc, u.etaA a, Category.assoc, m0.etaA a, Category.assoc]
  refine pullback.hom_ext ?_ e₂
  refine (Xo.rep _ _ inferInstance o').unique ⟨rfl, comp y m⟩ ⟨?_, comp y' ⟨m', a₁, a₂⟩⟩
  rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc, ← e₂, Category.assoc]
end GlobalTheory.AbelianLocusCover
