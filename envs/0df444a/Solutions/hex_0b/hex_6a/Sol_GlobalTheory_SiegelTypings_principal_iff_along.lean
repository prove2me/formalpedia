-- Prove2me | solution 1 for GlobalTheory.SiegelTypings.principal_iff_along
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T21:24:00.312683+00:00
-- url     : https://prove2.me/submissions/207c168f-cd2f-4124-9823-8f44d542261c

import Mathlib
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_6d.hex_2e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_SiegelFamilyZetaUnit
import Definitions.hex_c1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelObjectPullbackExistsAndPrincipal
import Definitions.hex_f5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIdCompCancel
import Definitions.hex_14.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsSharpAndPrim
import Definitions.hex_1e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GeneratorExtendsFromGenericFibreValuationRing
import Definitions.hex_e3.hex_99.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ImportsBis
import Definitions.hex_21.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardTorsionAbelianVariety
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_29.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSymplecticOfTranslFixed
import Theorems.hex_2b.hex_5a.Thm_GlobalTheory_SiegelTypings_principal_iff
import Theorems.hex_12.hex_96.Thm_GlobalTheory_SiegelTypings_ample_iff_along
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_EffCartierData_pull_comp
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_a0.hex_d2.Thm_GlobalTheory_SiegelPull_lift_sq
import Theorems.hex_26.hex_b2.Thm_GlobalTheory_SiegelPull_push_injective
import Theorems.hex_c2.hex_46.Thm_GlobalTheory_SiegelPull_push_surjective
import Theorems.hex_49.hex_31.Thm_GlobalTheory_SmallExtLift_Rel_slice
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelFamilyZetaUnit GlobalTheory.CechPic GlobalTheory.MatrixBundle GlobalTheory.SiegelPull GlobalTheory.SiegelPullComp GlobalTheory.EighthPower GlobalTheory.ZM
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.SiegelTypings
variable {h M : ℕ} {B B' : Type} [CommRing B] [CommRing B'] {S S' : Scheme.{0}} {s : S ⟶ Sp B} {s' : S' ⟶ Sp B'}
  {ζ : B} {ζ' : B'}
namespace GlobalTheory.SiegelTypings
theorem _root_.solution {o' : SiegPre h M ζ' s'} {o : SiegPre h M ζ s} {t : S' ⟶ S} (pb : SiegPB o' o t) :
    o'.Principal ↔ IsPrincipalAlong o.A o.P t := by
  refine (principal_iff o').trans (and_congr (ample_iff_along pb) ?_)
  obtain ⟨φ, φ₂, hφ, sq, iso, -⟩ := pb
  have hP : cls o'.P o'.isLB = pull φ₂ (cls o.P o.isLB) := (cls_eq_iff _ (pull_isLB o.isLB _)).2 iso
  have key : ∀ (T : Over S') (x : T ⟶ o'.A),
      IsTrivial (slice o'.A o'.P x) ↔ IsTrivial (slice o.A o.P (pushHom hφ T x)) := fun T x => by
    refine (cls_eq_zero_iff (pull_isLB o'.isLB _)).symm.trans (Iff.trans ?_ (cls_eq_zero_iff (pull_isLB o.isLB _)))
    rw [cls_pull o'.isLB, cls_pull o.isLB, hP, ← pull_comp]
    let T₀ : Over S := Over.mk (T.hom ≫ t)
    constructor
    · intro e
      have w₁ : (snd T₀ o.A).left ≫ o.A.hom = ((fst T₀ o.A).left ≫ T.hom) ≫ t :=
        pullback.condition.symm.trans (Category.assoc _ _ _).symm
      let a : (T₀ ⊗ o.A).left ⟶ o'.A.left := hφ.1.lift _ _ w₁
      have a₁ : a ≫ φ = (snd T₀ o.A).left := hφ.1.lift_fst _ _ _
      have a₂ : a ≫ o'.A.hom = (fst T₀ o.A).left ≫ T.hom := hφ.1.lift_snd _ _ _
      let χ : (T₀ ⊗ o.A).left ⟶ (T ⊗ o'.A).left := pullback.lift (fst T₀ o.A).left a a₂.symm
      have c₁ : χ ≫ (fst T o'.A).left = (fst T₀ o.A).left := pullback.lift_fst _ _ _
      have c₂ : χ ≫ (snd T o'.A).left = a := pullback.lift_snd _ _ _
      have := congrArg (pull χ) e
      rw [map_zero, ← pull_comp, lift_sq sq (T := T₀ ⊗ o.A) χ _ _ (𝟙 _) (fst T₀ o.A ≫ pushHom hφ T x) (snd T₀ o.A)
        (by rw [Over.comp_left, Category.assoc, ← Category.assoc χ, c₁, Category.id_comp]; rfl)
        (by rw [← Category.assoc, c₂, a₁, Category.id_comp]), Category.id_comp] at this
      exact this
    · intro e
      let χ : (T ⊗ o'.A).left ⟶ (T₀ ⊗ o.A).left := pullback.lift (fst T o'.A).left ((snd T o'.A).left ≫ φ) (by
        rw [Category.assoc, hφ.1.w, ← Category.assoc, Over.w (snd T o'.A), ← Over.w (fst T o'.A), Category.assoc]
        rfl)
      have c₁ : χ ≫ (fst T₀ o.A).left = (fst T o'.A).left := pullback.lift_fst _ _ _
      have c₂ : χ ≫ (snd T₀ o.A).left = (snd T o'.A).left ≫ φ := pullback.lift_snd _ _ _
      have := congrArg (pull χ) e
      rw [map_zero, ← pull_comp, ← lift_sq sq (T := Over.mk ((T ⊗ o'.A).hom ≫ t)) (𝟙 _) (fst T o'.A ≫ x) (snd T o'.A) χ
        _ _ (by rw [Over.comp_left, Over.comp_left, ← Category.assoc χ, c₁]; exact (Category.id_comp _).trans (Category.assoc _ _ _))
        ((Category.id_comp _).trans c₂.symm)] at this
      exact (congrArg (fun q => pull q _) (Category.id_comp _)).symm.trans this
  constructor
  · intro H T τ x hx
    obtain ⟨x', rfl⟩ := push_surjective hφ (Over.mk τ) x
    rw [H _ x' ((key _ x').2 hx)]
    exact map_one _
  · intro H T x hx
    exact push_injective hφ T ((H T.left T.hom _ ((key T x).1 hx)).trans (map_one _).symm)
end GlobalTheory.SiegelTypings
