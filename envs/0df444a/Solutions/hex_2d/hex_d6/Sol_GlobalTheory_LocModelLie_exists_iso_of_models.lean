-- Prove2me | solution 1 for GlobalTheory.LocModelLie.exists_iso_of_models
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:09:45.33308+00:00
-- url     : https://prove2.me/submissions/cb5631f4-5557-4f9f-9fff-e38021cf104f

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_35.hex_09.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalizationModelLieAlgebraStatement
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_5d.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeOfIsLocalModelAtPrime
import Theorems.hex_a3.hex_e2.Thm_GlobalTheory_CM_Ell_HasPeriod_unique
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
open GlobalTheory GlobalTheory.LocModelLie
namespace GlobalTheory.LocModelLie
theorem _root_.solution (h : HomExtDvr) (T K : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T]
    [Field K] [Algebra T K] [IsFractionRing T K] (G G' : Over (Sp T)) [GrpObj G] [GrpObj G']
    (hG : IsSemiAbelian G) (hG' : IsSemiAbelian G') (H : Over (Sp K)) [GrpObj H] {ψ : H.left ⟶ G.left}
    {ψ' : H.left ⟶ G'.left} (hψ : IsGrpPullback H G (spMap (algebraMap T K)) ψ)
    (hψ' : IsGrpPullback H G' (spMap (algebraMap T K)) ψ') :
    ∃ e : G ≅ G', IsMonHom e.hom ∧ ψ ≫ e.hom.left = ψ' := by
  obtain ⟨a, ha, ha'⟩ := grpPullback_iso hψ (isGrpPullback_pullback G _)
  obtain ⟨b, hb, hb'⟩ := grpPullback_iso hψ' (isGrpPullback_pullback G' _)
  let f := a.symm ≪≫ b
  have hf : IsMonHom f.hom := by
    change IsMonHom (a.inv ≫ b.hom)
    infer_instance
  obtain ⟨F, ⟨hF, eF⟩, -⟩ := h T K G G' hG hG' f.hom hf
  obtain ⟨F', ⟨hF', eF'⟩, -⟩ := h T K G' G hG' hG f.inv inferInstance
  refine ⟨⟨F, F', (h T K G G hG hG (𝟙 _) inferInstance).unique ⟨inferInstance, ?_⟩
      ⟨inferInstance, CategoryTheory.Functor.map_id _ _⟩,
    (h T K G' G' hG' hG' (𝟙 _) inferInstance).unique ⟨inferInstance, ?_⟩
      ⟨inferInstance, CategoryTheory.Functor.map_id _ _⟩⟩, hF, ?_⟩
  · rw [Functor.map_comp, eF, eF']
    exact f.hom_inv_id
  · rw [Functor.map_comp, eF, eF']
    exact f.inv_hom_id
  · have A : ((Over.pullback (spMap (algebraMap T K))).map F).left ≫ pullback.fst G'.hom _ =
        pullback.fst G.hom _ ≫ F.left := pullback.lift_fst _ _ _
    change ψ ≫ F.left = ψ'
    rw [← ha', Category.assoc, ← A, eF, ← hb', ← Category.assoc, ← Over.comp_left]
    congr 2
    exact a.hom_inv_id_assoc _
end GlobalTheory.LocModelLie
