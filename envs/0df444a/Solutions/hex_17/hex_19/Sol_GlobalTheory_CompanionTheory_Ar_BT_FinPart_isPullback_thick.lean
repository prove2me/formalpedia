-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.FinPart.isPullback_thick
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:32:41.37299+00:00
-- url     : https://prove2.me/submissions/c3590581-b126-485f-b5e8-776ebd3cc4db

import Mathlib
import Definitions.hex_26.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegUnif
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_17.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionEmbeddingGeometricPoints
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_de.hex_de.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionGroupOpenImmersionLift
import Theorems.hex_f3.hex_4d.Thm_GlobalTheory_CompanionTheory_Ar_BT_FinPart_thick_apply
import Theorems.hex_5b.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_BT_FinPart_pow_eq_one_iff
import Theorems.hex_99.hex_5d.Thm_P2M_GlobalTheory_CompanionTheory_Ar_BT_FinPart_comp_pow_id__0f34771dd44f
import Theorems.hex_fe.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_BT_FinPart_mono_finMap
import Theorems.hex_37.hex_30.Thm_GlobalTheory_CompanionTheory_Ar_BT_FinPart_finMap_pow
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_e7.hex_f5.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tors_comp_pow_id
import Theorems.hex_85.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tors_map_pow_id
import Theorems.hex_57.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tors_toPull_inj
import Theorems.hex_4c.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tors_toPull_ofPull
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_f1.hex_e3.Thm_GlobalTheory_SpecialTorsion_pow_eq_one_iff
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_fc.hex_5d.Thm_GlobalTheory_StabTriv_pow_eq_one_iff
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_d6.hex_1b.Thm_GlobalTheory_ThetaCoord_pow_eq_one_iff
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.FinPart
variable {R : Type} [CommRing R] [IsDomain R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G] {N : ℕ} {T : Type} [CommGroup T] {Γ : QFGroup R T} {i : Γ.G.left ⟶ G.left}
  {H : Type} [CommGroup H] {Γf : QFGroup R H} {u : Γf.G ⟶ Γ.G} [IsMonHom u]
namespace GlobalTheory.CompanionTheory.Ar.BT.FinPart
theorem _root_.solution (ht : Γ.IsTorsionAlong G (𝟙 _) N i) [IsLocalRing R] [IsOpenImmersion u.left]
    (hcl : ∀ g : Γ.G.left, Γ.G.hom g = IsLocalRing.closedPoint R → g ∈ Set.range u.left) (e : ℕ) :
    IsPullback ((Over.pullback (thick R (IsLocalRing.maximalIdeal R) e)).map (finMap ht u)) (toUnit _)
      ((𝟙 (thickObj R (IsLocalRing.maximalIdeal R) e G)) ^ N)
      η[thickObj R (IsLocalRing.maximalIdeal R) e G] := by
  set x := thick R (IsLocalRing.maximalIdeal R) e with hx
  have := mono_finMap (u := u) ht
  have hF : (𝟙 (thickObj R (IsLocalRing.maximalIdeal R) e G)) ^ N = (Over.pullback x).map ((𝟙 G) ^ N) :=
    (GlobalTheory.CompanionTheory.Ar.BT.Tors.map_pow_id (Over.pullback x) G N).symm
  refine GlobalTheory.Diag.isPullback_toUnit_of_lift _ ?_ ?_ ?_
  · rw [hF, ← Functor.map_comp, GlobalTheory.CompanionTheory.Ar.BT.Tors.comp_pow_id, finMap_pow, Functor.map_one, ← Hom.one_def]
  · intro Z a b h
    exact (cancel_mono _).1 h
  · intro Z t h
    have htN : t ^ N = 1 := by
      rw [← Hom.one_def] at h
      rw [← comp_pow_id', h]
    let g := GlobalTheory.CompanionTheory.Ar.BT.Tors.ofPull x G t
    have hg : GlobalTheory.CompanionTheory.Ar.BT.Tors.toPull x G g = t := GlobalTheory.CompanionTheory.Ar.BT.Tors.toPull_ofPull x G t
    have hgN : g ^ N = 1 := by
      apply (GlobalTheory.CompanionTheory.Ar.BT.Tors.toPull_inj (x := x) (G := G))
      have h1 := map_pow (GlobalTheory.CompanionTheory.Ar.BT.Tors.toPullHom x G Z) g N
      have h2 : GlobalTheory.CompanionTheory.Ar.BT.Tors.toPullHom x G Z g = GlobalTheory.CompanionTheory.Ar.BT.Tors.toPull x G g := rfl
      have h3 := map_one (GlobalTheory.CompanionTheory.Ar.BT.Tors.toPullHom x G Z)
      exact h1.trans ((by rw [h2, hg, htN]; exact h3.symm))
    obtain ⟨y, hy⟩ := (pow_eq_one_iff ht g).1 hgN
    have hrange : Set.range y.left ⊆ Set.range u.left := by
      rintro _ ⟨z, rfl⟩
      apply hcl
      rw [← Scheme.Hom.comp_apply, Over.w y]
      show x (Z.hom z) = _
      exact thick_apply R e _
    let l := IsOpenImmersion.lift u.left y.left hrange
    have hl : l ≫ u.left = y.left := IsOpenImmersion.lift_fac _ _ _
    let w : Over.mk (Z.hom ≫ x) ⟶ Γf.G := Over.homMk l (by
      have hu := Over.w u
      have hyw := Over.w y
      rw [← hu, ← Category.assoc, hl, hyw])
    refine ⟨GlobalTheory.CompanionTheory.Ar.BT.Tors.toPull x Γf.G w, ?_⟩
    apply GlobalTheory.CompanionTheory.Ar.BT.Tors.hom_ext_pull
    have h1 : ((Over.pullback x).map (finMap ht u)).left ≫ pullback.fst G.hom x =
        pullback.fst _ x ≫ (finMap ht u).left := pullback.lift_fst _ _ _
    rw [Over.comp_left, Category.assoc, h1, ← Category.assoc, GlobalTheory.CompanionTheory.Ar.BT.Tors.toPull_fst]
    show l ≫ u.left ≫ i = g.left
    rw [← Category.assoc, hl, hy]
end GlobalTheory.CompanionTheory.Ar.BT.FinPart
