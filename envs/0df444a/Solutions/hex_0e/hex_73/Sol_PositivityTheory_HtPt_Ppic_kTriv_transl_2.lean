-- Prove2me | solution 2 for PositivityTheory.HtPt.Ppic.kTriv_transl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:45:17.175681+00:00
-- url     : https://prove2.me/submissions/657ea95d-84b1-4509-84f8-41baf7458c76

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_55.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsAbLift
import Definitions.hex_f3.hex_92.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsIsoOfFlatOfClosedPoint
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_a2.hex_bd.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PpicTransl
import Theorems.hex_74.hex_a2.Thm_PositivityTheory_HtPt_Ppic_cls_translDiff
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_CechPic_pull_id
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_14.hex_0d.Thm_GlobalTheory_PrimitiveOverValuationRing_pull_eq_zero_of_mem
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ppic
open GlobalTheory.CechPic GlobalTheory.PrimitiveOverValuationRing
namespace PositivityTheory.HtPt.Ppic
theorem _root_.solution {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] {L M : LB A.left} (hL : L.IsLB)
    (hM : M.IsLB) (x : 𝟙_ (Over S) ⟶ A) (h : LBIso M (L.pull ((toUnit A ≫ x) * 𝟙 A).left)) (hK : Out.KTriv A L) :
    Out.KTriv A M := by
  have hτ : ((toUnit A ≫ x)⁻¹ * 𝟙 A) ≫ ((toUnit A ≫ x) * 𝟙 A) = 𝟙 A := by
    rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc, comp_toUnit, mul_inv_cancel_left]
  have hcM : cls M hM = GlobalTheory.CechPic.pull ((toUnit A ≫ x) * 𝟙 A).left (cls L hL) := by
    rw [(cls_eq_iff hM (LB.isLB_pull hL _)).mpr h, cls_pull hL]
  intro R _ t y hy
  apply hK R t y
  intro p
  obtain ⟨V, hpV, c, hc⟩ := hy p
  refine ⟨V, hpV, ?_⟩
  have hLy : (Out.translDiff A L y).IsLB := LB.isLB_linComb hL _ _
  have hMy : (Out.translDiff A M y).IsLB := LB.isLB_linComb hM _ _
  have hc0 := (cls_eq_zero_iff (LB.isLB_pull hMy _)).mpr ⟨c, hc⟩
  rw [cls_pull hMy, cls_translDiff hM, hcM, ← GlobalTheory.CechPic.pull_comp, ← GlobalTheory.CechPic.pull_comp,
    ← Over.comp_left, ← Over.comp_left] at hc0
  have hm : (fst (Over.mk t) A ≫ y * snd (Over.mk t) A) ≫ ((toUnit A ≫ x) * 𝟙 A) =
      lift (fst (Over.mk t) A) (snd (Over.mk t) A ≫ ((toUnit A ≫ x) * 𝟙 A)) ≫
        (fst (Over.mk t) A ≫ y * snd (Over.mk t) A) := by
    rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc, comp_toUnit, MonObj.comp_mul,
      ← Category.assoc, lift_fst, lift_snd, MonObj.comp_mul, Category.comp_id, ← Category.assoc,
      comp_toUnit, mul_left_comm]
  have hs : snd (Over.mk t) A ≫ ((toUnit A ≫ x) * 𝟙 A) =
      lift (fst (Over.mk t) A) (snd (Over.mk t) A ≫ ((toUnit A ≫ x) * 𝟙 A)) ≫ snd (Over.mk t) A :=
    (lift_snd _ _).symm
  rw [hs, hm, Over.comp_left, Over.comp_left, GlobalTheory.CechPic.pull_comp, GlobalTheory.CechPic.pull_comp,
    ← map_sub] at hc0
  have hψφ : lift (fst (Over.mk t) A) (snd (Over.mk t) A ≫ ((toUnit A ≫ x)⁻¹ * 𝟙 A)) ≫
      lift (fst (Over.mk t) A) (snd (Over.mk t) A ≫ ((toUnit A ≫ x) * 𝟙 A)) = 𝟙 _ := by
    ext
    · rw [Category.assoc, lift_fst, lift_fst, Category.id_comp]
    · rw [Category.assoc, lift_snd, ← Category.assoc, lift_snd, Category.assoc, hτ, Category.comp_id,
        Category.id_comp]
  have hψf : (lift (fst (Over.mk t) A) (snd (Over.mk t) A ≫ ((toUnit A ≫ x)⁻¹ * 𝟙 A))).left ≫
      (fst (Over.mk t) A).left = (fst (Over.mk t) A).left := by
    rw [← Over.comp_left, lift_fst]
  have key := pull_eq_zero_of_mem _
    ((Over.Hom.left (fst (Over.mk t) A) ⁻¹ᵁ V).ι ≫
      (lift (fst (Over.mk t) A) (snd (Over.mk t) A ≫ ((toUnit A ≫ x)⁻¹ * 𝟙 A))).left)
    (fun z => by
      rw [Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, Category.assoc, hψf, Scheme.Hom.comp_apply,
        ← Scheme.Hom.mem_preimage]
      exact (Scheme.Opens.range_ι _).le (Set.mem_range_self z)) hc0
  have e : ∀ D, GlobalTheory.CechPic.pull
      (lift (fst (Over.mk t) A) (snd (Over.mk t) A ≫ ((toUnit A ≫ x)⁻¹ * 𝟙 A))).left
      (GlobalTheory.CechPic.pull (lift (fst (Over.mk t) A) (snd (Over.mk t) A ≫ ((toUnit A ≫ x) * 𝟙 A))).left D) = D := by
    intro D
    rw [← GlobalTheory.CechPic.pull_comp, ← Over.comp_left, hψφ, Over.id_left, GlobalTheory.CechPic.pull_id]
  rw [GlobalTheory.CechPic.pull_comp, e] at key
  exact (cls_eq_zero_iff (LB.isLB_pull hLy _)).mp (by rw [cls_pull hLy, cls_translDiff hL]; exact key)
end PositivityTheory.HtPt.Ppic
