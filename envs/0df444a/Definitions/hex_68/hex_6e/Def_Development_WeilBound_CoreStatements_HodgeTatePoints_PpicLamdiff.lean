-- Prove2me | Definitions.hex_68.hex_6e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PpicLamdiff
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_PpicLamdiff
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T17:45:40.283724+00:00
-- url     : https://prove2.me/theorems/686e509a-b306-5928-850e-b5a850f07081
-- title:
--   Ppic Lamdiff
-- statement:
--   Definitions and structural lemmas for Ppic Lamdiff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/PpicLamdiff.lean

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
import Definitions.hex_35.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LiftConnectedOfTrivialUnique
import Definitions.hex_cb.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CommGroupCommonFactorQuotientCancel
import Definitions.hex_9f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnitOfIsWtZero
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm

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
namespace PositivityTheory.HtPt.Ppic
open GlobalTheory.CechPic GlobalTheory.UU
noncomputable def tqOfIso {S : Scheme.{0}} {X : Type} [AddCommGroup X] {G : Over S} [GrpObj G] (T : TQ G X) {A : Over S}
    [GrpObj A] (hA : IsAbelianScheme A) (β : T.B ≅ A) [IsMonHom β.hom] : TQ G X :=
  haveI : IsIso β.hom.left := inferInstanceAs (IsIso ((Over.forget _).map β.hom))
  { B := A
    comm := hA.comm
    isAb := hA
    q := T.q ≫ β.hom
    i := T.i
    q_hom := by have := T.q_hom; infer_instance
    i_hom := T.i_hom
    q_flat := by have := T.q_flat; rw [Over.comp_left]; infer_instance
    q_surj := by have := T.q_surj; rw [Over.comp_left]; infer_instance
    q_affine := by have := T.q_affine; rw [Over.comp_left]; infer_instance
    isKernel := by
      have sq : IsPullback η[T.B] (𝟙 _) β.hom η[A] :=
        IsPullback.of_vert_isIso ⟨by rw [IsMonHom.one_hom, Category.id_comp]⟩
      have h := T.isKernel.paste_vert sq
      rwa [Category.comp_id] at h
    loc := fun b χ => by
      obtain ⟨V, hV, u, hu⟩ := T.loc (β.inv.left b) χ
      have le : (T.q ≫ β.hom).left ⁻¹ᵁ (β.inv.left ⁻¹ᵁ V) ≤ T.q.left ⁻¹ᵁ V := by
        rw [← Scheme.Hom.comp_preimage, ← Over.comp_left, Category.assoc, β.hom_inv_id, Category.comp_id]
      exact ⟨β.inv.left ⁻¹ᵁ V, hV, res le u, hu.res le⟩ }
end PositivityTheory.HtPt.Ppic


