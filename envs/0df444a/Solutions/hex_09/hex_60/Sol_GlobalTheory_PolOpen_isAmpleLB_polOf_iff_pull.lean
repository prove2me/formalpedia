-- Prove2me | solution 1 for GlobalTheory.PolOpen.isAmpleLB_polOf_iff_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:22:33.740617+00:00
-- url     : https://prove2.me/submissions/23ddaf10-a94c-4c58-8edf-3d5d01aaab79

import Mathlib
import Definitions.hex_20.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsChartOf
import Definitions.hex_13.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBaseChangeModels
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_1a.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsChartOfOpenImmersionImageStatement
import Definitions.hex_a3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsChartOfOpenImmersionPreimageStatement
import Definitions.hex_33.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationPullIsLineBundleStatement
import Definitions.hex_73.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationComapOpenImmersionStatement
import Definitions.hex_ff.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationOpenImmersion
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_f2.hex_2d.Thm_GlobalTheory_DominatesStalk_eq_top_iff
import Theorems.hex_58.hex_7b.Thm_GlobalTheory_FlagMod_ev_detChg_mul
import Theorems.hex_cf.hex_63.Thm_GlobalTheory_FlagMod_isLB_of_ev
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_f7.hex_b6.Thm_GlobalTheory_IsAmpleLB_of_lbIso
import Theorems.hex_c7.hex_c8.Thm_GlobalTheory_IsBig_of_lbIso
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_IsGenerated_of_lbIso
import Theorems.hex_d3.hex_5b.Thm_GlobalTheory_IsNef_of_lbIso
import Theorems.hex_a5.hex_f8.Thm_GlobalTheory_IsPsEff_of_lbIso
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_fa.hex_ca.Thm_GlobalTheory_LevelExpansion_wchart_le
import Theorems.hex_87.hex_fc.Thm_GlobalTheory_LocDerExt_cover
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_47.hex_61.Thm_GlobalTheory_PolFin_isLB_detLie_of_polOf
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_1b.hex_33.Thm_GlobalTheory_T_exists_chart_of_open_immersion_image
import Theorems.hex_97.hex_de.Thm_GlobalTheory_T_exists_chart_of_open_immersion_preimage
import Theorems.hex_2d.hex_9e.Thm_GlobalTheory_T_polarization_comap_open_immersion
import Theorems.hex_1b.hex_df.Thm_GlobalTheory_T_polarization_pull_isLineBundle
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_22.Thm_GlobalTheory_WeightPoint_HasWtGen_of_lbIso
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_97.hex_da.Thm_GlobalTheory_ZV_CoordEmbed_cover
import Theorems.hex_b5.hex_ec.Thm_GlobalTheory_ZV_SegreSquare_cover
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.Reg GlobalTheory.FlagMod
open GlobalTheory GlobalTheory.PolOpen
namespace GlobalTheory.PolOpen
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O O' : Type} [CommRing O] [CommRing O'] {β : O →+* c.F} {β' : O' →+* c.F} (Y : Model Xo c β) (Y' : Model Xo c β') (v : Y'.X ⟶ Y.X) (DY : EffCartierData Y.X) (DY' : EffCartierData Y'.X) (m : ℕ), IsOpenImmersion v → Nonempty (SABMap Y'.t Y.t v) → DY.idealSheaf.comap v = DY'.idealSheaf → (GlobalTheory.IsAmpleLB (polOf Y' m DY') ↔ GlobalTheory.IsAmpleLB ((polOf Y m DY).pull v)) := by
  intro E _ _ _ H D l Xo c O O' _ _ β β' Y Y' v DY DY' m hv hm hI
  have covY' : (detLie Y').IsLB ↔ ∀ y, ∃ M' : MChart Y', y ∈ M'.U :=
    ⟨fun h y => TopologicalSpace.Opens.mem_iSup.1 (h.cover.ge (Set.mem_univ y)),
      fun h => isLB_of_ev _ (eq_top_iff.2 fun x _ => TopologicalSpace.Opens.mem_iSup.2 (h x))
        fun i j k _ _ z => ev_detChg_mul i j k z⟩
  have lbY' : (polOf Y' m DY').IsLB ↔ ∀ y, ∃ M' : MChart Y', y ∈ M'.U :=
    ⟨fun h => covY'.1 (PolFin.isLB_detLie_of_polOf h), fun h =>
      CechPic.isLB_tens (isLB_lbPow (CechPic.isLB_dual (covY'.2 h)) m) (CechPic.isLB_dual DY'.isLB_lb)⟩
  have lbY : ((polOf Y m DY).pull v).IsLB ↔ ∀ y, ∃ M : MChart Y, v y ∈ M.U := by
    refine ⟨fun h y => ?_, GlobalTheory.T.polarization_pull_isLineBundle Y m DY v⟩
    obtain ⟨J, hJ⟩ := TopologicalSpace.Opens.mem_iSup.1 (h.cover.ge (Set.mem_univ y))
    have h1 := LB.wchart_le _ _ J PUnit.unit hJ
    exact ⟨(J PUnit.unit).1 PUnit.unit, LB.wchart_le _ _ _ PUnit.unit h1.1⟩
  have cov : (∀ y, ∃ M' : MChart Y', y ∈ M'.U) ↔ ∀ y, ∃ M : MChart Y, v y ∈ M.U :=
    ⟨fun h y => let ⟨M', hM'⟩ := h y; GlobalTheory.T.exists_chart_of_open_immersion_image Y Y' v hv hm M' y hM',
      fun h y => let ⟨M, hM⟩ := h y; GlobalTheory.T.exists_chart_of_open_immersion_preimage Y Y' v hv hm M y hM⟩
  constructor
  · intro h
    have h2 : ((polOf Y m DY).pull v).IsLB := lbY.2 (cov.1 (lbY'.1 h.isLB))
    exact h.of_lbIso h2 (LBIso.symm (GlobalTheory.T.polarization_comap_open_immersion Y Y' v DY DY' m hv hm hI h2 h.isLB))
  · intro h
    have h2 := lbY'.2 (cov.2 (lbY.1 h.isLB))
    exact h.of_lbIso h2 (GlobalTheory.T.polarization_comap_open_immersion Y Y' v DY DY' m hv hm hI h.isLB h2)
end GlobalTheory.PolOpen
