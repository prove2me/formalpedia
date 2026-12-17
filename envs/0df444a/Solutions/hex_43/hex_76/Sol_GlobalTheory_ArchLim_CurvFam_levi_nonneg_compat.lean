-- Prove2me | solution 1 for GlobalTheory.ArchLim.CurvFam.levi_nonneg_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:22:14.383701+00:00
-- url     : https://prove2.me/submissions/9f0ca844-e235-4465-a100-3aa76c6bf2a4

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_0f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareFormStatementStatement
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_8e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPlurisubharmonicCorrection
import Definitions.hex_c5.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalModelChartFlag
import Definitions.hex_10.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSourceIffOfDensity
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousOnFrameDirectionsInverse
import Definitions.hex_d5.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineEigenframeNearPoint
import Definitions.hex_fe.hex_e2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureA
import Definitions.hex_31.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySettingOfPositivePotential
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d6.hex_b6.Thm_GlobalTheory_CurvInterp_contDiffAt_two_compat
import Theorems.hex_d8.hex_c0.Thm_GlobalTheory_CurvInterp_isCompatChart_chart
import Theorems.hex_3b.hex_c9.Thm_GlobalTheory_CurveDens_IsCosSq_symm
import Theorems.hex_9f.hex_05.Thm_GlobalTheory_DivisibleUnits_target
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_5e.hex_c9.Thm_GlobalTheory_LeviRed_levi_congr
import Theorems.hex_d8.hex_5a.Thm_GlobalTheory_LiftsToSymplectic_levi
import Theorems.hex_87.hex_fc.Thm_GlobalTheory_LocDerExt_cover
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_cd.hex_43.Thm_GlobalTheory_NatMulMemUnitaryExistence_target
import Theorems.hex_12.hex_0f.Thm_GlobalTheory_PoincareGrowth_levi_congr
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_80.hex_8d.Thm_GlobalTheory_Weight_SemiPos_chart
import Theorems.hex_79.hex_7c.Thm_GlobalTheory_Weight_StrictPos_chart
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_97.hex_da.Thm_GlobalTheory_ZV_CoordEmbed_cover
import Theorems.hex_b5.hex_ec.Thm_GlobalTheory_ZV_SegreSquare_cover
import Theorems.hex_9e.hex_d9.Thm_ReciprocityTheory_AnForm_M_PLAux_isCompatChart_chart
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_a3.hex_3c.Thm_ReciprocityTheory_AnForm_levi_zero
import Theorems.hex_21.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_cover
import Theorems.hex_ac.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_BabaiCovering_cover
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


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
open GlobalTheory GlobalTheory.ArchLim GlobalTheory.ArchLim.CurvFam
open Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms GlobalTheory.CurvInterp
open scoped ContDiff
variable {e m : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X} {α : LocPot X} {Λ : Fin m → LocPot X}
  {sg : Fin m → X → X → ℂ} {D : Fin m → Set X} {t : ℝ} {ψ : OpenPartialHomeomorph X (Fin e → ℂ)} {y : X}
namespace GlobalTheory.ArchLim.CurvFam
theorem _root_.solution (hα : IsPotential A α) (hαp : IsPosPot A α) (hψ : IsCompatChart A ψ) (hy : y ∈ ψ.source)
    (w : Fin e → ℂ) : 0 ≤ levi (α.φ y ∘ ψ.symm) (ψ y) w := by
  have hl := ψ.left_inv hy
  obtain ⟨k, hk⟩ := A.cover y
  have hk' := (A.chart k).left_inv hk
  have hm : ψ y ∈ ψ.target ∩ ψ.symm ⁻¹' (A.chart k).source := ⟨ψ.map_source hy, by rwa [Set.mem_preimage, hl]⟩
  have hK := contDiffAt_two_compat (isCompatChart_chart A k) (α.isOpen_U y) (hα.1 y) ((A.chart k).map_source hk)
    (by rw [hk']; exact α.mem_U y)
  have hev : (α.φ y ∘ ψ.symm) =ᶠ[𝓝 (ψ y)] ((α.φ y ∘ (A.chart k).symm) ∘ (A.chart k ∘ ψ.symm)) := by
    filter_upwards [(ψ.isOpen_inter_preimage_symm (A.chart k).open_source).mem_nhds hm] with u hu
    exact congrArg (α.φ y) ((A.chart k).left_inv hu.2).symm
  rw [levi_congr hev, levi_comp w ((hψ k).2 _ hm) (by rwa [Function.comp_apply, hl]), Function.comp_apply, hl]
  generalize fderiv ℂ (A.chart k ∘ ψ.symm) (ψ y) w = w'
  by_cases hw : w' = 0
  · rw [hw, levi_zero]
  · exact (hαp _ k _ ⟨(A.chart k).map_source hk, by rw [Set.mem_preimage, hk']; exact α.mem_U y⟩ w' hw).le
end GlobalTheory.ArchLim.CurvFam
