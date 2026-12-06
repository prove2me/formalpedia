-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.kTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:46:52.547595+00:00
-- url     : https://prove2.me/submissions/fdace705-6b43-497f-9e66-066613e5a8e5

import Mathlib
import Definitions.hex_f1.hex_9c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ClsZeroOfRep
import Definitions.hex_89.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RSubOneMem
import Definitions.hex_4f.hex_ee.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_PowKPull
import Definitions.hex_89.hex_c2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_IsFirstChernDeRhamUnique
import Definitions.hex_7b.hex_57.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_KIsoPf
import Definitions.hex_77.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeFiltrationViaTruncation
import Definitions.hex_b8.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClosed
import Definitions.hex_6e.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClassIndependent
import Definitions.hex_e9.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsConeLift
import Definitions.hex_0a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalProjectiveModel
import Definitions.hex_a2.hex_0b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_DlogClassExistsUnique
import Theorems.hex_e8.hex_87.Thm_CrystallineSemistableComparison_HT_DlogClassConstruction_plog_sub
import Theorems.hex_5d.hex_56.Thm_CrystallineSemistableComparison_HT_DlogClassConstruction_pow_rep
import Theorems.hex_a9.hex_5f.Thm_CrystallineSemistableComparison_B_ClD_h0
import Theorems.hex_c8.hex_99.Thm_CrystallineSemistableComparison_B_ClD_hi
import Theorems.hex_8e.hex_64.Thm_CrystallineSemistableComparison_HT_cls_zero_of_rep
import Theorems.hex_4b.hex_0d.Thm_CrystallineSemistableComparison_HT_rep_congr
import Theorems.hex_cd.hex_d8.Thm_CrystallineSemistableComparison_Pb_cov_ex
import Theorems.hex_78.hex_5a.Thm_CrystallineSemistableComparison_Pb_isFirstChernDeRham_exists
import Theorems.hex_fc.hex_ce.Thm_CrystallineSemistableComparison_Pb_k_iso_pf
import Theorems.hex_bc.hex_47.Thm_CrystallineSemistableComparison_Pb_lift_exists
import Theorems.hex_da.hex_1e.Thm_CrystallineSemistableComparison_Pb_plogK_mem
import Theorems.hex_17.hex_32.Thm_CrystallineSemistableComparison_Pb_powK_ne_zero
import Theorems.hex_d8.hex_ce.Thm_CrystallineSemistableComparison_Pb_powK_pull
import Theorems.hex_38.hex_d3.Thm_CrystallineSemistableComparison_Pb_r_sub_one_mem
import Theorems.hex_0e.hex_d5.Thm_GlobalTheory_CommonModel_isProper_of_isProjOver
import Theorems.hex_67.hex_5b.Thm_GlobalTheory_CompanionTheory_ConeLocal_rep_congr
import Theorems.hex_3e.hex_f5.Thm_GlobalTheory_CompanionTheory_GrForm_rep_congr
import Theorems.hex_9d.hex_01.Thm_GlobalTheory_CompanionTheory_RepLifts_plogK_mem
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_4e.hex_8d.Thm_GlobalTheory_LogCris_IsFirstChernClassOfLineBundle_pull
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_ba.hex_13.Thm_GlobalTheory_VB_IsVB_restrict
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict
import Theorems.hex_b6.hex_0d.Thm_P2M_CrystallineSemistableComparison_Pb_sSup__D_5ad137b11277
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb
open GlobalTheory.CatH (face toLast)
open DlogClassConstruction
namespace CrystallineSemistableComparison.HT
theorem _root_.solution : KTop := by
  intro K _ _ X q _ d _ D hD c hc h0
  obtain ⟨c', hc'⟩ := isFirstChernDeRham_exists q d D hD
  refine powK_ne_zero q d D hD c' hc' ?_
  obtain ⟨N, i, hi, hip, hO⟩ := hD
  have hP : IsProper q := GlobalTheory.CommonModel.isProper_of_isProjOver ⟨N, i, hi, hip⟩
  obtain ⟨U, hUd⟩ := (cov_ex q).2 d inferInstance
  have hcov : sSup (𝒱D D) = ⊤ := sSup_𝒱D D N i hO
  have hk := (k_iso_pf q U (d + 1) (fun α => by rw [hUd]; omega) (𝒱D D) hcov (2 * d)).1
  let g := (KS q (d + 1) (𝒱D D)).ι
  obtain ⟨Λ⟩ := lift_exists q D (d + 1)
  obtain ⟨z, hz, hzf, hzc⟩ := hc' (d + 1) _ g (fun c => c.property.1.1) (fun c => by
    obtain ⟨-, V, ⟨σ, hσ⟩, hV⟩ := c.property
    exact ⟨V, σ, hσ, hV⟩) Λ
  have r1 := hc _ g (fun c => c.property.2) Λ
  have r2 : Rep (Fg g ((1 : ℕ) : ℤ)) (Fg g (((1 : ℕ) : ℤ) + 1)) z ((CH.Mor.restrict (grT (smFun X q) 1) g).pull 2 c) :=
    rep_congr (fun s => by
      have := plog_sub (g.obj (s.obj (Fin.last 2))).δ d (r_sub_one_mem Λ s)
      rw [← hzf s] at this
      exact this) r1
  have r3 := (pow_rep q g c z (fun s => by
      have := mem1 (g.obj (s.obj (Fin.last 2))).δ (plogK_mem (g.obj (s.obj (Fin.last 2))).δ (d + 1) (r_sub_one_mem Λ s))
      rw [← hzf s] at this
      exact this) r2 d).2
  rw [h0, map_zero] at r3
  obtain ⟨hp, ep⟩ := powK_pull q g c' z hz hzc d
  have := cls_zero_of_rep (fun T => T.property.1.1) _ hp r3
  exact hk.1 ((ep.symm.trans this).trans (map_zero _).symm)
end CrystallineSemistableComparison.HT
