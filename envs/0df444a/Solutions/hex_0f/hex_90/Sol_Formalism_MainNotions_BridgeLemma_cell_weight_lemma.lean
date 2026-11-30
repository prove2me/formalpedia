-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.cell_weight_lemma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:28:21.566606+00:00
-- url     : https://prove2.me/submissions/7c38c8d7-f468-4992-91ef-499c3e5601e1

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_f7.hex_64.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LatticeSumBounds
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_3e.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_AbsPointwiseMonoConstant
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Theorems.hex_33.hex_fa.Thm_Formalism_MainNotions_BridgeLemma_block_ends_eq_partial_ends
import Theorems.hex_94.hex_6c.Thm_Formalism_MainNotions_BridgeLemma_cell_weight_induction
import Theorems.hex_b2.hex_d8.Thm_Formalism_MainNotions_BridgeLemma_minor_chain_of_step
import Theorems.hex_11.hex_ed.Thm_Formalism_MainNotions_BridgeLemma_leading_minor_norm_step
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_6f.hex_8a.Thm_Formalism_HermitianLatticeCounting_Final_ExpansionTerms_e4aValue
import Theorems.hex_b7.hex_73.Thm_Formalism_MainNotions_BesselShellMomentBounds_leadMinorK_eq
import Theorems.hex_a0.hex_c4.Thm_Formalism_MainNotions_BesselShellMomentBounds_ptMat_eq
import Theorems.hex_98.hex_2a.Thm_Formalism_MainNotions_BridgeLemma_cell_G_pos
import Theorems.hex_7f.hex_91.Thm_Formalism_MainNotions_BridgeLemma_cell_normSq
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.Cnt MeasureTheory
open scoped ENNReal
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) : CellWeightBound D := by
  intro z z' γ p hz hz' hT hT' hRel
  have hG := cell_G_pos D hRel hz hz' hT hT'
  have hδ : ∀ l (hl : l ≤ D.R.rS + 1), ‖DminN z z' γ l‖ =
      ‖Formalism.HermitianLatticeCounting.ExpansionTerms.leadingPrincipalMinor (Formalism.HermitianLatticeCounting.ExpansionTerms.blockAntidiagonalMatrix (Formalism.MainNotions.BesselShellMomentBounds.toComp p) (Formalism.MainNotions.BesselShellMomentBounds.toT p)) l‖ := by
    intro l hl
    have e : leadMinor (ptMat p) l hl =
        Formalism.HermitianLatticeCounting.ExpansionTerms.leadingPrincipalMinor (Formalism.HermitianLatticeCounting.ExpansionTerms.blockAntidiagonalMatrix (Formalism.MainNotions.BesselShellMomentBounds.toComp p) (Formalism.MainNotions.BesselShellMomentBounds.toT p)) l := by
      rw [← Formalism.MainNotions.BesselShellMomentBounds.ptMat_eq]
      exact Formalism.MainNotions.BesselShellMomentBounds.leadMinorK_eq _ _ _
    have h := cell_normSq D hRel l hl
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, e] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
  have hle : ∀ q, Formalism.MainNotions.BesselShellMomentBounds.pS p.1 q ≤ D.R.rS + 1 := fun q => (Formalism.MainNotions.BesselShellMomentBounds.toComp p).sizeUpTo_le q
  have hch : MinorModuliChain (fun l => ‖DminN z z' γ l‖) 0 p.1 := by
    apply minor_chain_of_step
    intro q hq
    simp only [zero_add]
    rw [hδ _ (hle _), hδ _ (hle _)]
    exact leading_minor_norm_step p q hq
  have h0 : ‖DminN z z' γ 0‖ = 1 := by
    rw [hδ 0 (Nat.zero_le _)]
    have := Formalism.HermitianLatticeCounting.Final.ExpansionTerms.e4aValue ℂ _ (Formalism.MainNotions.BesselShellMomentBounds.toComp p) (Formalism.MainNotions.BesselShellMomentBounds.toT p) 0
    rw [Composition.sizeUpTo_zero] at this
    rw [this]
    simp
  have a1 : DminN z z' γ (D.R.rS + 1) = Dmin D.R.k D.R.rS z z' γ (Fin.last (D.R.rS + 1)) := by
    unfold DminN; rw [dif_pos (by omega)]; rfl
  have a2 : DminN z z' γ D.R.rS = Dmin D.R.k D.R.rS z z' γ ⟨D.R.rS, by omega⟩ := by
    unfold DminN; rw [dif_pos (by omega)]
  have hGd : Gf D.R.k D.R.rS z z' γ = ‖DminN z z' γ (D.R.rS + 1)‖ ^ 2 -
      Tz D.R.k D.R.rS z * Tz D.R.k D.R.rS z' * ‖DminN z z' γ D.R.rS‖ ^ 2 := by
    rw [a1, a2, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]; rfl
  have hk : 1 ≤ D.R.k := by have := D.R.m_add_three_le_k; omega
  have hm : 2 * (D.R.rS + 1) + 4 ≤ D.R.m + 4 := by
    obtain ⟨t, ht⟩ := D.R.m_even
    have h2 := D.R.two_le_m
    simp only [Ranks.rS]
    omega
  obtain ⟨w0, w1⟩ := cell_weight_induction D.R.k D.R.rS (Tz D.R.k D.R.rS z) (Tz D.R.k D.R.rS z')
    (fun l => ‖DminN z z' γ l‖) (D.R.m + 4) hk hm (mul_nonneg hT.le hT'.le) _ hG hGd p.1 0 p.2.1
    (by rw [zero_add]; exact p.2.2) hch (by simp only [h0]; norm_num)
  refine ⟨w0, ?_⟩
  simp only [h0, one_pow, inv_one, max_self, mul_one] at w1
  rw [block_ends_eq_partial_ends, ← mul_assoc]
  exact w1
end Formalism.MainNotions.BridgeLemma
