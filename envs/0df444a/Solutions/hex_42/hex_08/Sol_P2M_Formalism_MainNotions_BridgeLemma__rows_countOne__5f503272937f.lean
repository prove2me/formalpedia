-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_countOne__5f503272937f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:04:24.162036+00:00
-- url     : https://prove2.me/submissions/4e6b898b-3632-4e25-9bcf-acd2a3256e5e

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_c2.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsCnt
import Theorems.hex_82.hex_8f.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_isTermF_e8d194d58e81
import Theorems.hex_28.hex_87.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_sum_wRow_a6de94f5c7b3
import Theorems.hex_cd.hex_07.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_card_le_mul_6e27f0c22e90
import Theorems.hex_49.hex_e6.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_mean_real_mul_a00912b81fc6
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_45.hex_8e.Thm_Formalism_MainNotions_S_Lem_Cnt_TEqv_refl
import Theorems.hex_a1.hex_91.Thm_Formalism_MainNotions_S_Lem_Cnt_cntSW_eq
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} (X : TermTie D) {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
variable {X}
open Classical
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution {C' Cl Cg cb Cu cT CT C0 A CSW C4 : ℝ} (hH : Cnt.Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A)
    (hSW : UnitaryVolumeMass.stSW D large₂ u u' C' Cl Cg cb Cu cT CT C0 A CSW) (hC4 : UnitaryVolumeMass.PartnerCountBound D large₂ u u' C' Cl Cg cb Cu cT CT C0 A C4)
    (hF : wordPairTermSingleFibre X Y) (Z' Z'' : GramM D) (hZ' : RelZ D Z') (hZ'' : RelZ D Z'')
    (hB : 0 ≤ wordPairSwapBound D large₂ u u' CSW Z'') (hP : 0 ≤ gramPairQuadrupleBound D large₂ C4 Z'' Z') (S : Finset (D.s.Pair u u'))
    (hS : ∀ p ∈ S, D.s.Gterm (D.s.pfst p) ≠ 0 ∧ D.s.Gterm (D.s.psnd p) ≠ 0 ∧
      D.s.generic (D.s.pfst p) ∧ D.s.generic (D.s.psnd p) ∧ D.s.s0 p = 1 ∧
      ZEquiv (termGramMatrix X (D.s.pfst p)) Z' ∧ ZEquiv (termGramMatrix X (D.s.psnd p)) Z'' ∧ RelZ D (termGramMatrix X (D.s.psnd p)) ∧
      HHZ D large₂.sc.b C4 (termGramMatrix X (D.s.psnd p)) = HHZ D large₂.sc.b C4 Z'') :
    ∑ p ∈ S, X.wRow p ≤ massRows D Y.F0 Y.what₂ * (wordPairSwapBound D large₂ u u' CSW Z'' * gramPairQuadrupleBound D large₂ C4 Z'' Z') := by
  have hM := hSW hH Y.F0 Y.flag_e_eq_hyperbolic Y.formsAtZero Y.what₂ Y.isRows Z'' hZ''
  rw [rows_sum_wRow Y S]
  refine rows_mean_real_mul Y.F0 Y.what₂ _ _ _ hB hP hM
    (fun Λ => (S.filter (fun p => X.abelian₂ (D.s.pfst p) = Λ)).card) (fun Λ hΛ => ?_)
  simp only [Formalism.MainNotions.S.Lem.Cnt.cntSW_eq]
  refine rows_card_le_mul _ (TEqv D Λ (lf D Y.F0)) (fun a _ => Formalism.MainNotions.S.Lem.Cnt.TEqv_refl D _ _ a) _
    (fun p => X.fl' (D.s.psnd p)) ?_ _ ?_
  · intro p hp
    obtain ⟨hpS, hpΛ⟩ := Finset.mem_filter.mp hp
    obtain ⟨-, hG2, -, hg2, -, -, hZ2, -, -⟩ := hS p hpS
    have hT := rows_isTermF Y _ hG2
    rw [← X.16 p, hpΛ] at hT
    simp only [Set.mem_setOf_eq]
    refine ⟨hT.1, hT.2, ?_, ?_⟩
    · rw [← hpΛ, X.16 p, ← Y.fl_eq (D.s.psnd p)]
      exact (X.14 _).mp hg2
    · rw [← Y.fl_eq (D.s.psnd p)]
      exact hZ2
  · intro i₀ hi₀ S' hS' hR
    obtain ⟨hi₀S, hi₀Λ⟩ := Finset.mem_filter.mp hi₀
    obtain ⟨-, hG2₀, -, hg2₀, -, -, -, hRel₀, hHH₀⟩ := hS i₀ hi₀S
    have hcnt := hF Z' i₀ S' (fun p hp => by
      obtain ⟨hpS, hpΛ⟩ := Finset.mem_filter.mp (hS' hp)
      obtain ⟨hG1, hG2, hg1, hg2, hs0, hZ1, -, -, -⟩ := hS p hpS
      refine ⟨hpΛ.trans hi₀Λ.symm, hG1, hG2, hg1, hg2, hs0, hZ1, ?_⟩
      have h := hR p hp
      rw [← hi₀Λ] at h
      exact h)
    have hT₀ := rows_isTermF Y _ hG2₀
    rw [← X.16 i₀] at hT₀
    have hgen₀ : IsGeneric (X.abelian₂ (D.s.pfst i₀)) (gS D) (lf D Y.F0) (X.fl' (D.s.psnd i₀)) := by
      rw [X.16 i₀, ← Y.fl_eq (D.s.psnd i₀)]
      exact (X.14 _).mp hg2₀
    have hRel : RelZ D (ZhatL (lf D Y.F0) (X.fl' (D.s.psnd i₀))) := by
      rw [← Y.fl_eq (D.s.psnd i₀)]
      exact hRel₀
    have hrow : IsRowLat D Y.F0 (X.abelian₂ (D.s.pfst i₀)) := Y.isRows.1 _ (Y.Lam_mem _)
    have h4 := hC4 hH Y.F0 Y.flag_e_eq_hyperbolic Y.formsAtZero _ hrow _ hT₀ hgen₀ hRel Z' hZ'
    have hHH : HHZ D large₂.sc.b C4 (ZhatL (lf D Y.F0) (X.fl' (D.s.psnd i₀))) = HHZ D large₂.sc.b C4 Z'' := by
      rw [← Y.fl_eq (D.s.psnd i₀)]
      exact hHH₀
    rw [hHH] at h4
    have hc := ENat.toENNReal_le.mpr hcnt
    rw [ENat.toENNReal_coe] at hc
    exact hc.trans h4
end Formalism.MainNotions.BridgeLemma₂
