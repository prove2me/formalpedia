-- Prove2me | solution 1 for GlobalTheory.Whole4.fourth_power_monomial_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T17:52:08.080384+00:00
-- url     : https://prove2.me/submissions/33a9773b-4551-40d1-81ba-889f195b3572

import Mathlib
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_96.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasChainW
import Definitions.hex_98.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousAevalOfWeighted
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_17.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainStatementOfPublishedInputsStatement
import Definitions.hex_93.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOfHasChainAtPrime
import Definitions.hex_c8.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TerminalChainOfPublishedInputsStatement
import Definitions.hex_51.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantChainOfPublishedInputsStatement
import Definitions.hex_b9.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourthPowerSumAtObjects
import Theorems.hex_0b.hex_96.Thm_GlobalTheory_Whole4_chains_whole
import Theorems.hex_c7.hex_82.Thm_GlobalTheory_Whole4_localW_of_chain
import Theorems.hex_5c.hex_20.Thm_GlobalTheory_Whole4_termW_all
import Theorems.hex_41.hex_f8.Thm_GlobalTheory_Whole4_consW_all
import Theorems.hex_cf.hex_7f.Thm_GlobalTheory_Whole4_one_le_dimFl
import Theorems.hex_3b.hex_57.Thm_GlobalTheory_Whole4_homog_rename_dr
import Theorems.hex_1b.hex_44.Thm_GlobalTheory_Whole4_tagDR_toR
import Theorems.hex_c5.hex_15.Thm_GlobalTheory_Whole4_collapse_toR
import Theorems.hex_6d.hex_09.Thm_AAInvW_collapse
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_0b.hex_e4.Thm_Formalism_FourierDecayAlt_P_DiscFubiniVolume_hp1
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_d6.hex_44.Thm_Formalism_FourierDecayAlt_P_Qx5_VecRel_cov
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b1.hex_42.Thm_Formalism_L2_Indef_IndefLink2_toR
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_c8.hex_a4.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_monomial
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_63.hex_f9.Thm_GlobalTheory_AmpleBig_IsLocalFn_monomial
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_c9.hex_4d.Thm_GlobalTheory_EX_PairWin_one_lt
import Theorems.hex_66.hex_42.Thm_GlobalTheory_FlagChain_Le_trans
import Theorems.hex_0b.hex_df.Thm_GlobalTheory_FlagChain_Same_trans
import Theorems.hex_70.hex_53.Thm_GlobalTheory_FlagEmb_LeftInv_change
import Theorems.hex_53.hex_d2.Thm_GlobalTheory_FlagLocal_Same_trans
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_78.hex_9e.Thm_GlobalTheory_GeoGraft_Keeps_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_6c.hex_39.Thm_GlobalTheory_HodgeTateGlobal_homog_evV
import Theorems.hex_de.hex_85.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UniformizationBase_IsUnifBase_out
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_04.hex_28.Thm_GlobalTheory_LineNorm_Good_change
import Theorems.hex_19.hex_ef.Thm_GlobalTheory_LocM_FJ_GrTriv_IsVal_change
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_83.hex_0a.Thm_GlobalTheory_LocM_SameFlag_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_b7.hex_a5.Thm_GlobalTheory_PolFan_Subordinate_trans
import Theorems.hex_b3.hex_5d.Thm_GlobalTheory_Published_ArCalc_arMix
import Theorems.hex_4e.hex_5e.Thm_GlobalTheory_Published_CycleHeights_arMix
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_f7.hex_8d.Thm_GlobalTheory_ShFam_Hor_Mark_Marks_trans
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_0c.hex_9b.Thm_GlobalTheory_TorsionCompare_UniversalJets_rename
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Whole4
open Formalism.BasicNotions.DV GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
namespace GlobalTheory.Whole4
theorem _root_.solution (hX : GlobalTheory.CovTop.HypothesesXH) (h2 : Hypotheses2) (hH : HypothesesH) (hRA : RegularAlteration) (hSW : ScholzeWeinsteinB)
    (hPD : PrismaticDieudonnePerfd) {D : D7} (O : Setup D) (hC : O.Core) (Sx : Finset ℕ) (R : ℝ) (hR : 2 ≤ R)
    (p : ℕ) (hp : p.Prime) (d : Rt D.what₂.Tau O.Y.N →₀ ℕ) (hd : d.degree = dimFl D.what₂.Tau O.Y.N - 1) :
    O.Y.arMix Sx R p ((X (Sum.inr (false, 2)) - X (Sum.inr (true, 2))) *
        tagDR D.what₂.Tau _ (Formalism.MainNotions.LatticeTransfer.toR (monomial d (1 : ℚ)))) =
      -(Real.log p * ((p : ℝ) / ((p : ℝ) ^ 2 - 1)) *
        O.Y.chern (chLieA D _ O.Y.j 1 * Formalism.MainNotions.LatticeTransfer.toR (monomial d (1 : ℚ)))) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hdim := one_le_dimFl O
  obtain ⟨ι, _, w, W, hW, jc, z, hpin, hsum, hT⟩ := termW_all h2 hH hRA hSW hPD D O hC p
  set m := dimFl D.what₂.Tau O.Y.N - 1 with hm
  set G' : MvPolynomial (Vm D.what₂.Tau O.Y.N) ℚ := rename (fun x => Sum.inl (false, x)) (monomial d (1 : ℚ)) with hG'
  have hG'h : G'.IsWeightedHomogeneous (Formalism.MainNotions.LatticeTransfer.wt D.what₂.Tau O.Y.N) m := hd ▸ homog_rename_dr d
  have e1 : tagDR D.what₂.Tau O.Y.N (Formalism.MainNotions.LatticeTransfer.toR (monomial d (1 : ℚ))) = Formalism.MainNotions.LatticeTransfer.toR G' := tagDR_toR _
  have e2 : collapse D O.Y.N (Formalism.MainNotions.LatticeTransfer.toR G') = Formalism.MainNotions.LatticeTransfer.toR (monomial d (1 : ℚ)) := collapse_toR _
  have hterm := hT Sx R hR 2 m (by norm_num) (by omega) G' hG'h
  have hloc : ∀ la, chk (mdlOf (z la) (jc la)).lieW 2 (Formalism.MainNotions.LatticeTransfer.evC (mdlOf (z la) (jc la)) (rootOf (z la) (jc la)) G') +
      chk (mdlOf (z la) (jc la)).omW 2 (Formalism.MainNotions.LatticeTransfer.evC (mdlOf (z la) (jc la)) (rootOf (z la) (jc la)) G') =
      (((p : ℝ) ^ 2 - 1)⁻¹ - ((p : ℝ) - 1)⁻¹) *
        chDiv (mdlOf (z la) (jc la)).lieW.x 1 (Formalism.MainNotions.LatticeTransfer.evC (mdlOf (z la) (jc la)) (rootOf (z la) (jc la)) G') :=
    fun la => localW_of_chain D _ _ _ _ _ p Fact.out (W la) (hW la) (z la) (jc la)
      (chains_whole hX h2 hH hRA hSW hPD D O hC p (W la) (hW la) (jc la) (hpin la) (z la)) 2 (by norm_num) m (show m + 2 = dimFl D.what₂.Tau O.Y.N + 1 by omega) _
      (GlobalTheory.HodgeTateGlobal.homog_evV _ _ hG'h)
  have hcons : ∀ la, chDiv (mdlOf (z la) (jc la)).lieW.x 1
      (Formalism.MainNotions.LatticeTransfer.evC (mdlOf (z la) (jc la)) (rootOf (z la) (jc la)) G') / ((mdlOf (z la) (jc la)).cov : ℝ) =
      O.Y.chern (chLieA D O.Y.N O.Y.j 1 * collapse D O.Y.N (Formalism.MainNotions.LatticeTransfer.toR G')) :=
    fun la => consW_all h2 hH hRA hSW hPD D O hC p (W la) (hW la) (jc la) (hpin la) (z la) m (show m + 1 = dimFl D.what₂.Tau O.Y.N by omega) G' hG'h
  rw [e1]
  change O.Y.arMix Sx R p (Formalism.MainNotions.LatticeTransfer.dCh D.what₂.Tau O.Y.N 2 * Formalism.MainNotions.LatticeTransfer.toR G') = _
  rw [hterm]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hs : ∀ la, w la * ((chk (mdlOf (z la) (jc la)).lieW 2
        (Formalism.MainNotions.LatticeTransfer.evC (mdlOf (z la) (jc la)) (rootOf (z la) (jc la)) G') +
      chk (mdlOf (z la) (jc la)).omW 2 (Formalism.MainNotions.LatticeTransfer.evC (mdlOf (z la) (jc la)) (rootOf (z la) (jc la)) G')) /
        ((mdlOf (z la) (jc la)).cov : ℝ)) =
      w la * ((((p : ℝ) ^ 2 - 1)⁻¹ - ((p : ℝ) - 1)⁻¹) *
        O.Y.chern (chLieA D O.Y.N O.Y.j 1 * collapse D O.Y.N (Formalism.MainNotions.LatticeTransfer.toR G'))) := fun la => by
    rw [hloc la, mul_div_assoc, hcons la]
  refine (congrArg (fun s => Real.log p * s) (Finset.sum_congr rfl fun la _ => hs la)).trans ?_
  rw [← Finset.sum_mul, hsum, one_mul, e2]
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h2' : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp
  ring
end GlobalTheory.Whole4
