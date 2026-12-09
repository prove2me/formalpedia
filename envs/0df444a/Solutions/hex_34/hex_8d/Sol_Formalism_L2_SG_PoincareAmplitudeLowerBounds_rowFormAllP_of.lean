-- Prove2me | solution 1 for Formalism.L2.SG.PoincareAmplitudeLowerBounds.rowFormAllP_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T20:37:32.748942+00:00
-- url     : https://prove2.me/submissions/adddc654-ee1a-462f-8d45-f6ead59cb537

import Mathlib
import Definitions.hex_96.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TheoremSRecursion
import Definitions.hex_88.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowsPos
import Definitions.hex_db.hex_6b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowFormAllOf
import Definitions.hex_c7.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TheoremSClosedP
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0
import Theorems.hex_02.hex_b0.Thm_Formalism_L2_SG_Closed_FoldOKC_outright
import Theorems.hex_df.hex_e4.Thm_Formalism_L2_SG_Closed_TermFun_holds
import Theorems.hex_93.hex_4b.Thm_Formalism_L2_SG_Closed_level_subgroup_properties
import Theorems.hex_95.hex_bd.Thm_Formalism_L2_SG_Pf_KernelOfEmbedding_ooIntAll_of
import Theorems.hex_61.hex_cc.Thm_Formalism_L2_SG_Pf_LiftedPhaseAgreement_phaseTieC_holds
import Theorems.hex_ff.hex_85.Thm_Formalism_L2_SG_Pf_NormRepX_norm_representative_holds
import Theorems.hex_93.hex_58.Thm_Formalism_L2_SG_Pf_absConvC_outright
import Theorems.hex_57.hex_d1.Thm_Formalism_L2_SG_Pf_fundExistsC_holds
import Theorems.hex_05.hex_66.Thm_Formalism_L2_SG_Pf_normRepExists_of
import Theorems.hex_e9.hex_b3.Thm_Formalism_L2_SG_Pf_rowFormC_of_leaves3
import Theorems.hex_a5.hex_61.Thm_Formalism_L2_SG_PoincareAmplitudeLowerBounds_gUnramAll
import Theorems.hex_27.hex_11.Thm_Formalism_L2_SG_PoincareAmplitudeLowerBounds_tprod_alpD_pos
import Theorems.hex_83.hex_ab.Thm_Formalism_L2_SG_TermOp_KExpCut_ooIntAll_of
import Theorems.hex_13.hex_17.Thm_Formalism_MainNotions_VanishingOnXAndXPlus_primeHyp_of_stand
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
open Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.SpectralTiesReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareAmplitudeLowerBounds
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.DataInst Formalism.L2.SG.CntLocal Formalism.L2.SG.RowsConc Formalism.L2.SG.RealObj
namespace Formalism.L2.SG.PoincareAmplitudeLowerBounds
theorem _root_.solution (hFC : FormulaC) (hVP : Formalism.L2.SG.VolPin.VolumeOddGeneric) (hVA : VIndepAtAllP) (hNc : NormalizingConstantPositiveAll) :
    RowFormAllP := by
  intro Cg cb Cw cTf CT C0f hcb hcT
  obtain ⟨C'₀, Cl₀, hV⟩ := hVA Cg cb Cw cTf CT C0f hcb hcT
  refine ⟨C'₀, Cl₀, fun C' Cl h1 h2 => ?_⟩
  intro D L T u u' X0 C Th Q i0 i0' νq Lsp ϖ κ hTies hH0 hne hSt hCT hg3 hdet hk hcong hi hPR hNu hRL hϖ
  have hWD : Formalism.L2.SG.WuDecay.WuDecay T.X := hCT.2.2.2.2.1
  have hAbs : Formalism.L2.SG.TermOp.AbsConvT (T.X.Fu u) (T.X.Fu u') T.Y.TR (T.Y.cs u) (T.Y.cs u') (T.Y.FN u) (T.Y.FN u') :=
    Formalism.L2.SG.Pf.absConvC_outright D T.X T.Y u u'
      (Formalism.L2.SG.Closed.FoldOKC_outright D T.X T.Y u (Formalism.L2.SG.Closed.level_subgroup_properties T.X) hWD)
      (Formalism.L2.SG.Closed.FoldOKC_outright D T.X T.Y u' (Formalism.L2.SG.Closed.level_subgroup_properties T.X) hWD)
      (Formalism.L2.SG.Pf.fundExistsC_holds D T.X T.Y u u')
      (Formalism.L2.SG.Pf.KernelOfEmbedding.ooIntAll_of (Y := T.Y) hWD u u')
  obtain ⟨hN, hc0⟩ := hNc D T u u' X0 C Th Q i0 i0' νq Lsp ϖ hne hSt hCT hdet hk hcong hi hPR hNu hϖ
  have hP := Formalism.MainNotions.VanishingOnXAndXPlus.primeHyp_of_stand D u u' hSt
  have hK2 := Formalism.L2.SG.Closed.level_subgroup_properties T.X
  have hV0 : 0 < T.X.volK2 := ENNReal.toReal_pos (ne_of_gt hK2.2.2.1) (ne_of_lt hK2.2.2.2)
  have hLT : Formalism.L2.SG.Pf.LocCP.LocTied D := by
    obtain ⟨_, _, _, _, _, _, _, hL⟩ := hCT.2.2.2.2.2.2.1
    exact hL
  exact Formalism.L2.SG.Pf.rowFormC_of_leaves3 T.X T.hb T.Y u u' X0 T.ψ _ C Th Q i0 i0' νq κ _ hRL hi hPR hNu hk hAbs
    (fun i => ⟨hg3 i, gUnramAll D u u' hSt i⟩) (Formalism.L2.SG.Pf.LiftedPhaseAgreement.phaseTieC_holds T.X T.Y u u' κ hP) hVP hP
    (Formalism.L2.SG.Pf.normRepExists_of (Formalism.L2.SG.Pf.NormRepX.norm_representative_holds D u u' hP)
      (Formalism.L2.SG.Closed.TermFun_holds D u u') (T.Y.rowsOK u))
    (hV C' Cl h1 h2 D L T u u' i0 i0' νq hTies hne hSt hCT hi hNu hPR hH0)
    hN hLT hV0 hc0 (hFC D T u u' Lsp hLT hSt hcong).1 (tprod_alpD_pos D hk u u')
end Formalism.L2.SG.PoincareAmplitudeLowerBounds
