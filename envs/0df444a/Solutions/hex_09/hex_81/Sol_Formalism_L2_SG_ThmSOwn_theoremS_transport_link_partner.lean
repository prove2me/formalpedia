-- Prove2me | solution 1 for Formalism.L2.SG.ThmSOwn.theoremS_transport_link_partner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T08:15:08.985865+00:00
-- url     : https://prove2.me/submissions/46881909-2c52-4495-a190-20bfef46850c

import Mathlib
import Definitions.hex_25.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LinkSPos
import Definitions.hex_44.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SzHypFam
import Definitions.hex_ea.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ThresholdLevels
import Definitions.hex_92.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LinkSFinalP
import Theorems.hex_2c.hex_26.Thm_Formalism_L2_SG_ThmSOwn_offDiagonalK0_of_rows
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_a7.hex_7a.Thm_Formalism_FourierDecayAlt_P_LEx1_L3
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_2b.hex_f5.Thm_Formalism_FourierDecayAlt_P_LEx2_L3
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_0a.hex_dc.Thm_Formalism_L2_SG_Pf_SzHypFam_hA_of_ranks
import Theorems.hex_71.hex_a5.Thm_Formalism_L2_SG_Pf_SzHypFam_hRw_of_ranks
import Theorems.hex_c9.hex_ba.Thm_Formalism_L2_SG_Pf_SzHypFam_hTF_of_ranks
import Theorems.hex_2e.hex_ec.Thm_Formalism_L2_SG_Pf_SzHypOf_sizesRowS_of
import Theorems.hex_76.hex_da.Thm_Formalism_L2_SG_Pf_ThresholdLevels_thrRow_holds
import Theorems.hex_b2.hex_75.Thm_Formalism_L2_SG_Pf_finXC_of
import Theorems.hex_26.hex_01.Thm_Formalism_L2_SG_ThmSOwn_absConvTied_holds
import Theorems.hex_02.hex_a6.Thm_Formalism_L2_SG_ThmSOwn_selOK_of
import Theorems.hex_ce.hex_5e.Thm_Formalism_L2_SG_ThmSOwn_theoremS_transport_link_zero
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2 Formalism.L2.SG.RowsConc
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.ThmSOwn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (C0 : ℝ)
variable [Fact Formalism.L2.SG.Pf.SzHypFD.DsigHC] [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram] [Fact Formalism.L2.SG.SplitPrimeNormLemmas.CoefWeightedLoc]
namespace Formalism.L2.SG.ThmSOwn
theorem _root_.solution (𝒞 : FamClass) (sel : SSel 𝒞)
    (hWu : Formalism.L2.SG.Pf.WuDecayOfGap) (hRF : Formalism.L2.SG.RowsDef.RowsFinDim)
    (hLoc : ∀ {eps : ℝ} (Fm : FamP eps) (hc : 𝒞 Fm) x (hx : Fm.x1 < x) (h0 : (sel Fm hc).1 ≤ x) (i : Fm.Ix x),
      Formalism.L2.SG.Pf.LocCP.LocTied (Fm.D x i))
    (hInst : ∀ {eps : ℝ} (Fm : FamP eps) (hc : 𝒞 Fm) x (hx : Fm.x1 < x) (h0 : (sel Fm hc).1 ≤ x) (i : Fm.Ix x),
      InstTie ((sel Fm hc).2 x hx h0 i).X.B.I)
    (hQ : ∀ {eps : ℝ} (Fm : FamP eps) (hc : 𝒞 Fm) x (hx : Fm.x1 < x) (h0 : (sel Fm hc).1 ≤ x) (i : Fm.Ix x),
      1 ≤ qqI ((sel Fm hc).2 x hx h0 i).X.B.I)
    (hRk : Formalism.L2.SG.Pf.SzHypFam.RanksRow C0 𝒞)
    (c30 : List ℝ → CountingConstants) (h1 : 1 ≤ C0)
    (hc30 : ∀ {eps : ℝ} (Fm : FamP eps), 0 ≤ (c30 Fm.cOut).C ∧ 2 * (Fm.CYL + 1) ≤ (c30 Fm.cOut).A)
    (hRes : Closed 𝒞 fun Fm _ => ResidEv Fm)
    (hTy : Formalism.L2.SG.RowsPos.TypeP) (hNG : Formalism.L2.SG.RowsPos.RowNGP) (hM : Formalism.L2.SG.RowsPos.RowMainEqP)
    (hLp : LoopRowS C0 𝒞 sel) (hT : TheoremSDistinctWords)
    (h30 : Closed 𝒞 fun Fm _ => CountE.CountAllPointsClass PLevT' Fm (c30 Fm.cOut).n0 (c30 Fm.cOut).A (c30 Fm.cOut).C
      (c30 Fm.cOut).c (c30 Fm.cOut).cb) :
    Closed 𝒞 fun Fm _ => TuSize Fm → Formalism.MainNotions.LinkS Fm C0 :=
  have hTF := Formalism.L2.SG.Pf.SzHypFam.hTF_of_ranks C0 hRk
  have hOK := selOK_of C0 (Formalism.L2.SG.Pf.finXC_of hWu hRF) hWu sel hLoc hTF
  theoremS_transport_link_zero C0 𝒞 sel hWu hRF hLoc hInst hQ hTF c30 h1 hc30 hRes hTy hNG hM hLp
    (offDiagonalK0_of_rows C0 hT h1 sel hOK
      (Formalism.L2.SG.Pf.SzHypOf.sizesRowS_of C0 sel (Formalism.L2.SG.Pf.SzHypFam.hRw_of_ranks C0 hRk)
        (Formalism.L2.SG.Pf.ThresholdLevels.thrRow_holds C0))
      (Formalism.L2.SG.Pf.SzHypFam.aSz C0) (Formalism.L2.SG.Pf.SzHypFam.hA_of_ranks C0 h1 hRk) hLp absConvTied_holds) h30
end Formalism.L2.SG.ThmSOwn
