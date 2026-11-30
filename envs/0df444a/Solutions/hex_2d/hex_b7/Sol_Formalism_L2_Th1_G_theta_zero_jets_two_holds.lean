-- Prove2me | solution 1 for Formalism.L2.Th1.G.theta_zero_jets_two_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T09:46:22.318061+00:00
-- url     : https://prove2.me/submissions/76209cc1-da7a-4b02-9ddd-4c5ae64a1c0a

import Definitions.hex_26.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_StatementT
import Definitions.hex_a0.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Hurwitz
import Definitions.hex_f9.hex_23.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_HurwitzB
import Definitions.hex_f7.hex_b3.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveSecondLogDerivative
import Definitions.hex_13.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_BridgeTwoMore
import Definitions.hex_93.hex_0a.Def_Formalism_GaussJetBounds_FinalB
import Definitions.hex_cc.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_ThetaZeroJetsCurveHolds
import Theorems.hex_ff.hex_e4.Thm_Formalism_L2_Th1_G_GramFrameCompositionTwoFacts_jetsIn1_lam
import Theorems.hex_f5.hex_16.Thm_Formalism_L2_Th1_G_GramFrameCompositionTwoFacts_subst_linv_subst_l
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_05.hex_73.Thm_Formalism_L2_Th1_C_Gram_constantCoeff_lam
import Theorems.hex_e0.hex_4e.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_cc_subst1
import Theorems.hex_4d.hex_06.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_hs1
import Theorems.hex_fc.hex_bb.Thm_Formalism_L2_Th1_C_constantCoeff_lam
import Theorems.hex_78.hex_d3.Thm_Formalism_L2_Th1_C_curveFrame
import Theorems.hex_35.hex_63.Thm_Formalism_L2_Th1_C_jetAdditive
import Theorems.hex_c4.hex_c6.Thm_Formalism_L2_Th1_C_jetExp
import Theorems.hex_82.hex_62.Thm_Formalism_L2_Th1_C_mvExpSubst
import Theorems.hex_e2.hex_d4.Thm_Formalism_L2_Th1_G_jets_of_dist_jets_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.G
open Formalism.L2.Th1.C
open Formalism.L2.Th1.A (logSer expSer wpReg xPlus)
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral jetPair)
open GramFrameCompositionTwoFacts
namespace Formalism.L2.Th1.G
theorem _root_.solution : ThetaZeroJetsTwo := by
  intro K _ _ _ W hW x0 y0 s2 hE h2 hx hy hs
  obtain ⟨hlp, -, -, -, hl1⟩ := curveFrame K (unitBall K) W hW
  have hΛ : JetsIn1 (unitBall K) (lam (wTr W x0 y0) s2) := jetsIn1_lam W hW x0 y0 s2 hE hx hy hs
  have cΛ : PowerSeries.constantCoeff (lam (wTr W x0 y0) s2) = 0 := constantCoeff_lam _ _
  have cph : PowerSeries.constantCoeff (phT W x0 y0 s2) = 0 := by
    unfold phT
    rw [JetSubstitutionLemmas.cc_subst1 hlp.1, cΛ]
  have p1 : ∀ i : ℕ, jet (logSer W) (phT W x0 y0 s2) i ∈ unitBall K := by
    intro i
    rw [jetAdditive K _ _ _ hlp i, phT, subst_linv_subst_l hlp]
    exact hΛ i
  have eq : PowerSeries.subst (logSer W) (th0 W x0 y0 s2) =
      (mvExp (-(phT W x0 y0 s2)) : PowerSeries K) := by
    unfold th0 phT
    rw [mvExpSubst K Unit (-(lam (wTr W x0 y0) s2)) (logSer W) (by rw [map_neg, cΛ, neg_zero]) hlp.1]
    congr 1
    rw [← sub_eq_zero, sub_neg_eq_add, ← PowerSeries.subst_add (JetSubstitutionLemmas.hs1 hlp.1), neg_add_cancel,
      ← PowerSeries.coe_substAlgHom (JetSubstitutionLemmas.hs1 hlp.1), map_zero]
  have p3 : ∀ i : ℕ, jet (logSer W) (PowerSeries.subst (logSer W) (th0 W x0 y0 s2)) i ∈
      unitBall K := by
    intro i
    rw [eq]
    exact jetExp K (unitBall K) _ _ _ hlp cph (fun i _ => p1 i) i
  have p2 := (jets_of_dist_jets_holds K (unitBall K) _ _ _ hlp).1 p3
  rw [subst_linv_subst_l hlp] at p2
  exact ⟨fun i _ => p1 i, p2, p3⟩
end Formalism.L2.Th1.G
