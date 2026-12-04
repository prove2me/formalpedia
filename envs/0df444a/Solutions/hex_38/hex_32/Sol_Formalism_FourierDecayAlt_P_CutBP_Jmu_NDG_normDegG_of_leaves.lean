-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG.normDegG_of_leaves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:39:32.485245+00:00
-- url     : https://prove2.me/submissions/f4a591ce-6fa1-473a-9291-abc8f2145f95

import Definitions.hex_a3.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmuDegG
import Definitions.hex_03.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLemB
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_7f.hex_f6.Def_Formalism_PeriodIntegrals_KFinSmooth
import Definitions.hex_16.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNormDegGCut
import Theorems.hex_fa.hex_72.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_NDG_AB_le_Acc
import Theorems.hex_f3.hex_75.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_NDG_normSq_of_beta
import Theorems.hex_46.hex_92.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_JFam_J_of_hc
import Theorems.hex_1c.hex_60.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_degPos_of
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_61.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_GS_hcc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.Jmu Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData MeasureTheory
open scoped ENNReal InnerProductSpace
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG
theorem _root_.solution [CompleteSpace Wp] [CompleteSpace Wq] (hJ : NormSquareTransferIdentity) (hC : CoefCC) (hA : BetaInfAbs)
    (hB : BetaInfCoef) (hL : B2.LemmaBAny) (hSch : SchurH) (hK : PI.KFinSmooth) (p : KB.Pl P Wp Wq) :
    NormDegG p := by
  intro F lam0 q0 hF
  obtain ⟨c, hc, -, -, hβ, -, -⟩ := hL P.k P.r Wp Wq p.T.base (Acc P.k P.r) (AB_le_Acc _ _)
  refine ⟨(c : ℝ), by exact_mod_cast hc, fun μ hμ hP => ?_⟩
  have hG := hF μ hμ hP.1
  have hcc := hC hK P.k P.r Wp Wq p.T.base _ _ _ _ _ _ _ (F.A μ) hG
  obtain ⟨hI, hE⟩ := hB hSch P.k P.r Wp Wq p.T.base _ _ _ _ _ _ _ (F.A μ) hG hP.2.1 hP.2.2
  have hinf := hA P.k P.r Wp Wq p.T.base (Acc P.k P.r) _ (AB_le_Acc _ _) hcc hI
  have hdeg : 0 < (F.A μ).deg p.T.base.μG := degPos_of hSch p F lam0 q0 hF μ hμ hP
  have hbeta : B.beta p.T.base (F.J p.T.base μ) (F.J p.T.base μ) =
      (((c : ℝ) * (F.A μ).deg p.T.base.μG : ℝ) : ℂ) := by
    rw [JFam.J_of_hc _ F _ hP.1, hβ _ _ hcc hcc, hinf, hE]
    push_cast
    ring
  rw [hJ P Wp Wq p, normSq_of_beta p.T.base _ _ (mul_pos (by exact_mod_cast hc) hdeg).ne' hbeta]
end Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG
