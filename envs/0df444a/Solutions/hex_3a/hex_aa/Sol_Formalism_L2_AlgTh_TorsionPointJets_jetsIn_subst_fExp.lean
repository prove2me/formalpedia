-- Prove2me | solution 1 for Formalism.L2.AlgTh.TorsionPointJets.jetsIn_subst_fExp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:43:24.633812+00:00
-- url     : https://prove2.me/submissions/a7562d36-0287-4259-b97c-7f210851c526

import Definitions.hex_a8.hex_0c.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementB
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_ac.hex_c1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSys
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
import Definitions.hex_10.hex_69.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_PhNormFromDatum
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_b8.hex_aa.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThmBGaussOrthOf
import Definitions.hex_a6.hex_52.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_EtJets
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_2d.hex_6f.Thm_Formalism_FG_FormalGroupCoefficients_cc_subst
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_c4.hex_c2.Thm_Formalism_L2_Th1_A_Q1_cc_subst
import Theorems.hex_d0.hex_4a.Thm_Formalism_L2_Th1_A_ZSer_cc_subst
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_1a.hex_ed.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_cc_subst
import Theorems.hex_c3.hex_7e.Thm_Formalism_L2_Th1_C_USideB_cc_subst
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_7b.hex_06.Thm_Formalism_L2_Th1_G_jetsExp
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key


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
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.AlgTh.TorsionPointJets
open PowerSeries
open Formalism.L2.Th1.G (JetsIn)
open Formalism.L2.Th1.C (IsLogPair IsOneUnit IntPS jet)
variable {K : Type} [Field K]
variable [CharZero K]
namespace Formalism.L2.AlgTh.TorsionPointJets
theorem _root_.solution {R : Subring K} {l e ph : PowerSeries K} (h : IsLogPair l e)
    (h0 : constantCoeff ph = 0) (hj : JetsIn R ((subst e ph : PowerSeries K) : MvPowerSeries Unit K)) :
    JetsIn R ((subst e (Formalism.L2.Th1.B.fExp ph) : PowerSeries K) : MvPowerSeries Unit K) := by
  have he0 : constantCoeff e = 0 := h.2.2.1
  have hse : HasSubst e := HasSubst.of_constantCoeff_zero' he0
  have hph : HasSubst ph := HasSubst.of_constantCoeff_zero' h0
  have key : subst e (Formalism.L2.Th1.B.fExp ph) =
      Formalism.L2.Th1.C.mvExp (subst e ph : MvPowerSeries Unit K) := by
    unfold Formalism.L2.Th1.B.fExp Formalism.L2.Th1.C.mvExp
    rw [subst_comp_subst_apply hph hse]
  have hcc : MvPowerSeries.constantCoeff (subst e ph : MvPowerSeries Unit K) = 0 := by
    have := Formalism.L2.Th1.A.ZSer.cc_subst (g := ph) he0
    rw [h0] at this
    exact this
  rw [key]
  exact Formalism.L2.Th1.G.jetsExp K R Unit _ hcc hj
end Formalism.L2.AlgTh.TorsionPointJets
