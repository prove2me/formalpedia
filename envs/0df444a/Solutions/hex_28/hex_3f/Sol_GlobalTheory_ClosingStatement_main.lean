-- Prove2me | solution 1 for GlobalTheory.ClosingStatement.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:39:59.249369+00:00
-- url     : https://prove2.me/submissions/d6587309-702a-41f4-9ddb-5d7fbb8437cd

import Mathlib
import Definitions.hex_eb.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoDuality
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_ab.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_DimensionInputTwoOfBlochKato
import Definitions.hex_14.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoLocalAllOfTateDualityEulerCharStatement
import Definitions.hex_3a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteH1PeriodDatumStatement
import Definitions.hex_f5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateH2PeriodDatumStatement
import Definitions.hex_23.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateDualDeRhamAndFilZeroDimAllStatement
import Definitions.hex_10.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalAbsorptionLengthBoundOfBlochKato
import Theorems.hex_48.hex_ea.Thm_Formalism_MainNotions_BlochKatoDuality_ramification_two_and_conjugation_at_q_and_d
import Theorems.hex_ac.hex_41.Thm_Formalism_MainNotions_BlochKatoDuality_second_proposition_every_localisation
import Theorems.hex_7f.hex_4b.Thm_Formalism_MainNotions_N_dimension_input_one_of_bloch_kato
import Theorems.hex_15.hex_f7.Thm_Formalism_MainNotions_N_dimension_input_two_of_bloch_kato
import Theorems.hex_6b.hex_20.Thm_GlobalTheory_T_blochKatoLocal_all_of_tateDuality_eulerChar
import Theorems.hex_f0.hex_ac.Thm_GlobalTheory_T_finite_H1_period_datum
import Theorems.hex_62.hex_7d.Thm_GlobalTheory_T_tateDual_deRham_and_filZero_dim_all
import Theorems.hex_e1.hex_45.Thm_GlobalTheory_T_tate_H2_period_datum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.ClosingStatement
namespace GlobalTheory.ClosingStatement
theorem _root_.solution : GlobalTheory.Published.BlochKatoLocal → Formalism.GaloisCohomology.LocalTateDualityK → Formalism.GaloisCohomology.LocalEulerCharK →
    ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F),
      BlochKatoDuality.Conclusion1 D ∧ BlochKatoDuality.Conclusion2 D := by
  intro hBK hTD hEC D _ _ _
  have h5 : Formalism.MainNotions.LocalSituation.Conclusion5 D := GlobalTheory.T.blochKatoLocal_all_of_tateDuality_eulerChar hBK hTD hEC D
  have a1 : BlochKatoDuality.adm1 D := dimension_input_one_of_bloch_kato D h5
  have a2 : BlochKatoDuality.adm2 D := dimension_input_two_of_bloch_kato D h5
  have a3 : BlochKatoDuality.adm3 D := fun l _ K => GlobalTheory.T.tate_H2_period_datum hTD l (D.loc l) K
  have a5 : BlochKatoDuality.adm5 D := fun l _ K => GlobalTheory.T.finite_H1_period_datum hTD l (D.loc l) K
  have a6 : BlochKatoDuality.adm6 D := fun l _ K => (GlobalTheory.T.tateDual_deRham_and_filZero_dim_all D l K).1
  exact ⟨BlochKatoDuality.ramification_two_and_conjugation_at_q_and_d D a1 a2 a6, BlochKatoDuality.second_proposition_every_localisation D a1 a2 a3 a5 a6⟩
end GlobalTheory.ClosingStatement
