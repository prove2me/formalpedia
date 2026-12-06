-- Prove2me | solution 3 for GlobalTheory.EX.hostEx_of_zeroFreeRegion
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T06:34:39.47334+00:00
-- url     : https://prove2.me/submissions/bdf02924-942c-4537-af8c-81a07afe1e61

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_14.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplZeta_63546cc11c238c13
import Definitions.hex_3d.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplChi_835b5c3e5944dd1c
import Definitions.hex_51.hex_30.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LogDerOne_a1ce1da79bfc3842
import Definitions.hex_5d.hex_26.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ZeroCount_7adbd364936f9fe0
import Definitions.hex_84.hex_90.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__Jutila_fbdb89691f60b7b2
import Definitions.hex_df.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__PageThm_f2e9c9300440fc89
import Definitions.hex_b4.hex_6d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsExcRat_5b5b692fee064c30
import Definitions.hex_a7.hex_8a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__QuadraticHeckeZeroEstimates_ea9382cec28607a3
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Definitions.hex_17.hex_94.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AuxiliaryPrimeMemAvoidedPrimes
import Definitions.hex_3f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HostExistenceOfChoicesStatement
import Definitions.hex_9a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormPrimesAndLevelPrimeStatement
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QdChoiceOfHyp
import Definitions.hex_58.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SmallPrimeOneOfTzRat
import Definitions.hex_da.hex_81.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThinChoiceOfZeroDensityStatement
import Definitions.hex_bd.hex_05.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TopsChoiceStatement
import Definitions.hex_1c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HostExOfPublished
import Theorems.hex_28.hex_fe.Thm_GlobalTheory_T_tops_choice
import Theorems.hex_4a.hex_2e.Thm_GlobalTheory_T_host_existence_of_choices
import Theorems.hex_ca.hex_6e.Thm_GlobalTheory_EX_thinChoice_host
import Theorems.hex_f7.hex_48.Thm_GlobalTheory_EX_smallPrimeOne_of_tzRat
import Theorems.hex_3a.hex_d8.Thm_GlobalTheory_EX_qdChoice_of_explicitFormula
import Theorems.hex_c4.hex_f6.Thm_GlobalTheory_EX_normPrimes_and_levelPrime_unconditional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX NumberField
open GlobalTheory GlobalTheory.EX
theorem _root_.solution :
    GlobalTheory.Mem.An.ExplZeta → GlobalTheory.Mem.An.ExplChi → GlobalTheory.Mem.An.LogDerOne → GlobalTheory.Mem.An.ZeroCount → Formalism.ZeroFreeDirichlet.ZFRDirichlet → GlobalTheory.Mem.An.TZRat → GlobalTheory.Mem.An.PageThm → GlobalTheory.Mem.An.Jutila → GlobalTheory.Mem.An.QuadraticHeckeZeroEstimates → HostEx := by
  first
  | exact (fun hh1 => (fun hh2 => (fun hh3 => (fun hh4 => (fun hh5 => (fun hh6 => (fun hh7 => (fun hh8 => (fun hh9 => (((((GlobalTheory.T.host_existence_of_choices ((((((((GlobalTheory.EX.qdChoice_of_explicitFormula hh1) hh2) hh3) hh4) hh5) hh6) hh7) hh8)) GlobalTheory.EX.thinChoice_host) (GlobalTheory.EX.normPrimes_and_levelPrime_unconditional).1) (GlobalTheory.EX.smallPrimeOne_of_tzRat hh6)) GlobalTheory.T.tops_choice))))))))))
  | (intros; exact (fun hh1 => (fun hh2 => (fun hh3 => (fun hh4 => (fun hh5 => (fun hh6 => (fun hh7 => (fun hh8 => (fun hh9 => (((((GlobalTheory.T.host_existence_of_choices ((((((((GlobalTheory.EX.qdChoice_of_explicitFormula hh1) hh2) hh3) hh4) hh5) hh6) hh7) hh8)) GlobalTheory.EX.thinChoice_host) (GlobalTheory.EX.normPrimes_and_levelPrime_unconditional).1) (GlobalTheory.EX.smallPrimeOne_of_tzRat hh6)) GlobalTheory.T.tops_choice)))))))))))
  | (apply GlobalTheory.EX.normPrimes_and_levelPrime_unconditional <;> first | assumption | infer_instance)
