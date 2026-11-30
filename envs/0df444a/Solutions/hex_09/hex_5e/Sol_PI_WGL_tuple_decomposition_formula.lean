-- Prove2me | solution 1 for PI.WGL.tuple_decomposition_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:38:00.600118+00:00
-- url     : https://prove2.me/submissions/65fe103a-0908-46f1-b5a3-f04e9608f006

import Definitions.hex_17.hex_ea.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_LiftDefs
import Definitions.hex_a9.hex_f8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_LiftTupleB
import Definitions.hex_d2.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_LiftTupleF
import Definitions.hex_91.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_LiftTuple
import Theorems.hex_6d.hex_91.Thm_PI_WGL_LTF_Mlift_rowW
import Theorems.hex_a8.hex_d1.Thm_PI_WGL_LTB_top_component_formula
import Theorems.hex_a8.hex_a8.Thm_PI_WGL_LTC_word_clause
import Theorems.hex_19.hex_1f.Thm_PI_WGL_LTD_goodL_exists
import Theorems.hex_bc.hex_f1.Thm_PI_WGL_LTE_Mlift_mem_colWt
import Theorems.hex_b4.hex_73.Thm_PI_WGL_LTE_colWt_eq
import Theorems.hex_f3.hex_cb.Thm_PI_WGL_LTF_bidet_rowW


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.WGL
open Formalism.BasicNotions Formalism.GradedWeylDivisibility MvPolynomial
namespace PI.WGL
theorem _root_.solution : TupleCore := by
  intro n N h lam sg hI K sz hsz hshape
  obtain ⟨L, hL⟩ := LTD.goodL_exists h lam sg hI sz hshape
  obtain ⟨htop, hstd1, hstd2, hstd3⟩ := LTB.top_component_formula n N h lam sg hI K sz hsz hshape L hL
  refine ⟨LTM.Mlift h lam sg sz hsz L, fun I => ⟨?_, LTF.Mlift_rowW h lam sg hI sz hsz hshape L hL I,
    LTF.bidet_rowW sz hsz I⟩, fun I w hw => LTC.word_clause h lam sg sz hsz L I w hw, htop,
    ⟨LTM.stdT sz hsz, hstd1, hstd2, hstd3⟩⟩
  have hm := LTE.Mlift_mem_colWt h lam sg sz hsz L I
  rw [LTE.colWt_eq h lam sg hI sz hsz hshape L hL] at hm
  exact hm
end PI.WGL
