-- Prove2me | solution 1 for Formalism.MainNotions.DIV.HookProducts.RBCompl3.phF_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:46:50.862039+00:00
-- url     : https://prove2.me/submissions/4501414f-0606-4840-8cd2-5d341bb1aafd

import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_17.hex_4d.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AbsPhFSubLeOfLe
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_55.hex_01.Thm_Formalism_landauIteratedDerivatives_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.RBCompl3
open Formalism.BasicNotions
namespace Formalism.MainNotions.DIV.HookProducts.RBCompl3
theorem _root_.solution {y y' : ℝ} (hy : 0 < y) (hy' : 0 < y') :
    phF y - phF y' ≤ (y - y') * Real.log y := by
  have h1 : Real.log (y / y') ≤ y / y' - 1 := Real.log_le_sub_one_of_pos (div_pos hy hy')
  rw [Real.log_div hy.ne' hy'.ne'] at h1
  have h2 : y' * (Real.log y - Real.log y') ≤ y - y' := by
    have h3 := mul_le_mul_of_nonneg_left h1 hy'.le
    have h4 : y' * (y / y' - 1) = y - y' := by
      rw [mul_sub, mul_div_cancel₀ _ hy'.ne', mul_one]
    rw [h4] at h3
    exact h3
  have key : phF y - phF y' - (y - y') * Real.log y = -(y - y' - y' * (Real.log y - Real.log y')) := by
    unfold phF; ring
  linarith
end Formalism.MainNotions.DIV.HookProducts.RBCompl3
