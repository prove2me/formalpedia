-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.nm_N_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:07:35.993749+00:00
-- url     : https://prove2.me/submissions/559ad256-167c-4bfb-bf6a-adf078f72cc9

import Definitions.hex_b6.hex_6e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RationalLowerBounds
import Definitions.hex_d9.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NmNEqZero
import Theorems.hex_39.hex_dd.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nm_p_ne
import Theorems.hex_93.hex_07.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nm_v_p


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open scoped Classical
variable {K : Type*} [Field K] {R : Subring K} {p : ℕ}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (h : nm_Hyp R p) : nm_N R p (p : K) = (p : ℝ)⁻¹ := by
  rw [nm_N_of_ne (nm_p_ne h), nm_v_p h, Real.rpow_neg_one]
end Formalism.MainNotions.FormalGroupSystem.Pf
