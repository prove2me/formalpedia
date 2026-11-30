-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AdmissibleAE_proof_dbe937b46767
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:22:23.062518+00:00
-- url     : https://prove2.me/submissions/82cc3542-eb08-4bf7-bca8-fbca85541927

import Mathlib
import Definitions.hex_0a.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsMahler
import Definitions.hex_d6.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAdmissibleAE
import Theorems.hex_d2.hex_70.Thm_P2M_GroundTheory_Heights__Heights_AdmissibleAE_formsIn_ne_top_cb95a9d30a4b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory
noncomputable section
open AdmissibleAE
namespace GroundTheory.Heights₂.Heights
namespace AdmissibleAE
theorem _root_.solution : AdmissibleAE.Statement := by
  intro n Z hrel
  unfold IsAdmissible
  refine (Filter.eventually_all_finset _).2 fun W hW => ?_
  rw [ae_iff]
  have hnull : volume (formsIn W : Set (Fin n → ℂ)) = 0 :=
    Measure.addHaar_submodule volume _ (formsIn_ne_top (hrel W hW))
  simp only [not_not]
  exact hnull
end AdmissibleAE
end GroundTheory.Heights₂.Heights
