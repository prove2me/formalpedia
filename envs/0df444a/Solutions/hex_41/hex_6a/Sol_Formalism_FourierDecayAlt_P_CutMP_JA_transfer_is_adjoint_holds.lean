-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.transfer_is_adjoint_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:41:54.277894+00:00
-- url     : https://prove2.me/submissions/8c5942b7-8d5b-4b98-b00f-e8825ff5c3cd

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_0b.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAIsAdj
import Theorems.hex_74.hex_79.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_lv_hat
import Theorems.hex_9f.hex_77.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_lv_bdd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
noncomputable section
variable (P : M.Par)
variable {P}
namespace Formalism.FourierDecayAlt.P.CutMP.JA
theorem _root_.solution : JAIsAdj := by
  intro P L hτ hL a ha
  have hsub : Submonoid.closure (hatSet P L ∪ bddSet P L) ≤ (MSa P).toSubmonoid :=
    Submonoid.closure_le.2 fun x hx => by
      rcases hx with hx | hx
      · exact lv_hat (le_of_lt hτ) hL hx
      · exact lv_bdd (le_of_lt hτ) hL hx
  intro π π'
  exact hsub ha π π'
end Formalism.FourierDecayAlt.P.CutMP.JA
