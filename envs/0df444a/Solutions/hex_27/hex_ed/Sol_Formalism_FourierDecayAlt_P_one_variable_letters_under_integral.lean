-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.one_variable_letters_under_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T04:32:47.262167+00:00
-- url     : https://prove2.me/submissions/b66a0169-e3e7-4f52-be1b-c6f326efab5a

import Definitions.hex_26.hex_0f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EntrywiseClassWordTransfer
import Definitions.hex_e3.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHB2
import Definitions.hex_0c.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneVariableLettersUnderIntegral
import Theorems.hex_f7.hex_24.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_good_of_goodFam
import Theorems.hex_da.hex_07.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_oneBT_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.LevelPointCoordinates Formalism.FourierDecayAlt.P.SliceIntegralLemmas
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : CutHB.OneBTInt := by
  intro E _ _ _ X _ _ _ _ _ μ _ ℓ hℓ S _ _ κ w Φ hΦ f hf t ht e
  exact (oneBT_int (μ := μ) hℓ κ w Φ f (good_of_goodFam hΦ) (fun b τ hτ => hf b τ hτ) e).2 t ht
end Formalism.FourierDecayAlt.P
