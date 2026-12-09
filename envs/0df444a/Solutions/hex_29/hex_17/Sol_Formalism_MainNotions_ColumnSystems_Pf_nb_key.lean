-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.nb_key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T20:37:43.001522+00:00
-- url     : https://prove2.me/submissions/81c227a8-98be-4f06-953a-11a386f70711

import Definitions.hex_2e.hex_85.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SegmentBlockOfMonomial
import Definitions.hex_c1.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_BlockYZeroLeOfBound
import Theorems.hex_5e.hex_3a.Thm_Formalism_MainNotions_ColumnSystems_Pf_nb_sum_mod_div

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {n : ℕ} (P a : ℕ) (f : Fin n → ℕ) (B : ℕ) (h : P * a + ∑ c, f c = B) :
    B = P * (a + ∑ c, f c / P) + ∑ c, f c % P := by
  rw [← h, nb_sum_mod_div f P]
  ring
end Formalism.MainNotions.ColumnSystems.Pf
