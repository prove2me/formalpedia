-- Prove2me | solution 1 for GlobalTheory.T.exists_mem_translate_unimodular_pair_of_stableRangeLe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:07:50.91014+00:00
-- url     : https://prove2.me/submissions/e97ffb91-29a8-4a88-aac3-34be2036768d

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_07.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_StabDirectedSystem
import Definitions.hex_89.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExistsMemTranslateUnimodularPairOfStableRangeLe
import Theorems.hex_01.hex_27.Thm_GlobalTheory_finsupp_coord_ideal_eq_top
import Theorems.hex_7a.hex_b0.Thm_GlobalTheory_finsupp_exists_form_of_span
import Theorems.hex_6e.hex_5a.Thm_GlobalTheory_unimodular_partner_aff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix UpperTheory.V.KL
open GlobalTheory.SeqCx Matrix UpperTheory.V.KL
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (s : ℕ), StableRangeLe R s → ∀ (n j : ℕ), s ≤ n → n ≤ j → ∀ v : ℕ →₀ R, [v] ∈ uniM R (ℕ →₀ R) → ∃ x ∈ aff R n j, [v, x] ∈ uniM R (ℕ →₀ R) := by
  first
  | exact @GlobalTheory.unimodular_partner_aff
  | exact @GlobalTheory.finsupp_exists_form_of_span
  | exact @GlobalTheory.finsupp_coord_ideal_eq_top
end _root_.GlobalTheory.T
