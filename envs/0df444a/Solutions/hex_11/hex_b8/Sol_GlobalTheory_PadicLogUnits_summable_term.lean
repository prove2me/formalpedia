-- Prove2me | solution 1 for GlobalTheory.PadicLogUnits.summable_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:43:31.185226+00:00
-- url     : https://prove2.me/submissions/071e8d58-7286-4bca-b46b-67ed03aa17f3

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_89.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUnitPowSubOne
import Theorems.hex_72.hex_c5.Thm_GlobalTheory_PadicLogUnits_norm_term_le
import Theorems.hex_ec.hex_70.Thm_GlobalTheory_PadicLogUnits_summable_geo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open GlobalTheory GlobalTheory.PadicLogUnits
variable {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.PadicLogUnits
theorem _root_.solution {y : ℚ_[l]} (hy : ‖y‖ ≤ 1 / 3) : Summable (term y) :=
  Summable.of_norm_bounded (summable_geo ‖y‖) (norm_term_le hy)
end GlobalTheory.PadicLogUnits
