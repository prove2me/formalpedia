-- Prove2me | solution 1 for LevelStatements.Ln03.emultiplicity_prime_eq_valuation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:45:51.108152+00:00
-- url     : https://prove2.me/submissions/b41671e0-bb56-4b71-83e8-72ea0c47fc85

import Mathlib
import Definitions.hex_22.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_EmultiplicityEqValuation
import Theorems.hex_91.hex_b8.Thm_LevelStatements_Ln03_pow_dvd_iff_le_valuation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LevelStatements LevelStatements.Ln03
open Polynomial
variable {l : ℕ} [Fact l.Prime]
namespace LevelStatements.Ln03
theorem _root_.solution (x : ℤ_[l]) (hx : x ≠ 0) :
    emultiplicity (l : ℤ_[l]) x = x.valuation := by
  rw [emultiplicity_eq_coe]
  refine ⟨(pow_dvd_iff_le_valuation x hx _).2 le_rfl, fun h => ?_⟩
  have := (pow_dvd_iff_le_valuation x hx _).1 h
  omega
end LevelStatements.Ln03
