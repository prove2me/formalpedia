-- Prove2me | solution 1 for GlobalTheory.T.exists_root_of_unit_zero_dimensional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:24:19.982939+00:00
-- url     : https://prove2.me/submissions/09d00215-40b2-4723-867a-8fdc123e1915

import Mathlib
import Definitions.hex_38.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRootOfUnitZeroDimensional
import Mathlib
import Definitions.hex_2a.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRootOfUnitZeroDimensionalStatement
import Theorems.hex_80.hex_85.Thm_GlobalTheory_exists_unit_pow_eq_of_krullDimLE_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [Ring.KrullDimLE 0 R] (q : ℕ), 0 < q → IsUnit (q : R) → ∀ u : Rˣ, (∀ m : Ideal R, m.IsMaximal → ∃ x : R, x ^ q - (u : R) ∈ m) → ∃ v : Rˣ, v ^ q = u := by
  first | (exact @GlobalTheory.exists_unit_pow_eq_of_krullDimLE_zero) | (exact GlobalTheory.exists_unit_pow_eq_of_krullDimLE_zero) | (intros; apply GlobalTheory.exists_unit_pow_eq_of_krullDimLE_zero  <;> assumption)
end _root_.GlobalTheory.T
