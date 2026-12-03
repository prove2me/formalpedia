-- Prove2me | solution 1 for P2M_GlobalTheory_T_padicInt_exists_pow_sub_norm_le_of_exact_level__323995d0307f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:31:05.119235+00:00
-- url     : https://prove2.me/submissions/fd00611d-b66f-49e5-9f6f-acac95d9f55f

import Mathlib
import Definitions.hex_8a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicIntExistsPowSubNormLeOfExactLevel
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_24.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicIntExistsPowSubNormLeOfExactLevelStatement
import Theorems.hex_1d.hex_b6.Thm_GlobalTheory_padicInt_exists_pow_sub_norm_le_of_exact_level


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (u v : ℤ_[l]) (m : ℕ), 1 ≤ m → ‖u - 1‖ = ‖((l : ℕ) : ℤ_[l])‖ ^ m → ‖v - 1‖ ≤ ‖((l : ℕ) : ℤ_[l])‖ ^ m → ∃ i : ℕ, ‖u ^ i - v‖ ≤ ‖((l : ℕ) : ℤ_[l])‖ ^ (m + 1) := by
  first | exact @GlobalTheory.padicInt_exists_pow_sub_norm_le_of_exact_level | exact GlobalTheory.padicInt_exists_pow_sub_norm_le_of_exact_level | (intros; apply GlobalTheory.padicInt_exists_pow_sub_norm_le_of_exact_level <;> assumption)
end _root_.GlobalTheory.T
