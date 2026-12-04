-- Prove2me | solution 1 for GlobalTheory.T.norm_inertia_pow_prime_pow_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:17:54.081297+00:00
-- url     : https://prove2.me/submissions/1bf57908-7420-4702-a567-9a1c1eb10864

import Mathlib
import Definitions.hex_6b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormInertiaPowPrimePowSubLe
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_77.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormInertiaPowPrimePowSubLeStatement
import Theorems.hex_e4.hex_b2.Thm_GlobalTheory_InertiaMove_norm_pow_sub_le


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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (γ : GQ l), γ ∈ (MaximalUnramifiedExtension l).fixingSubgroup → ∀ (H : Subgroup (GQ l)), H.Normal → H.index ≠ 0 → ∀ m n : ℕ, H.index ≤ l ^ m → γ ^ l ^ n ∈ H → ∀ j ≤ m, ∀ x : Om l, (∀ g ∈ H, g x = x) → ‖(γ ^ l ^ j) x - x‖ ≤ ‖((l : ℕ) : Om l)‖ ^ ((1 : ℝ) / (l : ℝ) ^ (m - j)) * ‖x‖ := by
  first | exact @GlobalTheory.InertiaMove.norm_pow_sub_le | exact GlobalTheory.InertiaMove.norm_pow_sub_le | (intros; apply GlobalTheory.InertiaMove.norm_pow_sub_le <;> assumption)
end _root_.GlobalTheory.T
