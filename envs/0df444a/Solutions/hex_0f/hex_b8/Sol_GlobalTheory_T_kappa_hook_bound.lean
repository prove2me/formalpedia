-- Prove2me | solution 1 for GlobalTheory.T.kappa_hook_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:41:39.157275+00:00
-- url     : https://prove2.me/submissions/5c1bb094-64c6-4032-8227-7a2fef4a6bcd

import Mathlib
import Definitions.hex_23.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaHookBound
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_79.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaHookBoundStatement
import Theorems.hex_57.hex_cd.Thm_GlobalTheory_KapBound_abs_kap_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (u : ι → Fin N → ℝ) (Q : ι → ℕ → MvPolynomial (ι × Fin N) ℝ) (g U : ℝ) (τ τ' : ι) (i : Fin N) (k : ℕ), 0 < g → (∀ τ a b, a ≠ b → u τ a ≠ u τ b) → IsDecomp u Q → 2 ≤ k → k ≤ N → (∀ a b, u τ a - u τ b ≤ U) → (∀ a, a ≠ i → g ≤ |u τ' i - u τ' a|) → |kap u k (X (τ', i) ^ (k - 1)) (Q τ k)| ≤ 2 ^ (k - 1) / (k.factorial : ℝ) * U * ((N : ℝ) * (1 + U / g)) ^ (k - 1) := by
  first | exact @GlobalTheory.KapBound.abs_kap_le | exact GlobalTheory.KapBound.abs_kap_le | (intros; apply GlobalTheory.KapBound.abs_kap_le <;> assumption)
end _root_.GlobalTheory.T
