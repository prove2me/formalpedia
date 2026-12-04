-- Prove2me | solution 1 for UpperTheory.Lit.linnik
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:39:56.11155+00:00
-- url     : https://prove2.me/submissions/27276bdb-bc5e-45c2-a617-e41375203b94

import Mathlib
import Definitions.hex_94.hex_c6.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_PrimesInProgressionNonempty
import Definitions.hex_81.hex_81.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PrimesAPIntervalOfPrimesRel
import Definitions.hex_f2.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PrimesInProgressionsRelativeErrorStatement
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_Linnik
import Theorems.hex_0d.hex_5a.Thm_UpperTheory_Lit_exists_prime_modEq_le_rpow_of_primesRel
import Theorems.hex_92.hex_ed.Thm_GlobalTheory_Published_linnik_iff_exists_prime
import Theorems.hex_df.hex_7d.Thm_GlobalTheory_T_primesInProgressions_relativeError


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Lit
namespace UpperTheory.Lit
theorem _root_.solution : GlobalTheory.Published.Linnik := by
  obtain ⟨A, hA, h⟩ := exists_prime_modEq_le_rpow_of_primesRel GlobalTheory.T.primesInProgressions_relativeError
  refine GlobalTheory.Published.linnik_iff_exists_prime.2 ⟨3, A, by norm_num, by linarith, fun a q _ hq hc => ?_⟩
  have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ A := Real.one_le_rpow (by exact_mod_cast hq) (by linarith)
  by_cases h2 : 2 < q
  · obtain ⟨p, h1, h3, h4⟩ := h a q h2 hc
    exact ⟨p, h1, h3, by linarith⟩
  · refine ⟨3, Nat.prime_three, ?_, by push_cast; linarith⟩
    have : q = 1 ∨ q = 2 := by omega
    rcases this with rfl | rfl
    · exact Nat.modEq_one
    · have : a % 2 = 1 := Nat.odd_iff.1 (Nat.coprime_two_right.1 hc)
      unfold Nat.ModEq; omega
end UpperTheory.Lit
