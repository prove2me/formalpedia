-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MajSum.exists_int_of_den_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:29:13.785973+00:00
-- url     : https://prove2.me/submissions/94b16e1e-6d71-42fd-9385-ab3b0d69191a

import Mathlib
import Definitions.hex_d6.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableLatticeWeightThree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajSum
namespace GlobalTheory.CompanionTheory.MajSum
theorem _root_.solution {M : ℕ} (hM : 0 < M) {q : ℚ} (h : ((M : ℚ) * q).den = 1) :
    ∃ m : ℤ, (m : ℚ) / M = q := by
  have hM0 : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨((M : ℚ) * q).num, ?_⟩
  rw [Rat.coe_int_num_of_den_eq_one h]
  field_simp
end GlobalTheory.CompanionTheory.MajSum
