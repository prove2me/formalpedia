-- Prove2me | solution 1 for GlobalTheory.scalar_eq_zero_of_isNilpotent_smul_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:30:19.96918+00:00
-- url     : https://prove2.me/submissions/a95733f7-bcc8-495f-80bf-10e3201f421d

import Mathlib
import Definitions.hex_b2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentTwistCharacterContinuous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Matrix
namespace GlobalTheory
theorem _root_.solution {d : ℕ} (hd : 0 < d) {c : ℂ}
    (h : IsNilpotent (c • (1 : Matrix (Fin d) (Fin d) ℂ))) : c = 0 := by
  obtain ⟨n, hn⟩ := h
  have h0 := congrFun (congrFun hn ⟨0, hd⟩) ⟨0, hd⟩
  rw [smul_pow, one_pow] at h0
  simp at h0
  exact h0.1
end GlobalTheory
