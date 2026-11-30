-- Prove2me | solution 1 for GlobalTheory.EX.exists_ranks_cyclic_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:14:34.039789+00:00
-- url     : https://prove2.me/submissions/54839722-263e-4a7d-8201-b9863fd62d69

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_bf.hex_30.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameCyclicGenerator
import Definitions.hex_dc.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRanksRankValFrame
import Theorems.hex_41.hex_1e.Thm_GlobalTheory_EX_exists_two_pow_between
import Theorems.hex_1a.hex_5c.Thm_GlobalTheory_EX_exists_ranks_rankVal_frame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
open GlobalTheory GlobalTheory.EX
namespace GlobalTheory.EX
theorem _root_.solution : ∀ eps : ℝ, 0 < eps → eps < 1 / 52 → ∃ x0 : ℝ, ∀ s : Scale, s.eps = eps → x0 ≤ s.x →
    ∃ R : Ranks, RankVal s R ∧ 2 ≤ R.e ∧ R.toFrame = Formalism.HC.cyclicFrame R.e := by
  intro eps h0 h1
  obtain ⟨x0, h⟩ := exists_ranks_rankVal_frame eps h0 h1
  refine ⟨max x0 2, fun s hs hx => ?_⟩
  have hx2 : (2 : ℝ) ≤ s.x := (le_max_right _ _).trans hx
  have hH1 : s.x ^ 2 ≤ s.x ^ (2 + 8 * s.eps) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  have p2 : 4 ≤ s.x ^ 2 := by nlinarith
  obtain ⟨e, he1, he2⟩ := exists_two_pow_between (s.x ^ (2 + 8 * s.eps)) (by linarith)
  have a5 : 2 ≤ e := by
    have : ((4 : ℕ) : ℝ) ≤ ((2 ^ e : ℕ) : ℝ) := by
      have : ((4 : ℕ) : ℝ) = 4 := by norm_num
      linarith
    have h4 : 2 ^ 2 ≤ 2 ^ e := by exact_mod_cast this
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h4
  obtain ⟨R, hφ, hR⟩ := h s hs ((le_max_left _ _).trans hx) (Formalism.HC.cyclicFrame e)
    he1 he2
  have hRe : R.e = e := congrArg Formalism.HC.Frame.e hφ
  exact ⟨R, hR, hRe ▸ a5, hRe ▸ hφ⟩
end GlobalTheory.EX
