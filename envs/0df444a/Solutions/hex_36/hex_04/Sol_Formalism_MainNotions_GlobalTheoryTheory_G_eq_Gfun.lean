-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.G_eq_Gfun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T19:03:41.881303+00:00
-- url     : https://prove2.me/submissions/f9fd0da3-324c-46c6-8338-d593828b6d5a

import Mathlib
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_a7.hex_10.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_FiltrationCocycleLiftCriterion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions
namespace Formalism.MainNotions.GlobalTheoryTheory
theorem _root_.solution (y : ℝ) : G y = Gfun y := by
  unfold G Gfun
  have hs : (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, abelian₂ n * max (y / n - 1) 0) =
      ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) * (y / n - 1) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hn1, hny⟩ := Finset.mem_Icc.mp hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hle : (n : ℝ) ≤ y := (Nat.le_floor_iff' (by omega)).mp hny
    have h0 : 0 ≤ y / n - 1 := by
      rw [sub_nonneg, le_div_iff₀ hnpos, one_mul]
      exact hle
    rw [max_eq_left h0]
  rw [hs]
  ring
end Formalism.MainNotions.GlobalTheoryTheory
