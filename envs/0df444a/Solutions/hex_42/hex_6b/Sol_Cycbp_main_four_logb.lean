-- Prove2me | solution 1 for Cycbp.main_four_logb
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T15:40:23.418194+00:00
-- url     : https://prove2.me/submissions/647adc4a-85da-4c86-98b9-c6cb4fcc88da

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase
import Definitions.hex_e6.hex_c7.Def_Cycbp_LemmaC
import Definitions.hex_ab.hex_1f.Def_FMS1_Even_RE
import Definitions.hex_f9.hex_7e.Def_FMS1_Even_Lower_StepOdd
import Definitions.hex_bd.hex_df.Def_FMS1_Even_Lower_Present
import Definitions.hex_cc.hex_fd.Def_FMS1_Even_Upper_NonBip_RepSum
import Theorems.hex_4d.hex_38.Thm_Cycbp_main_four_clog
import Mathlib.Tactic.LinearCombination
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.SpecialFunctions.Log.Base

open Cycbp
open SimpleGraph

/-- **`M_{C_4}(n)` for `n ≥ 5`**, real-logarithm form: `M_{C_4}(n) = ⌈log₃(2n - 4)⌉`. -/
theorem solution (n : ℕ) (hn : 5 ≤ n) :
    maxRunTime 4 n = ⌈Real.logb 3 (2 * (n : ℝ) - 4)⌉₊ := by
  rw [main_four_clog n hn]
  have hR : ((2 * n - 4 : ℕ) : ℝ) = 2 * (n : ℝ) - 4 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hB : ((3 : ℕ) : ℝ) = 3 := by norm_num
  rw [← hR, ← hB, Real.natCeil_logb_natCast]
