-- Prove2me | solution 1 for HighUncertHT.Game.eq_47
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:38:38.828539+00:00
-- url     : https://prove2.me/submissions/271fa4c3-0a1c-4446-81b9-7ac23f68d7e0

import Mathlib
import Definitions.hex_77.hex_69.Def_HighUncertHT_Game_Setting
import Definitions.hex_bd.hex_49.Def_HighUncertHT_Game_System
import Definitions.hex_b7.hex_8d.Def_HighUncertHT_Game_Control
import Definitions.hex_f4.hex_5b.Def_HighUncertHT_Game_Priority
import Definitions.hex_5f.hex_d3.Def_HighUncertHT_Game_HJB
import Theorems.hex_30.hex_d2.Thm_HighUncertHT_Game_cost_lindley
import Theorems.hex_c9.hex_17.Thm_HighUncertHT_Game_lindley_upper

open MeasureTheory Filter Topology
open scoped ENNReal

open HighUncertHT.Game in
theorem solution {L : ℕ} (S : Setting L) (u : ℝ → ℝ) (hu : IsClassicalSolution S u)
    (f : (n : ℕ) → AdversaryControl S n) :
    limsup (fun n => cost S n (betaStar S n) (f n)) atTop ≤ ENNReal.ofReal (u 0) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hη : (0 : ℝ) < (ε : ℝ) / 2 := by positivity
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [cost_lindley S f ((ε : ℝ) / 2) hη, lindley_upper S u hu ((ε : ℝ) / 2) hη]
    with n h1 h2
  calc cost S n (betaStar S n) (f n)
      ≤ ENNReal.ofReal (u 0 + (ε : ℝ) / 2) + ENNReal.ofReal ((ε : ℝ) / 2) :=
        h1.1.trans (add_le_add (h2 (f n)) le_rfl)
    _ ≤ ENNReal.ofReal (u 0) + ENNReal.ofReal ((ε : ℝ) / 2) + ENNReal.ofReal ((ε : ℝ) / 2) :=
        add_le_add ENNReal.ofReal_add_le le_rfl
    _ = ENNReal.ofReal (u 0) + ε := by
        rw [add_assoc, ← ENNReal.ofReal_add hη.le hη.le, add_halves, ENNReal.ofReal_coe_nnreal]
