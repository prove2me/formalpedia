-- Prove2me | solution 1 for FactorialHypergraph.div_log_le_aux
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:54:00.984781+00:00
-- url     : https://prove2.me/submissions/36dec24f-7e46-40a4-99bb-849923b2fbe7

import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_0f.hex_8b.Def_FactorialHypergraph_A3Apply

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {L m HR : ℝ} (hL0 : 0 < L) (hmR0 : 0 < m)
    (hHR2 : HR ≤ 2 * L / m) (hlogL100 : (100:ℝ) ≤ Real.log L)
    (hlogHRlow : Real.log L / 4 ≤ Real.log HR) (hlogHRpos : 0 < Real.log HR) :
    HR / Real.log HR ≤ 8 * (L / (m * Real.log L)) := by
  have hmlog : (0:ℝ) < m * Real.log L := by positivity
  rw [div_le_iff₀ hlogHRpos]
  have heq : 8 * (L / (m * Real.log L)) * Real.log HR
      = (8 * L * Real.log HR) / (m * Real.log L) := by ring
  rw [heq, le_div_iff₀ hmlog]
  have hHRm : HR * m ≤ 2 * L := (le_div_iff₀ hmR0).mp hHR2
  nlinarith [hHRm, hlogHRlow, hL0, hlogL100, hlogHRpos]
end FactorialHypergraph
