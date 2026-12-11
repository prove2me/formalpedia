-- Prove2me | solution 1 for Cycbp.upper_four
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T15:37:45.06489+00:00
-- url     : https://prove2.me/submissions/02d85ae9-d8eb-4e1e-95c1-35b6b72c9b2c

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase
import Definitions.hex_ab.hex_1f.Def_FMS1_Even_RE
import Definitions.hex_cc.hex_fd.Def_FMS1_Even_Upper_NonBip_RepSum
import Theorems.hex_4b.hex_9d.Thm_Cycbp_runTime_four_le_card
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.IntervalCases

namespace Cycbp

open SimpleGraph

universe u

theorem rE_four (n : ℕ) : rE n 4 = Nat.clog 3 (2 * n - 4) := by
  unfold rE
  norm_num
  rw [show 2 * n + 16 - 20 = 2 * n - 4 by omega]

end Cycbp

open Cycbp
open SimpleGraph
universe u

/-- **Upper bound** (K4.2(c)): every graph on `n` labelled vertices has `τ_4(G) ≤ rE n 4`,
i.e. `⌈log₃(2n - 4)⌉`. -/
theorem solution (n : ℕ) (G : SimpleGraph (Fin n)) : runTime 4 G ≤ rE n 4 := by
  rw [rE_four]
  have h := runTime_four_le_card G
  rwa [Fintype.card_fin] at h
