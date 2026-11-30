-- Prove2me | solution 1 for N4Code.dCode_le_of_rows_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:14:56.96716+00:00
-- url     : https://prove2.me/submissions/c45b3e18-80f3-4126-8b93-5adae740086d

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_db.hex_9f.Thm_N4Code_dCode_le_row
import Theorems.hex_f8.hex_4a.Thm_N4Code_le_min4

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C C' : Code n) (y : Word n)
    (h : ∀ j : Fin 4, ∃ j' : Fin 4, row C j = row C' j') :
    dCode C' y ≤ dCode C y := by
  unfold dCode
  rcases h 0 with ⟨j0', hj0⟩
  rcases h 1 with ⟨j1', hj1⟩
  rcases h 2 with ⟨j2', hj2⟩
  rcases h 3 with ⟨j3', hj3⟩
  have hle0 : dCode C' y ≤ hammingDist (row C 0) y := by rw [hj0]; exact dCode_le_row C' j0' y
  have hle1 : dCode C' y ≤ hammingDist (row C 1) y := by rw [hj1]; exact dCode_le_row C' j1' y
  have hle2 : dCode C' y ≤ hammingDist (row C 2) y := by rw [hj2]; exact dCode_le_row C' j2' y
  have hle3 : dCode C' y ≤ hammingDist (row C 3) y := by rw [hj3]; exact dCode_le_row C' j3' y
  exact le_min4 hle0 hle1 hle2 hle3
end N4Code
