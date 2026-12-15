-- Prove2me | solution 1 for LangtonsAnt.pos_cons
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:33:31.139664+00:00
-- url     : https://prove2.me/submissions/134ec5c3-8047-4f64-82ff-17c4aae39ed5

import Definitions.hex_d8.hex_01.Def_LangtonsAnt_ChainClosure
import Theorems.hex_6e.hex_a8.Thm_LangtonsAnt_Agree_run

/-
Closed states: what a covering of the contact chains has to establish, level by level
(`proofs/langtons_ant/three_black_cells_covering.md`, Section 3).

`Closed r ζ T` says of a list `ζ` of cells, met last first, and of a time `T` after its contacts:
the grid with the black cells of `ζ` reaches the highway; and if `r > 0`, the same holds, with
`r - 1`, for the list with one more cell `z`, for every cell `z` on which the ant of `ζ` stands
for the first time at a time `t ≥ T`. So `Closed m [] 0` says that every contact chain of at most
`m` cells reaches the highway (`good_of_closed`), which is what `onHighway_of_chains` needs.

The functions that establish `Closed` walk along the run of a state. `snap_run` is what they use:
up to the first contact with a new cell `z` the run is that of the state without `z`, and at the
contact the two states differ in the color of `z` only.
-/

namespace LangtonsAnt

/-! ### Closed states -/

/-! ### The first contact with a new cell -/

/-- The states of `ζ` and of `z :: ζ` agree away from `z`. -/
theorem agree_cons (z : Cell) (ζ : List Cell) :
    Agree (fun x => x ≠ z) (ofCells ζ) (ofCells (z :: ζ)) :=
  agree_ofCells (fun x hx => by
    rw [List.mem_cons]
    exact ⟨Or.inr, fun h => h.elim (fun e => absurd e hx) id⟩)

/-! ### What the functions of the covering establish -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {z : Cell} {ζ : List Cell} {t : Nat}
    (h : ∀ s, s < t → (run s (ofCells ζ)).pos ≠ z) :
    ∀ s, s ≤ t → (run s (ofCells (z :: ζ))).pos = (run s (ofCells ζ)).pos := by
  intro s hs
  exact ((agree_cons z ζ).run s (fun j hj => h j (by omega))).pos.symm
