-- Prove2me | solution 1 for LangtonsAnt.OnHighway.of_rotS
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:02.705922+00:00
-- url     : https://prove2.me/submissions/4dce300b-4c61-4ae0-8d3e-d0dde2208279

import Definitions.hex_9a.hex_42.Def_LangtonsAnt_Symmetry

/-
From the ant at the origin, heading north, to any starting cell and any heading
(`proofs/langtons_ant/two_black_cells.md`, Section 2), and the final statements of Theorems 1.1 and 1.2.

The rule of the ant commutes with translations (`run_shift` of `HighwayLemma.lean`) and with the
rotation by a quarter turn (`run_rotS` below). A state with exactly two black cells is therefore
a translate of a rotated copy of a state `ofCells [a, b]`, for which `two_black_cells_origin`
applies.
-/

namespace LangtonsAnt

/-! ### The quarter turn -/

theorem rotC_add (a b : Cell) : rotC (a + b) = rotC a + rotC b := by
  apply Cell.ext <;> simp [rotC] <;> omega

theorem rotA_add (a b : Cell) : rotA (a + b) = rotA a + rotA b := by
  apply Cell.ext <;> simp [rotA] <;> omega

theorem rotC_vec (d : Dir) : rotC d.vec = d.right.vec := by
  cases d <;> rfl

theorem Dir.right_left (d : Dir) : d.right.left = d := by cases d <;> rfl

theorem Dir.left_right (d : Dir) : d.left.right = d := by cases d <;> rfl

theorem turn_rotS (σ : State) : turn (rotS σ) = (turn σ).right := by
  show (if σ.col (rotA (rotC σ.pos)) = true then σ.dir.right.left else σ.dir.right.right)
      = (if σ.col σ.pos = true then σ.dir.left else σ.dir.right).right
  rw [rotA_rotC]
  by_cases h : σ.col σ.pos = true
  · rw [if_pos h, if_pos h, Dir.right_left, Dir.left_right]
  · rw [if_neg h, if_neg h]

/-- The rule does not depend on which way is north. -/
theorem step_rotS (σ : State) : step (rotS σ) = rotS (step σ) := by
  apply State.ext
  · funext z
    show (if z = rotC σ.pos then !σ.col (rotA z) else σ.col (rotA z))
        = (if rotA z = σ.pos then !σ.col (rotA z) else σ.col (rotA z))
    by_cases h : z = rotC σ.pos
    · have h' : rotA z = σ.pos := by rw [h, rotA_rotC]
      rw [if_pos h, if_pos h']
    · have h' : ¬ rotA z = σ.pos := fun e => h (by rw [← e, rotC_rotA])
      rw [if_neg h, if_neg h']
  · show rotC σ.pos + (turn (rotS σ)).vec = rotC (σ.pos + (turn σ).vec)
    rw [turn_rotS, rotC_add, rotC_vec]
  · exact turn_rotS σ

theorem run_rotS (n : Nat) (σ : State) : run n (rotS σ) = rotS (run n σ) := by
  induction n generalizing σ with
  | zero => rfl
  | succ n ih => rw [run_succ, step_rotS, ih, run_succ]

/-! ### Reaching the highway, for any state

`OnHighway σ` (`Statement.lean`): from some time on the ant moves with the period 104 and a drift
`(±2, ±2)`. -/

/-! ### Exactly two black cells -/

/-! ### Exactly one black cell -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {σ : State} (h : OnHighway (rotS σ)) : OnHighway σ := by
  obtain ⟨w, K, hx, hy, hK⟩ := h
  refine ⟨rotA w, K, ?_, ?_, fun j => ?_⟩
  · show -w.y = 2 ∨ -w.y = -2
    omega
  · show w.x = 2 ∨ w.x = -2
    exact hx
  · have key := hK j
    rw [run_rotS, run_rotS] at key
    have key' : rotC (run (K + j + 104) σ).pos = rotC (run (K + j) σ).pos + w := key
    have := congrArg rotA key'
    rw [rotA_add, rotA_rotC, rotA_rotC] at this
    exact this
