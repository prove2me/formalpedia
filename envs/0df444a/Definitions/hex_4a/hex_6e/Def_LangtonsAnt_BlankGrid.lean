-- Prove2me | Definitions.hex_4a.hex_6e.Def_LangtonsAnt_BlankGrid
-- name    : LangtonsAnt_BlankGrid
-- status  : Definition
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:12:42.605414+00:00
-- url     : https://prove2.me/theorems/4a6e9335-0621-5ec2-8394-80970469269e
-- title:
--   Langton's ant — BlankGrid definitions
-- statement:
--   Foundational Lean 4 definitions, data structures, typeclass instances, and immediate structural lemmas from module `LangtonsAnt/BlankGrid.lean` of the three-black-cells Langton's ant formalization.
--
--   **Scope.** Pure-kernel verification that Langton's ant from the blank grid enters the period-104 highway with drift $(-2,-2)$ at step $9{,}976$.
--
--   **Formalization Note.** Uploaded as an importable `Definitions` bundle (`Definitions.Def_LangtonsAnt_BlankGrid`) with zero `sorry` and zero `native_decide`.
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/BlankGrid.lean

import Definitions.hex_b5.hex_fe.Def_LangtonsAnt_Bitmask

/-
The highway from the blank grid.

Main result: from the blank grid, `pos (n + 104) = pos n + (-2, -2)` for every
`n ≥ 9976`, and `9976` is the smallest time with this property.

The proof has three parts.

1. A finite computation (`check`), evaluated by Lean's kernel:
   * replay the ant for `9976` steps, then `104` more;
   * run the ant at time `9976 + j` and the ant at time `10080 + j` in lockstep for
     `j < 528` and compare their positions;
   * at time `10504`, run one more period and check the hypotheses of the Highway Lemma.
2. The simulation theorems of `Bitmask.lean`, which turn the computation into
   statements about the real ant.
3. The Highway Lemma, which extends the last period to all later times.
-/

namespace LangtonsAnt

/-- The blank grid in the computable model. The origin has key `64 * 128 + 64 = 8256`. -/
def binit : BState := ⟨0, 8256, .N⟩

/-- The hypotheses of the Highway Lemma at a state `s0` and the state `s1` one period
later, in terms of the computable model. -/
def Cert (s0 s1 : BState) : Prop :=
  Interior s0.key ∧ s1.dir = s0.dir ∧ s1.key + 514 = s0.key ∧ ShiftedBelow s0.grid s1.grid

instance (s0 s1 : BState) : Decidable (Cert s0 s1) := by unfold Cert; exact inferInstance

/-- The finite computation behind the theorem. -/
def check : Bool :=
  match brun 9976 binit with
  | none => false
  | some a =>
    match brun 104 a with
    | none => false
    | some b =>
      match lock 528 a b with
      | none => false
      | some s0 =>
        match brunBelow 104 s0 with
        | none => false
        | some s1 => decide (Cert s0 s1)

/-- The finite computation behind the minimality of `9976`. -/
def checkMin : Bool :=
  match brun 9975 binit with
  | none => false
  | some a =>
    match brun 104 a with
    | none => false
    | some b => decide (Interior a.key ∧ b.key + 514 ≠ a.key)

/-! ### Data points, for comparison with simulations -/

/-! ### The seed: the black cells of the half-plane at time `10504` -/

end LangtonsAnt


