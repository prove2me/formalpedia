-- Prove2me | Definitions.hex_a6.hex_b4.Def_LangtonsAnt_FastLines
-- name    : LangtonsAnt_FastLines
-- status  : Definition
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:15:43.613594+00:00
-- url     : https://prove2.me/theorems/a6b42b0b-2130-5b02-8aa6-f3d802325116
-- title:
--   Langton's ant — FastLines definitions
-- statement:
--   Foundational Lean 4 definitions, data structures, typeclass instances, and immediate structural lemmas from module `LangtonsAnt/FastLines.lean` of the three-black-cells Langton's ant formalization.
--
--   **Scope.** Timed-rule line verifier and modular soundness of three-black-cell checks parameterized by any sound line verifier.
--
--   **Formalization Note.** Uploaded as an importable `Definitions` bundle (`Definitions.Def_LangtonsAnt_FastLines`) with zero `sorry` and zero `native_decide`.
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/FastLines.lean

import Definitions.hex_e8.hex_b9.Def_LangtonsAnt_ThreeCells

/-
A faster check of a line with timed rules, and the checks of `ThreeCells.lean` with any sound
check of a line.

`Line.ok` gives a line with timed rules (a line `CERTQ` or `CERTP`: a guard with a lane) to
`listFrom`, from the block 0 on. That function makes the lists of the cells of all blocks, and for
every block it makes the lists of the black cells of the state (`mkBlock`), whether the block has
a rule or not. For a line whose certificate is at the block 2,500 this takes a second, almost all
of it for these lists of black cells. In the runs of the checks of `three_black_cells` behind the
far first cells, one box of states with two cells can ask for fifty thousand such lines.

* `prefixQ` is `prefixT` with a block without a rule run by `crun`, as `loopL` runs it for the
  lines without timed rules; `prefixQ_eq`: the two functions are equal.
* `Line.okQ` gives a line with timed rules to `listFrom` from the block of its certificate on,
  with `prefixQ` for the blocks before it. `Line.soundQ`: what it accepts, `listFrom` accepts from
  that block on, and so every member of the family of the line reaches the highway.
* `B0W ok`, `S1W ok`, `B1W ok`, `S2W ok`, `checkNear3W ok` are the functions of `ThreeCells.lean`
  with the function `ok` in the place of `Line.ok`. The functions of that file are these with
  `Line.ok` (`B1_eq`, `checkNear3_eq`, by `rfl`), and `B1q`, `checkNear3q` are these with
  `Line.okQ`.
* `three_black_cells_w`: the theorem `three_black_cells` with, for every check, any function `ok`
  that is sound for lines. `three_black_cells_q`: for every time and every box, the check of
  `ThreeCells.lean` or the check with `Line.okQ` returns `true`.

`ThreeCells.lean` is not changed: the values of its functions that a compiled program has
computed are values of the functions of this theorem as well.
-/

namespace LangtonsAnt

/-! ### The blocks before the certificate, without the lists of black cells -/

/-- As `prefixT`. A block without a rule is run by `crun`, and the lists of the black cells of its
two states are not made. -/
def prefixQ : Nat → Nat → CSt → List Spec → List (Nat × EvQ) →
    Option (CSt × List Spec × List (Nat × EvQ) × List (Nat × Nat))
  | 0, _, c, cs, evs => some (c, cs, evs, [])
  | n + 1, B, c, cs, evs =>
    if (eventsAt B evs).1.isEmpty then
      let r := crun P c
      if cs.all (fun a => clearChkS a.d r.2 r.1.pos a.s) then prefixQ n (B + 1) r.1 cs (eventsAt B evs).2
      else none
    else
      let b := mkBlock c
      match applyEvsV c b B (eventsAt B evs).1 cs with
      | none => none
      | some (cs', _, ids) =>
        if cs'.all (fun a => clearChkS a.d b.ps b.c'.pos a.s) then
          match prefixQ n (B + 1) b.c' cs' (eventsAt B evs).2 with
          | none => none
          | some (c₀, cs₀, evs₀, ids') => some (c₀, cs₀, evs₀, ids ++ ids')
        else none

/-! ### Lines -/

/-- `listFrom`, from the block of the certificate on, with `prefixQ` for the blocks before it. -/
def listQ (ds : List (SDrift × Int)) (cells : List Cell) (w : Drift) (final : Nat) (evs : List (Nat × EvQ)) :
    Option (List (Nat × Nat) × List Entry × List (Nat × Nat)) :=
  if startChk (specs0 0 ds) cells && stackedChk (specs0 0 ds) then
    match prefixQ final 0 (initC cells) (specs0 0 ds) evs with
    | none => none
    | some (c₀, cs₀, evs₀, ids) =>
      match loopLV w final (final + 1) final c₀ cs₀ evs₀ with
      | none => none
      | some (L, ids') => some (ids, L, ids')
  else none

/-- The check of a line: as `Line.ok`, but a line with timed rules is given to `listQ`. -/
def Line.okQ (l : Line) : Bool :=
  if l.timed then (listQ l.ds l.cells l.w l.final l.rules).isSome
  else checkL l.ds l.cells l.w l.final l.plain

/-- A check of lines is sound: every member of the family of a line that it accepts reaches the
highway. -/
def LineSound (ok : Line → Bool) : Prop :=
  ∀ l, ok l = true → ∀ ν : Nat → Nat, ReachesHighway l.w (memberL ν (specs0 0 l.ds) l.cells)

/-! ### The levels, with a check of lines -/

/-- `B0`, with the check `ok` for the lines of the leaves. -/
def B0W (ok : Line → Bool) (oracle : Box → List Int) : Box → Bool :=
  closeBox (fun f ζ => single3 f ζ) (fun _ _ l _ => ok l) oracle

/-- `S1`, with the check `ok`. -/
def S1W (ok : Line → Bool) (oracle : Box → List Int) : List Cell → CSt → Std.HashSet Cell → Bool :=
  closeStateW fastNear (B0W ok oracle)

/-- `B1`, with the check `ok`. -/
def B1W (ok : Line → Bool) (oracle : Box → List Int) : Box → Bool :=
  closeBox (fun f ζ => scratch (S1W ok oracle) f ζ) (leafWith (B0W ok oracle)) oracle

/-- `S2`, with the check `ok`. -/
def S2W (ok : Line → Bool) (oracle : Box → List Int) : List Cell → CSt → Std.HashSet Cell → Bool :=
  closeState (S1W ok oracle) (B1W ok oracle)

/-- `checkNear3`, with the check `ok`. -/
def checkNear3W (ok : Line → Bool) (oracle : Box → List Int) (t : Nat) : Bool :=
  nearSeen t ||
    S2W ok oracle [(crunFast t (initC [])).pos]
      ((crunFast t (initC [])).withBlack (crunFast t (initC [])).pos)
      (Std.HashSet.ofList (crun t (initC [])).2)

/-- A box of states with two cells, with the faster check of the lines. -/
def B1q (oracle : Box → List Int) : Box → Bool := B1W Line.okQ oracle

/-- The check for the time `t`, with the faster check of the lines. -/
def checkNear3q (oracle : Box → List Int) (t : Nat) : Bool := checkNear3W Line.okQ oracle t

/-! ### The theorem -/

end LangtonsAnt


