-- Prove2me | Definitions.hex_bf.hex_af.Def_LangtonsAnt_ChainLists
-- name    : LangtonsAnt_ChainLists
-- status  : Definition
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:13:33.702477+00:00
-- url     : https://prove2.me/theorems/bfafb665-5de9-534d-9b7a-024f9926fbf2
-- title:
--   Langton's ant — ChainLists definitions
-- statement:
--   Foundational Lean 4 definitions, data structures, typeclass instances, and immediate structural lemmas from module `LangtonsAnt/ChainLists.lean` of the three-black-cells Langton's ant formalization.
--
--   **Scope.** Visited-cell list computation along parametric contact-chain branches.
--
--   **Formalization Note.** Uploaded as an importable `Definitions` bundle (`Definitions.Def_LangtonsAnt_ChainLists`) with zero `sorry` and zero `native_decide`.
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/ChainLists.lean

import Definitions.hex_34.hex_0b.Def_LangtonsAnt_ListsMany
import Definitions.hex_be.hex_f1.Def_LangtonsAnt_CoverFamilies

/-
The cells of the ant of a family before and after a time of its run.

`listFrom` (`ListsMany.lean`) lists the cells on which the ant of every member of a family stands
from the start of a block on. A covering of contact chains needs more of the same guard: the last
cell of a state is met at a time `tb` of the base run, and what is asked for are the cells on
which the ant of a member stands after the corresponding time of its own run.

`chainLists` reads what `listFrom` reads, and the time `tb`. If it accepts the guard, it returns

* `pre`: the crossings before the time `tb`, so that the time `tb` of the base run is the time
  `tb + ins ν pre` of the run of the member `ν`;
* `steps`, `cross`: entries for the cells on which the ant of a member stands before that time: the
  cells of the steps of the blocks, and the cells of the blocks of the crossings;
* `post`: entries for the cells on which it stands from that time on;
* `specs`: the stretches, with their seams, at that time.

`chainLists_sound`: every member reaches the highway; before the time `tb + ins ν pre` its ant
stands on cells of `steps` and `cross` only, and on every cell of `steps` it does stand; from that
time on it stands on cells of `post` only; and at that time it stands on the cell of the base run
at the time `tb`, moved by the stretches as they are then.
-/

namespace LangtonsAnt

/-! ### Parts of a block -/

/-! ### The blocks before a block, with their entries -/

/-- The blocks before the block `B₀`, as `prefixT`, with the entries of their steps and the
entries of their crossings. -/
def prefixV : Nat → Nat → CSt → List Spec → List (Nat × EvQ) →
    Option (CSt × List Spec × List (Nat × EvQ) × List (Nat × Nat) × List Entry × List Entry)
  | 0, _, c, cs, evs => some (c, cs, evs, [], [], [])
  | n + 1, B, c, cs, evs =>
    let b := mkBlock c
    match applyEvsV c b B (eventsAt B evs).1 cs with
    | none => none
    | some (cs', L, ids) =>
      if cs'.all (fun a => clearChkS a.d b.ps b.c'.pos a.s) then
        match prefixV n (B + 1) b.c' cs' (eventsAt B evs).2 with
        | none => none
        | some (c₀, cs₀, evs₀, ids', S, X) =>
          some (c₀, cs₀, evs₀, ids ++ ids', stepEntries B cs' b.ps ++ S, L ++ X)
      else none

/-! ### The lists before and after a time -/

/-- What `chainLists` returns. -/
structure ChainL where
  /-- the crossings before the time -/
  pre : List (Nat × Nat)
  /-- the cells of the steps before the time -/
  steps : List Entry
  /-- the cells of the blocks of the crossings before the time -/
  cross : List Entry
  /-- the cells from the time on -/
  post : List Entry
  /-- the stretches at the time -/
  specs : List Spec

/-- The lists of a family before and after the time `tb` of its base run. The arguments are those
of `listFrom`, with the time in place of the block. -/
def chainLists (ds : List (SDrift × Int)) (cells : List Cell) (w : Drift) (final : Nat)
    (evs : List (Nat × EvQ)) (tb : Nat) : Option ChainL :=
  if startChk (specs0 0 ds) cells && stackedChk (specs0 0 ds) then
    match prefixV (tb / P) 0 (initC cells) (specs0 0 ds) evs with
    | none => none
    | some (c, cs, evs', ids, S, X) =>
      match applyEvsV c (mkBlock c) (tb / P) (eventsAt (tb / P) evs').1 cs with
      | none => none
      | some (cs', L₀, ids₀) =>
        if cs'.all (fun a => clearChkS a.d (mkBlock c).ps (mkBlock c).c'.pos a.s) then
          match loopLV w final (final + 1) (tb / P + 1) (mkBlock c).c' cs' (eventsAt (tb / P) evs').2 with
          | none => none
          | some (L', _) =>
            some ⟨ids ++ ids₀, S ++ stepEntries (tb / P) cs' ((mkBlock c).ps.take (tb % P)), X ++ L₀,
              stepEntries (tb / P) cs' ((mkBlock c).ps.drop (tb % P)) ++ L', cs'⟩
        else none
  else none

end LangtonsAnt


