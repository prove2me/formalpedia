-- Prove2me | Definitions.hex_34.hex_0b.Def_LangtonsAnt_ListsMany
-- name    : LangtonsAnt_ListsMany
-- status  : Definition
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:13:22.316197+00:00
-- url     : https://prove2.me/theorems/340bb2a3-d802-578e-a83e-bf9c76be5381
-- title:
--   Langton's ant — ListsMany definitions
-- statement:
--   Foundational Lean 4 definitions, data structures, typeclass instances, and immediate structural lemmas from module `LangtonsAnt/ListsMany.lean` of the three-black-cells Langton's ant formalization.
--
--   **Scope.** Visit-list sound computation for multi-stretch parametric families.
--
--   **Formalization Note.** Uploaded as an importable `Definitions` bundle (`Definitions.Def_LangtonsAnt_ListsMany`) with zero `sorry` and zero `native_decide`.
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/ListsMany.lean

import Definitions.hex_35.hex_f6.Def_LangtonsAnt_CheckerMany

/-
Lists of the cells that the ant visits, for a family with any number of stretches.

For one stretch, `proofs/langtons_ant/two_black_cells.md` has formula (4.1): three kinds of lines that describe,
for all members of a family at once, the cells on which the ant stands from a given time on. This
file does the same for a stack of stretches, with the checker of `CheckerMany.lean`.

The function `listFrom` reads what `checkL` reads, and the number `B₀` of a block. If it accepts the
guard, it returns the names of the stretches that are crossed before the block `B₀`, and a list of
*entries*. An entry stands for the cells

    cell + (the vectors `ν i · v_i` of the stretches `i` of a first list) + j · dir
         + (the vectors of the stretches of a second list)

where `j` is 0, or runs through `0 ≤ j < ν i` or `1 ≤ j ≤ ν i` for one stretch `i` (the cells of a
block in which the seam of that stretch is crossed, forwards or backwards), or through all numbers
(the cells of a period of the final highway).

A stretch may move the cells by several periods of its drift at a time (an `SDrift`, see `Lanes.lean`);
`v_i` is then that multiple of the drift, and so is `dir` for the block of a crossing.

A rule of a guard is an `EvQ`: a crossing names the length `q` of its block, which need not be 104
(see `Lanes.lean`). The steps between the rules are made in blocks of 104 steps, as in the other
checkers; this is a choice of the checker and no restriction.

`listFrom_sound`: for every choice `ν` of the numbers of periods, the member of the family reaches
the highway; from the time `104 B₀ + Σ q ν i`, the sum over the crossings before the block `B₀`
(of the stretch `i`, in a block of `q` steps), its ant stands only on cells of the entries; and from
the time `104 final + Σ q ν i`, the sum over all crossings, it moves by the drift in every 104
steps. For `B₀ = 0` the entries contain every cell that the ant of any member ever visits.

The proof does not use guards as derivations. `Reached σ As₀ V k τ As K` is the conclusion of the
Insertion Theorem itself, with a clock: after `k` steps the base run is in `τ`, after `k + K` steps
the stretched run is in the stretched `τ`, and until then its ant has stood on cells of `V` only.
The rules of `GuardedLV` are lemmas about `Reached` (`Reached.step`, `Reached.seamUp`, …), with the
proofs of the cases of `insertionL_visited`.
-/

namespace LangtonsAnt

/-! ### The Insertion Theorem with a clock -/

/-- After `k` steps the run of `σ` is in `τ`; after `k + K` steps the run of the stretched `σ` is in
the stretched `τ`; and before that time its ant stands on cells of `V` only. -/
structure Reached (σ : State) (As₀ : List Layer) (V : Cell → Prop) (k : Nat) (τ : State)
    (As : List Layer) (K : Nat) : Prop where
  stacked : Stacked As
  base : run k σ = τ
  stretched : run (k + K) (stack As₀ σ) = stack As τ
  visited : ∀ t, t < k + K → V (run t (stack As₀ σ)).pos

section Rules

variable {σ : State} {As₀ : List Layer} {V : Cell → Prop} {k : Nat} {τ : State} {K : Nat}

theorem Reached.start (h : Stacked As₀) : Reached σ As₀ V 0 σ As₀ 0 :=
  ⟨h, rfl, rfl, fun t ht => absurd ht (by omega)⟩

end Rules

/-! ### Entries -/

/-- The stretches of a list that move a cell: the names and the drifts of the stretches whose seam
is at or below the level of the cell. -/
def movedOf : List Spec → Cell → List (Nat × SDrift)
  | [], _ => []
  | a :: cs, z => if a.d.lev z < a.s then movedOf cs z else (a.id, a.d) :: movedOf cs z

/-- A cell, moved by the stretches of a list, each by its number of periods. -/
def shiftBy (ν : Nat → Nat) : List (Nat × SDrift) → Cell → Cell
  | [], z => z
  | x :: r, z => shiftBy ν r z + Cell.nsmul (ν x.1) x.2.vec

/-- The values of the index `j` of an entry. -/
inductive Range where
  /-- `j = 0`: a cell of a step of the guard -/
  | point
  /-- `0 ≤ j < ν i`: a cell of the block of a forward crossing of the stretch `i` -/
  | below (i : Nat)
  /-- `1 ≤ j ≤ ν i`: a cell of the block of a backward crossing of the stretch `i` -/
  | upto (i : Nat)
  /-- all `j ≥ 0`: a cell of a period of the final highway -/
  | all

def Range.ok (ν : Nat → Nat) : Range → Nat → Prop
  | .point, j => j = 0
  | .below i, j => j < ν i
  | .upto i, j => 1 ≤ j ∧ j ≤ ν i
  | .all, _ => True

/-- An entry of a list of visited cells: a cell of the base run, the stretches inside the place of
the index that move it, the direction and the range of the index, the stretches outside that move
it, and the number of the block of the base run to which the entry belongs. -/
structure Entry where
  cell : Cell
  inner : List (Nat × SDrift)
  dir : SDrift
  range : Range
  outer : List (Nat × SDrift)
  block : Nat

/-- The cell of an entry for the numbers of periods `ν` and the index `j`. -/
def Entry.at (ν : Nat → Nat) (e : Entry) (j : Nat) : Cell :=
  shiftBy ν e.outer (shiftBy ν e.inner e.cell + Cell.nsmul j e.dir.vec)

/-- The cell `z` is one of the cells of the entries of the list. -/
def Listed (ν : Nat → Nat) (L : List Entry) (z : Cell) : Prop :=
  ∃ e, e ∈ L ∧ ∃ j, e.range.ok ν j ∧ z = e.at ν j

theorem Listed.append_left {ν : Nat → Nat} {L₁ L₂ : List Entry} {z : Cell} (h : Listed ν L₁ z) :
    Listed ν (L₁ ++ L₂) z := by
  obtain ⟨e, he, hj⟩ := h
  exact ⟨e, List.mem_append_left _ he, hj⟩

theorem Listed.append_right {ν : Nat → Nat} {L₁ L₂ : List Entry} {z : Cell} (h : Listed ν L₂ z) :
    Listed ν (L₁ ++ L₂) z := by
  obtain ⟨e, he, hj⟩ := h
  exact ⟨e, List.mem_append_right _ he, hj⟩

/-- The entries of the steps of a block. -/
def stepEntries (B : Nat) (cs : List Spec) (ps : List Cell) : List Entry :=
  ps.map (fun p => ⟨p, movedOf cs p, .mm, .point, [], B⟩)

/-- The entries of the block of a crossing of the stretch `a`, with the stretches `bs` outside it
and `inner` inside it. -/
def crossEntries (B : Nat) (bs : List Spec) (a : Spec) (inner : List Spec) (r : Range) (ps : List Cell) :
    List Entry :=
  ps.map (fun p => ⟨p, movedOf inner p, a.d, r, movedOf bs p, B⟩)

/-- The entries of a period of the final highway. -/
def highwayEntries (B : Nat) (w : Drift) (cs : List Spec) (ps : List Cell) : List Entry :=
  ps.map (fun p => ⟨p, movedOf cs p, w.plain, .all, [], B⟩)

/-! ### The cells of the block of a crossing -/

/-! ### The rules of the checker, with entries -/

/-- A rule of a guard in which every crossing names the length of its block: the position of the
stretch in the list, the new seam, and for a crossing the number of steps of the block. -/
inductive EvQ where
  | seam (k : Nat) (s : Int)
  | fwd (k : Nat) (s : Int) (q : Nat)
  | bwd (k : Nat) (s : Int) (q : Nat)
deriving Repr

/-- A rule of `Checker.lean`: its crossings are blocks of `P = 104` steps. -/
def Ev.toQ : Ev → EvQ
  | .seam k s => .seam k s
  | .fwd k s => .fwd k s P
  | .bwd k s => .bwd k s P

/-- The number of steps that crossings insert. A crossing is given by the name `i` of its stretch
and the length `q` of its block, and it inserts `q ν(i)` steps. -/
def ins (ν : Nat → Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | x :: r => x.2 * ν x.1 + ins ν r

section RulesV

variable {b : Block} {τ : State} (ν : Nat → Nat) {σ : State} {As₀ : List Layer}
  {V : Cell → Prop} {k K : Nat} {bs : List Spec} {a : Spec} {inner : List Spec} {t : Int}

end RulesV

/-- One rule of the guard, applied to the state `c`, whose block of 104 steps is `b`: the new list
of stretches, the entries of the rule (the cells of the block, if the rule is a crossing), and the
crossing. A crossing in a block of `q` steps makes these `q` steps itself. -/
def applyEvV (c : CSt) (b : Block) (B : Nat) (cs : List Spec) :
    EvQ → Option (List Spec × List Entry × List (Nat × Nat))
  | EvQ.seam k t =>
    match pick k cs with
    | none => none
    | some (bs, a, inner) =>
      if seamOk b bs a inner t then some (bs ++ a.withSeam t :: inner, [], []) else none
  | EvQ.fwd k t q =>
    match pick k cs with
    | none => none
    | some (bs, a, inner) =>
      if decide (0 < q) && fwdOk (mkBlockQ q c) bs a inner t then
        some (bs ++ a.withSeam t :: inner, crossEntries B bs a inner (.below a.id) (mkBlockQ q c).ps, [(a.id, q)])
      else none
  | EvQ.bwd k t q =>
    match pick k cs with
    | none => none
    | some (bs, a, inner) =>
      if decide (0 < q) && bwdOk (mkBlockQ q c) bs a inner t then
        some (bs ++ a.withSeam t :: inner, crossEntries B bs a inner (.upto a.id) (mkBlockQ q c).ps, [(a.id, q)])
      else none

/-- The rules of one block, in their order. -/
def applyEvsV (c : CSt) (b : Block) (B : Nat) :
    List EvQ → List Spec → Option (List Spec × List Entry × List (Nat × Nat))
  | [], cs => some (cs, [], [])
  | e :: rest, cs =>
    match applyEvV c b B cs e with
    | none => none
    | some (cs₁, L₁, ids₁) =>
      match applyEvsV c b B rest cs₁ with
      | none => none
      | some (cs₂, L₂, ids₂) => some (cs₂, L₁ ++ L₂, ids₁ ++ ids₂)

/-! ### The loop -/

/-- The rules of the block number `B` at the head of the list, and the rest. -/
def eventsAt {α : Type} (B : Nat) (evs : List (Nat × α)) : List α × List (Nat × α) :=
  ((evs.takeWhile (fun e => e.1 == B)).map (fun e => e.2), evs.dropWhile (fun e => e.1 == B))

/-- The main loop: as `loopL`, with rules that name the lengths of their blocks. It returns the
entries of the blocks from the present one on, and the crossings that are applied in them. -/
def loopLV (w : Drift) (final : Nat) :
    Nat → Nat → CSt → List Spec → List (Nat × EvQ) → Option (List Entry × List (Nat × Nat))
  | 0, _, _, _, _ => none
  | fuel + 1, B, c, cs, evs =>
    let b := mkBlock c
    match applyEvsV c b B (eventsAt B evs).1 cs with
    | none => none
    | some (cs', L, ids) =>
      if B = final then
        if finishL w b cs' then some (L ++ highwayEntries B w cs' b.ps, ids) else none
      else if cs'.all (fun a => clearChkS a.d b.ps b.c'.pos a.s) then
        match loopLV w final fuel (B + 1) b.c' cs' (eventsAt B evs).2 with
        | none => none
        | some (L', ids') => some (L ++ (stepEntries B cs' b.ps ++ L'), ids ++ ids')
      else none

/-- What the loop establishes, started at the block `B` with the clock `k` and `K` inserted steps:
after `n` more blocks, with `B + n = final`, the stretched run has reached a state with a
certificate on one side of every seam, and `V` contains the cells of the final highway. -/
def GoalLV (w : Drift) (ν : Nat → Nat) (σ : State) (As₀ : List Layer) (V : Cell → Prop)
    (B final k K : Nat) (ids : List (Nat × Nat)) : Prop :=
  ∃ (n : Nat) (τ : State) (cs : List Spec) (r : Strip),
    B + n = final ∧
    Reached σ As₀ V (k + P * n) τ (layers ν cs) (K + ins ν ids) ∧
    HighwayCert P w.vec (fun z => inStrip w r z = true) τ ∧
    Sided (fun z => inStrip w r z = true) (layers ν cs) ∧
    ∀ i m, i < P → V (mvs (layers ν cs) (run i τ).pos + Cell.nsmul m w.vec)

/-- The blocks before the block `B₀`: the state, the stretches and the remaining rules at the start
of that block, and the crossings that were applied. -/
def prefixT : Nat → Nat → CSt → List Spec → List (Nat × EvQ) →
    Option (CSt × List Spec × List (Nat × EvQ) × List (Nat × Nat))
  | 0, _, c, cs, evs => some (c, cs, evs, [])
  | n + 1, B, c, cs, evs =>
    let b := mkBlock c
    match applyEvsV c b B (eventsAt B evs).1 cs with
    | none => none
    | some (cs', _, ids) =>
      if cs'.all (fun a => clearChkS a.d b.ps b.c'.pos a.s) then
        match prefixT n (B + 1) b.c' cs' (eventsAt B evs).2 with
        | none => none
        | some (c₀, cs₀, evs₀, ids') => some (c₀, cs₀, evs₀, ids ++ ids')
      else none

/-! ### Families -/

/-- The lists of a family from the block `B₀` on: the crossings before that block, the entries of
the later blocks and of the final highway, and the crossings from that block on. The arguments are
those of `checkL`, with rules that name the lengths of the blocks of their crossings. -/
def listFrom (ds : List (SDrift × Int)) (cells : List Cell) (w : Drift) (final : Nat) (evs : List (Nat × EvQ))
    (B₀ : Nat) : Option (List (Nat × Nat) × List Entry × List (Nat × Nat)) :=
  if startChk (specs0 0 ds) cells && stackedChk (specs0 0 ds) then
    match prefixT B₀ 0 (initC cells) (specs0 0 ds) evs with
    | none => none
    | some (c₀, cs₀, evs₀, ids) =>
      match loopLV w final (final + 1) B₀ c₀ cs₀ evs₀ with
      | none => none
      | some (L, ids') => some (ids, L, ids')
  else none

end LangtonsAnt


