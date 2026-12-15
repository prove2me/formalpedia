-- Prove2me | Definitions.hex_c4.hex_f6.Def_LangtonsAnt_CoverLists
-- name    : LangtonsAnt_CoverLists
-- status  : Definition
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:13:21.335483+00:00
-- url     : https://prove2.me/theorems/c4f69fdb-7ed3-5af6-8fdf-e4771c1fdf80
-- title:
--   Langton's ant — CoverLists definitions
-- statement:
--   Foundational Lean 4 definitions, data structures, typeclass instances, and immediate structural lemmas from module `LangtonsAnt/CoverLists.lean` of the three-black-cells Langton's ant formalization.
--
--   **Scope.** Executable visit-list enumeration for one- and two-black-cell families.
--
--   **Formalization Note.** Uploaded as an importable `Definitions` bundle (`Definitions.Def_LangtonsAnt_CoverLists`) with zero `sorry` and zero `native_decide`.
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CoverLists.lean

import Definitions.hex_be.hex_f1.Def_LangtonsAnt_CoverFamilies

/-
The cells that the ant of a one-cell grid visits (`proofs/langtons_ant/two_black_cells.md`, Sections 4.1, 5
and 6.2), computed and proved in Lean.

* A *near* first cell `z1` is a single state. `nearData` runs it, finds its highway, and lists
  the cells of the ant from the time `t1` to `EXTRA` periods after the certificate, and the cells
  of the next period; a cell that the ant visits later is one of the latter, moved by a number of
  periods of the final highway. `nearCore` settles the two-cell states that arise: single states
  and families with one parameter (`nearCore_sound`).
* A *far* first cell is a member of a one-cell family: the base cell `z`, moved by `n` periods of
  the first highway. `farList` reads a guard of the family, tests it as `check1` does, and lists
  the cells of the ant of **every** member from the time `tmin + 104 n m₀` on, in the form of
  formula (4.1): cells that stay (`lo`), cells that move with the first cell (`hi`), cells of
  crossing blocks, which occur with `0, …, n` periods added (`cs`), and the cells of a period of
  the final highway (`qs`). `farList_sound` is formula (4.1). `farCore` settles the families of
  two-cell states that arise (`farCore_sound`).
-/

namespace LangtonsAnt

/-- The number of periods of the final highway whose cells are treated one by one. -/
def EXTRA : Nat := 40

/-! ### Near first cells -/

/-- The first cell is fixed; the second lies on the final highway, `m` periods after `q`. -/
def nearFam (z1 q : Cell) (w : Drift) : Fam := ⟨z1, q, w, w, false, false, true, false⟩

/-- For the first cell `z1`, visited first at the time `t1`: the second cells that are treated
as single states, and the families. -/
def nearData (z1 : Cell) (t1 : Nat) : Option (List Cell × List (Fam × Bool)) :=
  match findHighway FUEL 0 (initC [z1]) none with
  | none => none
  | some (F, w) =>
    if t1 ≤ P * (F + EXTRA) then
      some ((dedup (crun (P * (F + EXTRA) - t1) (crunFast t1 (initC [z1]))).2).filter
              (fun x => !decide (x = z1)),
            (dedup (crun P (crunFast (P * (F + EXTRA)) (initC [z1]))).2).map
              (fun q => (nearFam z1 q w, false)))
    else none

/-- The check for a near first cell. The list of numbers gives the guards of the families, and
must be used up by them. -/
def nearCore (z1 : Cell) (t1 : Nat) (toks : List Int) : Bool :=
  match nearData z1 t1 with
  | none => false
  | some (xs, fams) => xs.all (fun x => single [z1, x]) && usedUp (coverList fams toks)

/-! ### The rules of a block, with times and cells -/

/-- Apply the rules of one block; the result is the new seam and the number of crossings. -/
def applyEvsT (d : Drift) (b : Block) : List Ev → Int → Option (Int × Nat)
  | [], s => some (s, 0)
  | Ev.seam _ t :: rest, s => if seamChk d b s t = true then applyEvsT d b rest t else none
  | Ev.fwd _ t :: rest, s =>
    if crossFwdChk d b t s = true then
      match applyEvsT d b rest t with
      | none => none
      | some (s', x) => some (s', x + 1)
    else none
  | Ev.bwd _ t :: rest, s =>
    if crossBwdChk d b s t = true then
      match applyEvsT d b rest t with
      | none => none
      | some (s', x) => some (s', x + 1)
    else none

/-- The cells that the crossings of a block add: the cells of the block, moved by `0, …, n`
periods. -/
def CrossCells (d : Drift) (n : Nat) (τ : State) (z : Cell) : Prop :=
  ∃ j i, j ≤ n ∧ i < P ∧ z = (run i τ).pos + Cell.nsmul j d.vec

/-! ### The part of a guard before the time `tmin` -/

/-- `cnt` blocks of a guard, from the block `B` on. The result is the state after them, the
seam, the number of crossings, and the rules that are left. -/
def loopPre (d : Drift) :
    Nat → Nat → CSt → Int → Nat → List (Nat × Ev) → Option (CSt × Int × Nat × List (Nat × Ev))
  | 0, _, c, s, m, evs => some (c, s, m, evs)
  | cnt + 1, B, c, s, m, evs =>
    match applyEvsT d (mkBlock c) (eventsOf B evs).1 s with
    | none => none
    | some (s', x) =>
      if clearChk d (mkBlock c).ps (mkBlock c).c'.pos s' = true then
        loopPre d cnt (B + 1) (mkBlock c).c' s' (m + x) (eventsOf B evs).2
      else none

/-! ### The part after `tmin`: the cells of the ant -/

/-- What three lists of cells stand for, for the member `n`: the cells of `lo`; the cells of
`hi`, moved by `n` periods; the cells of `cs`, moved by `0, …, n` periods. -/
def DenV (d : Drift) (n : Nat) (lo hi cs : List Cell) (y : Cell) : Prop :=
  y ∈ lo ∨ (∃ z, z ∈ hi ∧ y = z + Cell.nsmul n d.vec) ∨
    (∃ z, z ∈ cs ∧ ∃ j, j ≤ n ∧ y = z + Cell.nsmul j d.vec)

/-- The blocks from `B` to the block `final` of the certificate. The cells of a block without a
crossing go to `lo` or to `hi`, according to the side of the seam; the cells of a block with a
crossing go to `cs`. The result is the state at the certificate, the side of the certificate
(`true`: at or above the seam), and the three lists. -/
def loopV (d w : Drift) (final : Nat) :
    Nat → Nat → CSt → Int → List (Nat × Ev) → List Cell → List Cell → List Cell →
    Option (CSt × Bool × List Cell × List Cell × List Cell)
  | 0, _, _, _, _, _, _, _ => none
  | fuel + 1, B, c, s, evs, lo, hi, cs =>
    match applyEvsT d (mkBlock c) (eventsOf B evs).1 s with
    | none => none
    | some (s', x) =>
      if B = final then
        if certChk w (mkBlock c) (stripOf w (mkBlock c).ps) = true then
          if belowChk d w (stripOf w (mkBlock c).ps) s' = true then
            some (c, false, lo, hi, if 0 < x then (mkBlock c).ps ++ cs else cs)
          else if aboveChk d w (stripOf w (mkBlock c).ps) s' = true then
            some (c, true, lo, hi, if 0 < x then (mkBlock c).ps ++ cs else cs)
          else none
        else none
      else if clearChk d (mkBlock c).ps (mkBlock c).c'.pos s' = true then
        if 0 < x then
          loopV d w final fuel (B + 1) (mkBlock c).c' s' (eventsOf B evs).2 lo hi ((mkBlock c).ps ++ cs)
        else if s' ≤ d.lev c.pos then
          loopV d w final fuel (B + 1) (mkBlock c).c' s' (eventsOf B evs).2 lo ((mkBlock c).ps ++ hi) cs
        else
          loopV d w final fuel (B + 1) (mkBlock c).c' s' (eventsOf B evs).2 ((mkBlock c).ps ++ lo) hi cs
      else none

/-! ### The lists of a far family -/

/-- The lists of formula (4.1) for a one-cell family: the number `m0` of crossings before the
time `tmin`; cells that stay (`lo`); cells that move with the first cell (`hi`); cells of
crossing blocks (`cs`); the cells of one period of the final highway (`qs`), which move with the
first cell if `f` is set. -/
structure FarList where
  m0 : Nat
  lo : List Cell
  hi : List Cell
  cs : List Cell
  qs : List Cell
  f : Bool

/-- The lists at the end: the cells `tail` of the `EXTRA` periods after the certificate stay or
move with the first cell, according to the side `f` of the certificate. -/
def mkFar (m0 : Nat) (f : Bool) (lo hi cs tail qs : List Cell) : FarList :=
  { m0 := m0
    lo := if f = true then lo else tail ++ lo
    hi := if f = true then tail ++ hi else hi
    cs := cs
    qs := qs
    f := f }

/-- What the lists stand for, for the member `n`. -/
def FarDen (d w : Drift) (n : Nat) (L : FarList) (y : Cell) : Prop :=
  DenV d n L.lo L.hi L.cs y ∨ ∃ q, q ∈ L.qs ∧ ∃ m', y = mv L.f n d q + Cell.nsmul m' w.vec

/-- The lists of a one-cell family with the stretch `(d, lo)`, from the time `tmin` on. The
guard is tested as in `check1`; the blocks before `tmin` only count crossings, the blocks after
it give the lists. -/
def farList (d : Drift) (lo : Int) (cells : List Cell) (w : Drift) (final : Nat) (evs : List (Nat × Ev))
    (tmin : Nat) : Option FarList :=
  if tmin / P < final then
    match loopPre d (tmin / P) 0 (initC cells) (lo + 4) 0 evs with
    | none => none
    | some (c, s, m, evs') =>
      match applyEvsT d (mkBlock c) (eventsOf (tmin / P) evs').1 s with
      | none => none
      | some (s', x) =>
        if clearChk d (mkBlock c).ps (mkBlock c).c'.pos s' = true then
          if s' ≤ d.lev c.pos then
            match loopV d w final (final + 1) (tmin / P + 1) (mkBlock c).c' s' (eventsOf (tmin / P) evs').2
                [] (crun (P - tmin % P) (crunFast (tmin % P) c)).2 [] with
            | none => none
            | some (cF, f, lo', hi', cs') =>
              some (mkFar (m + x) f lo' hi' cs' (crun (P * EXTRA) cF).2 (crun P (crun (P * EXTRA) cF).1).2)
          else
            match loopV d w final (final + 1) (tmin / P + 1) (mkBlock c).c' s' (eventsOf (tmin / P) evs').2
                (crun (P - tmin % P) (crunFast (tmin % P) c)).2 [] [] with
            | none => none
            | some (cF, f, lo', hi', cs') =>
              some (mkFar (m + x) f lo' hi' cs' (crun (P * EXTRA) cF).2 (crun P (crun (P * EXTRA) cF).1).2)
        else none
  else none

end LangtonsAnt


