-- Prove2me | Definitions.hex_5c.hex_8c.Def_LangtonsAnt_CloseState
-- name    : LangtonsAnt_CloseState
-- status  : Definition
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:15:05.794784+00:00
-- url     : https://prove2.me/theorems/5c8cab4a-d7bf-56ae-a757-ada12351bb3c
-- title:
--   Langton's ant — CloseState definitions
-- statement:
--   Foundational Lean 4 definitions, data structures, typeclass instances, and immediate structural lemmas from module `LangtonsAnt/CloseState.lean` of the three-black-cells Langton's ant formalization.
--
--   **Scope.** Recursive single-state and box-tree closure combinators (`closeState`, `closeT`).
--
--   **Formalization Note.** Uploaded as an importable `Definitions` bundle (`Definitions.Def_LangtonsAnt_CloseState`) with zero `sorry` and zero `native_decide`.
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CloseState.lean

import Definitions.hex_86.hex_06.Def_LangtonsAnt_Kids
import Definitions.hex_c4.hex_f6.Def_LangtonsAnt_CoverLists

/-
Closing single states, and trees for boxes.

* `closeState f g` (and `closeStateW near g`, in which the walk over the near cells is an argument)
  walks along the run of a state from a time `t` on. It finds the highway of
  the state. Every cell on which the ant stands for the first time before `EXTRA` periods after
  the certificate gives a state with one more cell, which `f` has to close; the state of its run
  at the contact is that of the walk with the cell made black (`snap_run`), so the run is not
  begun again. The cells of the next period give boxes with one parameter, the number of periods
  of the final highway, which `g` has to close; a cell on which the ant has stood since the
  certificate gives none, since its family is that of the earlier visit.
  `closeState_sound`: if `f` closes states to the depth `r` and `g` closes boxes to the depth `r`,
  `closeState f g` closes states to the depth `r + 1`.
* `singleFrom` is the function for the depth 0: it finds the highway.
* `scratch f` runs a state from the start to the first time at which the ant stands on the first
  cell of its list, and gives it to `f`.
* `closeT` reads a tree for a box, as `coverT` of `CoverBox.lean` does; what it asks of a box
  without parameters and of a box that is the family of a line are arguments. `closeT_sound`: if
  these two establish a property of the members, the tree establishes it for the box.
-/

namespace LangtonsAnt

/-! ### The depth 0 -/

/-- The number of blocks after which the search for the highway of a state of a walk gives up. -/
def FUELS : Nat := 16000

/-- A single state, from a state of its run: search for its highway. -/
def singleFrom (c : CSt) : Bool := (findSparse FUELS c none 0).isSome

/-! ### The walk: the cells of the run, one by one -/

/-- `n` steps of the run of `ζ`. A cell on which the ant has not stood before gives the state with
that cell, which `f` is given with the state of its run at this time. -/
def walkNear (f : List Cell → CSt → Std.HashSet Cell → Bool) (ζ : List Cell) :
    Nat → CSt → Std.HashSet Cell → Bool
  | 0, _, _ => true
  | n + 1, c, seen =>
    (seen.contains c.pos || f (c.pos :: ζ) (c.withBlack c.pos) seen) &&
      walkNear f ζ n (cstep c) (seen.insert c.pos)

/-- The box of the states with one more cell on the final highway of `ζ`: the cell `q`, moved by
any number of periods of the drift `w`. -/
def farBox (ζ : List Cell) (w : Drift) (q : Cell) : Box :=
  (q, [w.vec]) :: ζ.map (fun x => (x, [⟨0, 0⟩]))

/-- `n` steps of the run of `ζ` on its final highway. A cell that is not in the set `win` gives
the box of the states with that cell, moved along the highway. -/
def walkFar (g : Box → Bool) (ζ : List Cell) (w : Drift) : Nat → CSt → Std.HashSet Cell → Bool
  | 0, _, _ => true
  | n + 1, c, win =>
    (win.contains c.pos || g (farBox ζ w c.pos)) && walkFar g ζ w n (cstep c) (win.insert c.pos)

/-! ### Closing a state -/

/-- What a walk along the run of `ζ` has to establish: every cell on which the ant stands for the
first time during the steps of the walk gives a state that is closed to the depth `r`. -/
def NearSound (r : Nat) (ζ : List Cell) (near : Nat → CSt → Std.HashSet Cell → Bool) : Prop :=
  ∀ (n : Nat) (c : CSt) (seen : Std.HashSet Cell) (t : Nat), near n c seen = true →
    c.abs = run t (ofCells ζ) →
    (∀ x, seen.contains x = true → ∃ s, s < t ∧ (run s (ofCells ζ)).pos = x) →
    ∀ t', t ≤ t' → t' < t + n →
      (∀ s, s < t' → (run s (ofCells ζ)).pos ≠ (run t' (ofCells ζ)).pos) →
      Closed r ((run t' (ofCells ζ)).pos :: ζ) (t' + 1)

/-- Close the state of `ζ` from the state `c` of its run on: the walk `near` for the states with
one more near cell, `g` for the boxes of the states with one more cell on the final highway. -/
def closeStateW (near : List Cell → Nat → CSt → Std.HashSet Cell → Bool) (g : Box → Bool)
    (ζ : List Cell) (c : CSt) (seen : Std.HashSet Cell) : Bool :=
  match findHighway FUEL 0 c none with
  | none => false
  | some (F, w) =>
    near ζ (P * (F + EXTRA) - 1) (cstep c) (seen.insert c.pos) &&
    walkFar g ζ w P (crun (P * EXTRA) (crunFast (P * F) c)).1
      (Std.HashSet.ofList (crun (P * EXTRA) (crunFast (P * F) c)).2)

/-- Close the state of `ζ`: `f` for the states with one more near cell. -/
def closeState (f : List Cell → CSt → Std.HashSet Cell → Bool) (g : Box → Bool) :
    List Cell → CSt → Std.HashSet Cell → Bool :=
  closeStateW (walkNear f) g

/-! ### A state, from its start -/

/-- Run the state of `ζ` to the first time at which its ant stands on `z`, and give it to `f`. -/
def findStart (f : List Cell → CSt → Std.HashSet Cell → Bool) (ζ : List Cell) (z : Cell) :
    Nat → CSt → Std.HashSet Cell → Bool
  | 0, _, _ => false
  | n + 1, c, seen => if c.pos = z then f ζ c seen else findStart f ζ z n (cstep c) (seen.insert c.pos)

/-- A single state, from its start: `fuel` bounds the time of its last contact. -/
def scratch (f : List Cell → CSt → Std.HashSet Cell → Bool) (fuel : Nat) (ζ : List Cell) : Bool :=
  match ζ with
  | [] => false
  | z :: _ => findStart f ζ z fuel (initC ζ) (Std.HashSet.ofList [])

/-! ### Trees -/

/-- The number of the parameters of a box: that of its first cell. -/
def kOf (B : Box) : Nat :=
  match B with
  | [] => 0
  | c :: _ => c.2.length

/-- The boxes `mk v, …, mk (v + cnt - 1)`, one after the other, with one list of numbers. -/
def slabsT (f : Box → List Int → Option (List Int)) (mk : Nat → Box) :
    Nat → Nat → List Int → Option (List Int)
  | 0, _, toks => some toks
  | cnt + 1, v, toks =>
    match f (mk v) toks with
    | none => none
    | some toks' => slabsT f mk cnt (v + 1) toks'

/-- Read a tree for the box `B` with `k` parameters from the list, and return the rest of the
list. A leaf `0 f` is a box without parameters, for which `single f` is asked; a leaf
`1 line uses` is a box that is the family of a line, for which `leaf` is asked; `2 j δ …` splits
the parameter `j` at `δ`, and `3 j p …` splits it into its classes modulo `p`. -/
def closeT (k : Nat) (single : Nat → List Cell → Bool) (leaf : Box → Line → List Use → Bool) :
    Nat → Box → List Int → Option (List Int)
  | 0, _, _ => none
  | fuel + 1, B, toks =>
    match toks with
    | [] => none
    | tag :: rest =>
      if tag = 0 then
        match rest with
        | [] => none
        | f :: rest' => if constB B && single f.toNat (B.map (·.1)) then some rest' else none
      else if tag = 1 then
        match readLine rest with
        | none => none
        | some (l, r) =>
          match readUses l.ds.length r with
          | none => none
          | some (us, rest') => if leafFits k B l us && leaf B l us then some rest' else none
      else if tag = 2 then
        match rest with
        | j :: δ :: rest' =>
          match slabsT (closeT k single leaf fuel) (fun v => boxSub j.toNat v 0 B) δ.toNat 0 rest' with
          | none => none
          | some rest'' => closeT k single leaf fuel (boxSub j.toNat δ.toNat 1 B) rest''
        | _ => none
      else if tag = 3 then
        match rest with
        | j :: p :: rest' =>
          if 0 < p.toNat then
            slabsT (closeT k single leaf fuel) (fun r => boxSub j.toNat r p.toNat B) p.toNat 0 rest'
          else none
        | _ => none
      else none

/-- The tree that `oracle` has for the box is accepted, and uses its list up. The function `leaf`
is given the number of the parameters of the box. -/
def closeBox (single : Nat → List Cell → Bool) (leaf : Nat → Box → Line → List Use → Bool)
    (oracle : Box → List Int) (B : Box) : Bool :=
  match closeT (kOf B) single (leaf (kOf B)) ((oracle B).length + 1) B (oracle B) with
  | some [] => true
  | _ => false

end LangtonsAnt


