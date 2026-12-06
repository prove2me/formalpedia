-- Prove2me | Definitions.hex_76.hex_52.Def_Tile_Construction_Select_Base
-- name    : Tile_Construction_Select_Base
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:41:55.755804+00:00
-- url     : https://prove2.me/theorems/76529114-c84a-46d4-ae42-415f2ff23c7e
-- title:
--   Tile.Construction.Select.Base
-- statement:
--   Symbolic station stocks: route checks once per shape, not once per row.
--
--   Definition layer of module `Tile.Construction.Select.Base` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/Base.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_74.hex_0e.Def_Tile_Construction_Passes_Choice
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

/-- A label: its class and the values of its row parameters. -/
abbrev Label := ℕ × List ℕ

/-- A physical tile type over `Label`. -/
abbrev PTile := PhysicalTile 3 Label

/-- Every glue has strength one (temperature-one physics). -/
def physics : GluePhysics Label where strength := fun _ => 1

def xm : Direction 3 := ⟨0, .negative⟩

def xp : Direction 3 := ⟨0, .positive⟩

def ym : Direction 3 := ⟨1, .negative⟩

def yp : Direction 3 := ⟨1, .positive⟩

def zm : Direction 3 := ⟨2, .negative⟩

def zp : Direction 3 := ⟨2, .positive⟩

/-- The cell `(x, y, z)`. -/
def pos (x y z : ℤ) : Position 3 := ![x, y, z]

/-- A tile from its six faces in the order `xm xp ym yp zm zp`. -/
def mk (a b c d e f : GluePort Label) : PTile := fun q =>
  if q = xm then a else if q = xp then b else
  if q = ym then c else if q = yp then d else
  if q = zm then e else f

/-- The direction from a cell to an adjacent cell (`xp` if not adjacent). -/
def routeDirection (current next : Position 3) : Direction 3 :=
  ((directions 3).find? fun d => decide (nbr current d = next)).getD xp

/-- A row parameter a label value may be: the source state, the target state,
or the reset key of the target state. -/
inductive Sel
  | s
  | t
  | key
  deriving DecidableEq, Repr

/-- A symbolic face: blank, or a class with the row parameters filling its
values. -/
abbrev Face := Option (ℕ × List Sel)

/-- A tile type with symbolic faces. -/
structure Kind where
  fxm : Face
  fxp : Face
  fym : Face
  fyp : Face
  fzm : Face
  fzp : Face
  deriving DecidableEq, Repr

/-- The symbolic face of a kind in a direction. -/
def Kind.face (κ : Kind) (q : Direction 3) : Face :=
  if q = xm then κ.fxm else if q = xp then κ.fxp else
  if q = ym then κ.fym else if q = yp then κ.fyp else
  if q = zm then κ.fzm else κ.fzp

/-- All selectors a kind reads. -/
def Kind.sels (κ : Kind) : List Sel :=
  [κ.fxm, κ.fxp, κ.fym, κ.fyp, κ.fzm, κ.fzp].flatMap fun f =>
    match f with
    | none => []
    | some x => x.2

theorem Kind.sels_of_face (κ : Kind) (q : Direction 3) (c : ℕ) (A : List Sel)
    (h : κ.face q = some (c, A)) : ∀ x ∈ A, x ∈ κ.sels := by
  intro x hx
  unfold Kind.face at h
  unfold Kind.sels
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  split_ifs at h
  all_goals
    first
    | exact ⟨_, Or.inl rfl, by rw [h]; exact hx⟩
    | exact ⟨_, Or.inr (Or.inl rfl), by rw [h]; exact hx⟩
    | exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by rw [h]; exact hx⟩
    | exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by rw [h]; exact hx⟩
    | exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by rw [h]; exact hx⟩
    | exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by rw [h]; exact hx⟩

/-- The class of a kind's face in a direction. -/
def Kind.classAt (κ : Kind) (q : Direction 3) : Option ℕ := (κ.face q).map Prod.fst

/-- One transition row of the machine: source, read bit, written bit, target. -/
structure Row where
  s : ℕ
  b : Bool
  bp : Bool
  t : ℕ
  deriving DecidableEq, Repr

/-- The value of a selector at a row. -/
def evalSel (keyOf : ℕ → ℕ) (r : Row) : Sel → ℕ
  | .s => r.s
  | .t => r.t
  | .key => keyOf r.t

/-- Where a slot is entered: an ordinary serial step, or the choice cell
(the first cell whose tile depends on the chosen option). -/
inductive Mode
  | plain
  | choice
  deriving DecidableEq, Repr

/-- A zero-origin cell of a shape with its kind and entry mode. -/
abbrev Slot := Position 3 × Kind × Mode

/-- A class site: shape `(b, bp)`, direction, kind and mode of a slot face
carrying the class. -/
abbrev Site := Bool × Bool × Direction 3 × Kind × Mode

/-- The finite data of a symbolic station stock (generated). -/
structure Data where
  /-- number of machine states (`0, …, n-1`) -/
  n : ℕ
  /-- reset-key id of each state (index = state) -/
  keyTable : List ℕ
  /-- options `(written bit, target)` of each `(state, read bit)`, index `2s + b` -/
  optTable : List (List (Bool × ℕ))
  /-- the four shapes -/
  slots : Bool → Bool → List Slot
  /-- the launch kind `LU` (first slot of every shape) -/
  luKind : Kind
  /-- the kind of the choice slot of each shape -/
  choiceKind : Bool → Bool → Kind
  /-- the non-station tiles of the stock: handoff heads and guard -/
  extras : List PTile
  /-- the handoff head of a live reset key -/
  head : ℕ → PTile
  /-- the live reset keys (ALIGN, OUT, PACE, bterm) -/
  liveKeys : List ℕ
  /-- the class of launch labels (fork `+z`, `LU` `-z`) -/
  launchClass : ℕ
  /-- the class of reset-start labels (fork `+y`, head `-y`) -/
  resetClass : ℕ
  /-- all classes of the stock are `< nClasses` -/
  nClasses : ℕ
  /-- class sites, index = class -/
  sites : List (List Site)
  /-- directions at which some extra tile carries the class, index = class -/
  extraSites : List (List (Direction 3))

namespace Data

variable (D : Data)

def keyOf (t : ℕ) : ℕ := D.keyTable.getD t 0

def opts (s : ℕ) (b : Bool) : List (Bool × ℕ) := D.optTable.getD (2 * s + b.toNat) []

def sitesOf (c : ℕ) : List Site := D.sites.getD c []

def extraDirs (c : ℕ) : List (Direction 3) := D.extraSites.getD c []

/-- A kind evaluated at a row. -/
def tile (κ : Kind) (r : Row) : PTile := fun q =>
  (κ.face q).map fun f => (f.1, f.2.map (evalSel D.keyOf r))

/-- All transition rows. -/
def rows : List Row :=
  (List.range D.n).flatMap fun s => [false, true].flatMap fun b =>
    (D.opts s b).map fun o => ⟨s, b, o.1, o.2⟩

/-- The tiles of the station of a row. -/
def stationTiles (r : Row) : List PTile :=
  (D.slots r.b r.bp).map fun x => D.tile x.2.1 r

/-- **The stock**: every shape tile at every row, and the extras. -/
def stock : Finset PTile :=
  ((D.rows.flatMap D.stationTiles) ++ D.extras).toFinset

/-- The other tiles of a system carry no stock class, except launch labels on
`+z` faces. -/
def Foreign (S : System 3 Label) : Prop :=
  ∀ v ∈ S.tileSet, v ∈ D.stock ∨
    ∀ q L, v q = some L → L.1 < D.nClasses → q = zp ∧ L.1 = D.launchClass

/-- The class sites are complete and every class is below `nClasses`. -/
structure Complete : Prop where
  slots : ∀ b bp, ∀ x ∈ D.slots b bp, ∀ q c, x.2.1.classAt q = some c →
    c < D.nClasses ∧ ((b, bp, q, x.2.1, x.2.2) : Site) ∈ D.sitesOf c
  extras : ∀ v ∈ D.extras, ∀ q L, v q = some L → L.1 < D.nClasses ∧ q ∈ D.extraDirs L.1

/-- The executable form of `Complete`. -/
def completeB : Bool :=
  ([(false, false), (false, true), (true, false), (true, true)] : List (Bool × Bool)).all
    (fun bb => (D.slots bb.1 bb.2).all fun x => (directions 3).all fun q =>
      match x.2.1.classAt q with
      | none => true
      | some c => decide (c < D.nClasses) &&
          decide (((bb.1, bb.2, q, x.2.1, x.2.2) : Site) ∈ D.sitesOf c)) &&
  D.extras.all fun v => (directions 3).all fun q =>
    match v q with
    | none => true
    | some L => decide (L.1 < D.nClasses) && decide (q ∈ D.extraDirs L.1)

theorem tile_apply (κ : Kind) (r : Row) (q : Direction 3) :
    D.tile κ r q = (κ.face q).map fun f => (f.1, f.2.map (evalSel D.keyOf r)) := rfl

theorem mem_rows (r : Row) : r ∈ D.rows ↔ r.s < D.n ∧ (r.bp, r.t) ∈ D.opts r.s r.b := by
  obtain ⟨s, b, bp, t⟩ := r
  simp only [rows, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨s', hs', b', hb', o, ho, heq⟩
    simp only [Row.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    exact ⟨hs', ho⟩
  · rintro ⟨hs, ho⟩
    refine ⟨s, hs, b, by cases b <;> simp, (bp, t), ho, rfl⟩

theorem mem_stock (v : PTile) : v ∈ D.stock ↔
    (∃ r ∈ D.rows, ∃ x ∈ D.slots r.b r.bp, v = D.tile x.2.1 r) ∨ v ∈ D.extras := by
  simp only [stock, List.mem_toFinset, List.mem_append, List.mem_flatMap, stationTiles,
    List.mem_map]
  constructor
  · rintro (⟨r, hr, x, hx, rfl⟩ | h)
    · exact Or.inl ⟨r, hr, x, hx, rfl⟩
    · exact Or.inr h
  · rintro (⟨r, hr, x, hx, rfl⟩ | h)
    · exact Or.inl ⟨r, hr, x, hx, rfl⟩
    · exact Or.inr h

theorem tile_mem_stock (r : Row) (hr : r ∈ D.rows) (x : Slot) (hx : x ∈ D.slots r.b r.bp) :
    D.tile x.2.1 r ∈ D.stock :=
  (D.mem_stock _).2 (Or.inl ⟨r, hr, x, hx, rfl⟩)

/-- Two rows agreeing on every selector a kind reads give the same tile. -/
theorem tile_congr (κ : Kind) (r r' : Row)
    (h : ∀ x ∈ κ.sels, evalSel D.keyOf r' x = evalSel D.keyOf r x) :
    D.tile κ r' = D.tile κ r := by
  funext q
  rw [tile_apply, tile_apply]
  cases hf : κ.face q with
  | none => rfl
  | some f =>
      obtain ⟨c, A⟩ := f
      simp only [Option.map_some]
      exact congrArg (fun l => some (c, l))
        (List.map_congr_left fun x hx => h x (κ.sels_of_face q c A hf x hx))

/-- The selectors of `κ` are determined by the values of `A` (`key` by `t`). -/
def closedB (κ : Kind) (A : List Sel) : Bool :=
  κ.sels.all fun x => decide (x ∈ A) || (decide (x = Sel.key) && decide (Sel.t ∈ A))

theorem closedB_sound (κ : Kind) (A : List Sel) (hc : closedB κ A = true) (r r' : Row)
    (hA : A.map (evalSel D.keyOf r') = A.map (evalSel D.keyOf r)) :
    D.tile κ r' = D.tile κ r := by
  have hpt : ∀ x ∈ A, evalSel D.keyOf r' x = evalSel D.keyOf r x :=
    fun x hx => (List.map_inj_left.mp hA) x hx
  apply D.tile_congr
  intro x hx
  have h := List.all_eq_true.mp hc x hx
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨rfl, ht⟩
  · exact hpt x h
  · have := hpt Sel.t ht
    simp only [evalSel] at this ⊢
    rw [this]

end Data

/-- The exact port index of a system: its fibres are the real fibres. -/
def selIndex (S : System 3 Label) : PortIndex 3 Label where
  keys := S.tileSet.biUnion fun t => (Finset.univ : Finset (Direction 3)).image fun q => (q, t q)
  fiber := fun key => S.tileSet.filter fun t => t key.1 = key.2

namespace Data

variable (D : Data)

/-- The face of `κ` at `o` is received by `κ'` alone, with the same selectors,
and `κ'` reads nothing more. -/
def uniqueB (o : Direction 3) (κ κ' : Kind) : Bool :=
  match κ.face o with
  | none => false
  | some (c, A) =>
      decide (c < D.nClasses) && !(decide (o.opposite = zp) && decide (c = D.launchClass)) &&
      decide (κ'.face o.opposite = some (c, A)) &&
      (D.sitesOf c).all (fun z => !(decide (z.2.2.1 = o.opposite)) || decide (z.2.2.2.1 = κ')) &&
      !(decide (o.opposite ∈ D.extraDirs c)) &&
      closedB κ' A

/-- **The options of a source are told apart by the written bit**: for every
`(s, b)` the written bits of the options are distinct.  Then a row is
determined by its source, read bit and written bit. -/
def OptsFun : Prop := ∀ s b, ((D.opts s b).map Prod.fst).Nodup

/-- The face of `κ` at `o` carries the source (`Sel.s`) and is received, among
all shape tiles, only by slots of the shape `(b, bp)` of kind `κ'`, with the
same selectors; `κ'` may read more (the target), which the row determines. -/
def uniqueRowB (b bp : Bool) (o : Direction 3) (κ κ' : Kind) : Bool :=
  match κ.face o with
  | none => false
  | some (c, A) =>
      decide (c < D.nClasses) && !(decide (o.opposite = zp) && decide (c = D.launchClass)) &&
      decide (κ'.face o.opposite = some (c, A)) && decide (Sel.s ∈ A) &&
      (D.sitesOf c).all (fun z => !(decide (z.2.2.1 = o.opposite)) ||
        (decide (z.1 = b) && decide (z.2.1 = bp) && decide (z.2.2.2.1 = κ'))) &&
      !(decide (o.opposite ∈ D.extraDirs c))

/-- No stock tile receives the face of `κ` at `d`. -/
def emptyB (d : Direction 3) (κ : Kind) : Bool :=
  match κ.face d with
  | none => true
  | some (c, _) =>
      decide (c < D.nClasses) && !(decide (d.opposite = zp) && decide (c = D.launchClass)) &&
      (D.sitesOf c).all (fun z => !(decide (z.2.2.1 = d.opposite))) &&
      !(decide (d.opposite ∈ D.extraDirs c))

/-- Every face other than `o` looks at an occupied cell or has no receiver. -/
def othersB (occ : List (Position 3)) (p : Position 3) (κ : Kind) (o : Direction 3) : Bool :=
  (directions 3).all fun d => decide (d = o) || decide (nbr p d ∈ occ) || D.emptyB d κ

/-- The face `(c, [s])` of `κ` at `o` is received exactly by the choice-slot
kinds of read bit `b`. -/
def choiceB (b : Bool) (o : Direction 3) (κ : Kind) : Bool :=
  match κ.face o with
  | none => false
  | some (c, A) =>
      decide (A = [Sel.s]) && decide (c < D.nClasses) &&
      !(decide (o.opposite = zp) && decide (c = D.launchClass)) &&
      (D.sitesOf c).all (fun z => !(decide (z.2.2.1 = o.opposite)) ||
        (decide (z.1 = b) && decide (z.2.2.2.1 = D.choiceKind z.1 z.2.1))) &&
      !(decide (o.opposite ∈ D.extraDirs c)) &&
      decide ((D.choiceKind b false).face o.opposite = some (c, [Sel.s])) &&
      decide ((D.choiceKind b true).face o.opposite = some (c, [Sel.s]))

/-- The tiles offered at the choice cell of source `s` reading `b`: one per
option. -/
def choiceTiles (s : ℕ) (b : Bool) : Finset PTile :=
  ((D.opts s b).map fun o => D.tile (D.choiceKind b o.1) ⟨s, b, o.1, o.2⟩).toFinset

/-- The launch tile `LU` of state `s`. -/
def luTile (s : ℕ) : PTile := D.tile D.luKind ⟨s, false, false, 0⟩

/-- The fork's `+z` launch face `(launch, [t])` is received exactly by the
launch kind, whose labels read only the source state. -/
def exitLUB (κ : Kind) : Bool :=
  decide (κ.face zp = some (D.launchClass, [Sel.t])) && decide (D.launchClass < D.nClasses) &&
  (D.sitesOf D.launchClass).all (fun z => !(decide (z.2.2.1 = zm)) ||
      decide (z.2.2.2.1 = D.luKind)) &&
  !(decide (zm ∈ D.extraDirs D.launchClass)) &&
  decide (D.luKind.face zm = some (D.launchClass, [Sel.s])) &&
  closedB D.luKind [Sel.s]

/-- The fork's `+y` reset face `(reset, [key])` is received by no shape tile, and
for every live key exactly by that key's head among the extras. -/
def exitHeadB (κ : Kind) : Bool :=
  decide (κ.face yp = some (D.resetClass, [Sel.key])) && decide (D.resetClass < D.nClasses) &&
  (D.sitesOf D.resetClass).all (fun z => !(decide (z.2.2.1 = ym))) &&
  D.liveKeys.all fun k =>
    decide ((D.extras.filter fun v => decide (v ym = some (D.resetClass, [k]))) = [D.head k])

/-- The route entry of a slot at a row; the choice slot carries the declared
alternative. -/
def slotEntry (r : Row) (alt : Option PTile) (x : Slot) : Entry 3 Label :=
  ((x.1, D.tile x.2.1 r), if x.2.2 = Mode.choice then alt else none)

/-- The exit of a station: the next station's launch (`final = false`) or the
handoff head of the reset key (`final = true`), next to the fork at `p`. -/
def exitMove (final : Bool) (p : Position 3) (r : Row) : PhysicalMove 3 Label :=
  if final then (nbr p yp, D.head (D.keyOf r.t)) else (nbr p zp, D.luTile r.t)

/-- **The route check of a shape** from an occupied list: every step is a
unique-receiver step or (into the choice slot) a choice step, every other
face is blocked or unreceived, and the last slot's exit is the launch or the
head. -/
def routeB (b bp final : Bool) : List (Position 3) → List Slot → Bool
  | _, [] => false
  | occ, [x] =>
      let o := if final then yp else zp
      decide (nbr x.1 o ∉ occ) &&
      (if final then D.exitHeadB x.2.1 else D.exitLUB x.2.1) &&
      D.othersB occ x.1 x.2.1 o
  | occ, x :: y :: rest =>
      let o := routeDirection x.1 y.1
      decide (nbr x.1 o = y.1) && decide (y.1 ∉ occ) &&
      (match y.2.2 with
        | Mode.plain => D.uniqueB o x.2.1 y.2.1 || D.uniqueRowB b bp o x.2.1 y.2.1
        | Mode.choice => D.choiceB b o x.2.1) &&
      D.othersB occ x.1 x.2.1 o &&
      routeB b bp final (x.1 :: occ) (y :: rest)

end Data

end Tile.Construction.Select.Select


