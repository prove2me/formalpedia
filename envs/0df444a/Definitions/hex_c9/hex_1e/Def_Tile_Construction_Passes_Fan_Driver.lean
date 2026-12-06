-- Prove2me | Definitions.hex_c9.hex_1e.Def_Tile_Construction_Passes_Fan_Driver
-- name    : Tile_Construction_Passes_Fan_Driver
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:27:30.831797+00:00
-- url     : https://prove2.me/theorems/c91e1942-0ac8-4529-b622-4e554fb3e9c1
-- title:
--   Tile.Construction.Passes.Fan.Driver
-- statement:
--   # Source geometry consumed by the pass driver -/.
--
--   Definition layer of module `Tile.Construction.Passes.Fan.Driver` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/Driver.lean

import Definitions.hex_45.hex_54.Def_Tile_Construction_Select_Fits_grp
import Definitions.hex_e6.hex_b3.Def_Tile_Construction_Passes_Driver
import Definitions.hex_b3.hex_39.Def_Tile_Construction_Passes_Tdn_Route_grp
import Aesop.Search.Queue
import Init.Core
import Init.Prelude
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz
import Std.Data.String.ToNat

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Driver

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Driver

def resetHeadTile (p : Parity) : PhysicalTile 3 Label :=
  roleTile p (.tail ⟨0, by decide⟩)

def readGuard (b : Bool) : Position 3 :=
  if b then pos 2 0 0 else pos 2 2 0

def fanDriver (p : Parity) : Driver 3 Label where
  State := Tile.Construction.Passes.Fan.Core.State
  step := nextState
  shift := pos (-32) 0 0
  template := stationPiece p
  first := fun s _ => (pos (-1) 1 1, readerTile p s false .lu)
  exit := fun s b final =>
    if final then (pos 31 2 0, resetHeadTile p)
    else (pos 31 1 1, readerTile p (nextState s b) false .lu)
  carried := fun s b final =>
    {readGuard b} ∪
      (if final then {pos 31 1 1}
       else if nextState s b = .done then {pos 31 2 0} else ∅)
  parent := fun _ _ _ => {pos (-1) 1 0}
  live := fun s b => decide (nextState s b = .done)

end Tile.Construction.Passes.Fan.Driver

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralWord

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Select.Select (encF)

open Tile.Construction.Select.SiteIndex (bits bits_nil bits_cons bits_append)

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

def fanInit : State := .header

/-- **FAN on a row**: the triples written (bays `0`, `1`, `3`) and the state
left after reading `w` from `s`. -/
def fanRun : State → List Bool → List (Bool × Bool × Bool) × State
  | s, [] => ([], s)
  | s, b :: w => (output s b :: (fanRun (nextState s b) w).1, (fanRun (nextState s b) w).2)

theorem fanRun_append (s : State) (u v : List Bool) :
    fanRun s (u ++ v) =
      ((fanRun s u).1 ++ (fanRun (fanRun s u).2 v).1, (fanRun (fanRun s u).2 v).2) := by
  induction u generalizing s with
  | nil => rfl
  | cons b u ih => simp [fanRun, ih]

/-- A bit copied to the three bays. -/
def cp (b : Bool) : Bool × Bool × Bool := (b, b, b)

/-- The bit of bay index `k` (bays `0`, `1`, `3`) in a written triple. -/
def bayBit (k : Fin 3) (x : Bool × Bool × Bool) : Bool :=
  if k.val = 0 then x.1 else if k.val = 1 then x.2.1 else x.2.2

theorem bayBit_cp (k : Fin 3) (b : Bool) : bayBit k (cp b) = b := by
  unfold bayBit cp; split_ifs <;> rfl

/-- **The `D` digits of chain `0`, `1`, `3`** (bay index `k = 0, 1, 2`). -/
def chainDigits (k : Fin 3) : Bool × Bool :=
  if k.val = 0 then (false, false) else if k.val = 1 then (false, true) else (true, true)

/-- The chain of bay index `k`. -/
def chainId (k : Fin 3) : ℕ := if k.val = 0 then 0 else if k.val = 1 then 1 else 3

theorem digVal_chainDigits (k : Fin 3) : digVal (chainDigits k) = chainId k := by
  fin_cases k <;> rfl

/-- The body state `(sym, 0, 1)`: at a symbol boundary, no `E` prefix pending. -/
def bodyState : State := .symbol 0 true

/-- **Every symbol but `E` is copied**, returning to the body state. -/
theorem block_copy (x : Sym) (hx : x ≠ Sym.E) :
    fanRun bodyState (encF x) = ((encF x).map cp, bodyState) := by
  cases x with
  | E => exact absurd rfl hx
  | D a => cases a <;> rfl
  | cnt b a => cases b <;> cases a <;> rfl
  | S a => cases a <;> rfl
  | B a b => cases a <;> cases b <;> rfl
  | SEG a => cases a <;> rfl
  | flag m e t => cases m <;> cases e <;> cases t <;> rfl
  | P a => cases a <;> rfl

/-- **`E` is copied and ends the scan** (the semantic done state). -/
theorem block_E : fanRun bodyState (encF Sym.E) = ((encF Sym.E).map cp, .done) := by
  rfl

theorem run_copy : ∀ l : List Sym, Sym.E ∉ l → fanRun bodyState (bits l) =
    ((bits l).map cp, bodyState)
  | [], _ => rfl
  | x :: l, h => by
      have hx : x ≠ Sym.E := by rintro rfl; exact h (by simp)
      have hl : Sym.E ∉ l := fun hl => h (by simp [hl])
      rw [bits_cons, fanRun_append, block_copy x hx]
      simp only [run_copy l hl, List.map_append]

theorem run_tail (l : List Sym) (h : Sym.E ∉ l) :
    fanRun bodyState (bits (l ++ [Sym.E])) = ((bits (l ++ [Sym.E])).map cp, .done) := by
  rw [bits_append, fanRun_append, run_copy l h]
  simp only [bits_cons, bits_nil, List.append_nil, block_E, List.map_append]

/-- **The header and the two `D` symbols**: from `hdr`, reading `1 · D x · D y`
ends in the body state. -/
theorem head_state : ∀ x y : Bool,
    (fanRun fanInit (true :: (encF (Sym.D x) ++ encF (Sym.D y)))).2 = bodyState := by
  intro x y
  cases x <;> cases y <;> rfl

/-- **The header and the two `D` symbols, per bay**: bay `k` receives
`1 · D d₀ · D d₁` with `(d₀, d₁) = chainDigits k`, whatever the input digits. -/
theorem head_bays : ∀ (x y : Bool) (k : Fin 3),
    (fanRun fanInit (true :: (encF (Sym.D x) ++ encF (Sym.D y)))).1.map (bayBit k) =
      true :: (encF (Sym.D (chainDigits k).1) ++ encF (Sym.D (chainDigits k).2)) := by
  intro x y k
  fin_cases k <;> cases x <;> cases y <;> rfl

/-- The part of a rendered word between the two `D` symbols and the final `E`. -/
def midOf (c : Content) (mk : Marks) : List Sym :=
  cbSyms mk.sstar 0 c.cb ++ [Sym.S false] ++
    (Sym.B (decide (mk.bstar = some 0)) (decide (mk.bdag = some 0)) :: recsFrom c mk 1 c.n) ++
      (Sym.S false :: (c.probe.map Sym.P ++ [Sym.S false]))

theorem render_split (c : Content) (mk : Marks) :
    render c mk = Sym.D c.dig.1 :: Sym.D c.dig.2 :: (midOf c mk ++ [Sym.E]) := by
  simp [render, preSyms, postSyms, midOf]

theorem recsFrom_dig (c : Content) (mk : Marks) (d : Bool × Bool) (k : ℕ) :
    ∀ r, recsFrom { c with dig := d } mk r k = recsFrom c mk r k := by
  induction k with
  | zero => intro r; simp [recsFrom]
  | succ k ih => intro r; simp [recsFrom, recSyms, segsOf, segSyms, ih]

theorem midOf_dig (c : Content) (mk : Marks) (d : Bool × Bool) :
    midOf { c with dig := d } mk = midOf c mk := by
  simp only [midOf, recsFrom_dig]

theorem cbSyms_noE (ss : Option ℕ) (cb : List (List (Bool × Bool))) :
    ∀ i, Sym.E ∉ cbSyms ss i cb := by
  induction cb with
  | nil => intro i; simp [cbSyms]
  | cons c cs ih => intro i; simp [cbSyms, ih]

theorem flagSyms_noE (L : Bool) (em t : Option ℕ) (ms : List Mark) :
    ∀ i, Sym.E ∉ flagSyms L em t i ms := by
  induction ms with
  | nil => intro i; simp [flagSyms]
  | cons m ms ih => intro i; simp [flagSyms, ih]

theorem recsFrom_noE (c : Content) (mk : Marks) (k : ℕ) : ∀ r, Sym.E ∉ recsFrom c mk r k := by
  induction k with
  | zero => intro r; simp [recsFrom]
  | succ k ih => intro r; simp [recsFrom, recSyms, segsOf, segSyms, flagSyms_noE, ih]

theorem midOf_noE (c : Content) (mk : Marks) : Sym.E ∉ midOf c mk := by
  simp [midOf, cbSyms_noE, recsFrom_noE]

theorem row_split (c : Content) (mk : Marks) :
    true :: bits (render c mk) =
      true :: (encF (Sym.D c.dig.1) ++ encF (Sym.D c.dig.2)) ++ bits (midOf c mk ++ [Sym.E]) := by
  rw [render_split, bits_cons, bits_cons]
  simp

/-- **The word effect of FAN.**  On the row `1 · bits (render c mk)` of any
carried word, FAN ends in the semantic done state (so the row's last station is live and
the release runs), and the row written to bay index `k` (chain
`chainId k = 0, 1, 3`) is `1 · bits (render { c with dig := chainDigits k } mk)`:
the same content and marks, with the `D` digits of that chain. -/
theorem fan_word (c : Content) (mk : Marks) :
    (fanRun fanInit (true :: bits (render c mk))).2 = .done ∧
      ∀ k : Fin 3, (fanRun fanInit (true :: bits (render c mk))).1.map (bayBit k) =
        true :: bits (render { c with dig := chainDigits k } mk) := by
  have ht := run_tail (midOf c mk) (midOf_noE c mk)
  rw [row_split, fanRun_append, head_state]
  refine ⟨by simp only [ht], fun k => ?_⟩
  rw [row_split]
  have hid : (bayBit k ∘ cp) = id := funext (bayBit_cp k)
  simp only [ht, List.map_append, head_bays, List.map_map, hid, List.map_id, midOf_dig]

end Tile.Construction.Passes.Fan.StructuralWord


