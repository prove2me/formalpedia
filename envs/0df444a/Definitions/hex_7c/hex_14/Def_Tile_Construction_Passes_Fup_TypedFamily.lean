-- Prove2me | Definitions.hex_7c.hex_14.Def_Tile_Construction_Passes_Fup_TypedFamily
-- name    : Tile_Construction_Passes_Fup_TypedFamily
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T21:56:49.895852+00:00
-- url     : https://prove2.me/theorems/7c14ea7c-1ad0-4571-90cd-38f7c0715f42
-- title:
--   Tile.Construction.Passes.Fup.TypedFamily
-- statement:
--   The FUP stock from typed templates (cheap generator; draft, not imported by `Tile`).
--
--   Definition layer of module `Tile.Construction.Passes.Fup.TypedFamily` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/TypedFamily.lean

import Definitions.hex_be.hex_cf.Def_Tile_Construction_Passes_Fup_Base_grp
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.String.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.TypedFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State step written)

open Tile.Construction.Passes.Lift.Lft1Spelling (paritySpell bitSpell storeEdgeSpell GuidePort)

open Tile.Construction.Passes.Lift.Lift1J (Parity LL GLab relabel MoveL stationL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR GR MoveR TR LoR WR HR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab stL rtL idS)

/-- A label of the FUP stock: label `l` of pass `j` (`FUP.(j+1)`), FAN's launch at parity `p`, or
FAN's `ln 0` at parity `p` (`fanLn`, G4-b).  The last two are the labels of FAN's launch tile
(`fanRowT`), the receiver of `FUP.9`'s handoff: `fan p` is its `zm` (what `FUP.9`'s head exposes),
`fanLn p` its `xp`, a label no FUP tile carries (the two FAN-only codes of the literal stock, rows
`7884`/`7885`). -/
inductive FupLab
  | pass (j : Fin 9) (l : FLab)
  | fan (p : Parity)
  | fanLn (p : Parity)
  deriving DecidableEq

/-- The label the route of pass `j` at parity `p` launches: pass `j+1`'s LU input at the other
parity (`fup_stock.launch_of`), FAN's after pass `9`. -/
def nextLab (j : Fin 9) (p : Parity) : FupLab :=
  if h : j.val + 1 < 9 then .pass ⟨j.val + 1, h⟩ (.inl (.rdr p.flip idS (.lo false 3)))
  else .fan p.flip

/-- A pass-`0` typed label in pass `j`. -/
def passLab (j : Fin 9) : FLab → FupLab
  | .inr (p, _, .launch) => nextLab j p
  | l => .pass j l

/-- The six faces of a typed tile, in `TileRow` order. -/
def faces {α : Type} (t : PhysicalTile 3 α) : List (Option α) :=
    [t xm, t xp, t ym, t yp, t zm, t zp]

/-- A label that depends on the station's bit: transition-private, or the reader's branch-taken
`q`, `d`, `sa`. -/
def bitDep : FLab → Bool
  | .inl (.prv ..) => true
  | .inl (.rdr _ _ (.q _)) => true
  | .inl (.rdr _ _ (.d _)) => true
  | .inl (.rdr _ _ (.sa _)) => true
  | _ => false

/-- A tile with a bit-dependent label. -/
def tileBitDep (t : PhysicalTile 3 FLab) : Bool := (faces t).any fun o => o.any bitDep

/-- Station `b` of parity `p`, typed (positions dropped). -/
def stationTiles (p : Parity) (b : Bool) : List (PhysicalTile 3 FLab) :=
  (stationL p b b).map fun m => relabel (stL p b) m.2

/-- The distinct route tiles of parity `p`: tail, eastmost segment, next segment's lower path,
head. -/
def routeTiles (p : Parity) : List (PhysicalTile 3 FLab) :=
  (TR ++ LoR true ++ WR ++ LoR false ++ HR).map fun m => relabel (rtL p) m.2

/-- **The pass-`0` templates of parity `p`**, in the serial pass's first-occurrence order. -/
def templatesP (p : Parity) : List (List (Option FLab)) :=
  ((stationTiles p false ++ (stationTiles p true).filter tileBitDep) ++ routeTiles p).map faces

/-- **The pass-`0` templates**: parity `e`, then `o` (no tile compared with another). -/
def templates0 : List (List (Option FLab)) := templatesP .even ++ templatesP .odd

/-- **The FUP rows**: pass `j`'s rows are the templates in pass `j`. -/
def fupRows : List (List (Option FupLab)) :=
  (List.finRange 9).flatMap fun j => templates0.map fun r => r.map (Option.map (passLab j))

/-- **FAN's launch tile at parity `p`** (G4-b; the literal rows `7884`/`7885`,
`fanLaunchE`/`fanLaunchO`, `⟨0, 4537, 0, 0, 4575, 0⟩` and `⟨0, 4556, 0, 0, 4612, 0⟩`): FAN's launch
`fan p` on `zm`, FAN's `ln 0` (`fanLn p`) on `xp`, in `TileRow` face order. -/
def fanRowT (p : Parity) : List (Option FupLab) :=
    [none, some (.fanLn p), none, none, some (.fan p), none]

def stTok (p : Parity) (st : String) : String := paritySpell p ++ ":k" ++ st

def tup (p : Parity) (st : String) (b : Bool) : String :=
  paritySpell p ++ "," ++ stTok p st ++ "," ++ bitSpell b ++ "," ++ bitSpell (written idS b) ++
      "," ++
    stTok p st

def nb (raw : String) : String := "north[north17[base," ++ raw ++ "]]"

/-- The text after the `c43-r1-` root of a non-shear station label
(`Tile.Construction.Passes.Lift.Lft1Spelling`), state name `st`, reset token `key`. -/
def bodyL (st key : String) (p : Parity) (b : Bool) : LL → String
  | .lo _ n => nb ("lo[" ++ paritySpell p ++ "," ++ stTok p st ++ "," ++ toString n ++ "]")
  | .ln e => nb ("ln[" ++ paritySpell p ++ "," ++ stTok p st ++ "," ++ toString e.val ++ "]")
  | .bi => nb ("bi[" ++ paritySpell p ++ "," ++ stTok p st ++ "]")
  | .cp => nb ("cp[" ++ paritySpell p ++ "," ++ stTok p st ++ "]")
  | .branch b' => nb ("branch[" ++ paritySpell p ++ "," ++ stTok p st ++ "," ++ bitSpell b' ++ "]")
  | .q b' => nb ("q[" ++ paritySpell p ++ "," ++ stTok p st ++ "," ++ bitSpell b' ++ "]")
  | .d b' => nb ("d[" ++ paritySpell p ++ "," ++ stTok p st ++ "," ++ bitSpell b' ++ "]")
  | .sa b' => nb ("sa[" ++ paritySpell p ++ "," ++ stTok p st ++ "," ++ bitSpell b' ++ "]")
  | .store e => nb ("store[" ++ tup p st b ++ "," ++ storeEdgeSpell e ++ "]")
  | .northPath n => nb ("np[" ++ tup p st b ++ "," ++ toString n ++ "]")
  | .evenJog e => nb ("even-jog[" ++ tup p st b ++ "," ++ toString e.val ++ "]")
  | .evenDrop e => nb ("even-drop[" ++ tup p st b ++ "," ++ toString e.val ++ "]")
  | .oddRepair n => nb ("odd-repair[" ++ tup p st b ++ "," ++ toString n ++ "]")
  | .returnPath n => nb ("return[" ++ tup p st b ++ "," ++ toString n ++ "]")
  | .bridge k o => "north[north17[bridge," ++ tup p st b ++ "," ++ toString k.val ++ "," ++
      (if o then "out" else "in") ++ "]]"
  | .guide .entrance => "guide-in[" ++ paritySpell p ++ "," ++ st ++ "]"
  | .guide (.edge i) => "edge[guide," ++ paritySpell p ++ "," ++ st ++ "," ++ toString i.val ++ "]"
  | .guide .fork => "guide-fork[" ++ paritySpell p ++ "," ++ st ++ "]"
  | .reset => "reset-start[" ++ paritySpell p ++ "," ++ key ++ "]"
  | .shear _ _ => ""
  | .missing => ""

/-- `Tile.Construction.Passes.Lift.Lft1Route.routeLabel` after the root, key `key`. -/
def rl (key fam : String) (fields : List String) : String :=
  fam ++ "[" ++ String.intercalate "," fields ++ "]#" ++ key

def fm (first : Bool) : String := if first then "first" else "middle"

/-- The text after the root of a non-shear route label (`Tile.Construction.Passes.Lift.Lft1Route`),
key `key`. -/
def bodyR (key : String) (p : Parity) : LR → String
  | .resetStart => "reset-start[" ++ paritySpell p ++ "," ++ key ++ "]"
  | .tailEdge i => rl key "edge" ["tail", paritySpell p, toString i]
  | .tailFork => rl key "reset-tail-fork" [paritySpell p]
  | .lowerStart f => rl key "reset-lower" [paritySpell p, fm f]
  | .lowerEdge f i => rl key "edge" ["lower", paritySpell p, fm f, toString i]
  | .westIn => rl key "reset-west-in" [paritySpell p]
  | .westEdge i => rl key "edge" ["west", paritySpell p, toString i]
  | .westArrive => rl key "reset-arrive" [paritySpell p]
  | .upperStart => rl key "reset-upper" [paritySpell p]
  | .headEdge i => rl key "edge" ["head", paritySpell p, toString i]
  | .launch => ""
  | .shear _ _ => ""
  | .missing => ""

def stName (j : Fin 9) : String := "FUP." ++ toString (j.val + 1)

def keyName (j : Fin 9) : String := "FUP" ++ toString (j.val + 1)

/-- FAN{side}'s launch at parity `p`, after the root (`fup_stock.fan_launch`). -/
def fanBody (side : Fin 4) (p : Parity) : String :=
  nb ("lo[" ++ paritySpell p ++ "," ++ paritySpell p ++ ":kFAN" ++ toString side.val ++ ".14,3]")

/-- FAN's `ln 0` at parity `p`, after the root.  The pinned source tail (`FupSpellingData`, names
`4536` and `4555`) spells the FAN state `kFAN0.14` for every side; only the outer namespace is the
side's (`Tile.Construction.Passes.Fup.String.labelName side i = fupPrefix side ++ tailName i`). -/
def fanLnBody (p : Parity) : String :=
  nb ("ln[" ++ paritySpell p ++ "," ++ paritySpell p ++ ":kFAN0.14,0]")

end Tile.Construction.Passes.Fup.TypedFamily


