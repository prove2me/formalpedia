-- Prove2me | Definitions.hex_26.hex_73.Def_Tile_Construction_Family_SelectKeyedRoute
-- name    : Tile_Construction_Family_SelectKeyedRoute
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:20:51.010585+00:00
-- url     : https://prove2.me/theorems/26731111-bc9c-4e21-921a-0a812016dd33
-- title:
--   Tile.Construction.Family.SelectKeyedRoute
-- statement:
--   Source-primary CBP keyed-return supplement.
--
--   Definition layer of module `Tile.Construction.Family.SelectKeyedRoute` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/SelectKeyedRoute.lean

import Definitions.hex_09.hex_d8.Def_Tile_Construction_Family_SeedFrozenRoots_grp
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
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Family.SelectKeyedRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

abbrev xp : Direction 3 := ⟨0, .positive⟩

abbrev xm : Direction 3 := ⟨0, .negative⟩

abbrev yp : Direction 3 := ⟨1, .positive⟩

abbrev ym : Direction 3 := ⟨1, .negative⟩

abbrev zp : Direction 3 := ⟨2, .positive⟩

abbrev zm : Direction 3 := ⟨2, .negative⟩

set_option backward.isDefEq.respectTransparency false in
/-- The four live consumer keys in `cbp_stock.LIVE_KEYS`. -/
inductive Key | align | pace | fup | bterm
  deriving DecidableEq, Fintype

set_option backward.isDefEq.respectTransparency false in
/-- Lower return geometry differs at the last station. -/
inductive Phase | first | middle
  deriving DecidableEq, Fintype

/-- Source cells after deleting precisely the already installed tail cell zero. -/
inductive Role
  | tailRest (i : Fin 12) | tailFork
  | lower (phase : Phase) (i : Fin 47)
  | west (i : Fin 30) | middleFork | head (i : Fin 51)
  deriving DecidableEq, Fintype

/-- Parity and key affect spelling; role determines geometry. -/
structure Index where
  parity : Bool
  key : Key
  role : Role
  deriving DecidableEq, Fintype

/-- Source edge names and fork/consumer interfaces; no reset-start port remains. -/
inductive Port
  | tailEdge (i : Fin 12) | tailFork | resetLower (phase : Phase)
  | lowerEdge (phase : Phase) (i : Fin 46)
  | resetWestIn | westEdge (i : Fin 29) | resetArrive | resetUpper
  | headEdge (i : Fin 50) | launch
  deriving DecidableEq, Fintype

/-- Tail's five upward, one eastward and six northward internal steps. -/
def tailStep (i : Fin 12) : Direction 3 :=
  if i.val < 5 then zp else if i.val < 6 then xp else yp

/-- Lower polyline steps, including the distinct first/middle cap detours. -/
def lowerStep (phase : Phase) (i : Fin 46) : Direction 3 :=
  if i.val < 1 then yp else if i.val < 2 then xm else if i.val < 7 then zp
  else match phase with
  | .first =>
    if i.val < 16 then yp else if i.val < 24 then zm
    else if i.val < 26 then xp else if i.val < 28 then zm
    else if i.val < 30 then xm else if i.val < 40 then ym else zp
  | .middle =>
    if i.val < 17 then yp else if i.val < 26 then zm
    else if i.val < 27 then xp else if i.val < 28 then zm
    else if i.val < 29 then xm else if i.val < 40 then ym else zp

/-- Head returns to the consumer after the elevated westward detour. -/
def headStep (i : Fin 50) : Direction 3 :=
  if i.val < 2 then xm else if i.val < 7 then zp else if i.val < 23 then yp
  else if i.val < 30 then zm else if i.val < 31 then yp
  else if i.val < 35 then xp else if i.val < 40 then zm
  else if i.val < 42 then xm else if i.val < 49 then ym else zp

/-- Reverse of the preceding edge, or the source's initial interface. -/
def incoming {n : ℕ} (step : Fin n → Direction 3) (edge : Fin n → Port)
    (first : Direction 3 × Port) (i : Fin (n + 1)) : Direction 3 × Port :=
  if h : i.val = 0 then first
  else let e : Fin n := ⟨i.val - 1, by omega⟩
       ((step e).opposite, edge e)

/-- Forward edge or final interface of a source path cell. -/
def outgoing {n : ℕ} (step : Fin n → Direction 3) (edge : Fin n → Port)
    (last : Direction 3 × Port) (i : Fin (n + 1)) : Direction 3 × Port :=
  if h : i.val < n then (step ⟨i.val, h⟩, edge ⟨i.val, h⟩) else last

/-- Two-face serial source constructor; the source paths have distinct faces. -/
def serial (a b : Direction 3 × Port) : PhysicalTile 3 Port :=
  fun d => if d = a.1 then some a.2 else if d = b.1 then some b.2 else none

/-- The exact tail, forks, lower, west, and head face constructors. -/
def sourceFaces : Role → PhysicalTile 3 Port
  | .tailRest i => serial ((tailStep i).opposite, .tailEdge i)
      (outgoing tailStep Port.tailEdge (xm, .tailFork) i.succ)
  | .tailFork => fun d => if d = xp then some .tailFork
      else if d = zm then some (.resetLower .first)
      else if d = zp then some .resetUpper else none
  | .lower ph i => serial (incoming (lowerStep ph) (Port.lowerEdge ph)
      (zp, .resetLower ph) i)
      (outgoing (lowerStep ph) (Port.lowerEdge ph) (xm, .resetWestIn) i)
  | .west i => serial (incoming (fun _ => xm) Port.westEdge (xp, .resetWestIn) i)
      (outgoing (fun _ => xm) Port.westEdge (xm, .resetArrive) i)
  | .middleFork => fun d => if d = xp then some .resetArrive
      else if d = zm then some (.resetLower .middle)
      else if d = zp then some .resetUpper else none
  | .head i => serial (incoming headStep Port.headEdge (zm, .resetUpper) i)
      (outgoing headStep Port.headEdge (zp, .launch) i)

/-- Independent exact port-direction grammar, with the deleted endpoint excluded. -/
def PortFace (d : Direction 3) : Port → Prop
  | .tailEdge i => if i.val = 0 then d = (tailStep i).opposite
      else d = tailStep i ∨ d = (tailStep i).opposite
  | .tailFork => d = xm ∨ d = xp
  | .resetLower _ => d = zm ∨ d = zp
  | .lowerEdge ph i => d = lowerStep ph i ∨ d = (lowerStep ph i).opposite
  | .resetWestIn | .westEdge _ | .resetArrive => d = xm ∨ d = xp
  | .resetUpper => d = zp ∨ d = zm
  | .headEdge i => d = headStep i ∨ d = (headStep i).opposite
  | .launch => d = zp

/-- The Python parity convention. -/
def parityName (b : Bool) : String := if b then "o" else "e"

def keyName : Key → String
  | .align => "ALIGN" | .pace => "PACE" | .fup => "FUP" | .bterm => "bterm"

def phaseName : Phase → String | .first => "first" | .middle => "middle"

/-- Source stems before the key suffix and family prefix are applied. -/
def stem (parity : Bool) : Port → String
  | .tailEdge i => ((((((toString "edge[tail,") ++ (toString (parityName parity))) ++ (toString ",")) ++ (toString (i.val))) ++ (toString "]")) : String)
  | .tailFork => ((((toString "reset-tail-fork[") ++ (toString (parityName parity))) ++ (toString "]")) : String)
  | .resetLower ph => ((((((toString "reset-lower[") ++ (toString (parityName parity))) ++ (toString ",")) ++ (toString (phaseName ph))) ++ (toString "]")) : String)
  | .lowerEdge ph i => ((((((((toString "edge[lower,") ++ (toString (parityName parity))) ++ (toString ",")) ++ (toString (phaseName ph))) ++ (toString ",")) ++ (toString (i.val))) ++ (toString "]")) : String)
  | .resetWestIn => ((((toString "reset-west-in[") ++ (toString (parityName parity))) ++ (toString "]")) : String)
  | .westEdge i => ((((((toString "edge[west,") ++ (toString (parityName parity))) ++ (toString ",")) ++ (toString (i.val))) ++ (toString "]")) : String)
  | .resetArrive => ((((toString "reset-arrive[") ++ (toString (parityName parity))) ++ (toString "]")) : String)
  | .resetUpper => ((((toString "reset-upper[") ++ (toString (parityName parity))) ++ (toString "]")) : String)
  | .headEdge i => ((((((toString "edge[head,") ++ (toString (parityName parity))) ++ (toString ",")) ++ (toString (i.val))) ++ (toString "]")) : String)
  | .launch => ""

/-- Final launch override occurs after tagging, and retains the consumer namespace. -/
def launchSpell (side : Fin 4) (parity : Bool) (key : Key) : String :=
  let q := parityName (!parity)
  let state := match key with
    | .align => "H.al" | .pace => "H.pa" | .fup => "FUP.1" | .bterm => "LFT1.H"
  let nsPrefix := match key with
    | .align | .pace => ((((toString "BF") ++ (toString (side.val))) ++ (toString ":")) : String)
    | .fup => ((((toString "FUP") ++ (toString (side.val))) ++ (toString ":")) : String)
    | .bterm => ""
  ((((((((((toString "c43-r1-") ++ (toString (nsPrefix))) ++ (toString "north[north17[base,lo[")) ++ (toString (q))) ++ (toString ",")) ++ (toString (q))) ++ (toString ":k")) ++ (toString (state))) ++ (toString ",3]]]")) : String)

/-- Direct `rlab`, key tagging, launch override and `PF.relabel` spelling. -/
def spell (side : Fin 4) (parity : Bool) (key : Key) : Port → String
  | .launch => launchSpell side parity key
  | p => (((((((toString "c43-r1-BF") ++ (toString (side.val))) ++ (toString ":")) ++ (toString (stem parity p))) ++ (toString "#")) ++ (toString (keyName key))) : String)

/-- Source constructor spelled before the outer CBP frame action. -/
def sourceTile (side : Fin 4) (i : Index) : PhysicalTile 3 String :=
  fun d => (sourceFaces i.role d).map (spell side i.parity i.key)

/-- Supplement family indexed only by source parity, live key and path role. -/
def stringFamily (side : Fin 4) : Family String where
  Index := Index
  gen := sourceTile side

/-- Independent face-sensitive string grammar. -/
def baseAllows (side : Fin 4) (d : Direction 3) (s : String) : Prop :=
  ∃ parity key p, PortFace d p ∧ spell side parity key p = s

end Tile.Construction.Family.SelectKeyedRoute


