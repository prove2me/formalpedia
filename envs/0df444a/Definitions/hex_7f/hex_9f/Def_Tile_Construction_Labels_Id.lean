-- Prove2me | Definitions.hex_7f.hex_9f.Def_Tile_Construction_Labels_Id
-- name    : Tile_Construction_Labels_Id
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:10:29.345113+00:00
-- url     : https://prove2.me/theorems/7f9f07e5-20e2-4a29-8770-062a6d1c4a97
-- title:
--   Tile.Construction.Labels.Id
-- statement:
--   Semantic IDs and frozen order of the 101 v7g U4 families.  These names.
--
--   Definition layer of module `Tile.Construction.Labels.Id` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Labels/Id.lean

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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Labels.Inventory

inductive Fam where
  | bgate (frame : Fin 4)
  | bgateSide (side frame : Fin 4)
  | cbp (side : Fin 4)
  | cdprime (frame : Fin 4)
  | drp (frame : Fin 4)
  | f (frame : Fin 4)
  | fan (side : Fin 4)
  | fup (side : Fin 4)
  | leg (frame : Fin 4)
  | originGate (frame : Fin 4)
  | originProbeRace (frame : Fin 4)
  | originRetCd (frame : Fin 4)
  | originSeal (frame : Fin 4)
  | q6d (frame : Fin 4)
  | q6eStitch (frame : Fin 4)
  | q6e (frame : Fin 4)
  | race55 (frame : Fin 4)
  | ret (frame : Fin 4)
  | retSide (side : Fin 3) (frame : Fin 4)
  | seed
  | z10b (frame : Fin 4)
  deriving DecidableEq

def frames : List (Fin 4) := List.finRange 4

def retSides : List (Fin 3) := List.finRange 3

/-- The order in the frozen family census.  Q6E's F0 row precedes the stitch
rows, while its remaining frame rows follow them. -/
def famOrder : List Fam :=
  frames.map Fam.bgate ++
  frames.flatMap (fun s => frames.map (Fam.bgateSide s)) ++
  frames.map Fam.cbp ++
  frames.map Fam.cdprime ++
  frames.map Fam.drp ++
  frames.map Fam.f ++
  frames.map Fam.fan ++
  frames.map Fam.fup ++
  frames.map Fam.leg ++
  frames.map Fam.originGate ++
  frames.map Fam.originProbeRace ++
  frames.map Fam.originRetCd ++
  frames.map Fam.originSeal ++
  frames.map Fam.q6d ++
  [Fam.q6e 0] ++
  frames.map Fam.q6eStitch ++
  (frames.drop 1).map Fam.q6e ++
  frames.map Fam.race55 ++
  frames.map Fam.ret ++
  retSides.flatMap (fun s => frames.map (Fam.retSide s)) ++
  [Fam.seed] ++
  frames.map Fam.z10b

theorem mem_famOrder (f : Fam) : f ∈ famOrder := by
  cases f with
  | bgate frame => fin_cases frame <;> decide +kernel
  | bgateSide side frame => fin_cases side <;> fin_cases frame <;> decide +kernel
  | cbp side => fin_cases side <;> decide +kernel
  | cdprime frame => fin_cases frame <;> decide +kernel
  | drp frame => fin_cases frame <;> decide +kernel
  | f frame => fin_cases frame <;> decide +kernel
  | fan side => fin_cases side <;> decide +kernel
  | fup side => fin_cases side <;> decide +kernel
  | leg frame => fin_cases frame <;> decide +kernel
  | originGate frame => fin_cases frame <;> decide +kernel
  | originProbeRace frame => fin_cases frame <;> decide +kernel
  | originRetCd frame => fin_cases frame <;> decide +kernel
  | originSeal frame => fin_cases frame <;> decide +kernel
  | q6d frame => fin_cases frame <;> decide +kernel
  | q6eStitch frame => fin_cases frame <;> decide +kernel
  | q6e frame => fin_cases frame <;> decide +kernel
  | race55 frame => fin_cases frame <;> decide +kernel
  | ret frame => fin_cases frame <;> decide +kernel
  | retSide side frame => fin_cases side <;> fin_cases frame <;> decide +kernel
  | seed => decide +kernel
  | z10b frame => fin_cases frame <;> decide +kernel

instance : Fintype Fam := Fintype.ofList famOrder mem_famOrder

end Tile.Construction.Labels.Inventory


