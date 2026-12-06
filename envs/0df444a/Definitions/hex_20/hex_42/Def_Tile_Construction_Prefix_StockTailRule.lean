-- Prove2me | Definitions.hex_20.hex_42.Def_Tile_Construction_Prefix_StockTailRule
-- name    : Tile_Construction_Prefix_StockTailRule
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:17:51.873958+00:00
-- url     : https://prove2.me/theorems/20428a3a-52d4-445c-9856-0d2c7872a5bb
-- title:
--   Tile.Construction.Prefix.StockTailRule
-- statement:
--   The rendered part of the Q6SER / PROBE6 stock tail.
--
--   Definition layer of module `Tile.Construction.Prefix.StockTailRule` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/StockTailRule.lean

import Definitions.hex_c2.hex_95.Def_Tile_Construction_Prefix_SealLN
import Definitions.hex_87.hex_83.Def_Tile_Construction_Prefix_StockTailDrop
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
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
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Prefix.StockTail

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

/-- A label of the stock: a Q6SER label, a PROBE6 label, a port of one of the tail renderers (the
PROBE6 reset inventory `rst`, the namespaced Q6SER working reset `work`, the periodic return `ret`,
the Q6SEAL `sealP`), or a private label of the literal rows (`.tail k`). -/
inductive GLab where
  | q6 (l : Tile.Construction.Prefix.PrefixStructuralReader.Label)
  | pr (l : Tile.Construction.Prefix.ProbeReader.Label)
  | rst (p : Tile.Construction.Prefix.ProbeResetLN.Port)
  | work (p : Tile.Construction.Prefix.ProbeResetLN.Port)
  | ret (p : Tile.Construction.Prefix.Return.Port)
  | sealP (p : Tile.Construction.Prefix.SealLN.Port)
  | drop (priv : Bool) (l : Tile.Construction.Prefix.StockTailDrop.DLab)
  | tail (k : Nat)
  deriving DecidableEq

/-- A PROBE6 reset port as a stock label: the reset starts and the launch are PROBE6 station
labels. -/
def ofReset : Tile.Construction.Prefix.ProbeResetLN.Port → GLab
  | .continueIn p => .pr (.resetStart p .continueKey)
  | .terminalIn p => .pr (.resetStart p .terminalKey)
  | .launch p => .pr (.north (.lo (!p) .head 3))
  | p => .rst p

/-- A Q6SEAL port as a stock label: the original reset is the Q6SER reset start, the direct return
is the periodic return's exit, the launch is the even PROBE6 head. -/
def ofSeal : Tile.Construction.Prefix.SealLN.Port → GLab
  | .originalReset => .q6 (.resetStart true .complete)
  | .directReturn => .ret .toQ0
  | .launch => .pr (.north (.lo false .head 3))
  | p => .sealP p

/-- A DROP7 writer label as a stock label: the private writer's launch is the Q6SER head, the old
writer's launch (`c43-r1-B0:north[...]`) is its own label. -/
def ofDrop (priv : Bool) : Tile.Construction.Prefix.StockTailDrop.DLab → GLab
  | .launch => if priv then .q6 (.north (.lo true .head 3)) else .drop false .launch
  | l => .drop priv l

section Work

/-- The reset phase of the working reset as a PROBE6 reset phase (same edge stems). -/
def phaseOf : Tile.Construction.Prefix.Stitch.ResetPhase →
    Tile.Construction.Prefix.ProbeResetLN.Phase
  | .tail => .tail
  | .lowerFirst => .lowerFirst
  | .lowerMiddle => .lowerMiddle
  | .west => .west
  | .head => .head

/-- `Tile.Construction.Prefix.WorkingReset.firstLabel`. -/
def workFirst : Tile.Construction.Prefix.Stitch.ResetPhase → GLab
  | .tail => .q6 (.resetStart true .complete)
  | .lowerFirst => .work (.lower true true)
  | .lowerMiddle => .work (.lower true false)
  | .west => .work (.westIn true)
  | .head => .work (.upper true)

/-- `Tile.Construction.Prefix.WorkingReset.finalLabel`. -/
def workFinal : Tile.Construction.Prefix.Stitch.ResetPhase → GLab
  | .tail => .work (.tailFork true)
  | .lowerFirst | .lowerMiddle => .work (.westIn true)
  | .west => .work (.arrive true)
  | .head => .ret .fromHead

/-- `Tile.Construction.Prefix.WorkingReset.resetTile` with typed labels. -/
def workTile (p : Tile.Construction.Prefix.Stitch.ResetPhase)
    (i : Fin (Tile.Construction.Prefix.Stitch.points p).length) : PhysicalTile 3 GLab :=
  let q := (Tile.Construction.Prefix.Stitch.points p)[i.val]
  let prev := if h : i.val = 0 then Tile.Construction.Prefix.Stitch.producer p
    else (Tile.Construction.Prefix.Stitch.points p)[i.val - 1]'(by omega)
  let il := if i.val = 0 then workFirst p else .work (.edge true (phaseOf p) (i.val - 1))
  fun d =>
    if d = Tile.Construction.Prefix.NativeReturn.toward q prev then some il
    else if h : i.val + 1 < (Tile.Construction.Prefix.Stitch.points p).length then
      if d = Tile.Construction.Prefix.NativeReturn.toward q
          ((Tile.Construction.Prefix.Stitch.points p)[i.val + 1]'h) then
        some (.work (.edge true (phaseOf p) i.val))
      else none
    else if d = Tile.Construction.Prefix.Stitch.finalDirection p then some (workFinal p) else none

/-- `Tile.Construction.Prefix.WorkingReset.resetFork` with typed labels. -/
def workFork (first : Bool) : PhysicalTile 3 GLab := fun d =>
  if d = Tile.Construction.Prefix.Return.xp then some
                                                  (.work
      (if first then .tailFork true else .arrive true))
  else if d = Tile.Construction.Prefix.Return.zm then some
                                                          (workFirst (if first
      then .lowerFirst else .lowerMiddle))
  else if d = Tile.Construction.Prefix.Return.zp then some (workFirst .head) else none

end Work

/-- A role of the tail: a tile of one of the four renderers, by its source role with natural-number
positions, or a literal row. -/
inductive TRole where
  | rstSerial (p : Bool) (ph : Tile.Construction.Prefix.ProbeResetLN.Phase) (i : Nat)
  | rstFork (p first : Bool)
  | rstGuard
  | work (ph : Tile.Construction.Prefix.Stitch.ResetPhase) (i : Nat)
  | workFork (first : Bool)
  | retEntrance (i : Nat)
  | retFork
  | retMiddle (i : Nat)
  | retTerminal (i : Nat)
  | sealCap (i : Nat)
  | sealWest (i : Nat)
  | sealHead (i : Nat)
  | sealFork
  | dropT (priv : Bool) (j : Nat)
  | lit (k : Nat)

/-- The face of a rendered role on direction `q` (`none` outside the renderer's positions; a literal
role has no rendered faces). -/
def roleFace : TRole → Direction 3 → Option GLab
  | .rstSerial p ph i, q =>
    if h : i < (Tile.Construction.Prefix.ProbeResetLN.points ph).length then
      (Tile.Construction.Prefix.ProbeResetLN.serialTile p ph ⟨i, h⟩ q).map ofReset
    else none
  | .rstFork p first, q => (Tile.Construction.Prefix.ProbeResetLN.forkTile p first q).map ofReset
  | .rstGuard, _ => none
  | .work ph i, q =>
    if h : i < (Tile.Construction.Prefix.Stitch.points ph).length then
        workTile ph ⟨i, h⟩ q else none
  | .workFork first, q => workFork first q
  | .retEntrance i, q =>
    if h : i < 35 then (Tile.Construction.Prefix.Return.entranceTile ⟨i, h⟩ q).map .ret else none
  | .retFork, q => (Tile.Construction.Prefix.Return.forkTile q).map .ret
  | .retMiddle i, q =>
    if h : i < 35 then (Tile.Construction.Prefix.Return.middleTile ⟨i, h⟩ q).map .ret else none
  | .retTerminal i, q =>
    if h : i < 36 then (Tile.Construction.Prefix.Return.terminalTile ⟨i, h⟩ q).map .ret else none
  | .sealCap i, q =>
    if h : i < (Tile.Construction.Prefix.SealLN.points .cap).length - 14 then
      (Tile.Construction.Prefix.SealLN.capTile ⟨i, h⟩ q).map ofSeal
    else none
  | .sealWest i, q =>
    if h : i < (Tile.Construction.Prefix.SealLN.points .west).length then
      (Tile.Construction.Prefix.SealLN.serialTile .west ⟨i, h⟩ q).map ofSeal
    else none
  | .sealHead i, q =>
    if h : i < (Tile.Construction.Prefix.SealLN.points .head).length then
      (Tile.Construction.Prefix.SealLN.serialTile .head ⟨i, h⟩ q).map ofSeal
    else none
  | .sealFork, q => (Tile.Construction.Prefix.SealLN.forkTile q).map ofSeal
  | .dropT priv j, q => (Tile.Construction.Prefix.StockTailDrop.writer2[j]?.bind fun t => t.2 q).map
                          (ofDrop priv)
  | .lit _, _ => none

/-- A periodic-return port as a number. -/
def encRet : Tile.Construction.Prefix.Return.Port → Nat
  | .entrance i => 8 * i
  | .middle i => 8 * i + 1
  | .terminal i => 8 * i + 2
  | .forkIn => 3
  | .continuePort => 4
  | .stopPort => 5
  | .fromHead => 6
  | .toQ0 => 7

def decRet (c : Nat) : Option Tile.Construction.Prefix.Return.Port :=
  let n := c / 8
  match c % 8 with
  | 0 => some (.entrance n)
  | 1 => some (.middle n)
  | 2 => some (.terminal n)
  | t => if n ≠ 0 then none else match t with
    | 3 => some .forkIn | 4 => some .continuePort | 5 => some .stopPort
    | 6 => some .fromHead | 7 => some .toQ0 | _ => none

/-- The index of a Q6SEAL phase. -/
def sealIdx : Tile.Construction.Prefix.SealLN.Phase → Nat
  | .cap => 0 | .west => 1 | .head => 2

def sealOf : Nat → Tile.Construction.Prefix.SealLN.Phase
  | 0 => .cap | 1 => .west | _ => .head

/-- A Q6SEAL port as a number. -/
def encSeal : Tile.Construction.Prefix.SealLN.Port → Nat
  | .edge ph i => 8 * (3 * i + sealIdx ph)
  | .forkIn => 1
  | .continuePort => 2
  | .stopPort => 3
  | .originalReset => 4
  | .directReturn => 5
  | .launch => 6

def decSeal (c : Nat) : Option Tile.Construction.Prefix.SealLN.Port :=
  let n := c / 8
  match c % 8 with
  | 0 => some (.edge (sealOf (n % 3)) (n / 3))
  | t => if n ≠ 0 then none else match t with
    | 1 => some .forkIn | 2 => some .continuePort | 3 => some .stopPort
    | 4 => some .originalReset | 5 => some .directReturn | 6 => some .launch | _ => none

end Tile.Construction.Prefix.StockTail


