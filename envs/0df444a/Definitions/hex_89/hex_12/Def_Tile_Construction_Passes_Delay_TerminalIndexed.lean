-- Prove2me | Definitions.hex_89.hex_12.Def_Tile_Construction_Passes_Delay_TerminalIndexed
-- name    : Tile_Construction_Passes_Delay_TerminalIndexed
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:55:46.3554+00:00
-- url     : https://prove2.me/theorems/891284b1-fdba-492d-a4b9-66bfe274ee7b
-- title:
--   Tile.Construction.Passes.Delay.TerminalIndexed
-- statement:
--   Parity-indexed source terminal cells. Both five-cell even and six-cell odd.
--
--   Definition layer of module `Tile.Construction.Passes.Delay.TerminalIndexed` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/TerminalIndexed.lean

import Definitions.hex_8c.hex_1a.Def_Tile_Construction_Passes_Delay_RouteForcing_grp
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

namespace Tile.Construction.Passes.Delay.TerminalIndexed

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.StorePrefix

open Tile.Construction.Passes.Delay.StoreBridge

open Tile.Construction.Passes.Delay.StoreCorner

open Tile.Construction.Passes.Delay.StoreRun

open Tile.Construction.Passes.Delay.StoreBridge0

open Tile.Construction.Passes.Delay.PassRouteRun

open Tile.Construction.Passes.Delay.Inventory

/-- Number of source terminal cells, including the return-path producer. -/
def terminalCount : Parity → Nat | .even => 5 | .odd => 6

def rawTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :=
  match p with
  | .even => evenTerminal μ p s b
  | .odd => oddTerminal μ p s b

theorem terminalMoves_length (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (terminalMoves μ p s b).length = terminalCount p := by
  cases p <;> simp [terminalCount,terminalMoves,evenTerminal,oddTerminal]

/-- Source terminal move after the native north translation and entry patch. -/
def terminalMove (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (terminalCount p)) : PhysicalMove 3 Label :=
  (terminalMoves μ p s b)[i.val]'(by rw [terminalMoves_length]; exact i.isLt)

def receiverDir (p : Parity) (i : Fin (terminalCount p - 1)) : Direction 3 :=
  match p with
  | .even => if i.val < 2 then xm else zp
  | .odd => if i.val = 0 ∨ i.val = 4 then zp else xm

def outputDir (p : Parity) (i : Fin (terminalCount p - 1)) : Direction 3 :=
  match p with
  | .even => if i.val < 2 then xp else zm
  | .odd => if i.val = 0 ∨ i.val = 4 then zm else xp

/-- Internal wire indexed by edge rather than tile identity. -/
def edgeWire (μ : Mode) (p : Parity) (tr : Transition)
    (i : Fin (terminalCount p - 1)) : Label :=
  match p with
  | .even => if h : i.val < 2 then .north μ (.evenJog tr ⟨i.val,h⟩)
      else .north μ (.evenDrop tr ⟨i.val-2,by have hi :=
                                                  i.isLt; simp only [terminalCount] at hi; omega⟩)
  | .odd => .north μ (.oddRepair tr i.val)

def receiverWire (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (terminalCount p - 1)) : Label :=
  edgeWire μ p (transitionOf p s b) i

def nextIndex (p : Parity) (i : Fin (terminalCount p - 1)) : Fin (terminalCount p) :=
  ⟨i.val+1,by have h := i.isLt; omega⟩

def rawNext (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (terminalCount p - 1)) : PhysicalMove 3 Label :=
  (rawTerminal μ p s b)[(nextIndex p i).val]'(by
    have h := (nextIndex p i).isLt
    cases p <;> simpa [rawTerminal,evenTerminal,oddTerminal,terminalCount] using h)

/-- The incoming face of a terminal source cell; the first cell receives its
entry patch from the north-run bridge. -/
def previousDir (p : Parity) (i : Fin (terminalCount p - 1)) : Direction 3 :=
  if i.val = 0 then ym else
  match p with
  | .even => if i.val ≤ 2 then xm else zp
  | .odd => if i.val = 1 then zp else xm

def previousPos (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (terminalCount p - 1)) : Position 3 :=
  if i.val = 0 then (storeBridge μ p s b).1
  else (terminalMove μ p s b ⟨i.val-1,by have h := i.isLt; omega⟩).1

/-- The source cut before the parity-selected terminal placements. -/
def TerminalCut (μ : Mode) (p₀ : Parity) (s : DState) (b : Bool)
    (B : Finset (Position 3)) : Prop :=
  (storeBridge μ p₀ s b).1 ∈ B ∧
    ∀ j : Fin (terminalCount p₀), (terminalMove μ p₀ s b j).1 ∉ B

def terminalNat (μ : Mode) (p₀ : Parity) (s : DState) (b : Bool)
    (k : Nat) : PhysicalMove 3 Label :=
  terminalMove μ p₀ s b
    ⟨k % terminalCount p₀, Nat.mod_lt _ (by cases p₀ <;> decide : 0 < terminalCount p₀)⟩

def terminalOccupied (μ : Mode) (p₀ : Parity) (s : DState) (b : Bool)
    (B : Finset (Position 3)) (k : Nat) : Finset (Position 3) :=
  Tile.Construction.Passes.Delay.IndexedRoute.rangeOccupied B (terminalNat μ p₀ s b) k

end Tile.Construction.Passes.Delay.TerminalIndexed


