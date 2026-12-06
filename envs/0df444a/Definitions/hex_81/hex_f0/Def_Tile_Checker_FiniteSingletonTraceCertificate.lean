-- Prove2me | Definitions.hex_81.hex_f0.Def_Tile_Checker_FiniteSingletonTraceCertificate
-- name    : Tile_Checker_FiniteSingletonTraceCertificate
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:20:42.776925+00:00
-- url     : https://prove2.me/theorems/81f0d850-feb6-46ab-8d0d-b635b44e25f1
-- title:
--   Tile.Checker.FiniteSingletonTraceCertificate
-- statement:
--   Finite singleton-trace certificates.
--
--   Definition layer of module `Tile.Checker.FiniteSingletonTraceCertificate` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Checker/FiniteSingletonTraceCertificate.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_9d.hex_d0.Def_Tile_ATAM_FiniteRun
import Definitions.hex_16.hex_be.Def_Tile_ATAM_Advance
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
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

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

abbrev PhysicalTile (d : ℕ) (Label : Type*) :=
  TileType d (GluePort Label)

abbrev PhysicalMove (d : ℕ) (Label : Type*) :=
  Geometry.Position d × PhysicalTile d Label

abbrev PortKey (d : ℕ) (Label : Type*) :=
  Geometry.Direction d × GluePort Label

abbrev PortEntry := PortKey (d := d) (Label := Label) ×
  PhysicalTile (d := d) (Label := Label)

/-- The graph of all physical tile faces.  Its source has exactly
`tileSet.card * Fintype.card (Geometry.Direction d)` entries before the
`Finset.image` quotient. -/
def expectedPortEntries
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label))) :
    Finset (PortEntry (d := d) (Label := Label)) :=
  (tileSet ×ˢ (Finset.univ : Finset (Geometry.Direction d))).image
    fun entry => ((entry.2, entry.1 entry.2), entry.1)

/-- Generated grouped face data.  `fiber` is inspected only at listed keys
during the one-time inventory check and at one key during each later query. -/
structure PortIndex (d : ℕ) (Label : Type*) [DecidableEq Label] where
  keys : Finset (PortKey (d := d) (Label := Label))
  fiber : PortKey (d := d) (Label := Label) →
    Finset (PhysicalTile (d := d) (Label := Label))

namespace PortIndex

variable (index : PortIndex d Label)

/-- Flatten the generated grouped rows for the one-time reflection check. -/
def proposedEntries : Finset (PortEntry (d := d) (Label := Label)) :=
  index.keys.biUnion fun key =>
    (index.fiber key).image fun tile => (key, tile)

/-- Check the generated port graph against one six-face pass over the physical
inventory. -/
def checkB
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label))) : Bool :=
  decide (index.proposedEntries = expectedPortEntries tileSet)

/-- Constant-key query used by trace rows. -/
def lookup (key : PortKey (d := d) (Label := Label)) :
    Finset (PhysicalTile (d := d) (Label := Label)) :=
  if key ∈ index.keys then index.fiber key else ∅

end PortIndex

/-- Receiver lookup through the checked index.  Blank and zero-strength
producer ports return the empty fibre without touching the inventory. -/
def indexedIncoming (S : System d Label) (index : PortIndex d Label)
    (producer : PhysicalTile (d := d) (Label := Label))
    (out : Geometry.Direction d) :
    Finset (PhysicalTile (d := d) (Label := Label)) :=
  match producer out with
  | none => ∅
  | some label =>
      if 0 < S.glue.strength label then
        index.lookup (out.opposite, some label)
      else
        ∅

namespace ExactSupport

variable {S : System d Label} {st : S.State}

variable {occupied : Finset (Geometry.Position d)}

end ExactSupport

@[ext]
structure KernelSnapshot (d : ℕ) (Label : Type*) [DecidableEq Label] where
  occupied : Finset (Geometry.Position d)
  moves : Finset (PhysicalMove (d := d) (Label := Label))

/-- One generated transition: consume `current`, expose exactly `next`, with
the latter reached through the outward direction `out`. -/
structure SingletonRow (d : ℕ) (Label : Type*) [DecidableEq Label] where
  current : PhysicalMove (d := d) (Label := Label)
  out : Geometry.Direction d
  next : PhysicalMove (d := d) (Label := Label)

namespace KernelSnapshot

def advance (snapshot : KernelSnapshot d Label)
    (row : SingletonRow d Label) : KernelSnapshot d Label where
  occupied := insert row.current.1 snapshot.occupied
  moves := {row.next}

def replay : KernelSnapshot d Label → List (SingletonRow d Label) →
    KernelSnapshot d Label
  | snapshot, [] => snapshot
  | snapshot, row :: rest => replay (advance snapshot row) rest

end KernelSnapshot

/-- Executable enumeration of the `2d` signed coordinate directions. -/
def directions (d : ℕ) : List (Geometry.Direction d) :=
  (List.finRange d).flatMap fun axis =>
    [⟨axis, Geometry.AxisSign.negative⟩,
      ⟨axis, Geometry.AxisSign.positive⟩]

/-- Complete local facts expressed only with the occupied set and indexed
receiver fibres. -/
def LocalStepOK (S : System d Label) (index : PortIndex d Label)
    (occupied : Finset (Geometry.Position d))
    (row : SingletonRow d Label) : Prop :=
  nbr row.current.1 row.out = row.next.1 ∧
    row.next.1 ∉ occupied ∧
      indexedIncoming S index row.current.2 row.out = {row.next.2} ∧
        ∀ direction, direction ≠ row.out →
          nbr row.current.1 direction ∈ occupied ∨
            indexedIncoming S index row.current.2 direction = ∅

namespace Move

def toPlacement (S : System d Label)
    (move : PhysicalMove (d := d) (Label := Label)) : S.Placement where
  position := move.1
  tile := move.2

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

end Tile.Checker.FiniteSingletonTrace


