-- Prove2me | Definitions.hex_7e.hex_af.Def_Tile_Movies_Event
-- name    : Tile_Movies_Event
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:13:51.026207+00:00
-- url     : https://prove2.me/theorems/7eaf1b3c-2b5e-413c-828f-6ae9b7d4dec4
-- title:
--   Tile.Movies.Event
-- statement:
--   Oriented atomic window events.
--
--   Definition layer of module `Tile.Movies.Event` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Movies/Event.lean

import Definitions.hex_45.hex_ed.Def_Tile_ATAM_FiniteRun_part2
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Basic

namespace Tile

namespace Movies

open ATAM

variable {d : ℕ} {Label : Type*}

/-- One nonblank glue appearance on an oriented window face. -/
@[ext]
structure Event (d : ℕ) (Label : Type*) where
  source : Geometry.Position d
  direction : Geometry.Direction d
  label : Label

namespace Event

/-- Classical equality for fully located movie events.  Seed-aware movie
modules share this one instance so translated `Finset` interfaces have a
stable elaborated representation across independently imported modules.
Computable developments may override it with a local instance. -/
noncomputable instance (priority := low) classicalDecidableEq :
    DecidableEq (Event d Label) :=
  Classical.decEq _

/-- The actual oriented grid face named by an event. -/
def face (event : Event d Label) : Geometry.Face d :=
  Geometry.Face.based event.source event.direction

/-- Translate the physical face while preserving its orientation and glue. -/
def translate (v : Geometry.Position d) (event : Event d Label) :
    Event d Label :=
  ⟨Geometry.Position.translate v event.source, event.direction, event.label⟩

@[simp]
theorem translate_source (v : Geometry.Position d) (event : Event d Label) :
    (event.translate v).source =
      Geometry.Position.translate v event.source := rfl

@[simp]
theorem translate_direction (v : Geometry.Position d)
    (event : Event d Label) :
    (event.translate v).direction = event.direction := rfl

@[simp]
theorem translate_label (v : Geometry.Position d) (event : Event d Label) :
    (event.translate v).label = event.label := rfl

@[simp]
theorem face_translate (v : Geometry.Position d) (event : Event d Label) :
    (event.translate v).face = event.face.translate v := rfl

@[simp]
theorem translate_neg (v : Geometry.Position d) (event : Event d Label) :
    (event.translate v).translate (-v) = event := by
  ext <;> simp [translate]

@[simp]
theorem translate_neg_left (v : Geometry.Position d) (event : Event d Label) :
    (event.translate (-v)).translate v = event := by
  simpa using translate_neg (-v) event

end Event

/-- All simultaneous window events caused by one chronological placement.
The placement's tile type is deliberately not part of the observation:
Definition 3.2 records positions and glues, while the source run separately
retains the concrete placement used for replay. -/
@[ext]
structure Batch (d : ℕ) (Label : Type*) where
  position : Geometry.Position d
  events : List (Event d Label)

namespace Batch

/-- Translate the physical coordinates without changing glue labels or face
orientations. -/
def translate (v : Geometry.Position d) (batch : Batch d Label) :
    Batch d Label where
  position := Geometry.Position.translate v batch.position
  events := batch.events.map (Event.translate v)

@[simp]
theorem translate_events (v : Geometry.Position d) (batch : Batch d Label) :
    (batch.translate v).events = batch.events.map (Event.translate v) := rfl

@[simp]
theorem translate_position (v : Geometry.Position d)
    (batch : Batch d Label) :
    (batch.translate v).position =
      Geometry.Position.translate v batch.position := rfl

@[simp]
theorem translate_neg (v : Geometry.Position d) (batch : Batch d Label) :
    (batch.translate v).translate (-v) = batch := by
  ext
  · simp [translate]
  · simp [translate]

end Batch

end Movies

end Tile


