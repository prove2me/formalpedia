-- Prove2me | solution 1 for Tile.Construction.Passes.Fan.ReturnRoute.nativeReturnPiece_route
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:05:26.415559+00:00
-- url     : https://prove2.me/submissions/b1ac5a49-f517-4466-a0b3-1b334af14e14

import Definitions.hex_a6.hex_ee.Def_Tile_Construction_Passes_Delay_TrvRouteExclusion_grp
import Definitions.hex_2c.hex_d3.Def_Tile_Construction_Passes_Fan_ReturnExclusion
import Definitions.hex_a1.hex_e0.Def_Tile_Checker_RouteTransport
import Definitions.hex_c4.hex_f3.Def_Tile_Construction_Passes_Fan_Receivers
import Definitions.hex_ec.hex_72.Def_Tile_Construction_Passes_Fan_ReturnLoExclusion
import Definitions.hex_d0.hex_72.Def_Tile_Construction_Passes_Fan_ReturnLo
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
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Basic
import Mathlib.Tactic
import Std.Data.String.ToNat
import Aesop.Search.Queue
import Init.Core
import Init.Prelude
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Size
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Antilipschitz

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.ATAM.Frontier
section

namespace Tile

namespace ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

variable [DecidableEq (Geometry.Position d)]

omit [DecidableEq (Geometry.Position d)] in
theorem mem_incomingTiles {S : System d Label} {u t : TileType d (GluePort Label)}
    {e : Geometry.Direction d} :
    t ∈ incomingTiles S u e ↔
      t ∈ S.tileSet ∧ 0 < S.glue.interactionLaw.strength (t e.opposite) (u e) := by
  simp [incomingTiles]

variable [DecidableEq (TileType d (GluePort Label))]

omit [DecidableEq (Geometry.Position d)] [DecidableEq (TileType d (GluePort Label))] in
/-- **A blank face admits nothing.** -/
theorem incomingTiles_of_blank {S : System d Label}
    {u : TileType d (GluePort Label)} {e : Geometry.Direction d}
    (h : u e = none) : incomingTiles S u e = ∅ := by
  refine Finset.filter_eq_empty_iff.mpr ?_
  intro t _
  simp only [GluePhysics.interactionLaw, h]
  cases ht : t e.opposite <;> simp [GluePhysics.bond]

end ATAM

end Tile



end

-- source: Tile.Checker.FiniteSingletonTraceCertificate
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace PortIndex

variable (index : PortIndex d Label)

@[simp]
theorem mem_expectedPortEntries_iff
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label)))
    (direction : Geometry.Direction d) (port : GluePort Label)
    (tile : PhysicalTile (d := d) (Label := Label)) :
    ((direction, port), tile) ∈ expectedPortEntries tileSet ↔
      tile ∈ tileSet ∧ tile direction = port := by
  simp [expectedPortEntries, and_comm]

/-- A checked lookup is exactly the physical inventory fibre at that face
direction and port value. -/
theorem mem_lookup_iff
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label)))
    (hcheck : index.checkB tileSet = true)
    (key : PortKey (d := d) (Label := Label))
    (tile : PhysicalTile (d := d) (Label := Label)) :
    tile ∈ index.lookup key ↔
      tile ∈ tileSet ∧ tile key.1 = key.2 := by
  have htable : index.proposedEntries = expectedPortEntries tileSet :=
    of_decide_eq_true hcheck
  constructor
  · intro htile
    by_cases hkey : key ∈ index.keys
    · have hfiber : tile ∈ index.fiber key := by
        simpa [lookup, hkey] using htile
      have hentry : (key, tile) ∈ index.proposedEntries := by
        apply Finset.mem_biUnion.mpr
        refine ⟨key, hkey, ?_⟩
        exact Finset.mem_image.mpr ⟨tile, hfiber, rfl⟩
      rw [htable] at hentry
      exact (mem_expectedPortEntries_iff tileSet key.1 key.2 tile).mp hentry
    · simp [lookup, hkey] at htile
  · intro hphysical
    have hentry : (key, tile) ∈ expectedPortEntries tileSet :=
      (mem_expectedPortEntries_iff tileSet key.1 key.2 tile).mpr hphysical
    rw [← htable] at hentry
    rcases Finset.mem_biUnion.mp hentry with ⟨key', hkey', himage⟩
    rcases Finset.mem_image.mp himage with ⟨tile', htile', heq⟩
    have hkeyEq : key' = key := congrArg Prod.fst heq
    have htileEq : tile' = tile := congrArg Prod.snd heq
    subst key'
    subst tile'
    simpa [lookup, hkey'] using htile'

end PortIndex

/-- The one-time port-index check identifies the fast receiver query with the
repository's full-inventory `incomingTiles` semantics. -/
theorem indexedIncoming_eq_incomingTiles
    (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true)
    (producer : PhysicalTile (d := d) (Label := Label))
    (out : Geometry.Direction d) :
    indexedIncoming S index producer out = incomingTiles S producer out := by
  ext candidate
  simp only [mem_incomingTiles]
  cases hport : producer out with
  | none =>
      simp [indexedIncoming, hport, GluePhysics.interactionLaw,
        GluePhysics.bond]
  | some label =>
      by_cases hpositive : 0 < S.glue.strength label
      · simp [indexedIncoming, hport, hpositive,
          PortIndex.mem_lookup_iff index S.tileSet hindex,
          GluePhysics.interactionLaw, GluePhysics.bond_pos_iff]
      · simp [indexedIncoming, hport, hpositive,
          GluePhysics.interactionLaw, GluePhysics.bond_pos_iff]

namespace ExactSupport

variable {S : System d Label} {st : S.State}

variable {occupied : Finset (Geometry.Position d)}

end ExactSupport

namespace KernelSnapshot

end KernelSnapshot

namespace Move

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Checker.RouteTransport
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- The canonical index passes the inventory check of its own stock. -/
theorem canonicalIndex_checkB (T : Finset (PhysicalTile d Label)) :
    (canonicalIndex T).checkB T = true := by
  unfold PortIndex.checkB
  apply decide_eq_true
  ext ⟨k, t⟩
  simp only [PortIndex.proposedEntries, canonicalIndex, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨k', -, t', ⟨⟨k'', t''⟩, ⟨hmem, rfl⟩, rfl⟩, rfl, rfl⟩
    exact hmem
  · intro hmem
    exact ⟨k, ⟨(k, t), hmem, rfl⟩, t, ⟨(k, t), ⟨hmem, rfl⟩, rfl⟩, rfl, rfl⟩

variable {Label' : Type*} [DecidableEq Label']

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

theorem fibre_union (F G : Family Label) (e : Direction 3) (p : GluePort Label) :
    (F.union G).fibre e p = F.fibre e p ∪ G.fibre e p := by
  simp only [fibre, stock_union, Finset.filter_union]

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Passes.Fan.Station
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralReader

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

end Tile.Construction.Passes.Fan.StructuralReader

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

end Tile.Construction.Passes.Fan.StructuralGuide

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralMachine

end Tile.Construction.Passes.Fan.StructuralExcursion

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralStore

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

end Tile.Construction.Passes.Fan.StructuralStore

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralGuide

end Tile.Construction.Passes.Fan.StructuralReturn

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Station

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.StructuralReader

/-- A station stock tile is exactly the image of one source path role. This
keeps deliberate duplicate types as one physical stock member. -/
theorem mem_stationFamily_stock_iff (t : PhysicalTile 3 Label) :
    t ∈ stationFamily.stock ↔
      ∃ (p : Parity) (s : State) (b : Bool) (q : Position 3),
        (q, t) ∈ stationPiece p s b := by
  constructor
  · intro ht
    obtain ⟨⟨⟨p, s, b⟩, i⟩, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change ((stationPiece p s b)[i.val]'i.isLt).2 = t at hi
    refine ⟨p, s, b, ((stationPiece p s b)[i.val]'i.isLt).1, ?_⟩
    have hmem : (stationPiece p s b)[i.val]'i.isLt ∈ stationPiece p s b :=
      List.getElem_mem i.isLt
    have hpair : (stationPiece p s b)[i.val]'i.isLt =
        (((stationPiece p s b)[i.val]'i.isLt).1, t) := Prod.ext rfl hi
    rw [← hpair]
    exact hmem
  · rintro ⟨p, s, b, q, hmem⟩
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
    apply Tile.Construction.Family.Family.mem_stock.mpr
    refine ⟨⟨(p, s, b), ⟨j, hj⟩⟩, ?_⟩
    change ((stationPiece p s b)[j]'hj).2 = t
    exact congrArg Prod.snd hget

end Tile.Construction.Passes.Fan.Station



end

-- source: Tile.Construction.Passes.Fan.Route
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Route

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralStore

end Tile.Construction.Passes.Fan.Route

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralInventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Route

end Tile.Construction.Passes.Fan.StructuralInventory

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchFibre

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.Route

end Tile.Construction.Passes.Fan.StructuralLaunchFibre

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchPrimitive

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

end Tile.Construction.Passes.Fan.StructuralLaunchPrimitive

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchRoute

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

end Tile.Construction.Passes.Fan.StructuralLaunchRoute

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchRoutePieces

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

end Tile.Construction.Passes.Fan.StructuralLaunchRoutePieces

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

end Tile.Construction.Passes.Fan.StructuralRouteRoles

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralTranslate

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

end Tile.Construction.Passes.Fan.StructuralTranslate

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralRouteCoverage

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralTranslate

end Tile.Construction.Passes.Fan.StructuralRouteCoverage

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

/-- Face selection cannot introduce a label absent from the source ports. -/
theorem serialTile_ne_face (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (g : Label) (e : Direction 3) (hin : incoming ≠ g) (hedge : ∀ k, edge k ≠ g)
    (hfinal : ∀ d l, finalPort = some (d,l) → e = d → l ≠ g) :
    serialTile xs producer incoming edge finalPort i e ≠ some g := by
  intro hface
  by_cases he : e = toward (point xs i) (prior xs producer i)
  · simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hz : i.val = 0
    · simp only [hz, ↓reduceIte] at hface
      exact hin (Option.some.inj hface)
    · simp only [hz, ↓reduceIte] at hface
      exact hedge _ (Option.some.inj hface)
  · simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hn : i.val + 1 < xs.length
    · simp only [hn, dite_true] at hface
      by_cases hd : e = toward (point xs i) (point xs ⟨i.val + 1,hn⟩)
      · simp only [hd, ↓reduceIte] at hface
        exact hedge _ (Option.some.inj hface)
      · simp only [hd, ↓reduceIte] at hface
        contradiction
    · simp only [hn, dite_false] at hface
      cases hf : finalPort with
      | none => simp only [hf] at hface; contradiction
      | some dl =>
        obtain ⟨d,l⟩ := dl
        simp only [hf] at hface
        by_cases hd : e = d
        · simp only [hd, ↓reduceIte] at hface
          exact hfinal d l hf hd (Option.some.inj hface)
        · simp only [hd, ↓reduceIte] at hface
          contradiction

theorem serialTile_ne_label (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (g : Label) (hin : incoming ≠ g) (hedge : ∀ k, edge k ≠ g)
    (hfinal : ∀ d l, finalPort = some (d,l) → l ≠ g) :
    ∀ e, serialTile xs producer incoming edge finalPort i e ≠ some g := by
  intro e
  exact serialTile_ne_face xs producer incoming edge finalPort i g e hin hedge
    (fun d l hf _ => hfinal d l hf)

end Tile.Construction.Passes.Fan.StructuralSerialReceivers



end

-- source: Tile.Construction.Passes.Fan.ReturnLoExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReturnLoExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

theorem noLoXm_readerTile (p : Parity) (s : State) (b : Bool)
    (r : Role) : NoLoXm (readerTile p s b r) := by
  intro q st k
  cases b <;> cases r <;> simp [readerTile,xm,xp,ym,yp,zp,zm]

theorem noLoXm_readerPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ readerPiece p s b) : NoLoXm x.2 := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hx
  rw [← hr]
  exact noLoXm_readerTile p s b r

theorem noLoXm_startTile (p : Parity) (s : State) (b : Bool) :
    NoLoXm (startTile p s b) := by
  intro q st k
  cases p <;> simp [startTile,tile2,xm,xp,ym,yp,zp,zm]

theorem noLoXm_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoLoXm (startSecondTile p s b) := by
  intro q st k
  simp [startSecondTile,tile2,xm,xp,ym,yp,zp,zm]

theorem noLoXm_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoLoXm (bridgeStartTile p s b) := by
  intro q st k
  simp [bridgeStartTile,tile2,xm,xp,ym,yp,zp,zm]

theorem noLoXm_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoLoXm (northCornerTile p s b) := by
  intro q st k
  simp [northCornerTile,tile2,xm,xp,ym,yp,zp,zm]

theorem noLoXm_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoLoXm (northRunTile p s b i) := by
  intro q st k
  simp [northRunTile,tile2,xm,xp,ym,yp,zp,zm]

theorem noLoXm_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoLoXm x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals intro q st k; simp [tile2,xm,xp,ym,yp,zp,zm]

theorem noLoXm_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoLoXm x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals intro q st k; simp [tile2,xm,xp,ym,yp,zp,zm]

theorem noLoXm_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoLoXm x.2 := by
  cases p
  · simp [rawStorePiece, noLoXm_startTile, noLoXm_bridgeStartTile,
      noLoXm_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noLoXm_northRunTile false s b i
    · exact noLoXm_evenTerminal false s b (a, t) h
  · simp [rawStorePiece, noLoXm_startTile, noLoXm_startSecondTile,
      noLoXm_bridgeStartTile, noLoXm_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noLoXm_northRunTile true s b i
    · exact noLoXm_oddTerminal true s b (a, t) h

theorem noLoXm_changedStoreTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoLoXm t) :
    NoLoXm (changedStoreTile p s b q t) := by
  intro r st k
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht r st k

/-- Native store rows and their bridge have no Lo receiver on xm. -/
theorem noLoXm_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeStorePiece p s b, NoLoXm x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q, t⟩, hraw, hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoLoXm t := noLoXm_rawStorePiece p s b (q, t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · intro q st k; simp only [storeBridge,tile2]; split_ifs <;> simp_all
    · simpa only [hbridge] using noLoXm_changedStoreTile p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noLoXm_changedStoreTile p s b q t ht

theorem noLoXm_forkTile (p : Parity) (s : State) (b : Bool) :
    NoLoXm (forkTile p s b) := by
  intro q st k
  simp only [forkTile]
  split_ifs <;> cases q <;> simp_all

open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

theorem roleTile_noLoXm (p : Parity) (r : Tile.Construction.Passes.Fan.StructuralRouteRoles.Role) :
    NoLoXm (roleTile p r) := by
  intro q st k
  cases r with
  | tail i =>
      exact serialTile_ne_label (tailPoints 31) (31, 1, 0)
        (.resetStart p .live) (fun j => .route p (.tailEdge j))
        (some (xm, .route p .tailFork)) i (.north (.lo q st k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) xm
  | lowerFirst i =>
      exact serialTile_ne_label (lowerPoints true 31) (31, 8, 5)
        (.route p (.lowerStart true)) (fun j => .route p (.lowerEdge true j))
        (some (xm, .west p .entrance)) i (.north (.lo q st k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) xm
  | lowerMiddle i =>
      exact serialTile_ne_label (lowerPoints false 31) (31, 8, 5)
        (.route p (.lowerStart false)) (fun j => .route p (.lowerEdge false j))
        (some (xm, .west p .entrance)) i (.north (.lo q st k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) xm
  | head i =>
      have hbase := serialTile_ne_label (headPoints (-1)) (-1, 8, 5)
        (.route p .upperStart) (fun j => .route p (.headEdge j))
        none i (.north (.lo q st k)) (by simp)
        (by intro j; simp) (by intro d l h; cases h) xm
      by_cases he : xm = zp
      · cases hbay : forkBay (-1) (point (headPoints (-1)) i) with
        | none => simpa [roleTile,headTile,he,hbay] using hbase
        | some bay => simp [roleTile,headTile,he,hbay]
      · simpa [roleTile,headTile,he] using hbase
  | tailFork => simp [roleTile, tailForkTile] <;> split_ifs <;> simp_all
  | west i => simp [roleTile, westTile] <;> split_ifs <;> simp_all
  | middleFork => simp [roleTile, middleForkTile] <;> split_ifs <;> simp_all
  | gate bay => simp [roleTile, gateTile] <;> split_ifs <;> simp_all

/-- Guide faces use a disjoint label constructor. -/
theorem guide_noLoXm (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ guidePiece p s) :
    NoLoXm x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro q st k
  simp only [guideTile]
  split_ifs <;> simp

/-- Excursions carry a separate label constructor on both faces. -/
theorem noLoXm_excursionPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ excursionPiece p s b) :
    NoLoXm x.2 := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  intro q st k
  simp only [excursionTile]
  split_ifs <;> simp

end Tile.Construction.Passes.Fan.ReturnLoExclusion



end

-- source: Tile.Construction.Passes.Fan.ReturnBridgeExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReturnBridgeExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

theorem noBridgeOne_readerTile (p : Parity) (s : State) (b : Bool)
    (r : Role) : NoBridgeOne (readerTile p s b r) := by
  intro e q st bit k
  cases r <;> simp [readerTile] <;> split_ifs <;> simp_all

theorem noBridgeOne_readerPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ readerPiece p s b) : NoBridgeOne x.2 := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hx
  rw [← hr]
  exact noBridgeOne_readerTile p s b r

theorem noBridgeOne_startTile (p : Parity) (s : State) (b : Bool) :
    NoBridgeOne (startTile p s b) := by
  cases p <;> intro e q st bit k
  all_goals simp only [startTile,Bool.false_eq_true,↓reduceIte,tile2]
  all_goals split_ifs <;> simp_all

theorem noBridgeOne_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoBridgeOne (startSecondTile p s b) := by
  intro e q st bit k; simp only [startSecondTile,tile2]; split_ifs <;> simp_all

theorem noBridgeOne_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoBridgeOne (bridgeStartTile p s b) := by
  intro e q st bit k; simp only [bridgeStartTile,tile2]; split_ifs <;> simp_all

theorem noBridgeOne_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoBridgeOne (northCornerTile p s b) := by
  intro e q st bit k; simp only [northCornerTile,tile2]; split_ifs <;> simp_all

theorem noBridgeOne_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoBridgeOne (northRunTile p s b i) := by
  intro e q st bit k; simp only [northRunTile,tile2]; split_ifs <;> simp_all

theorem noBridgeOne_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoBridgeOne x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals intro e q st bit k
  all_goals simp only [tile2]
  all_goals split_ifs <;> simp_all <;> omega

theorem noBridgeOne_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoBridgeOne x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals intro e q st bit k
  all_goals simp only [tile2]
  all_goals split_ifs <;> simp_all <;> omega

theorem noBridgeOne_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoBridgeOne x.2 := by
  cases p
  · simp [rawStorePiece, noBridgeOne_startTile, noBridgeOne_bridgeStartTile,
      noBridgeOne_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noBridgeOne_northRunTile false s b i
    · exact noBridgeOne_evenTerminal false s b (a, t) h
  · simp [rawStorePiece, noBridgeOne_startTile, noBridgeOne_startSecondTile,
      noBridgeOne_bridgeStartTile, noBridgeOne_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noBridgeOne_northRunTile true s b i
    · exact noBridgeOne_oddTerminal true s b (a, t) h

theorem noBridgeOne_changedStoreTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoBridgeOne t) :
    NoBridgeOne (changedStoreTile p s b q t) := by
  intro e r st bit k
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht e r st bit k

/-- Native store rows and their index-zero bridge cannot receive a return bridge port. -/
theorem noBridgeOne_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeStorePiece p s b, NoBridgeOne x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q, t⟩, hraw, hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoBridgeOne t := noBridgeOne_rawStorePiece p s b (q, t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · intro e q st bit k; simp only [storeBridge,tile2]; split_ifs <;> simp_all
    · simpa only [hbridge] using noBridgeOne_changedStoreTile p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noBridgeOne_changedStoreTile p s b q t ht

theorem noBridgeOne_changedLoTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoBridgeOne t) :
    NoBridgeOne (changedLoTile p s b q t) := by
  intro e r st bit k
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht e r st bit k

theorem noBridgeOne_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoBridgeOne x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals intro e q st bit k
  all_goals simp only [tile2]
  all_goals split_ifs <;> simp_all <;> omega

theorem noBridgeOne_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoBridgeOne x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  intro e q st bit k; simp only [storeBridge,tile2]; split_ifs <;> simp_all

theorem noBridgeOne_forkTile (p : Parity) (s : State) (b : Bool) :
    NoBridgeOne (forkTile p s b) := by
  intro e q st bit k
  simp only [forkTile]
  split_ifs <;> cases q <;> simp_all

open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

theorem roleTile_noBridgeOne (p : Parity)
    (r : Tile.Construction.Passes.Fan.StructuralRouteRoles.Role) :
    NoBridgeOne (roleTile p r) := by
  intro e q st bit k
  cases r with
  | tail i =>
      exact serialTile_ne_label (tailPoints 31) (31, 1, 0)
        (.resetStart p .live) (fun j => .route p (.tailEdge j))
        (some (xm, .route p .tailFork)) i (.north (.bridge (transition q st bit) 1 k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerFirst i =>
      exact serialTile_ne_label (lowerPoints true 31) (31, 8, 5)
        (.route p (.lowerStart true)) (fun j => .route p (.lowerEdge true j))
        (some (xm, .west p .entrance)) i (.north (.bridge (transition q st bit) 1 k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerMiddle i =>
      exact serialTile_ne_label (lowerPoints false 31) (31, 8, 5)
        (.route p (.lowerStart false)) (fun j => .route p (.lowerEdge false j))
        (some (xm, .west p .entrance)) i (.north (.bridge (transition q st bit) 1 k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | head i =>
      have hbase := serialTile_ne_label (headPoints (-1)) (-1, 8, 5)
        (.route p .upperStart) (fun j => .route p (.headEdge j))
        none i (.north (.bridge (transition q st bit) 1 k)) (by simp)
        (by intro j; simp) (by intro d l h; cases h) e
      by_cases he : e = zp
      · cases hbay : forkBay (-1) (point (headPoints (-1)) i) with
        | none => simpa [roleTile,headTile,he,hbay] using hbase
        | some bay => simp [roleTile,headTile,he,hbay]
      · simpa [roleTile,headTile,he] using hbase
  | tailFork => simp [roleTile, tailForkTile] <;> split_ifs <;> simp_all
  | west i => simp [roleTile, westTile] <;> split_ifs <;> simp_all
  | middleFork => simp [roleTile, middleForkTile] <;> split_ifs <;> simp_all
  | gate bay => simp [roleTile, gateTile] <;> split_ifs <;> simp_all

/-- Guide faces use a disjoint label constructor. -/
theorem guide_noBridgeOne (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ guidePiece p s) :
    NoBridgeOne x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro e q st bit k
  simp only [guideTile]
  split_ifs <;> simp

/-- Excursions carry a separate label constructor on both faces. -/
theorem noBridgeOne_excursionPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ excursionPiece p s b) :
    NoBridgeOne x.2 := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  intro e q st bit k
  simp only [excursionTile]
  split_ifs <;> simp

/-- The native Lo tail carries only Lo and guide labels. -/
theorem noBridgeOne_nativeLoTail (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ ((if p then oddLoTail p s b else evenLoTail p s b).map fun (q,t) =>
      (q,changedLoTile p s b q t))) : NoBridgeOne x.2 := by
  obtain ⟨⟨q,t⟩,hr,rfl⟩ := List.mem_map.mp hx
  apply noBridgeOne_changedLoTile
  cases p
  · exact noBridgeOne_evenLoTail false s b (q,t) (by simpa using hr)
  · exact noBridgeOne_oddLoTail true s b (q,t) (by simpa using hr)

end Tile.Construction.Passes.Fan.ReturnBridgeExclusion



end

-- source: Tile.Construction.Passes.Fan.ReturnExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReturnExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

theorem noReturnPath_readerTile (p : Parity) (s : State) (b : Bool)
    (r : Role) : NoReturnPath (readerTile p s b r) := by
  intro e q st bit k hk
  cases r <;> simp [readerTile] <;> split_ifs <;> simp_all

theorem noReturnPath_readerPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ readerPiece p s b) : NoReturnPath x.2 := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hx
  rw [← hr]
  exact noReturnPath_readerTile p s b r

theorem noReturnPath_startTile (p : Parity) (s : State) (b : Bool) :
    NoReturnPath (startTile p s b) := by
  cases p <;> intro e q st bit k hk
  all_goals simp only [startTile,Bool.false_eq_true,↓reduceIte,tile2]
  all_goals split_ifs <;> simp_all

theorem noReturnPath_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoReturnPath (startSecondTile p s b) := by
  intro e q st bit k hk; simp only [startSecondTile,tile2]; split_ifs <;> simp_all

theorem noReturnPath_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoReturnPath (bridgeStartTile p s b) := by
  intro e q st bit k hk; simp only [bridgeStartTile,tile2]; split_ifs <;> simp_all

theorem noReturnPath_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoReturnPath (northCornerTile p s b) := by
  intro e q st bit k hk; simp only [northCornerTile,tile2]; split_ifs <;> simp_all

theorem noReturnPath_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoReturnPath (northRunTile p s b i) := by
  intro e q st bit k hk; simp only [northRunTile,tile2]; split_ifs <;> simp_all

theorem noReturnPath_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoReturnPath x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals intro e q st bit k hk
  all_goals simp only [tile2]
  all_goals split_ifs <;> simp_all <;> omega

theorem noReturnPath_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoReturnPath x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals intro e q st bit k hk
  all_goals simp only [tile2]
  all_goals split_ifs <;> simp_all <;> omega

theorem noReturnPath_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoReturnPath x.2 := by
  cases p
  · simp [rawStorePiece, noReturnPath_startTile, noReturnPath_bridgeStartTile,
      noReturnPath_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noReturnPath_northRunTile false s b i
    · exact noReturnPath_evenTerminal false s b (a, t) h
  · simp [rawStorePiece, noReturnPath_startTile, noReturnPath_startSecondTile,
      noReturnPath_bridgeStartTile, noReturnPath_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noReturnPath_northRunTile true s b i
    · exact noReturnPath_oddTerminal true s b (a, t) h

theorem noReturnPath_changedStoreTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoReturnPath t) :
    NoReturnPath (changedStoreTile p s b q t) := by
  intro e r st bit k hk
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht e r st bit k hk

/-- Native store rows and their inserted bridge have no positive returnPath receiver. -/
theorem noReturnPath_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeStorePiece p s b, NoReturnPath x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q, t⟩, hraw, hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoReturnPath t := noReturnPath_rawStorePiece p s b (q, t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · intro e q st bit k hk; simp only [storeBridge,tile2]; split_ifs <;> simp_all
    · simpa only [hbridge] using noReturnPath_changedStoreTile p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noReturnPath_changedStoreTile p s b q t ht

theorem noReturnPath_changedLoTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoReturnPath t) :
    NoReturnPath (changedLoTile p s b q t) := by
  intro e r st bit k hk
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht e r st bit k hk

theorem noReturnPath_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoReturnPath x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals intro e q st bit k hk
  all_goals simp only [tile2]
  all_goals split_ifs <;> simp_all <;> omega

theorem noReturnPath_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoReturnPath x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  intro e q st bit k hk; simp only [storeBridge,tile2]; split_ifs <;> simp_all

theorem noReturnPath_forkTile (p : Parity) (s : State) (b : Bool) :
    NoReturnPath (forkTile p s b) := by
  intro e q st bit k hk
  simp only [forkTile]
  split_ifs <;> cases q <;> simp_all

open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

theorem roleTile_noReturnPath (p : Parity)
    (r : Tile.Construction.Passes.Fan.StructuralRouteRoles.Role) :
    NoReturnPath (roleTile p r) := by
  intro e q st bit k hk
  cases r with
  | tail i =>
      exact serialTile_ne_label (tailPoints 31) (31, 1, 0)
        (.resetStart p .live) (fun j => .route p (.tailEdge j))
        (some (xm, .route p .tailFork)) i (.north (.returnPath (transition q st bit) k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerFirst i =>
      exact serialTile_ne_label (lowerPoints true 31) (31, 8, 5)
        (.route p (.lowerStart true)) (fun j => .route p (.lowerEdge true j))
        (some (xm, .west p .entrance)) i (.north (.returnPath (transition q st bit) k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | lowerMiddle i =>
      exact serialTile_ne_label (lowerPoints false 31) (31, 8, 5)
        (.route p (.lowerStart false)) (fun j => .route p (.lowerEdge false j))
        (some (xm, .west p .entrance)) i (.north (.returnPath (transition q st bit) k))
        (by simp) (by intro j; simp)
        (by intro d l h; cases h; simp) e
  | head i =>
      have hbase := serialTile_ne_label (headPoints (-1)) (-1, 8, 5)
        (.route p .upperStart) (fun j => .route p (.headEdge j))
        none i (.north (.returnPath (transition q st bit) k)) (by simp)
        (by intro j; simp) (by intro d l h; cases h) e
      by_cases he : e = zp
      · cases hbay : forkBay (-1) (point (headPoints (-1)) i) with
        | none => simpa [roleTile,headTile,he,hbay] using hbase
        | some bay => simp [roleTile,headTile,he,hbay]
      · simpa [roleTile,headTile,he] using hbase
  | tailFork => simp [roleTile, tailForkTile] <;> split_ifs <;> simp_all
  | west i => simp [roleTile, westTile] <;> split_ifs <;> simp_all
  | middleFork => simp [roleTile, middleForkTile] <;> split_ifs <;> simp_all
  | gate bay => simp [roleTile, gateTile] <;> split_ifs <;> simp_all

/-- Guide faces use a disjoint label constructor. -/
theorem guide_noReturnPath (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ guidePiece p s) :
    NoReturnPath x.2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro e q st bit k hk
  simp only [guideTile]
  split_ifs <;> simp

/-- Excursions carry a separate label constructor on both faces. -/
theorem noReturnPath_excursionPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label) (hx : x ∈ excursionPiece p s b) :
    NoReturnPath x.2 := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  intro e q st bit k hk
  simp only [excursionTile]
  split_ifs <;> simp

/-- The native Lo tail carries only Lo and guide labels. -/
theorem noReturnPath_nativeLoTail (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ ((if p then oddLoTail p s b else evenLoTail p s b).map fun (q,t) =>
      (q,changedLoTile p s b q t))) : NoReturnPath x.2 := by
  obtain ⟨⟨q,t⟩,hr,rfl⟩ := List.mem_map.mp hx
  apply noReturnPath_changedLoTile
  cases p
  · exact noReturnPath_evenLoTail false s b (q,t) (by simpa using hr)
  · exact noReturnPath_oddLoTail true s b (q,t) (by simpa using hr)

/-- The inserted return bridge uses its separate bridge port constructor. -/
theorem noReturnPath_returnBridge (p : Parity) (s : State) (b : Bool) :
    NoReturnPath (returnBridge p s b).2 := by
  intro e q st bit k hk
  simp only [returnBridge,tile2]
  split_ifs <;> simp

end Tile.Construction.Passes.Fan.ReturnExclusion



end

-- source: Tile.Construction.Passes.Fan.RouteComposition
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.RouteComposition

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fan.Core

/-- Extra occupied cells preserve a local step when its next position stays vacant. -/
theorem localStep_enlarge (S : System 3 Label) (index : PortIndex 3 Label)
    (A B : Finset (Position 3)) (row : SingletonRow 3 Label)
    (h : LocalStepOK S index A row) (hsub : A ⊆ B) (hfresh : row.next.1 ∉ B) :
    LocalStepOK S index B row := by
  refine ⟨h.1,hfresh,h.2.2.1,?_⟩
  intro d hd
  rcases h.2.2.2 d hd with hb | he
  · exact Or.inl (hsub hb)
  · exact Or.inr he

/-- A disjoint earlier component may be added to every occupied prefix of a route. -/
theorem route_addOccupied (S : System 3 Label) (index : PortIndex 3 Label)
    (A extra : Finset (Position 3)) (moves : List (PhysicalMove 3 Label))
    (h : RouteOK S index A moves)
    (hdis : ∀ m ∈ moves, m.1 ∉ extra) : RouteOK S index (A ∪ extra) moves := by
  induction moves generalizing A with
  | nil => trivial
  | cons a moves ih =>
    cases moves with
    | nil => trivial
    | cons b rest =>
      rcases h with ⟨⟨d,hd⟩,ht⟩
      refine ⟨⟨d,localStep_enlarge S index A (A ∪ extra) _ hd Finset.subset_union_left ?_⟩,?_⟩
      · intro hb
        rcases Finset.mem_union.mp hb with hb | hb
        · exact hd.2.1 hb
        · exact hdis b (by simp) hb
      · have hr := ih (insert a.1 A) ht (fun m hm => hdis m (List.mem_cons_of_mem a hm))
        simpa only [Finset.insert_union] using hr

/-- Two route components share one sentinel, which is consumed only by the second. -/
theorem route_splice (S : System 3 Label) (index : PortIndex 3 Label)
    (A : Finset (Position 3)) (pre : List (PhysicalMove 3 Label))
    (sentinel : PhysicalMove 3 Label) (post : List (PhysicalMove 3 Label))
    (hpre : RouteOK S index A (pre ++ [sentinel]))
    (hpost : RouteOK S index (occupiedAfter A pre) (sentinel :: post)) :
    RouteOK S index A (pre ++ sentinel :: post) := by
  induction pre generalizing A with
  | nil => exact hpost
  | cons a pre ih =>
    cases pre with
    | nil => exact ⟨hpre.1,hpost⟩
    | cons b rest =>
      exact ⟨hpre.1,ih (insert a.1 A) hpre.2 hpost⟩

end Tile.Construction.Passes.Fan.RouteComposition



end

-- source: Tile.Construction.Passes.Fan.ExcursionExit
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ExcursionExit

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.ATAM

open Tile.Construction.Passes.Fan.ExcursionReceivers

/-- Convert a proved canonical fibre into the executable index query used
by LocalStepOK. Blank producer faces are deliberately outside this adapter. -/
theorem indexedIncoming_of_fibre (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (t target : PhysicalTile 3 Label) (d : Direction 3) (g : Label)
    (hface : t d = some g)
    (hfibre : canonicalFanFamily.fibre d.opposite (some g) = {target}) :
    indexedIncoming S (canonicalIndex S.tileSet) t d = {target} := by
  rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
  ext u
  rw [mem_incomingTiles,hface]
  constructor
  · rintro ⟨hu,hbond⟩
    obtain ⟨g',hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hf : u d.opposite = some g := by rw [hg,Option.some.inj he]
    have hm := Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using hu,hf⟩
    rw [hfibre] at hm
    exact hm
  · intro hu
    have hm : u ∈ canonicalFanFamily.fibre d.opposite (some g) := by
      rw [hfibre]; exact hu
    obtain ⟨hs,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    exact ⟨by simpa only [hstock] using hs,
      (GluePhysics.bond_pos_iff S.glue _ _).mpr ⟨g,hf,rfl,hpos g⟩⟩

end Tile.Construction.Passes.Fan.ExcursionExit



end

-- source: Tile.Construction.Passes.Fan.StoreStart
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StoreStart

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

/-- Full transition labels retain the source parity, state and read bit. -/
theorem transition_key (p q : Parity) (s u : State) (b c : Bool)
    (h : transition q u c = transition p s b) : q = p ∧ u = s ∧ c = b := by
  exact ⟨congrArg Transition.parity h,congrArg Transition.current h,
    congrArg Transition.readBit h⟩

end Tile.Construction.Passes.Fan.StoreStart



end

-- source: Tile.Construction.Passes.Fan.ReturnReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReturnReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

open Tile.Construction.Passes.Fan.StructuralReturn

/-- The four source return polylines do not immediately reverse. -/
theorem no_reverse (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length) :
    toward (returnPoint p w i) (predecessor p w i) ≠
      toward (returnPoint p w i) (successor p w i) := by
  decide +revert

/-- The original return row receives its own private path index. -/
theorem incoming_face (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    returnTile p s b i (toward (returnPoint p (output s b).1 i)
      (predecessor p (output s b).1 i)) =
      some (.north (.returnPath (transition p s b) i.val)) := by
  simp [returnTile]

/-- An internal original return row emits the successor index. -/
theorem outgoing_face (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length)
    (hi : i.val + 1 < (returnPoints p (output s b).1).length) :
    returnTile p s b i (toward (returnPoint p (output s b).1 i)
      (successor p (output s b).1 i)) =
      some (.north (.returnPath (transition p s b) (i.val+1))) := by
  simp [returnTile,Ne.symm (no_reverse p (output s b).1 i),hi]

/-- The native return patch can remove a path face, but cannot create one. -/
theorem changed_path_source (p : Parity) (s : State) (b : Bool)
    (j : Fin (returnPoints p (output s b).1).length) (e : Direction 3)
    (tr : Transition) (k : Nat)
    (hf : changedReturnTile p s b j e = some (.north (.returnPath tr k))) :
    returnTile p s b j e = some (.north (.returnPath tr k)) := by
  simp only [changedReturnTile] at hf
  split_ifs at hf <;> try (solve | simp at hf)
  exact hf

/-- Return path labels retain parity, state and the read bit. -/
theorem receiver_label (q p : Parity) (u s : State) (c b : Bool)
    (j : Fin (returnPoints q (output u c).1).length) (e : Direction 3) (k : Nat)
    (hf : returnTile q u c j e = some (.north (.returnPath (transition p s b) k))) :
    q = p ∧ u = s ∧ c = b := by
  simp only [returnTile] at hf
  split_ifs at hf <;> try (solve | simp at hf)
  all_goals
    have h := (NorthPort.returnPath.inj (Label.north.inj (Option.some.inj hf))).1
    exact Tile.Construction.Passes.Fan.StoreStart.transition_key p q s u b c h

/-- The opposite face of an internal producer selects its successor row. -/
theorem receiver_index (p : Parity) (s : State) (b : Bool)
    (i j : Fin (returnPoints p (output s b).1).length)
    (hi : i.val + 1 < (returnPoints p (output s b).1).length)
    (hf : returnTile p s b j
      (toward (returnPoint p (output s b).1 i) (successor p (output s b).1 i)).opposite =
      some (.north (.returnPath (transition p s b) (i.val+1)))) : j.val = i.val+1 := by
  let w := (output s b).1
  let d := toward (returnPoint p w i) (successor p w i)
  change returnTile p s b j d.opposite = _ at hf
  by_cases hin : d.opposite = toward (returnPoint p w j) (predecessor p w j)
  · rw [hin,incoming_face] at hf
    exact (NorthPort.returnPath.inj (Label.north.inj (Option.some.inj hf))).2
  · by_cases hout : d.opposite = toward (returnPoint p w j) (successor p w j)
    · dsimp [w] at hin hout
      simp only [returnTile] at hf
      rw [if_neg hin,if_pos hout] at hf
      split_ifs at hf <;> try (solve | simp at hf)
      have he := (NorthPort.returnPath.inj (Label.north.inj (Option.some.inj hf))).2
      have hj : j = i := Fin.ext (by omega)
      subst j
      exact False.elim (Direction.opposite_ne_self d hout)
    · dsimp [w] at hin hout
      simp [returnTile,hin,hout] at hf

/-- Consecutive original return vertices see opposite sides of the same edge. -/
theorem adjacent_opposite (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length)
    (hi : i.val+1 < (returnPoints p w).length) :
    (toward (returnPoint p w i) (successor p w i)).opposite =
      toward (returnPoint p w ⟨i.val+1,hi⟩) (predecessor p w ⟨i.val+1,hi⟩) := by
  decide +revert

/-- A descending bridge producer receives from above, never from below. -/
theorem crossDown_not_incoming (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) (hc : crossesDown p w i = true) :
    toward (returnPoint p w i) (predecessor p w i) ≠ ym := by
  decide +revert

/-- The native incoming path face survives away from the crossing and first row. -/
theorem changed_incoming_face (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) (hi : 0 < i.val)
    (hc : crossesIn p (output s b).1 i = false) :
    changedReturnTile p s b i (toward (returnPoint p (output s b).1 i)
      (predecessor p (output s b).1 i)) =
      some (.north (.returnPath (transition p s b) i.val)) := by
  have hn : i.val ≠ 0 := by omega
  by_cases hd : crossesDown p (output s b).1 i = true
  · simp [changedReturnTile,hn,hc,hd,crossDown_not_incoming p (output s b).1 i hd,incoming_face]
  · simp [changedReturnTile,hn,hc,hd,incoming_face]

/-- Every native internal-path receiver has the original semantic key and
successor index, even in the presence of return bridge and excursion patches. -/
theorem native_receiver_index (q p : Parity) (u s : State) (c b : Bool)
    (i : Fin (returnPoints p (output s b).1).length)
    (j : Fin (returnPoints q (output u c).1).length)
    (hi : i.val+1 < (returnPoints p (output s b).1).length)
    (hf : changedReturnTile q u c j
      (toward (returnPoint p (output s b).1 i) (successor p (output s b).1 i)).opposite =
      some (.north (.returnPath (transition p s b) (i.val+1)))) :
    q = p ∧ u = s ∧ c = b ∧ j.val = i.val+1 := by
  have hr := changed_path_source q u c j _ _ _ hf
  obtain ⟨hq,hu,hc⟩ := receiver_label q p u s c b j _ _ hr
  subst q; subst u; subst c
  exact ⟨rfl,rfl,rfl,receiver_index p s b i j hi hr⟩

/-- The first return row leaves away from both excursion-patched faces. -/
theorem first_outgoing (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length)
    (hi : i.val = 0) :
    toward (returnPoint p w i) (successor p w i) ≠ xm ∧
    toward (returnPoint p w i) (successor p w i) ≠ zm := by
  decide +revert

/-- The row below the inserted bridge leaves away from its patched input face. -/
theorem crossIn_not_outgoing (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) (hc : crossesIn p w i = true) :
    toward (returnPoint p w i) (successor p w i) ≠ yp := by
  decide +revert

/-- Consecutive rows mark the two sides of the same descending insertion. -/
theorem crossing_next (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length)
    (hi : i.val+1 < (returnPoints p w).length) :
    crossesIn p w ⟨i.val+1,hi⟩ = crossesDown p w i := by
  decide +revert

/-- An internal edge that does not insert a bridge keeps its private output. -/
theorem changed_outgoing_face (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length)
    (hi : i.val+1 < (returnPoints p (output s b).1).length)
    (hc : crossesDown p (output s b).1 i = false) :
    changedReturnTile p s b i (toward (returnPoint p (output s b).1 i)
      (successor p (output s b).1 i)) =
      some (.north (.returnPath (transition p s b) (i.val+1))) := by
  simp only [changedReturnTile]
  rw [if_neg (fun h => (first_outgoing p (output s b).1 i h.1).1 h.2),
      if_neg (fun h => (first_outgoing p (output s b).1 i h.1).2 h.2),
      if_neg (by simp [hc]),
      if_neg (fun h => crossIn_not_outgoing p (output s b).1 i h.1 h.2)]
  exact outgoing_face p s b i hi

/-- The unbroken native successor receives across the producer's opposite face. -/
theorem changed_successor_face (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length)
    (hi : i.val+1 < (returnPoints p (output s b).1).length)
    (hc : crossesDown p (output s b).1 i = false) :
    changedReturnTile p s b ⟨i.val+1,hi⟩
      (toward (returnPoint p (output s b).1 i) (successor p (output s b).1 i)).opposite =
      some (.north (.returnPath (transition p s b) (i.val+1))) := by
  rw [adjacent_opposite]
  exact changed_incoming_face p s b ⟨i.val+1,hi⟩ (by change 0 < i.val+1; omega)
    (by rw [crossing_next]; exact hc)

end Tile.Construction.Passes.Fan.ReturnReceivers



end

-- source: Tile.Construction.Passes.Fan.ReturnInternal
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReturnInternal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

open Tile.Construction.Passes.Fan.ReturnReceivers

open Tile.Construction.Passes.Fan.ReturnExclusion

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.StructuralRouteRoles

/-- Receiver recovery identifies the actual patched successor tile. -/
theorem changed_receiver (p q : Parity) (s u : State) (b c : Bool)
    (i : Fin (returnPoints p (output s b).1).length)
    (hi : i.val+1 < (returnPoints p (output s b).1).length)
    (j : Fin (returnPoints q (output u c).1).length)
    (hf : changedReturnTile q u c j (out p s b i).opposite =
      some (.north (.returnPath (transition p s b) (i.val+1)))) :
    changedReturnTile q u c j = changedReturnTile p s b ⟨i.val+1,hi⟩ := by
  obtain ⟨hq,hu,hc,hj⟩ := native_receiver_index q p u s c b i j hi hf
  subst q; subst u; subst c
  have hji : j = ⟨i.val+1,hi⟩ := Fin.ext hj
  subst j
  rfl

/-- Inserted bridges cannot add a returnPath receiver to the native path. -/
theorem path_receiver (p q : Parity) (s u : State) (b c : Bool)
    (i : Fin (returnPoints p (output s b).1).length)
    (hi : i.val+1 < (returnPoints p (output s b).1).length)
    (x : PhysicalMove 3 Label) (hx : x ∈ nativeReturnPath q u c)
    (hf : x.2 (out p s b i).opposite =
      some (.north (.returnPath (transition p s b) (i.val+1)))) :
    x.2 = changedReturnTile p s b ⟨i.val+1,hi⟩ := by
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hx
  by_cases hc : crossesDown q (output u c).1 j = true
  · simp only [hc,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl
    · exact changed_receiver p q s u b c i hi j hf
    · exact False.elim (noReturnPath_returnBridge q u c _ p s b (i.val+1) (by omega) hf)
  · simp [hc] at hj
    subst x
    exact changed_receiver p q s u b c i hi j hf

/-- Classification through every station source component. -/
theorem station_receiver (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length)
    (hi : i.val+1 < (returnPoints p (output s b).1).length)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t (out p s b i).opposite =
      some (.north (.returnPath (transition p s b) (i.val+1)))) :
    t = changedReturnTile p s b ⟨i.val+1,hi⟩ := by
  obtain ⟨q,u,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hn | hfork
  · rcases List.mem_append.mp hn with hn | hg
    · unfold nativeStationPiece at hn
      rcases List.mem_append.mp hn with hn | hr
      · rcases List.mem_append.mp hn with hn | he
        · rcases List.mem_append.mp hn with hreader | hstore
          · exact False.elim (noReturnPath_readerPiece q u c (x,t) hreader _ p s b _ (by omega) hf)
          · exact False.elim (noReturnPath_nativeStorePiece q u c (x,t) hstore _ p s b _ (by omega)
              hf)
        · exact False.elim (noReturnPath_excursionPiece q u c (x,t) he _ p s b _ (by omega) hf)
      · rcases List.mem_append.mp hr with hp | hl
        · exact path_receiver p q s u b c i hi (x,t) hp hf
        · exact False.elim (noReturnPath_nativeLoTail q u c (x,t) hl _ p s b _ (by omega) hf)
    · exact False.elim (guide_noReturnPath q (nextState u c) (x,t) hg _ p s b _ (by omega) hf)
  · have he := congrArg Prod.snd (List.mem_singleton.mp hfork)
    change t = forkTile q u c at he
    rw [he] at hf
    exact False.elim (noReturnPath_forkTile q u c _ p s b _ (by omega) hf)

/-- Every native return row is generated by the actual station source. -/
theorem changed_mem_station (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    changedReturnTile p s b i ∈ stationFamily.stock := by
  apply (mem_stationFamily_stock_iff _).mpr
  let a := returnPoint p (output s b).1 i
  refine ⟨p,s,b,northShift (sourceStoreY (output s b).1) (pos a.1 a.2.1 a.2.2),?_⟩
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨i,by simp,?_⟩
  split_ifs <;> simp [a]

/-- Exact FAN-local receiving fibre on every native edge without an insertion. -/
theorem canonical_fibre (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length)
    (hi : i.val+1 < (returnPoints p (output s b).1).length)
    (hc : crossesDown p (output s b).1 i = false) :
    canonicalFanFamily.fibre (out p s b i).opposite
      (some (.north (.returnPath (transition p s b) (i.val+1)))) =
      {changedReturnTile p s b ⟨i.val+1,hi⟩} := by
  have hs : stationFamily.fibre (out p s b i).opposite
      (some (.north (.returnPath (transition p s b) (i.val+1)))) =
      {changedReturnTile p s b ⟨i.val+1,hi⟩} := by
    ext t
    rw [Tile.Construction.Family.Family.mem_fibre]
    constructor
    · rintro ⟨ht,hf⟩
      exact Finset.mem_singleton.mpr (station_receiver p s b i hi t ht hf)
    · intro ht
      have he := Finset.mem_singleton.mp ht
      subst t
      exact ⟨changed_mem_station p s b _,changed_successor_face p s b i hi hc⟩
  have hr : routeRoleFamily.fibre (out p s b i).opposite
      (some (.north (.returnPath (transition p s b) (i.val+1)))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact roleTile_noReturnPath q r _ p s b _ (by omega) hf
  have hb : bfLauncherFamily.fibre (out p s b i).opposite
      (some (.north (.returnPath (transition p s b) (i.val+1)))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    simp only [bfLauncherTile] at hf
    split_ifs at hf <;> simp_all
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union,hs,hr,hb,
      Finset.union_empty]

/-- Original first-row input is west, the face removed at the excursion landing. -/
theorem first_incoming (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length)
    (hi : i.val = 0) : toward (returnPoint p w i) (predecessor p w i) = xm := by
  decide +revert

/-- The lower side of an inserted bridge is a later row receiving from above. -/
theorem crossIn_input (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length)
    (hc : crossesIn p w i = true) :
    0 < i.val ∧ toward (returnPoint p w i) (predecessor p w i) = yp := by
  decide +revert

/-- North17 preserves adjacency exactly on edges without an inserted bridge. -/
theorem native_adjacent (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length)
    (hi : i.val+1 < (returnPoints p w).length) (hc : crossesDown p w i = false) :
    nbr (northShift (sourceStoreY w)
      (pos (returnPoint p w i).1 (returnPoint p w i).2.1 (returnPoint p w i).2.2))
      (toward (returnPoint p w i) (successor p w i)) =
    northShift (sourceStoreY w) (pos (returnPoint p w ⟨i.val+1,hi⟩).1
      (returnPoint p w ⟨i.val+1,hi⟩).2.1 (returnPoint p w ⟨i.val+1,hi⟩).2.2) := by
  decide +revert

/-- Apart from the selected output and actual native input, the source tile is blank. -/
theorem changed_blank (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length)
    (hc : crossesDown p (output s b).1 i = false) (e : Direction 3)
    (ho : e ≠ out p s b i) (hb : e ≠ back p (output s b).1 i) :
    changedReturnTile p s b i e = none := by
  simp only [changedReturnTile,hc,Bool.false_eq_true,false_and,↓reduceIte]
  split_ifs with hxm hzm hcin
  · rfl
  · exact False.elim (hb (by simpa [back,hzm.1] using hzm.2))
  · have h := crossIn_input p (output s b).1 i hcin.1
    have hn : i.val ≠ 0 := by omega
    exact False.elim (hb (by simpa [back,hn,h.2] using hcin.2))
  · simp only [returnTile]
    split_ifs with hin hout
    · by_cases hz : i.val = 0
      · exact False.elim (hxm ⟨hz,hin.trans (first_incoming p (output s b).1 i hz)⟩)
      · exact False.elim (hb (by simpa [back,hz] using hin))
    · exact False.elim (ho hout)
    · rfl

/-- Every unbroken native return edge is a local step once its source input
neighbour is occupied and its successor cell is fresh. -/
theorem localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length)
    (hi : i.val+1 < (returnPoints p (output s b).1).length)
    (hc : crossesDown p (output s b).1 i = false)
    (occupied : Finset (Position 3)) (hfresh : (move p s b ⟨i.val+1,hi⟩).1 ∉ occupied)
    (hback : nbr (move p s b i).1 (back p (output s b).1 i) ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨move p s b i,out p s b i,move p s b ⟨i.val+1,hi⟩⟩ := by
  refine ⟨native_adjacent p (output s b).1 i hi hc,hfresh,?_,?_⟩
  · apply Tile.Construction.Passes.Fan.ExcursionExit.indexedIncoming_of_fibre S hstock hpos
      _ _ (out p s b i) (.north (.returnPath (transition p s b) (i.val+1)))
    · exact changed_outgoing_face p s b i hi hc
    · exact canonical_fibre p s b i hi hc
  · intro e he
    by_cases hb : e = back p (output s b).1 i
    · subst e
      exact Or.inl hback
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      exact changed_blank p s b i hc e he hb

end Tile.Construction.Passes.Fan.ReturnInternal



end

-- source: Tile.Construction.Passes.Fan.ReturnBridgeReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReturnBridgeReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

/-- Source crossing markers select exactly the source producer index. -/
theorem crossesDown_iff (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length) :
    crossesDown p w i = true ↔ i = crossingIndex p w := by
  decide +revert

/-- The lower receiving row immediately follows the source crossing producer. -/
theorem crossesIn_iff (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length) :
    crossesIn p w i = true ↔ i = ⟨(crossingIndex p w).val+1,crossing_next_lt p w⟩ := by
  decide +revert

/-- Unpatched return rows use returnPath or Lo ports, never bridge ports. -/
theorem raw_no_bridge (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) (e : Direction 3)
    (tr : Transition) (k : Fin 2) (v : Bool) :
    returnTile p s b i e ≠ some (.north (.bridge tr k v)) := by
  simp only [returnTile]
  split_ifs <;> simp

/-- No patched return row receives the producer-side bridge label from above. -/
theorem changed_no_false (p q : Parity) (s u : State) (b c : Bool)
    (j : Fin (returnPoints q (output u c).1).length) :
    changedReturnTile q u c j yp ≠ some (.north (.bridge (transition p s b) 1 false)) := by
  simp only [changedReturnTile]
  split_ifs <;> try (solve | simp_all [yp,ym,zp,zm,xm])
  exact raw_no_bridge q u c j yp _ _ _

/-- The receiver-side bridge patch uniquely selects the successor source row. -/
theorem changed_true_receiver (p q : Parity) (s u : State) (b c : Bool)
    (j : Fin (returnPoints q (output u c).1).length)
    (hf : changedReturnTile q u c j yp = some (.north (.bridge (transition p s b) 1 true))) :
    changedReturnTile q u c j = changedReturnTile p s b
      ⟨(crossingIndex p (output s b).1).val+1,crossing_next_lt p (output s b).1⟩ := by
  simp only [changedReturnTile] at hf
  split_ifs at hf <;> try (solve | simp_all [yp,ym,zp,zm,xm])
  · have he := (NorthPort.bridge.inj (Label.north.inj (Option.some.inj hf))).1
    obtain ⟨hq,hu,hc⟩ := Tile.Construction.Passes.Fan.StoreStart.transition_key p q s u b c he
    subst q; subst u; subst c
    have hj : j = ⟨(crossingIndex p (output s b).1).val+1,crossing_next_lt p (output s b).1⟩ :=
      (crossesIn_iff p (output s b).1 j).mp (by simp_all only [and_true])
    subst j
    rfl
  · exact False.elim (raw_no_bridge q u c j yp _ _ _ hf)

end Tile.Construction.Passes.Fan.ReturnBridgeReceivers



end

-- source: Tile.Construction.Passes.Fan.ReturnBridge
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReturnBridge

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.ReturnBridgeReceivers

open Tile.Construction.Passes.Fan.ReturnBridgeExclusion

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.StructuralRouteRoles

/-- Classification in the native source path, including inserted rows. -/
theorem path_receiver (p q : Parity) (s u : State) (b c v : Bool)
    (x : PhysicalMove 3 Label) (hx : x ∈ nativeReturnPath q u c)
    (hf : x.2 yp = some (.north (.bridge (transition p s b) 1 v))) :
    x.2 = receiver p s b v := by
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hx
  have hrow : changedReturnTile q u c j yp = some (.north (.bridge (transition p s b) 1 v)) →
      changedReturnTile q u c j = receiver p s b v := by
    intro h
    cases v
    · exact False.elim (changed_no_false p q s u b c j h)
    · exact changed_true_receiver p q s u b c j h
  have hbridge : (returnBridge q u c).2 yp = some (.north (.bridge (transition p s b) 1 v)) →
      (returnBridge q u c).2 = receiver p s b v := by
    intro h
    cases v
    · simp only [returnBridge,tile2,ite_true] at h
      have he := (NorthPort.bridge.inj (Label.north.inj (Option.some.inj h))).1
      obtain ⟨hq,hu,hc⟩ := Tile.Construction.Passes.Fan.StoreStart.transition_key p q s u b c he
      subst q; subst u; subst c
      rfl
    · simp [returnBridge,tile2] at h
  by_cases hc : crossesDown q (output u c).1 j = true
  · simp only [hc,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl
    · exact hrow hf
    · exact hbridge hf
  · simp [hc] at hj
    subst x
    exact hrow hf

/-- All remaining station components exclude bridge index one. -/
theorem station_receiver (p : Parity) (s : State) (b v : Bool)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t yp = some (.north (.bridge (transition p s b) 1 v))) :
    t = receiver p s b v := by
  obtain ⟨q,u,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hn | hfork
  · rcases List.mem_append.mp hn with hn | hg
    · unfold nativeStationPiece at hn
      rcases List.mem_append.mp hn with hn | hr
      · rcases List.mem_append.mp hn with hn | he
        · rcases List.mem_append.mp hn with hreader | hstore
          · exact False.elim (noBridgeOne_readerPiece q u c (x,t) hreader yp p s b v hf)
          · exact False.elim (noBridgeOne_nativeStorePiece q u c (x,t) hstore yp p s b v hf)
        · exact False.elim (noBridgeOne_excursionPiece q u c (x,t) he yp p s b v hf)
      · rcases List.mem_append.mp hr with hp | hl
        · exact path_receiver p q s u b c v (x,t) hp hf
        · exact False.elim (noBridgeOne_nativeLoTail q u c (x,t) hl yp p s b v hf)
    · exact False.elim (guide_noBridgeOne q (nextState u c) (x,t) hg yp p s b v hf)
  · have he := congrArg Prod.snd (List.mem_singleton.mp hfork)
    change t = forkTile q u c at he
    rw [he] at hf
    exact False.elim (noBridgeOne_forkTile q u c yp p s b v hf)

/-- The crossing marker inserts the actual return bridge in its station. -/
theorem bridge_mem_station (p : Parity) (s : State) (b : Bool) :
    (returnBridge p s b).2 ∈ stationFamily.stock := by
  apply (mem_stationFamily_stock_iff _).mpr
  refine ⟨p,s,b,(returnBridge p s b).1,?_⟩
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨crossingIndex p (output s b).1,by simp,?_⟩
  simp [crossesDown_iff]

/-- Both receiving faces have the actual bridge port selected by the edge. -/
theorem receiver_face (p : Parity) (s : State) (b v : Bool) :
    receiver p s b v yp = some (.north (.bridge (transition p s b) 1 v)) := by
  cases v
  · simp [receiver,returnBridge,tile2]
  · have hi : (crossingIndex p (output s b).1).val+1 ≠ 0 := by omega
    simp [receiver,changedReturnTile,hi,crossesIn_iff,yp,ym,xm,zm]

/-- Exact receiving fibre for either edge of the inserted crossing. -/
theorem canonical_fibre (p : Parity) (s : State) (b v : Bool) :
    canonicalFanFamily.fibre yp (some (.north (.bridge (transition p s b) 1 v))) =
      {receiver p s b v} := by
  have hs : stationFamily.fibre yp (some (.north (.bridge (transition p s b) 1 v))) =
      {receiver p s b v} := by
    ext t
    rw [Tile.Construction.Family.Family.mem_fibre]
    constructor
    · rintro ⟨ht,hf⟩
      exact Finset.mem_singleton.mpr (station_receiver p s b v t ht hf)
    · intro ht
      have he := Finset.mem_singleton.mp ht
      subst t
      refine ⟨?_,receiver_face p s b v⟩
      cases v
      · exact bridge_mem_station p s b
      · exact Tile.Construction.Passes.Fan.ReturnInternal.changed_mem_station p s b
          ⟨(crossingIndex p (output s b).1).val+1,crossing_next_lt p (output s b).1⟩
  have hr : routeRoleFamily.fibre yp (some (.north (.bridge (transition p s b) 1 v))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact roleTile_noBridgeOne q r yp p s b v hf
  have hb : bfLauncherFamily.fibre yp (some (.north (.bridge (transition p s b) 1 v))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    simp [bfLauncherTile,yp,zp,zm,xp] at hf
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union,hs,hr,hb,
      Finset.union_empty]

/-- The source crossing input is distinct from its downward output. -/
theorem crossingBack_ne (p : Parity) (w : Bool) : crossingBack p w ≠ ym := by
  cases p <;> cases w <;> decide

/-- The unique crossing leaves downward at the threshold, with its source input preserved. -/
theorem crossing_geometry (p : Parity) (w : Bool) :
    returnPoint p w (crossingIndex p w) = (if p then 5 else 3,sourceStoreY w,3) ∧
    returnPoint p w ⟨(crossingIndex p w).val+1,crossing_next_lt p w⟩ =
      (if p then 5 else 3,sourceStoreY w-1,3) ∧
    Tile.Construction.Passes.Fan.StructuralGuide.toward (returnPoint p w (crossingIndex p w))
      (predecessor p w (crossingIndex p w)) = crossingBack p w ∧
    Tile.Construction.Passes.Fan.StructuralGuide.toward (returnPoint p w (crossingIndex p w))
      (successor p w (crossingIndex p w)) = ym ∧
    (crossingIndex p w).val ≠ 0 ∧ crossesIn p w (crossingIndex p w) = false := by
  cases p <;> cases w <;> decide

/-- The source tile above the bridge keeps its input and patches its downward output. -/
theorem current_tile (p : Parity) (s : State) (b : Bool) :
    (currentMove p s b).2 =
      tile2 (crossingBack p (output s b).1) (.north (.returnPath (transition p s b)
          (crossingIndex p (output s b).1).val))
        ym (.north (.bridge (transition p s b) 1 false)) := by
  have hg := crossing_geometry p (output s b).1
  have hc := (crossesDown_iff p (output s b).1 (crossingIndex p (output s b).1)).mpr rfl
  have hne := crossingBack_ne p (output s b).1
  funext e
  simp only [currentMove,Tile.Construction.Passes.Fan.ReturnInternal.move,changedReturnTile,
    hg.2.2.2.2.1,hg.2.2.2.2.2,hc,false_and,true_and,Bool.false_eq_true,↓reduceIte,
    returnTile,hg.2.2.1,hg.2.2.2.1,crossing_next_lt,tile2]
  split_ifs <;> simp_all [yp,ym]

/-- Shifted producer coordinate is one above the inserted bridge. -/
theorem current_position (p : Parity) (s : State) (b : Bool) :
    (currentMove p s b).1 = pos (if p then 5 else 3) (sourceStoreY (output s b).1+1) 3 := by
  change northShift (sourceStoreY (output s b).1)
    (pos (returnPoint p (output s b).1 (crossingIndex p (output s b).1)).1
      (returnPoint p (output s b).1 (crossingIndex p (output s b).1)).2.1
      (returnPoint p (output s b).1 (crossingIndex p (output s b).1)).2.2) = _
  rw [(crossing_geometry p (output s b).1).1]
  simp [northShift,pos]

/-- The source successor lies below the shift threshold and is not translated. -/
theorem next_position (p : Parity) (s : State) (b : Bool) :
    (nextMove p s b).1 = pos (if p then 5 else 3) (sourceStoreY (output s b).1-1) 3 := by
  change northShift (sourceStoreY (output s b).1)
    (pos (returnPoint p (output s b).1 ⟨(crossingIndex p (output s b).1).val+1,
        crossing_next_lt p (output s b).1⟩).1
      (returnPoint p (output s b).1 ⟨(crossingIndex p (output s b).1).val+1,
          crossing_next_lt p (output s b).1⟩).2.1
      (returnPoint p (output s b).1 ⟨(crossingIndex p (output s b).1).val+1,
          crossing_next_lt p (output s b).1⟩).2.2) = _
  rw [(crossing_geometry p (output s b).1).2.1]
  have hn : ¬sourceStoreY (output s b).1 ≤ sourceStoreY (output s b).1-1 := by omega
  simp [northShift,pos,hn]

/-- First half of the crossing uses the exact inserted return bridge. -/
theorem enter_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (occupied : Finset (Position 3))
    (hfresh : (returnBridge p s b).1 ∉ occupied)
    (hback : nbr (currentMove p s b).1 (crossingBack p (output s b).1) ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨currentMove p s b,ym,returnBridge p s b⟩ := by
  refine ⟨?_,hfresh,?_,?_⟩
  · rw [current_position]
    funext a
    fin_cases a <;> simp [returnBridge,nbr,Position.translate,Direction.step,AxisSign.coefficient,
                        ym,pos] <;> omega
  · apply Tile.Construction.Passes.Fan.ExcursionExit.indexedIncoming_of_fibre S hstock hpos
      _ _ ym (.north (.bridge (transition p s b) 1 false))
    · rw [current_tile]
      simp [tile2,Ne.symm (crossingBack_ne p (output s b).1)]
    · exact canonical_fibre p s b false
  · intro e he
    by_cases hb : e = crossingBack p (output s b).1
    · subst e
      exact Or.inl hback
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      rw [current_tile]
      simp [tile2,hb,he]

/-- Second half leaves the bridge through its private true port. -/
theorem leave_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (occupied : Finset (Position 3))
    (hfresh : (nextMove p s b).1 ∉ occupied)
    (hback : nbr (returnBridge p s b).1 yp ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨returnBridge p s b,ym,nextMove p s b⟩ := by
  refine ⟨?_,hfresh,?_,?_⟩
  · rw [next_position]
    funext a
    fin_cases a <;> simp [returnBridge,nbr,Position.translate,Direction.step,AxisSign.coefficient,
                        ym,pos] <;> omega
  · apply Tile.Construction.Passes.Fan.ExcursionExit.indexedIncoming_of_fibre S hstock hpos
      _ _ ym (.north (.bridge (transition p s b) 1 true))
    · simp [returnBridge,tile2,ym,yp]
    · exact canonical_fibre p s b true
  · intro e he
    by_cases hb : e = yp
    · subst e
      exact Or.inl hback
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      simp [returnBridge,tile2,hb,he]

/-- The complete inserted crossing composes both local steps with the shared bridge. -/
theorem crossing_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (occupied : Finset (Position 3))
    (hbridge : (returnBridge p s b).1 ∉ occupied)
    (hnext : (nextMove p s b).1 ∉ insert (currentMove p s b).1 occupied)
    (hback : nbr (currentMove p s b).1 (crossingBack p (output s b).1) ∈ occupied) :
    RouteOK S (canonicalIndex S.tileSet) occupied
      [currentMove p s b,returnBridge p s b,nextMove p s b] := by
  refine ⟨⟨ym,enter_localStep S hstock hpos p s b occupied hbridge hback⟩,
    ⟨⟨ym,leave_localStep S hstock hpos p s b _ hnext ?_⟩,trivial⟩⟩
  have he : nbr (returnBridge p s b).1 yp = (currentMove p s b).1 := by
    rw [current_position]
    funext a
    fin_cases a <;> simp [returnBridge,nbr,Position.translate,Direction.step,AxisSign.coefficient,
                        yp,pos] <;> omega
  rw [he]
  exact Finset.mem_insert_self _ _

end Tile.Construction.Passes.Fan.ReturnBridge



end

-- source: Tile.Construction.Passes.Fan.ReturnLo
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReturnLo

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

/-- Exact source Lo suffix after the final guide-face patch. -/
theorem nativeLo_decomposition (p : Parity) (s : State) (b : Bool) :
    ((if p then oddLoTail p s b else evenLoTail p s b).map fun (q,t) =>
      (q,changedLoTile p s b q t)) =
      (List.range (count p)).map (loMove p (nextState s b)) := by
  cases p <;> simp [oddLoTail,evenLoTail,changedLoTile,loMove,loTile,count,List.range_succ,pos]
  all_goals repeat' apply And.intro
  all_goals funext e; simp [changedLoTile,pos,tile2] <;> split_ifs <;> simp_all [xm,xp,zp]

/-- Lo receiving faces recover parity, next state and index, not the original transition. -/
theorem lo_receiver (p q : Parity) (s u : State) (i j : Nat)
    (hf : loTile q u j xm = some (.north (.lo p s i))) :
    q = p ∧ u = s ∧ j = i := by
  simpa [loTile,tile2] using hf

/-- Last original return row leaves horizontally toward the first Lo row. -/
theorem last_outgoing (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length)
    (hi : ¬i.val+1 < (returnPoints p w).length) :
    toward (returnPoint p w i) (successor p w i) = xp := by
  decide +revert

/-- Lo labels in original return rows are outputs on xp, never receivers on xm. -/
theorem raw_no_lo_xm (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) (q : Parity) (u : State) (k : Nat) :
    returnTile p s b i xm ≠ some (.north (.lo q u k)) := by
  intro hf
  simp only [returnTile] at hf
  split_ifs at hf <;> try (solve | simp at hf)
  have hd := last_outgoing p (output s b).1 i (by assumption)
  simp_all [xp,xm]

/-- Native return patches do not create any Lo receiver on xm. -/
theorem changed_no_lo_xm (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) (q : Parity) (u : State) (k : Nat) :
    changedReturnTile p s b i xm ≠ some (.north (.lo q u k)) := by
  simp only [changedReturnTile]
  split_ifs <;> try (solve | simp_all)
  exact raw_no_lo_xm p s b i q u k

end Tile.Construction.Passes.Fan.ReturnLo



end

-- source: Tile.Construction.Passes.Fan.ReturnLoRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReturnLoRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.ReturnLo Tile.Construction.Passes.Fan.ReturnLoExclusion

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.StructuralRouteRoles

/-- The shifted return path and its inserted bridge have no Lo input on xm. -/
theorem path_no_lo (p : Parity) (s : State) (b : Bool)
    (x : PhysicalMove 3 Label) (hx : x ∈ nativeReturnPath p s b)
    (q : Parity) (u : State) (k : Nat) : x.2 xm ≠ some (.north (.lo q u k)) := by
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hx
  by_cases hc : crossesDown p (output s b).1 j = true
  · simp only [hc,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl
    · exact changed_no_lo_xm p s b j q u k
    · simp [returnBridge,tile2,xm,ym,yp]
  · simp [hc] at hj
    subst x
    exact changed_no_lo_xm p s b j q u k

/-- Native Lo source occurrences are classified by their normalized next-state tile. -/
theorem native_receiver (p q : Parity) (s u : State) (b c : Bool) (k : Nat)
    (x : PhysicalMove 3 Label)
    (hx : x ∈ ((if q then oddLoTail q u c else evenLoTail q u c).map fun (a,t) =>
      (a,changedLoTile q u c a t)))
    (hf : x.2 xm = some (.north (.lo p (nextState s b) k))) :
    x.2 = loTile p (nextState s b) k := by
  rw [nativeLo_decomposition] at hx
  obtain ⟨j,_,he⟩ := List.mem_map.mp hx
  rw [← he] at hf ⊢
  obtain ⟨hq,hs,hj⟩ := lo_receiver p q (nextState s b) (nextState u c) k j hf
  subst q; subst j
  change loTile p (nextState u c) k = _
  rw [hs]

/-- Source station classification excludes all families except the native Lo tail. -/
theorem station_receiver (p : Parity) (s : State) (b : Bool) (k : Nat)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (hf : t xm = some (.north (.lo p (nextState s b) k))) :
    t = loTile p (nextState s b) k := by
  obtain ⟨q,u,c,x,hx⟩ := (mem_stationFamily_stock_iff t).mp ht
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hn | hfork
  · rcases List.mem_append.mp hn with hn | hg
    · unfold nativeStationPiece at hn
      rcases List.mem_append.mp hn with hn | hr
      · rcases List.mem_append.mp hn with hn | he
        · rcases List.mem_append.mp hn with hreader | hstore
          · exact False.elim (noLoXm_readerPiece q u c (x,t) hreader p (nextState s b) k hf)
          · exact False.elim (noLoXm_nativeStorePiece q u c (x,t) hstore p (nextState s b) k hf)
        · exact False.elim (noLoXm_excursionPiece q u c (x,t) he p (nextState s b) k hf)
      · rcases List.mem_append.mp hr with hp | hl
        · exact False.elim (path_no_lo q u c (x,t) hp p (nextState s b) k hf)
        · exact native_receiver p q s u b c k (x,t) hl hf
    · exact False.elim (guide_noLoXm q (nextState u c) (x,t) hg p (nextState s b) k hf)
  · have he := congrArg Prod.snd (List.mem_singleton.mp hfork)
    change t = forkTile q u c at he
    rw [he] at hf
    exact False.elim (noLoXm_forkTile q u c p (nextState s b) k hf)

/-- A valid suffix index is present in the source transition's actual native tail. -/
theorem lo_mem_station (p : Parity) (s : State) (b : Bool) (k : Nat) (hk : k < count p) :
    loTile p (nextState s b) k ∈ stationFamily.stock := by
  apply (mem_stationFamily_stock_iff _).mpr
  refine ⟨p,s,b,(loMove p (nextState s b) k).1,?_⟩
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  apply List.mem_append_right
  rw [nativeLo_decomposition]
  exact List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩

/-- Exact canonical Lo receiving fibre for a source-reachable next state. -/
theorem canonical_fibre (p : Parity) (s : State) (b : Bool) (k : Nat) (hk : k < count p) :
    canonicalFanFamily.fibre xm (some (.north (.lo p (nextState s b) k))) =
      {loTile p (nextState s b) k} := by
  have hs : stationFamily.fibre xm (some (.north (.lo p (nextState s b) k))) =
      {loTile p (nextState s b) k} := by
    ext t
    rw [Tile.Construction.Family.Family.mem_fibre]
    constructor
    · rintro ⟨ht,hf⟩
      exact Finset.mem_singleton.mpr (station_receiver p s b k t ht hf)
    · intro ht
      have he := Finset.mem_singleton.mp ht
      subst t
      exact ⟨lo_mem_station p s b k hk,by simp [loTile,tile2]⟩
  have hr : routeRoleFamily.fibre xm (some (.north (.lo p (nextState s b) k))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile q r = t at he
    rw [← he] at hf
    exact roleTile_noLoXm q r p (nextState s b) k hf
  have hb : bfLauncherFamily.fibre xm (some (.north (.lo p (nextState s b) k))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨ht,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨q,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change bfLauncherTile q = t at he
    rw [← he] at hf
    simp [bfLauncherTile,xm,zp,zm,xp] at hf
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union,hs,hr,hb,
      Finset.union_empty]

/-- A horizontal internal Lo edge retains its canonical private receiver. -/
theorem localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (k : Nat) (hk : k+1 < count p)
    (occupied : Finset (Position 3)) (hfresh : (loMove p (nextState s b) (k+1)).1 ∉ occupied)
    (hback : nbr (loMove p (nextState s b) k).1 xm ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨loMove p (nextState s b) k,xp,loMove p (nextState s b) (k+1)⟩ := by
  refine ⟨?_,hfresh,?_,?_⟩
  · funext a
    fin_cases a <;> simp [loMove,nbr,Position.translate,Direction.step,AxisSign.coefficient,xp,
                        pos] <;> omega
  · apply Tile.Construction.Passes.Fan.ExcursionExit.indexedIncoming_of_fibre S hstock hpos
      _ _ xp (.north (.lo p (nextState s b) (k+1)))
    · simp [loMove,loTile,tile2,hk,xp,xm]
    · exact canonical_fibre p s b (k+1) hk
  · intro e he
    by_cases hb : e = xm
    · subst e
      exact Or.inl hback
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      simp [loMove,loTile,tile2,hb,he]

/-- The normalized Lo suffix runs from its actual last-return predecessor.
The odd suffix is a single sentinel; the even suffix checks both internal edges. -/
theorem suffix_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet) {pos (if p then 6 else 4) 1 0}
      ((List.range (count p)).map (loMove p (nextState s b))) := by
  cases p
  · change RouteOK S (canonicalIndex S.tileSet) {pos 4 1 0}
      [loMove false (nextState s b) 0,loMove false (nextState s b) 1,loMove false (nextState s b) 2]
    refine ⟨⟨xp,localStep S hstock hpos false s b 0 (by decide) _ ?_ ?_⟩,
      ⟨⟨xp,localStep S hstock hpos false s b 1 (by decide) _ ?_ ?_⟩,trivial⟩⟩
    all_goals dsimp only [loMove]
    all_goals decide
  · trivial

end Tile.Construction.Passes.Fan.ReturnLoRoute



end

-- source: Tile.Construction.Passes.Fan.ReturnLoEntry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReturnLoEntry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.ReturnLo

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

/-- The final row lies on the ground horizontal exit and misses every native patch. -/
theorem last_geometry (p : Parity) (w : Bool) :
    returnPoint p w (lastIndex p w) = (if p then 6 else 4,1,0) ∧
    toward (returnPoint p w (lastIndex p w)) (predecessor p w (lastIndex p w)) = xm ∧
    toward (returnPoint p w (lastIndex p w)) (successor p w (lastIndex p w)) = xp ∧
    (lastIndex p w).val ≠ 0 ∧ crossesDown p w (lastIndex p w) = false ∧
    crossesIn p w (lastIndex p w) = false := by
  cases p <;> cases w <;> decide

/-- The last source row is untranslated at y=1. -/
theorem last_position (p : Parity) (s : State) (b : Bool) :
    (lastMove p s b).1 = pos (if p then 6 else 4) 1 0 := by
  change northShift (sourceStoreY (output s b).1)
    (pos (returnPoint p (output s b).1 (lastIndex p (output s b).1)).1
      (returnPoint p (output s b).1 (lastIndex p (output s b).1)).2.1
      (returnPoint p (output s b).1 (lastIndex p (output s b).1)).2.2) = _
  rw [(last_geometry p (output s b).1).1]
  cases hw : (output s b).1 <;> simp [northShift,sourceStoreY,hw,pos]

/-- Exact last-row tile exposes its source returnPath input and Lo0 output. -/
theorem last_tile (p : Parity) (s : State) (b : Bool) :
    (lastMove p s b).2 =
      tile2 xm (.north (.returnPath (transition p s b) (lastIndex p (output s b).1).val))
        xp (.north (.lo p (nextState s b) 0)) := by
  have hg := last_geometry p (output s b).1
  have hn : ¬(lastIndex p (output s b).1).val+1 < (returnPoints p (output s b).1).length := by
    simp only [lastIndex]
    omega
  funext e
  simp [lastMove,Tile.Construction.Passes.Fan.ReturnInternal.move,changedReturnTile,hg.2.2.2.1,
    hg.2.2.2.2.1,hg.2.2.2.2.2,returnTile,hg.2.1,hg.2.2.1,hn,tile2]

/-- The last native return tile selects the normalized, source-reachable Lo0 receiver. -/
theorem localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (occupied : Finset (Position 3))
    (hfresh : (loMove p (nextState s b) 0).1 ∉ occupied)
    (hback : nbr (lastMove p s b).1 xm ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨lastMove p s b,xp,loMove p (nextState s b) 0⟩ := by
  refine ⟨?_,hfresh,?_,?_⟩
  · rw [last_position]
    funext a
    cases p <;> fin_cases a <;>
      simp [loMove,nbr,Position.translate,Direction.step,AxisSign.coefficient,xp,pos]
  · apply Tile.Construction.Passes.Fan.ExcursionExit.indexedIncoming_of_fibre S hstock hpos
      _ _ xp (.north (.lo p (nextState s b) 0))
    · rw [last_tile]
      simp [tile2,xp,xm]
    · exact Tile.Construction.Passes.Fan.ReturnLoRoute.canonical_fibre p s b 0
        (by cases p <;> decide)
  · intro e he
    by_cases hb : e = xm
    · subst e
      exact Or.inl hback
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      apply incomingTiles_of_blank
      rw [last_tile]
      simp [tile2,hb,he]

end Tile.Construction.Passes.Fan.ReturnLoEntry



end

-- source: Tile.Construction.Passes.Fan.ReturnRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReturnRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralReturn Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- A source row consumes exactly its own native footprint. -/
theorem occupied_succ (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length) :
    occupied p w (i.val+1) = if crossesDown p w i then
      insert (bridgePos p w) (insert (atPos p w i) (occupied p w i.val))
    else insert (atPos p w i) (occupied p w i.val) := by
  have hfilter : (Finset.univ.filter fun j : Fin (returnPoints p w).length => j.val < i.val+1) =
      insert i (Finset.univ.filter fun j : Fin (returnPoints p w).length => j.val < i.val) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]
    omega
  simp only [occupied,hfilter,Finset.biUnion_insert]
  cases hc : crossesDown p w i <;>
    simp [footprint,hc,Finset.insert_union,Finset.insert_comm]

/-- Empty source prefix retains only the excursion endpoint. -/
theorem occupied_zero (p : Parity) (w : Bool) : occupied p w 0 = {parent w} := by
  simp [occupied]

/-- The actual input neighbour is already placed in every source prefix. -/
theorem input_occupied (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length) :
    nbr (atPos p w i) (Tile.Construction.Passes.Fan.ReturnInternal.back p w i) ∈
        occupied p w i.val := by
  simp only [occupied,Finset.mem_insert,Finset.mem_biUnion,Finset.mem_filter,
    Finset.mem_univ,true_and]
  cases p <;> cases w <;> decide +revert

/-- The next original return row is fresh before its producer is consumed. -/
theorem next_fresh (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length)
    (hi : i.val+1 < (returnPoints p w).length) :
    atPos p w ⟨i.val+1,hi⟩ ∉ occupied p w i.val := by
  simp only [occupied,Finset.mem_insert,Finset.mem_biUnion,Finset.mem_filter,
    Finset.mem_univ,true_and]
  cases p <;> cases w <;> decide +revert

/-- The inserted bridge is fresh at the uniquely marked producer. -/
theorem bridge_fresh (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length)
    (hc : crossesDown p w i = true) : bridgePos p w ∉ occupied p w i.val := by
  simp only [occupied,Finset.mem_insert,Finset.mem_biUnion,Finset.mem_filter,
    Finset.mem_univ,true_and]
  cases p <;> cases w <;> decide +revert

/-- The source successor is fresh after consuming the crossing producer. -/
theorem bridge_next_fresh (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length)
    (hi : i.val+1 < (returnPoints p w).length) (hc : crossesDown p w i = true) :
    atPos p w ⟨i.val+1,hi⟩ ∉ insert (atPos p w i) (occupied p w i.val) := by
  have hn : atPos p w ⟨i.val+1,hi⟩ ≠ atPos p w i := by
    cases p <;> cases w <;> decide +revert
  simpa only [Finset.mem_insert,not_or] using And.intro hn (next_fresh p w i hi)

/-- The crossing-specific source input blocker is in the earlier native prefix. -/
theorem bridge_input_occupied (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length)
    (hc : crossesDown p w i = true) :
    nbr (atPos p w i) (Tile.Construction.Passes.Fan.ReturnBridge.crossingBack p w) ∈
        occupied p w i.val := by
  have hb : Tile.Construction.Passes.Fan.ReturnBridge.crossingBack p w =
      Tile.Construction.Passes.Fan.ReturnInternal.back p w i := by
    cases p <;> cases w <;> decide +revert
  rw [hb]
  exact input_occupied p w i

/-- Native source rows stay west of the first Lo column. -/
theorem atPos_x_lt (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length) :
    atPos p w i 0 < (if p then 7 else 5) := by
  cases p <;> cases w <;> decide +revert

/-- Every Lo target lies strictly beyond the complete source return path. -/
theorem lo_fresh (p : Parity) (w : Bool) (k : Fin (Tile.Construction.Passes.Fan.ReturnLo.count p)) :
    pos ((if p then 7 else 5)+(k.val : Int)) 1 0 ∉ occupied p w (returnPoints p w).length := by
  intro hm
  simp only [occupied,Finset.mem_insert,Finset.mem_biUnion] at hm
  rcases hm with he | ⟨i,_,hm⟩
  · have hx := congrFun he 0
    cases p <;> simp [parent,pos] at hx <;> omega
  · have hx := atPos_x_lt p w i
    cases hc : crossesDown p w i <;> simp [footprint,hc] at hm
    · have he := congrFun hm 0
      simp [pos] at he
      omega
    · rcases hm with he | he
      · have he := congrFun he 0
        simp [pos] at he
        omega
      · have he := congrFun he 0
        cases p <;> simp [bridgePos,pos] at he <;> omega

/-- Every earlier source row occurs in its native footprint. -/
theorem atPos_mem_occupied (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) (k : Nat) (hi : i.val < k) :
    atPos p w i ∈ occupied p w k := by
  apply Finset.mem_insert_of_mem
  apply Finset.mem_biUnion.mpr
  refine ⟨i,by simp [hi],?_⟩
  cases hc : crossesDown p w i <;> simp [footprint,hc]

/-- The last original return row is present before the Lo suffix begins. -/
theorem lo_parent_occupied (p : Parity) (w : Bool) :
    pos (if p then 6 else 4) 1 0 ∈ occupied p w (returnPoints p w).length := by
  have he : atPos p w (Tile.Construction.Passes.Fan.ReturnLoEntry.lastIndex p w) =
      pos (if p then 6 else 4) 1 0 := by
    cases p <;> cases w <;> decide
  rw [← he]
  exact atPos_mem_occupied p w _ _ (Tile.Construction.Passes.Fan.ReturnLoEntry.lastIndex p w).isLt

/-- Extending the source index only adds occupied native footprints. -/
theorem occupied_mono (p : Parity) (w : Bool) {j k : Nat} (hjk : j ≤ k) :
    occupied p w j ⊆ occupied p w k := by
  intro a ha
  simp only [occupied,Finset.mem_insert,Finset.mem_biUnion,Finset.mem_filter,
    Finset.mem_univ,true_and] at ha ⊢
  rcases ha with h | ⟨i,hi,ha⟩
  · exact Or.inl h
  · exact Or.inr ⟨i,by omega,ha⟩

/-- Lo0 is fresh even before its final return producer is consumed. -/
theorem first_lo_fresh (p : Parity) (w : Bool) :
    pos (if p then 7 else 5) 1 0 ∉
        occupied p w (Tile.Construction.Passes.Fan.ReturnLoEntry.lastIndex p w).val := by
  have h := lo_fresh p w ⟨0,by cases p <;> decide⟩
  simp only [Nat.cast_zero,add_zero] at h
  exact fun hm => h (occupied_mono p w
    (Nat.le_of_lt (Tile.Construction.Passes.Fan.ReturnLoEntry.lastIndex p w).isLt) hm)

/-- The final return row's west input has already been placed. -/
theorem last_input_occupied (p : Parity) (w : Bool) :
    nbr (atPos p w (Tile.Construction.Passes.Fan.ReturnLoEntry.lastIndex p w)) xm ∈
      occupied p w (Tile.Construction.Passes.Fan.ReturnLoEntry.lastIndex p w).val := by
  have hb : Tile.Construction.Passes.Fan.ReturnInternal.back p w
      (Tile.Construction.Passes.Fan.ReturnLoEntry.lastIndex p w) = xm := by
    cases p <;> cases w <;> decide
  simpa only [hb] using input_occupied p w (Tile.Construction.Passes.Fan.ReturnLoEntry.lastIndex p
      w)

/-- Exact original flatMap grammar, with no route reconstruction or table adapter. -/
theorem nativePath_decomposition (p : Parity) (s : State) (b : Bool) :
    nativeReturnPath p s b =
      (List.finRange (returnPoints p (output s b).1).length).flatMap (expanded p s b) := rfl

/-- Dropping an indexed prefix exposes exactly the next original source row. -/
theorem drop_cons_at {α : Type} (xs : List α) (k : Nat) (hk : k < xs.length) :
    xs.drop k = xs[k] :: xs.drop (k+1) := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons a xs ih =>
    cases k with
    | zero => rfl
    | succ k => simpa using ih k (by simpa using hk)

/-- Each source expansion begins with the original translated row. -/
theorem expanded_head (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    expanded p s b i = Tile.Construction.Passes.Fan.ReturnInternal.move p s b i ::
      (if crossesDown p (output s b).1 i then [returnBridge p s b] else []) := by
  cases hc : crossesDown p (output s b).1 i <;> simp [expanded,hc]

/-- The checked Lo suffix accepts the entire native-path prefix as occupied context. -/
theorem lo_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet)
      (occupied p (output s b).1 (returnPoints p (output s b).1).length)
      ((List.range (Tile.Construction.Passes.Fan.ReturnLo.count p)).map
        (Tile.Construction.Passes.Fan.ReturnLo.loMove p (nextState s b))) := by
  have hr := Tile.Construction.Passes.Fan.RouteComposition.route_addOccupied S
      (canonicalIndex S.tileSet)
    {pos (if p then 6 else 4) 1 0}
    (occupied p (output s b).1 (returnPoints p (output s b).1).length) _
    (Tile.Construction.Passes.Fan.ReturnLoRoute.suffix_route S hstock hpos p s b) (by
      intro m hm
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hm
      exact lo_fresh p (output s b).1 ⟨k,List.mem_range.mp hk⟩)
  have hu : {pos (if p then 6 else 4) 1 0} ∪
      occupied p (output s b).1 (returnPoints p (output s b).1).length =
      occupied p (output s b).1 (returnPoints p (output s b).1).length := by
    simp [Finset.singleton_union,lo_parent_occupied]
  simpa only [hu] using hr

/-- One original source row expands into one edge or the checked crossing pair,
ending at the shared successor sentinel. -/
theorem expanded_step (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length)
    (hi : i.val+1 < (returnPoints p (output s b).1).length) :
    RouteOK S (canonicalIndex S.tileSet) (occupied p (output s b).1 i.val)
      (expanded p s b i ++ [Tile.Construction.Passes.Fan.ReturnInternal.move p s b
          ⟨i.val+1,hi⟩]) := by
  cases hc : crossesDown p (output s b).1 i with
  | false =>
    simp only [expanded,hc,Bool.false_eq_true,↓reduceIte,List.cons_append,List.nil_append]
    exact ⟨⟨Tile.Construction.Passes.Fan.ReturnInternal.out p s b i,
      Tile.Construction.Passes.Fan.ReturnInternal.localStep S hstock hpos p s b i hi hc _
        (next_fresh p (output s b).1 i hi) (input_occupied p (output s b).1 i)⟩,trivial⟩
  | true =>
    have he := (Tile.Construction.Passes.Fan.ReturnBridgeReceivers.crossesDown_iff p (output s b).1
        i).mp hc
    subst i
    simpa only [expanded,hc,↓reduceIte,List.cons_append,List.nil_append,
      Tile.Construction.Passes.Fan.ReturnBridge.currentMove,
          Tile.Construction.Passes.Fan.ReturnBridge.nextMove] using
      Tile.Construction.Passes.Fan.ReturnBridge.crossing_route S hstock hpos p s b _
        (bridge_fresh p (output s b).1 _ hc)
        (bridge_next_fresh p (output s b).1 _ hi hc)
        (bridge_input_occupied p (output s b).1 _ hc)

/-- Consuming one native expansion gives precisely the next source-index cut. -/
theorem expanded_occupied (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    Tile.Construction.Passes.Fan.RouteComposition.occupiedAfter (occupied p (output s b).1 i.val)
      (expanded p s b i) = occupied p (output s b).1 (i.val+1) := by
  rw [occupied_succ]
  cases hc : crossesDown p (output s b).1 i <;>
    simp [expanded,hc,Tile.Construction.Passes.Fan.RouteComposition.occupiedAfter,
      Tile.Construction.Passes.Fan.ReturnInternal.move,atPos,bridgePos,returnBridge]

/-- The remaining expanded source path starts at its indexed native row. -/
theorem tail_head (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    ((List.finRange (returnPoints p (output s b).1).length).drop i.val).flatMap
        (expanded p s b) = expanded p s b i ++
      ((List.finRange (returnPoints p (output s b).1).length).drop (i.val+1)).flatMap
        (expanded p s b) := by
  rw [drop_cons_at _ i.val (by simpa using i.isLt)]
  simp

/-- Lo0 is the sentinel shared by the final original row and the Lo suffix. -/
theorem lo_head (p : Parity) (q : State) :
    (List.range (Tile.Construction.Passes.Fan.ReturnLo.count p)).map
        (Tile.Construction.Passes.Fan.ReturnLo.loMove p q) =
      Tile.Construction.Passes.Fan.ReturnLo.loMove p q 0 ::
        (List.range' 1 (Tile.Construction.Passes.Fan.ReturnLo.count p - 1)).map
          (Tile.Construction.Passes.Fan.ReturnLo.loMove p q) := by
  cases p <;> rfl

/-- The last source expansion is a singleton and joins the already checked Lo suffix. -/
theorem last_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet)
      (occupied p (output s b).1 (Tile.Construction.Passes.Fan.ReturnLoEntry.lastIndex p
          (output s b).1).val)
      (expanded p s b (Tile.Construction.Passes.Fan.ReturnLoEntry.lastIndex p (output s b).1) ++
        (List.range (Tile.Construction.Passes.Fan.ReturnLo.count p)).map
          (Tile.Construction.Passes.Fan.ReturnLo.loMove p (nextState s b))) := by
  have hc : crossesDown p (output s b).1
      (Tile.Construction.Passes.Fan.ReturnLoEntry.lastIndex p (output s b).1) = false := by
    generalize (output s b).1 = w
    cases p <;> cases w <;> decide
  have hlen : (Tile.Construction.Passes.Fan.ReturnLoEntry.lastIndex p (output s b).1).val+1 =
      (returnPoints p (output s b).1).length := by
    have := (Tile.Construction.Passes.Fan.ReturnLoEntry.lastIndex p (output s b).1).isLt
    simp only [Tile.Construction.Passes.Fan.ReturnLoEntry.lastIndex] at *
    omega
  rw [expanded,hc]
  simp only [Bool.false_eq_true,↓reduceIte,List.cons_append,List.nil_append]
  rw [lo_head]
  refine ⟨⟨xp,Tile.Construction.Passes.Fan.ReturnLoEntry.localStep S hstock hpos p s b _
    (by simpa [Tile.Construction.Passes.Fan.ReturnLo.loMove] using first_lo_fresh p (output s b).1)
    (last_input_occupied p (output s b).1)⟩,?_⟩
  have hr := lo_route S hstock hpos p s b
  rw [← hlen,occupied_succ,hc] at hr
  simpa only [Bool.false_eq_true,↓reduceIte,lo_head,
      Tile.Construction.Passes.Fan.ReturnInternal.move,atPos] using hr

/-- Source-index induction threads the exact native footprint through the return
path, including each inserted crossing bridge and the final Lo suffix. -/
theorem suffix_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (n k : Nat)
    (hkn : k+n = (returnPoints p (output s b).1).length) :
    RouteOK S (canonicalIndex S.tileSet) (occupied p (output s b).1 k)
      (((List.finRange (returnPoints p (output s b).1).length).drop k).flatMap
        (expanded p s b) ++ (List.range (Tile.Construction.Passes.Fan.ReturnLo.count p)).map
          (Tile.Construction.Passes.Fan.ReturnLo.loMove p (nextState s b))) := by
  induction n generalizing k with
  | zero =>
    have hk : k = (returnPoints p (output s b).1).length := by omega
    subst k
    have hd : (List.finRange (returnPoints p (output s b).1).length).drop
        (returnPoints p (output s b).1).length = [] :=
      List.drop_eq_nil_iff.mpr (by simp)
    simpa only [hd,List.flatMap_nil,List.nil_append] using lo_route S hstock hpos p s b
  | succ n ih =>
    let i : Fin (returnPoints p (output s b).1).length := ⟨k,by omega⟩
    cases n with
    | zero =>
      have he : i = Tile.Construction.Passes.Fan.ReturnLoEntry.lastIndex p (output s b).1 := by
        apply Fin.ext
        simp only [i,Tile.Construction.Passes.Fan.ReturnLoEntry.lastIndex]
        omega
      have hd : (List.finRange (returnPoints p (output s b).1).length).drop (i.val+1) = [] := by
        apply List.drop_eq_nil_iff.mpr
        simp only [List.length_finRange]
        dsimp [i]
        omega
      change RouteOK S _ (occupied p (output s b).1 i.val) _
      rw [tail_head p s b i,hd]
      simpa only [List.flatMap_nil,List.append_nil,he] using last_route S hstock hpos p s b
    | succ n =>
      have hi : i.val+1 < (returnPoints p (output s b).1).length := by dsimp [i]; omega
      let j : Fin (returnPoints p (output s b).1).length := ⟨i.val+1,hi⟩
      let rest := (if crossesDown p (output s b).1 j then [returnBridge p s b] else []) ++
        ((List.finRange (returnPoints p (output s b).1).length).drop (j.val+1)).flatMap
          (expanded p s b) ++ (List.range (Tile.Construction.Passes.Fan.ReturnLo.count p)).map
            (Tile.Construction.Passes.Fan.ReturnLo.loMove p (nextState s b))
      have hr := ih (k+1) (by omega)
      have hpost : RouteOK S (canonicalIndex S.tileSet) (occupied p (output s b).1 j.val)
          (Tile.Construction.Passes.Fan.ReturnInternal.move p s b j :: rest) := by
        change RouteOK S _ (occupied p (output s b).1 j.val)
          (((List.finRange _).drop j.val).flatMap (expanded p s b) ++ _) at hr
        dsimp only [rest]
        simpa only [tail_head p s b j,expanded_head,List.cons_append,List.nil_append,
          List.append_assoc] using hr
      have hs := Tile.Construction.Passes.Fan.RouteComposition.route_splice S
          (canonicalIndex S.tileSet)
        (occupied p (output s b).1 i.val) (expanded p s b i)
        (Tile.Construction.Passes.Fan.ReturnInternal.move p s b j) rest
        (expanded_step S hstock hpos p s b i hi) (by
          rw [expanded_occupied]
          exact hpost)
      change RouteOK S _ (occupied p (output s b).1 i.val) _
      rw [tail_head p s b i]
      rw [List.append_assoc]
      change RouteOK S _ _ (expanded p s b i ++
        (((List.finRange _).drop j.val).flatMap (expanded p s b) ++ _))
      simpa only [tail_head p s b j,expanded_head,List.cons_append,List.nil_append,
        List.append_assoc,rest] using hs

/-- Complete native return, with its actual excursion endpoint as the initial
blocker. The final patched Lo row remains the sentinel for the guide handoff. -/
theorem nativeReturnPiece_route_proof (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet) {parent (output s b).1}
      (nativeReturnPiece p s b) := by
  have h := suffix_route S hstock hpos p s b (returnPoints p (output s b).1).length 0 (by omega)
  simpa only [occupied_zero,List.drop_zero,nativeReturnPiece,nativePath_decomposition,
    Tile.Construction.Passes.Fan.ReturnLo.nativeLo_decomposition] using h

end Tile.Construction.Passes.Fan.ReturnRoute



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Fan in
open Tile.Construction.Passes.Fan.ReturnRoute in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Fan.Core in
open Tile.Construction.Passes.Fan.StructuralMachine in
open Tile.Construction.Passes.Fan.StructuralStore in
open Tile.Construction.Passes.Fan.Station in
open Tile.Construction.Passes.Fan.StructuralReturn in
open Tile.Construction.Passes.Fan.StructuralExcursion in
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory in
theorem solution :
    ∀ (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool),
    RouteOK S (canonicalIndex S.tileSet) {parent (output s b).1}
      (nativeReturnPiece p s b) :=
  @Tile.Construction.Passes.Fan.ReturnRoute.nativeReturnPiece_route_proof
end
