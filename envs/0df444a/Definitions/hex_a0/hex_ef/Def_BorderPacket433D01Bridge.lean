-- Prove2me | Definitions.hex_a0.hex_ef.Def_BorderPacket433D01Bridge
-- name    : BorderPacket433D01Bridge
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T19:46:38.068603+00:00
-- url     : https://prove2.me/theorems/a0effeaf-1f1b-5d6d-a646-f162e8347d95
-- title:
--   Packet fields for the routed cube and physical transfer
-- statement:
--   The routed cube and physical transfer data locate the signed fields, header words and placement addresses used by a packet transmission. Adapted from OpenAI under Apache 2.0 for Lean 4.33.1.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/PackedFrozenMeasuredFixed.lean

import Definitions.hex_7c.hex_8a.Def_BorderPacket433D01Part

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.VPVNP.MotifGrid
end OAI.Computability.VPVNP.MotifGrid
namespace OAI.Computability.BorderVNP.CellSparse
end OAI.Computability.BorderVNP.CellSparse
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
namespace OAI.Computability.BorderVNP.TeamTapeHandoff
end OAI.Computability.BorderVNP.TeamTapeHandoff
namespace OAI.Computability.BorderVNP.Shortening.StaticRows
end OAI.Computability.BorderVNP.Shortening.StaticRows
namespace OAI.Computability.BorderVNP.TeamTapeInputRoute
end OAI.Computability.BorderVNP.TeamTapeInputRoute
namespace OAI.Computability.BorderVNP.TeamLocalClock
end OAI.Computability.BorderVNP.TeamLocalClock
namespace OAI.Computability.BorderVNP.TeamPrivateFragment
end OAI.Computability.BorderVNP.TeamPrivateFragment
namespace OAI.Computability.BorderVNP.TeamRecords
end OAI.Computability.BorderVNP.TeamRecords
namespace OAI.Computability.VPVNP.LiveProgram
end OAI.Computability.VPVNP.LiveProgram
namespace OAI.Computability.BorderVNP.Packing.Directory
end OAI.Computability.BorderVNP.Packing.Directory
namespace OAI.Computability.BorderVNP.GeometryFrameEncoding
end OAI.Computability.BorderVNP.GeometryFrameEncoding
namespace OAI.Computability.BorderVNP.GridPlacement
end OAI.Computability.BorderVNP.GridPlacement
namespace OAI.Computability.BorderVNP.Crossing.Profile.Cell
end OAI.Computability.BorderVNP.Crossing.Profile.Cell
namespace OAI.Computability.BorderVNP.CellSparse.Packet.Source
end OAI.Computability.BorderVNP.CellSparse.Packet.Source
namespace OAI.Computability.BorderVNP.Crossing.CellBox
end OAI.Computability.BorderVNP.Crossing.CellBox
namespace OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
end OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
-- OAI.Computability.BorderVNP.RoutingISACubeArenaFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally

/-- Scalar installed at an absolute extended-frame position. The geometric
reconstruction fields, actual header and report-scan controls have their own
encoders and remain available through the caller's vector. -/
noncomputable def Layout.operand (l : Layout) : ℕ → Option ℕ
  | 47 => some (CubeConstants.idBase l.stop l.n l.b l.h l.K l.s)
  | 48 => some l.publicBase
  | 49 => some l.heads
  | 50 => some l.nodes
  | 51 => some l.demands
  | 52 => some l.cableMean
  | 53 => some l.dataMean
  | 56 => some l.alphabet
  | 57 => some l.widthBase
  | 58 => some l.ordinalBase
  | 62 => some l.powerBase
  | 72 => some l.hostDirectory
  | 74 => some l.header.d
  | 75 => some l.groupWeights
  | 76 => some l.teamTotals
  | 77 => some l.ownerBase
  | 78 => some l.vertexBase
  | 79 => some (l.stop+2)
  | 81 => some l.stop
  | 82 => some (l.stop+1)
  | 83 => some (argumentWidth l.n l.b l.h l.K l.s)
  | 84 => some (Fintype.card (Vertex (l.n+1)))
  | 85 => some l.pairBase
  | 86 => some l.pairStride
  | 88 => some l.singleBank
  | 91 => some l.pairDirectory
  | 93 => some (bankWidth l.n l.b l.h l.K l.s)
  | 94 => some (selectorWidth l.n l.K l.h)
  | _ => none

/-- Pack the address choices into the true 81-word literal extension. -/
noncomputable def Layout.extension {w : ℕ} (l : Layout) (old : Fin 81 → Word w) (j : Fin 81) : Word w :=
  (l.operand (31+j.val)).elim (old j) (TeamTapeInputEmit.word w)

/-- Ordinary public operands controlling the actual contiguous routing table.
A native table starts at its true frame-12 pointer and computes its row count
before using these four address banks. -/
def Layout.bootOperand (l : Layout) (frame : ℕ) : ℕ → Option ℕ
  | 13 => some l.records
  | 14 => some 0
  | 17 => some (l.table frame 0).widths
  | 18 => some (l.table frame 0).offsets
  | 19 => some (l.table frame 0).used
  | 21 => some (l.table frame 0).ordinals
  | _ => none

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAFragmentArena
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentArena

/-- Actual scalar words reconstructed at frame-92 controls 28 through 36.
The emitter replaces the initial capacity by the populated row count. -/
def Layout.controls (l : Layout) (old : ℕ → ℕ) : ℕ → ℕ
  | 28 => l.quads | 29 => l.capacity | 30 => l.cells | 31 => l.pairs | 32 => l.triples
  | 33 => l.cursors | 34 => l.external | 35 => l.stride | 36 => l.counts | i => old i

end RoutingISA.FragmentArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankProfileBirthCharges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep
  Inherited InheritedBank BankPacket BankJoint BankSite BankCharges CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (a : S)

noncomputable abbrev L_C264 := (output e p bin perm positive first q).layout

variable {ns ne np : ℕ} (siteID : (L_C264 e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L_C264 e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (binName : S → ℕ)

noncomputable abbrev fields := raw e p bin perm positive first q a siteID edgeID portID

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedVirtualBank
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited BankSite CellAddresses CellSparse
open scoped Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (v : N.Site) (aux : N.Site → ℕ) {ns ne np : ℕ} (siteID : N.Site ↪ Fin ns)
variable (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)

variable {m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Type} [Fintype S] (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
variable (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
noncomputable abbrev G_C268 := (output e p bin perm positive first q).layout
variable (a : S)

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedFlatOrder
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Flat

open Crossing Shortening Adaptive CellAddresses

open scoped Classical

variable {k D M np : ℕ} {P : Type} {bits : P → ℕ} {R : Type*} (b : ℕ)
    (p : Pack D (Port k P b) (width bits k b) R) (rows : p.layout.Edge ↪ Fin M)
    (portID : Port k P b ↪ Fin np) (v : p.layout.Site)

abbrev L := (flattenPack b p).layout

/-- Exactly the original attached words with their flat free-port labels. -/
def attached : Attached p.layout v ≃ Attached (L b p) v :=
  (portEquiv k P b).subtypeEquiv (fun u => by
    change p.layout.attach u = v ↔ p.layout.attach ((portEquiv k P b).symm (portEquiv k P b u)) = v
    rw [Equiv.symm_apply_apply])

def supplied : Supplied p.layout id v ≃ Supplied (L b p) id v :=
  Equiv.sumCongr (Equiv.refl _) (attached b p v)

theorem supply_width (u : Supplied p.layout id v) :
    suppliedWidth (L b p) id v (supplied b p v u) = suppliedWidth p.layout id v u := by
  rcases u with e|x
  · rfl
  · exact (width_portEquiv bits k b x.val).symm

variable [Fintype P] [Fintype (Port k P b)]

/-- Flat port names give the same full local incidence capacity. -/
theorem incoming_eq : incoming (flattenPack b p).layout v = incoming p.layout v := by
  unfold incoming
  congr 1
  unfold suppliedSize
  rw [←(supplied b p v).sum_comp]
  exact Finset.sum_congr rfl (fun x _ => supply_width b p v x)

end Packing.Inherited.Flat

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryGeometryPaths
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA GeometryAdvice DiagonalResidueRAM
open RoutingISA.Evaluator

variable {w k o : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank : Bank w} {mem : Memory w}

/-- The complete prefix on the evaluation branch after the common header is selected. -/
def pinGeometry : Code := .seq preparePins reconstruct

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryReservedExecute
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots JointHeader GeometryAdvice GeometryFrameEncoding
open VerifierNetwork DiagonalResidueRAM

variable {reserve o b w : ℕ}

/-- The values of all the gate references actually gathered after executing a
native multi-output table on its public profile. -/
def nativeTableWords (t : Table (Fin reserve ⊕ Fin 0) o b) (word : Fin reserve → Bool) (i : Fin o) : ℕ :=
  let x := Sum.elim word Fin.elim0
  ParseBatchSort.value fun j => (t.bit i j).read id x (t.program.run x)

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V] {active : ℕ}
    (hist : Frame (σ ⊕ S) (V ⊕ Unit)) (ord : S ≃ Fin active) (fit : active≤reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool)

/-- Fixed-address table used by the physical profile evaluator. -/
noncomputable def reservedGeometryTable (ceiling : ℕ) := (geometryTable hist ord fit emit x).reserve ceiling

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometrySiteSplice
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteSort

open ParseBatchSort VPVNP.VerifierNetwork
variable {s C N M R p q k w start : ℕ} {E : Type*} [Fintype E]

/-- The numerical final cell label and row word at one physical public source slot. -/
def pair (pins : Schema.Pins N M k w E → Bool) (i : Fin N) : ℕ × ℕ :=
  (value (fun j => pins (.inl (i,.inl j))),value (fun j => pins (.inl (i,.inr j))))

end CellPacketGeometry.SiteSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionSlices
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing Placement
open scoped Classical

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (route : N.WireRoutes) (v : N.Site)
local notation "G" => N.subdivide route

variable (oldID : N.Edge ↪ Fin m) (newID : (N.subdivide route).Edge ↪ Fin n) (portID : P ↪ Fin np)

/-- The public rows are emitted in source ID order. Empty old words consume no records. -/
noncomputable def cuts : List Slice :=
  ((ordered N oldID portID v).filter fun r => decide (0 < width N v r)).map (slice N route v oldID newID portID)

/-- The location of each old input bit in the newly presented incidence array. -/
noncomputable def nextLane : InputLane N v → InputLane G (.inl v)
  | .inl ⟨e,j⟩ => .inl ⟨endpoint N route v e,Fin.cast (endpoint_width N route v e).symm j⟩
  | .inr ⟨p,j⟩ => .inr ⟨attached N route v p,j⟩

/-- Project the subdivided incidence vector onto the old source-first table input. -/
noncomputable def read : Fin (incoming N v) → Fin (incoming G (.inl v)) :=
  sourceOrder G newID portID (.inl v) ∘ nextLane N route v ∘ (sourceOrder N oldID portID v).symm

theorem lane (r : Row N v) (j : Fin (width N v r)) :
    ∃ k : Fin (incoming N v), k.val = (slice N route v oldID newID portID r).oldStart+j.val ∧
      (read N route v oldID newID portID k).val = (slice N route v oldID newID portID r).newStart+j.val := by
  cases r with
  | inl e =>
    refine ⟨sourceOrder N oldID portID v (.inl ⟨e,j⟩),wireOrdinal N oldID portID v e j,?_⟩
    simp only [read,Function.comp_apply,Equiv.symm_apply_apply,nextLane]
    exact wireOrdinal G newID portID (.inl v) (endpoint N route v e) _
  | inr p =>
    refine ⟨sourceOrder N oldID portID v (.inr ⟨p,j⟩),portOrdinal N oldID portID v p j,?_⟩
    simp only [read,Function.comp_apply,Equiv.symm_apply_apply,nextLane]
    exact portOrdinal G newID portID (.inl v) (attached N route v p) j

theorem has_cut (r : Row N v) (positive : 0 < width N v r) :
    slice N route v oldID newID portID r ∈ cuts N route v oldID newID portID := by
  apply List.mem_map.mpr ⟨r,?_,rfl⟩
  apply List.mem_filter.mpr
  exact ⟨by simp [ordered],decide_eq_true positive⟩

/-- The sparse whole-word rows cover exactly the canonical reading of every old bit. -/
theorem covers : Covers (incoming N v) (incoming G (.inl v)) (cuts N route v oldID newID portID)
    (read N route v oldID newID portID) := by
  refine { oldFit := ?old, newFit := ?new, agrees := ?agrees, covers := ?covers }
  case old =>
    rintro p hp
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
    exact (limits N route v oldID newID portID r).1
  case new =>
    rintro p hp
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
    exact (limits N route v oldID newID portID r).2
  case agrees =>
    rintro p hp
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
    intro j
    obtain ⟨k,ho,hn⟩ := lane N route v oldID newID portID r j
    exact (congrArg (fun t => (read N route v oldID newID portID t).val) (Fin.ext ho).symm).trans hn
  case covers =>
    intro k
    obtain ⟨a,rfl⟩ := (sourceOrder N oldID portID v).surjective k
    rcases a with ⟨e,j⟩ | ⟨p,j⟩
    · exact ⟨_,has_cut N route v oldID newID portID (.inl e) (Nat.zero_lt_of_lt j.isLt),j,
        (wireOrdinal N oldID portID v e j).symm⟩
    · exact ⟨_,has_cut N route v oldID newID portID (.inr p) (Nat.zero_lt_of_lt j.isLt),j,
        (portOrdinal N oldID portID v p j).symm⟩

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankBirthOperandBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing CellSparse Shortening Shortening.CombiningStep Shortening.SeedIntervals
  Shortening.StaticRows Inherited InheritedBank CellAddresses BankSite BankJoint BankCircuit
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

local notation "work" => workAt e p bin perm positive first q

/-- A common bound on the work and incident wires in every singleton birth bank. -/
noncomputable def birthCapacity (M : ℕ) := (BankCharges.bound e+1)*M

variable {T : Type*} (tile : (L e p bin perm positive first q).Site → T) (prior payload : p.layout.Site → ℕ) (M : ℕ)
    (cap : BirthTileCap e p bin perm positive first q tile prior payload M)

variable (a : S) {ns ne np : ℕ} (siteID : (L e p bin perm positive first q).Site ↪ Fin ns) (edgeID : (L e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalCellOrdinals
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Crossing Cover Cover.AddressCircuit Shortening Shortening.PublicCapacity
open PackedHistogram ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

variable {D q d V E w C b : ℕ} {I : Type} [Fintype I] (enum : Fin q ≃ I)
    (number : (I → Deck (d+1)) ≃ Fin C) (fit : C ≤ 2^b)

def query {Move : Type*} (v : Fin V) (j : Fin (keyWidth q (d+1))) :
    Expr (RouteRows.Pins Move q (d+1) V E w) :=
  .input (.inr (.inr (.inl (v,(keySlots q (d+1)).symm j))))

/-- The public owner table is indexed by the encoded residue, with its real
finite cell ordinal as payload. -/
noncomputable def frame (Move : Type*) [Fintype Move] :
    Frame (RouteRows.Pins Move q (d+1) V E w) (Fin V × Fin b) :=
  PackedLookup.lookup (layout (Fin q → Deck (d+1)) (Fin V)) (productKey q (d+1))
    (fun a => fixed ((number (a ∘ enum.symm)).castLE fit)) query

variable {P K : Type*} {bits : P → ℕ} (N : Pack D P bits K) {L : ℝ} (r : SiteRoutes N I d L)
    {S : Shape} (rows : Rows S N.layout) (dummy : Fin S.edges → N.layout.Site)
    (x : RouteRows.Pins (allowedMoves I L) q (d+1) S.sites S.edges w → Bool)
    (ready : RouteRows.Ready enum N r rows dummy x)

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISALocalRowPinnedBoot
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open CubeHeaderInstall TeamContraction.JointHeader TeamContraction.ProcessorSlots
open PackedHistoryCircuit

/-- Physical words needed from the original pin loader and common broadcast. -/
structure BootPins {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame)
    (ext : Fin 81 → Word w) (bits : List Bool) (m : Memory w) : Prop where
  /-- The executing team's identifier. -/
  team : frameField (readings pub) (readings m) 0 = f.team
  /-- The common number of physical teams, used by group assignment. -/
  teams : frameField (readings pub) (readings m) 1 = f.teams
  /-- Address of the common broadcast copy. -/
  saved : frameField (readings pub) (readings m) 25 = f.dst
  /-- All extended words, with their original unsigned spelling. -/
  extension : ∀ j : Fin 81, m ((pub 0).val+31+j.val) = ext j
  /-- Every bit of the actual common header. -/
  copy : FlatAt m f.dst bits

variable {w : ℕ} {pub : Arg → Word w} {f : BroadcastFrame} {ext : Fin 81 → Word w}
variable {bits : List Bool} {m : Memory w}

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBottomGridRepeat
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomRepeat

open Crossing Inherited CellSparse BottomReports
open scoped Classical

variable {D qe qa : ℕ} {A : Type} [Fintype A] {width : A → ℕ}
variable (N : Network D A width) (edges : N.Edge ↪ Fin qe) (ports : A ↪ Fin qa) (v : N.Site)

/-- The exact repeated input lane from which the staged one-copy bit is read. -/
def repeatInput (copies : ℕ) (i : Fin copies) : InputLane N v → InputLane (wide N copies) v
  | .inl ⟨e,k⟩ => .inl ⟨e,finProdFinEquiv (i,k)⟩
  | .inr ⟨p,k⟩ => .inr ⟨p,finProdFinEquiv (i,k)⟩

end Packing.BottomRepeat

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBottomBankWitness
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open scoped Classical

/-- Public and private lengths of one bottom copy. -/
structure Slab where
  /-- Actual private fine wire bits. -/
  guessed : ℕ
  /-- Actual fine external bits (crossing edges and live argument bits). -/
  supplied : ℕ
  /-- Public capacity for both of these regions. -/
  capFine : ℕ
  /-- Full public cable and grouped-port incidence bits per copy. -/
  incoming : ℕ
  /-- Number of private weighted sources. -/
  used : ℕ
  /-- Fixed number of report staging lanes per copy. -/
  capReport : ℕ
  /-- The actual private topology fits the common fine-bit reservation. -/
  fineFits : guessed+supplied ≤ capFine
  /-- The immutable sidecar fits the common report reservation. -/
  reportFits : used ≤ capReport

/-- One-copy storage used before the report staging interval. -/
def Slab.orig (s : Slab) := s.capFine+s.incoming

/-- The physical stride for every copy of the original site's immutable private box. -/
def Slab.stride (s : Slab) := bottomStride s.orig s.capReport

/-- Old fine guesses, old supplied values, zero padding, public incidence, and
reported unary uses in the actual order of the padded private work slab. -/
def Slab.complete (s : Slab) (guess : Fin s.guessed → Bool) (supplied : Fin s.supplied → Bool)
    (input : Fin s.incoming → Bool) (use : Fin s.used → Bool) (k : Fin s.stride) : Bool :=
  if h : k.val < s.guessed then guess ⟨k,h⟩
  else if h : k.val < s.guessed+s.supplied then supplied ⟨k.val-s.guessed,by omega⟩
  else if h : k.val < s.capFine then false
  else if h : k.val < s.capFine+s.incoming then input ⟨k.val-s.capFine,by omega⟩
  else if h : k.val < s.capFine+s.incoming+s.used then use ⟨k.val-(s.capFine+s.incoming),by omega⟩
  else false

/-- Read an independent fine wire choice directly from its physical copy. -/
def Slab.extractGuess (s : Slab) (bank : Fin s.stride → Bool) (j : Fin s.guessed) : Bool :=
  bank ⟨j.val,by have := s.fineFits; have := j.isLt; simp only [stride,orig,bottomStride]; omega⟩

/-- The forced region begins exactly after the original fine wire guesses. -/
def Slab.Forced (s : Slab) (supplied : Fin s.supplied → Bool) (input : Fin s.incoming → Bool)
    (use : Fin s.used → Bool) (bank : Fin s.stride → Bool) : Prop :=
  ∀ k : Fin s.stride, s.guessed ≤ k.val →
    bank k = s.complete (fun _ => false) supplied input use k

/-- The added forced lanes cannot change any of the free original fine bits. -/
@[simp] theorem Slab.extract_complete (s : Slab) (g : Fin s.guessed → Bool) (u i r) :
    s.extractGuess (s.complete g u i r) = g := by
  funext k
  simp only [extractGuess,complete,k.isLt,dite_true]

/-- The genuine auxiliary assignments form one copy of the original fine guess space. -/
def Slab.guessEquiv (s : Slab) (u : Fin s.supplied → Bool) (i : Fin s.incoming → Bool)
    (r : Fin s.used → Bool) : (Fin s.guessed → Bool) ≃ {b : Fin s.stride → Bool // s.Forced u i r b} where
  toFun g := ⟨s.complete g u i r,fun k hk => by simp [complete,Nat.not_lt.mpr hk]⟩
  invFun b := s.extractGuess b.val
  left_inv g := s.extract_complete g u i r
  right_inv b := by
    apply Subtype.ext
    funext k
    by_cases h : k.val < s.guessed
    · simp only [complete,h,dite_true,extractGuess]
    · rw [b.property k (Nat.le_of_not_lt h)]
      simp [complete,h]

/-- The inputs appearing in the physical equalities, separately from all padding. -/
def Slab.Lanes (s : Slab) (u : Fin s.supplied → Bool) (i : Fin s.incoming → Bool)
    (r : Fin s.used → Bool) (bank : Fin s.stride → Bool) : Prop :=
  (∀ (k : Fin s.stride) (j : Fin s.supplied), k.val = s.guessed+j.val → bank k = u j) ∧
  (∀ k : Fin s.stride, s.guessed+s.supplied ≤ k.val → k.val < s.capFine → bank k = false) ∧
  (∀ (k : Fin s.stride) (j : Fin s.incoming), k.val = s.capFine+j.val → bank k = i j) ∧
  (∀ (k : Fin s.stride) (j : Fin s.used), k.val = s.orig+j.val → bank k = r j) ∧
  ∀ k : Fin s.stride, s.orig+s.used ≤ k.val → bank k = false

/-- Satisfaction of the actual five address ranges is equivalent to having the
unique extension of one's own free fine-wire guess. -/
theorem Slab.forced_iff_lanes (s : Slab) (u i r) (bank : Fin s.stride → Bool) :
    s.Forced u i r bank ↔ s.Lanes u i r bank := by
  have hfit := s.fineFits
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro k j hk
      have hj := j.isLt
      have hn : ¬ k.val < s.guessed := by omega
      have hy : k.val < s.guessed+s.supplied := by omega
      simp only [h k (by omega),complete,hn,dite_false,hy,dite_true]
      congr 1
      exact Fin.ext (by dsimp only; omega)
    · intro k hl hr
      simp [h k (by omega),complete,Nat.not_lt.mpr (by omega : s.guessed ≤ k.val),Nat.not_lt.mpr hl,hr]
    · intro k j hk
      have hj := j.isLt
      simp only [h k (by omega),complete,Nat.not_lt.mpr (by omega : s.guessed ≤ k.val),
        Nat.not_lt.mpr (by omega : s.guessed+s.supplied ≤ k.val),Nat.not_lt.mpr (by omega : s.capFine ≤ k.val),
        dite_false,dite_eq_left (by omega : k.val < s.capFine+s.incoming)]
      congr 1
      exact Fin.ext (by dsimp only; omega)
    · intro k j hk
      dsimp only [orig] at hk
      have hj := j.isLt
      simp only [h k (by omega),complete,Nat.not_lt.mpr (by omega : s.guessed ≤ k.val),
        Nat.not_lt.mpr (by omega : s.guessed+s.supplied ≤ k.val),Nat.not_lt.mpr (by omega : s.capFine ≤ k.val),
        Nat.not_lt.mpr (by omega : s.capFine+s.incoming ≤ k.val),dite_false,
        dite_eq_left (by omega : k.val < s.capFine+s.incoming+s.used)]
      congr 1
      exact Fin.ext (by dsimp only; omega)
    · intro k hk
      dsimp only [orig] at hk
      simp [h k (by omega),complete,Nat.not_lt.mpr (by omega : s.guessed ≤ k.val),
        Nat.not_lt.mpr (by omega : s.guessed+s.supplied ≤ k.val),Nat.not_lt.mpr (by omega : s.capFine ≤ k.val),
        Nat.not_lt.mpr (by omega : s.capFine+s.incoming ≤ k.val),Nat.not_lt.mpr hk]
  · rintro ⟨hu,hz,hi,hr,ht⟩ k hk
    unfold complete
    split
    · omega
    split
    · exact hu _ _ (by dsimp only; omega)
    split
    · exact hz _ (by omega) (by assumption)
    split
    · exact hi _ _ (by dsimp only; omega)
    split
    · exact hr _ _ (by dsimp only [orig]; omega)
    · exact ht _ (by dsimp only [orig]; omega)

/-- One free fine guess per copy is equivalent to the physical work slab conditioned
on the exact supplied and reported values. -/
noncomputable def Slab.bundleGuessEquiv (s : Slab) (b : ℕ)
    (u : Fin b → Fin s.supplied → Bool) (i : Fin b → Fin s.incoming → Bool) (r : Fin b → Fin s.used → Bool) :
    (Fin b → Fin s.guessed → Bool) ≃
      {bank : Fin (b*s.stride) → Bool // ∀ c : Fin b, s.Lanes (u c) (i c) (r c)
        (fun j => bank (finProdFinEquiv (c,j)))} where
  toFun g := ⟨fun k => s.complete (g (finProdFinEquiv.symm k).1) (u (finProdFinEquiv.symm k).1)
    (i (finProdFinEquiv.symm k).1) (r (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2,by
    intro c
    simp only [Equiv.symm_apply_apply]
    exact (s.forced_iff_lanes ..).mp ((s.guessEquiv (u c) (i c) (r c)) (g c)).property⟩
  invFun bank c := s.extractGuess (fun j => bank.val (finProdFinEquiv (c,j)))
  left_inv g := by
    funext c
    simp only [Equiv.symm_apply_apply,extract_complete]
  right_inv bank := by
    apply Subtype.ext
    funext k
    obtain ⟨⟨c,j⟩,rfl⟩ := finProdFinEquiv.surjective k
    simp only [Equiv.symm_apply_apply]
    let row : {z // s.Forced (u c) (i c) (r c) z} :=
      ⟨fun t => bank.val (finProdFinEquiv (c,t)), (s.forced_iff_lanes ..).mpr (bank.property c)⟩
    exact congrFun (congrArg Subtype.val ((s.guessEquiv (u c) (i c) (r c)).apply_symm_apply row)) j

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenTapeRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Shortening.PublicParallel ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {R B : Type*}

variable {d d' : ℕ} (S : Schema R B)

/-- All live records belong to an actual named site, and each site's fields are
exactly its chronological sparse directory. -/
structure Schema.Image {V : Type*} (x : Pins R B d → Bool) (id : V ↪ ℕ) (states : V → Site) : Prop where
  /-- Every enabled row has an attained site owner. -/
  owners : ∀ r ∈ S.rows, x (.inl (r,.inl ())) = true → ∃ v, owner x r = id v
  /-- Complete canonical tagged rows, in their physical execution order. -/
  records : ∀ v, S.atSite x (id v) = (states v).rows.map marked

variable {copies V : ℕ} [Fintype R] [Fintype B]
variable (oldCode : Fin V ↪ Fin (2^d)) (newCode : Fin (copies*V) ↪ Fin (2^d'))
variable (f : Frame (Fin copies × Pins R B d) (Fin copies × Pins R B d'))
variable (carry : Carries oldCode newCode f) (x : Fin copies × Pins R B d → Bool)
variable (live : ∀ i r, r ∈ S.rows → x (i,.inl (r,.inl ())) = true → ∃ v, owner (fun z => x (i,z)) r = (oldCode v).val)

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenBottomRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Bottom

open CellSparse ParseBatchCounts ParseBatchSort VPVNP.VerifierNetwork

open scoped Classical

variable {V : Type} [Fintype V] (rows : V → List Record) (holes width : ℕ)

variable {d : ℕ} (id : V ↪ Fin (2^d))

/-- Fit of the actual published words in the producer's chosen width. -/
def Fits := ∀ v (r : Record), r ∈ rows v → ∀ z ∈ marked r, z.2 < 2^width

end Packing.Inherited.FrozenTape.Bottom

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryRecordTags
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket.Stored

open Inherited CellSparse Word

/-- Shape of the actual mathematical row, with histogram and route arities. -/
def shape : Record → Shape
  | .zero .. => .zero
  | .equal .. => .equal
  | .box .. => .box
  | .profile _ _ _ h rs => .profile h.length rs.length

end Packing.BankPacket.Stored

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnFragmentSortCover
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

variable {n w old k : ℕ}

def hit (j : ℕ) (p : Interval) : Bool := decide (p.oldStart ≤ j ∧ j < p.oldStart+p.width)

/-- An unordered sparse source covers every old lane exactly once by occurrence.
Zero-width rows have no occurrences and may be enabled before the sort. -/
def UniqueCover (old : ℕ) (xs : List Interval) : Prop :=
  ∀ j : Fin old, ∃! i : Fin xs.length,
    (xs.get i).oldStart ≤ j.val ∧ j.val < (xs.get i).oldStart+(xs.get i).width

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkDirectory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork Word

open scoped Classical

variable {s m n C d k w : ℕ} {σ : Type*} [Fintype σ]
variable (F : Fields s m n C d k w σ) (work : Frame σ (Fin s × Fin w))

/-- Read the two stored fields as separate gate outputs without recompiling them. -/
noncomputable def column (f : Frame σ (Fin s × Bool × Fin w)) (extent : Bool) : Frame σ (Fin s × Fin w) :=
  f.select fun z => (z.1,extent,z.2)

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionGateSource
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {m np extra d d' w : ℕ} {σ : Type*} [Fintype σ] (F : Fields m np extra d d' w σ)

/-- Pointer of the newly selected endpoint, or the true predecessor's relay destination. -/
def owner (x : σ → Bool) (r : Row m np extra) : ℕ :=
  value (x ∘ F.newPtr (r.elim (fun a => oldTarget a (long F x a)) (fun p => relayLeft p.1 p.2)))

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFinalTieFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing CellAddressCircuit PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {s m np C d k w : ℕ} {σ : Type*} [Fintype σ]
    (F : Fields s m np C d k w σ) (work : Fin s → Fin w → σ)

variable (occupied : Fin m → σ) (portUsed : Fin np → Bool)

/-- Scalar operands before the final address additions. -/
noncomputable def args (x : σ → Bool) (r : Row m np) (a : Layer.Arg) : ℕ :=
  value (fun j => (inputs F work occupied portUsed).eval x (r,.inr (.inr (a,j))))

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenTapeRound
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open CellSparse Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open BankJoint InheritedBank InheritedProfile
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P A : Type} [Fintype P] {bits : P → ℕ} [Fintype A] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable (first : Fin D × Bool) (q : Counts e p bin perm) (binName : A → ℕ) (position : e.Entry → ℕ)

variable {ns ne np : ℕ} (siteID : (G e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (G e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

/-- Existing history at a retained site. Seed sites start at the current stage. -/
def carriedRows : SiteShape e p A → List Record := Sum.elim (fun v => (old v).rows) (fun _ => [])

/-- New interval rows at the old endpoint, in the physical cut order. -/
def layerRows : SiteShape e p A → List Record :=
  Sum.elim (fun v => (cuts v).map (Slice.record (old v))) (fun _ => [])

/-- A terminal's compact gathered-hook rows follow its main profile checks. -/
noncomputable def terminalRows : SiteShape e p A → List Record
  | .inr ⟨a,.inr (.inl t)⟩ => hookRows e p bin perm positive first q a siteID edgeID portID binName t
  | _ => []

section Joint

variable {R₀ R₁ R₂ R₃ B₀ B₁ B₂ B₃ σ : Type*} [Fintype σ]
variable [Fintype R₀] [Fintype R₁] [Fintype R₂] [Fintype R₃]
variable [Fintype B₀] [Fintype B₁] [Fintype B₂] [Fintype B₃]
variable (S₀ : Schema R₀ B₀) (S₁ : Schema R₁ B₁) (S₂ : Schema R₂ B₂) (S₃ : Schema R₃ B₃)
variable {d : ℕ} (f₀ : Frame σ (Pins R₀ B₀ d)) (f₁ : Frame σ (Pins R₁ B₁ d))
variable (f₂ : Frame σ (Pins R₂ B₂ d)) (f₃ : Frame σ (Pins R₃ B₃ d))

end Joint

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteSewnFieldUnique
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open scoped Classical

/-- A source ordinal belongs to this row's half-open old interval. -/
def Interval.Hits (p : Interval) (k : ℕ) : Prop := p.oldStart ≤ k ∧ k < p.oldStart+p.width

/-- Two descriptor occurrences share no original lane. This includes empty rows at any offset. -/
def Interval.Separate (p q : Interval) : Prop := ∀ k, p.Hits k → q.Hits k → False

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankInheritedDenseCharges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Inherited
open scoped Classical

variable {D E : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits) (slot : N.Edge ↪ Fin E) (v : N.Site)

end Packing.InheritedBank

namespace PackedHistoryCircuit.Normalized.Stage

open Crossing Cover Epoch Epoch.Round Packing Packing.Inherited Packing.InheritedBank Shortening
open scoped Classical

variable {D m k d d' : ℕ} [NeZero D] {K : Type*} [Field K] {I B P : Type}
    [Fintype I] [Fintype B] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (s : Stage m B d' child) (j : Fin k) (v : (child j).pack.layout.Site)

variable [Fintype P]

variable (data : ∀ i, RecordData (child i).pack.layout)

variable (e : PaidIdentity K D m) (q : s.Index e)

/-- The cumulative site fields on the actual stable-order output of this selected histogram. -/
noncomputable def bankRecordData (data : ∀ i, RecordData (child i).pack.layout) : RecordData (s.result e q).pack.layout :=
  ⟨nextPrior e s.input s.label s.perm s.orient (0,false) q (fun v => (data v.1).prior v.2),
   nextPayload e s.input s.label s.perm s.orient (0,false) q (fun v => (data v.1).payload v.2)⟩

variable {ns ne np : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns)
    (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne) (portID : Fin k × P ↪ Fin np)
    (binName : ((I → Deck (d'+1)) × B) → ℕ) (position : e.Entry → ℕ)
    (programs : ∀ i, (child i).pack.layout.Site → Site) (cuts : s.input.layout.Site → List Slice)

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryHistoryRead
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open CellSparse BankPacket Word ParseBatchSort
variable {R B V I : Type*} {d : ℕ}

/-- Native record slots selected by their actual enable and owner, in the
same chronological order as the immutable source rectangle. -/
def Schema.selected (S : Schema R B) (x : Pins R B d → Bool) (k : ℕ) : List R :=
  S.rows.filter fun r => x (.inl (r,.inl ())) && decide (owner x r=k)

/-- One physical source scalar of the history's stored numerical tape. -/
def Schema.scalar (S : Schema R B) (x : Pins R B d → Bool) (r : R) (i : Fin (S.tags r).length) :=
  value fun j => x (.inr (S.pin r i j))

/-- The actual fixed typed record decoded on these numerical source operands. -/
def Schema.typed (S : Schema R B) (x : Pins R B d → Bool) (r : R) : Record :=
  (Stored.fromTags (S.tags r) id).read (S.scalar x r)

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryHistoryTemplate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse CellSparse.Packet Packing.Inherited Packing.BankPacket Packing.Word
open FrozenTape LiveWords

variable {a C cap d t : ℕ} {R B U V E Orig : Type}

/-- Global ordinal of the real site anchor. -/
def anchorSlot (S : Schema R B) (L : Schema U V) (j : Fin a) : Fin (roster a S L).length :=
  ⟨j.val,by simp [roster]; omega⟩

/-- Real records are grouped ahead of the inactive anchor, which is distinct
from every old or newly introduced network site. -/
def holeSlot (a : ℕ) (S : Schema R B) (L : Schema U V) : Fin (roster a S L).length :=
  ⟨a,by simp [roster]⟩

/-- Actual final site anchor of a complete public source piece. -/
def anchor (S : Schema R B) (L : Schema U V) (x : Pins R B d → Bool) (y : Pins U V t → Bool)
    (i : Fin (roster a S L).length) : Fin (roster a S L).length :=
  (siteOf x y ((roster a S L).get i)).elim (holeSlot a S L) (anchorSlot S L)

/-- Final cell of a public piece, with the one extra skipped cell for holes. -/
def cellOf (S : Schema R B) (L : Schema U V) (x : Pins R B d → Bool) (y : Pins U V t → Bool)
    (cells : Fin a → Fin C) (i : Fin (roster a S L).length) : Fin (C+1) :=
  (siteOf x y ((roster a S L).get i)).elim (Fin.last C) (fun j => (cells j).castSucc)

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalOriginalRowExecution
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Cover Crossing Shortening Adaptive Packing Epoch Epoch.Round CellEntries PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube

variable {D : ℕ} {P : Type} {bits : P → ℕ} {s : Shape}

/-- Change only the recorded presentation of an identical layout. -/
def sameRows {N M : Network D P bits} (h : N = M) (old : Rows s N) : Rows s M := h ▸ old

variable {m rounds k : ℕ} [NeZero D] {E : Type} [Field E] [Fintype P] {e : PaidIdentity E D m}
    {h H ν : ℝ} {path : StagePath rounds e (Cube D) h H ν} {C : Fin rounds → ℕ}
    {last high : ℕ} {hk : 0 < k} {machine : SiteMachine path C last high hk P bits}
    {low : ℕ} {L weight error A Cout : ℝ} {cap : ℕ} {hh : 0 < h}
    {input : Fin (k^rounds) → Pack D P bits E} {route : ∀ i, SiteRoutes (input i) (Cube D) high L}
    (run : SiteExecution (low := low) machine hh input route weight error A Cout cap)

section ProgramRows

variable {b : ℕ} {I : Type} [Fintype I] {State : ℕ → Type*}
    {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {view : ∀ n, State n → PlacedPack D (Port k P n) (width bits k n) E I (depth n)}
    (F : Adaptive.Program (B := B) e view)
    (stored : ∀ i c q, (view (i.val+1) (F.advance i c q)).pack.layout = ((F.step i c).result e q).pack.layout)
    (base : Shape) (seeds : ℕ → ℕ)
    (seed : ∀ i : Fin b, ((I → Deck (depth (i.val+1)+1)) × B i) ↪ Fin (seeds i.val))

end ProgramRows
end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionRelay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing CellSparse
open scoped Classical

variable {D ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (routes : N.WireRoutes)
local notation "G" => N.subdivide routes
variable (edgeID : (N.subdivide routes).Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (j : (e : N.Edge) × Fin (routes.interior e))

/-- Incoming hop at an interior subdivision site. -/
def leftHop : Incident G (.inr j) := ⟨⟨j.1,j.2.castSucc⟩,.inr (by simp [Network.subdivide])⟩

/-- Outgoing hop at the same subdivision site. -/
def rightHop : Incident G (.inr j) := ⟨⟨j.1,j.2.succ⟩,.inl (by simp [Network.subdivide])⟩

noncomputable def first := wireStart G edgeID portID (.inr j) (leftHop N routes j)
noncomputable def second := wireStart G edgeID portID (.inr j) (rightHop N routes j)

/-- Single compressed equality row for all bits of both adjacent hop words. -/
noncomputable def relayRecord : Record :=
  .equal 1 (N.width j.1) ⟨first N routes edgeID portID j,0,1⟩ ⟨second N routes edgeID portID j,0,1⟩

/-- Relay at birth, with no work or opaque tables and one compressed equality command. -/
noncomputable def relaySite : Site :=
  ⟨0,incoming G (.inr j),[],[[relayRecord N routes edgeID portID j]]⟩

/-- Complete intrinsic lineage of a subdivision relay, prior to any further retention. -/
noncomputable def relayLineage : Site.Lineage (incoming G (.inr j)) :=
  Site.Lineage.start (relaySite N routes edgeID portID j) rfl

variable (z : ∀ h : Incident (N.subdivide routes) (.inr j), Fin ((N.subdivide routes).width h.val) → Bool)
variable (x : ∀ p : Attached (N.subdivide routes) (.inr j), Fin (bits p.val) → Bool)

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedProgramBoxRoster
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep Shortening.StaticRows Shortening.PublicParallel CellSparse
open scoped Classical

namespace BoxRoster

/-- A fixed padded table specifies the real box bodies and fills every
unoccupied physical site with an empty list. -/
structure Realizes {X α : Type*} {s : ℕ} (row : X ↪ Fin s) (bodies : X → List α)
    (known : Fin s → List α) : Prop where
  live : ∀ v, known (row v) = bodies v
  hole : ∀ i, i ∉ Set.range row → known i = []

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (number : e.Entry → ℕ)

variable [NeZero D] {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ} (p : Pack D P bits K)
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
    (first : Fin D × Bool) (q : Counts e p bin perm) (names : A → ℕ) {s n ne np : ℕ}
    (oldSite : p.layout.Site ↪ Fin s) (seed : A ≃ Fin n) {ns : ℕ}
    (used : (output e p bin perm positive first q).layout.Site ↪ Fin ns)
    (edge : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

end BoxRoster
end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoutingWideFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressCircuit

open Crossing CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork Diagonal.ExternalSew.FieldExport

variable {σ : Type*} {s m n C d k w b : ℕ} (F : Fields s m n C d k w σ)

/-- Zero-extend an unsigned MSB-first word by connecting existing pins. -/
def widthPins (h : w≤b) (zero : σ) (a : Fin w → σ) (j : Fin b) : σ :=
  OAI.Computability.BorderVNP.Packing.extend zero a (b-w) (Fin.cast (by omega) j)

/-- Width extension does not add gates to the public source. Site and cell
keys, pointers, and all attachment maps are forwarded directly. -/
def Fields.widenWidths (h : w≤b) (zero : σ) : Fields s m n C d k b σ :=
  { F with edgeWidth := fun e => widthPins h zero (F.edgeWidth e)
           auxWidth := fun v => widthPins h zero (F.auxWidth v)
           portWidth := fun p => widthPins h zero (F.portWidth p) }

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (aux : N.Site → ℕ) (site : N.Site ↪ Fin s) (edge : N.Edge ↪ Fin m) (port : P ↪ Fin n)
    [Fintype σ]

end Packing.CellAddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedHookBlock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedHook

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile BankSite BankJoint BankPacket CellSparse DirectoryCircuit
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Type} [Fintype S] {n old sites np C d h w : ℕ} (seed : S ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w)) (occupied : Fin (edgeCapacity e old n) → σ)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
variable (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
noncomputable abbrev G_C326 := (output e p bin perm positive first q).layout
variable (oldSite : p.layout.Site ↪ Fin sites) (oldEdge : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np)
variable (cell : (G_C326 e p bin perm positive first q).Site → Fin C) (aux : (G_C326 e p bin perm positive first q).Site → ℕ)

variable {x : σ → Bool} (rep : Represents (G_C326 e p bin perm positive first q) cell aux (siteRows e p oldSite seed)
    (outputRows e p bin perm positive first q oldEdge seed) portID F x)

end Packing.InheritedHook

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryHistoryGateCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited FrozenTape Packing.BankPacket Packing.Word LiveWords SiteWords

variable {a C cap : ℕ} {R B U V E Orig : Type}

theorem roster_sum (S : Schema R B) (L : Schema U V) (f : Slot a R U → ℕ) :
    (∑ i : Fin (roster a S L).length, f ((roster a S L).get i)) =
      (∑ j : Fin a, f (.inl j)) + f (.inr none) +
      (S.rows.map fun r => f (.inr (some (.inl r)))).sum +
      (L.rows.map fun u => f (.inr (some (.inr u)))).sum := by
  rw [←List.sum_ofFn]
  change (List.ofFn (fun i : Fin (roster a S L).length => f (roster a S L)[i.val])).sum = _
  rw [List.ofFn_getElem_eq_map]
  simp [roster,List.map_map,Function.comp_def,←List.ofFn_eq_map,List.sum_ofFn,Nat.add_assoc]

variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ u, (L.tags u).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))

local notation3 (prettyPrint := false) "T" => template S L boxes sh lh priv rep

theorem box_sum (m : List (Source.Box Orig) → ℕ) (zero : m []=0) :
    (∑ i, m ((T).boxes i)) = ∑ j, m (boxes j) := by
  let f : Slot a R U → ℕ := fun v => m (v.elim boxes (fun _ => []))
  change (∑ i, f ((roster a S L).get i)) = _
  rw [roster_sum S L f]
  simp [f,zero]

variable {σ : Type} [Fintype σ] [Fintype E] {k w q : ℕ}

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankCoupledReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Epoch.Round Diagonal.ExternalSew
open scoped Classical
attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {I P K : Type} [Fintype I] [Fintype P] [Field K]
  {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
  (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

/-- Put each flat input occurrence's two fields at its own sites in the parallel leaf network. -/
noncomputable def parallelLeafData (view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)) :
    ∀ (n : ℕ) (flat : Fin (k^n) → A 0) (_data : ∀ j, RecordData (view 0 (flat j)).pack.layout),
    RecordData (parallelLeaves (fun a => (view 0 a).pack) n (leavesEquiv k _ n flat)).layout
  | 0, _, data => data 0
  | n+1, flat, data =>
    let sub (j : Fin k) := parallelLeafData view n (fun x => flat (copyIndex k n (j,x))) (fun x => data (copyIndex k n (j,x)))
    ⟨fun v => (sub v.1).prior v.2,fun v => (sub v.1).payload v.2⟩

variable (R : ℕ → Site → ℕ → ℕ → Prop)

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenHookOrder
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.HookTape

open InheritedHook
open scoped Classical

variable {old D : ℕ}

/-- Old cable row first, then direction, then source/destination flag. -/
def orderKey (r : Row old D) : Fin old ×ₗ (Fin D ×ₗ Bool) := toLex (r.1,toLex r.2)

end Packing.Inherited.HookTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedHookSavedBlock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedHook

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile BankSite BankJoint BankPacket CellSparse DirectoryCircuit
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open scoped Classical

variable {D m old binBits w : ℕ} [NeZero D] {S : Type} [Fintype S] {σ : Type*} [Fintype σ]
variable (pop : PublicPopulation.Pins (Fin old) σ binBits w) (binCode : S ↪ Fin (2^binBits))
variable (perm : Fin D → Equiv.Perm S)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))

variable {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {n sites np C d h : ℕ} (seed : S ↪ Fin n)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (occupied : Fin (edgeCapacity e old n) → σ)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin old)
variable (bin : p.layout.Edge → Option S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)

noncomputable abbrev dense_C340 := densePack p slot
noncomputable abbrev which_C340 := CutCircuit.denseBin p.layout slot bin
noncomputable abbrev priorID_C340 := CutCircuit.denseRows p.layout slot
noncomputable abbrev orient_C340 := positive ∘ (Names.denseSlot p.layout slot).symm
variable (q : Counts e (dense_C340 p slot) (which_C340 p slot bin) perm)
noncomputable abbrev G_C340 := (output e (dense_C340 p slot) (which_C340 p slot bin) perm (orient_C340 p slot positive) first q).layout
variable (oldSite : (dense_C340 p slot).layout.Site ↪ Fin sites) (portID : P ↪ Fin np)
variable (cell : (G_C340 perm e p slot bin positive first q).Site → Fin C)
variable (aux : (G_C340 perm e p slot bin positive first q).Site → ℕ)

end Packing.InheritedHook

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFinalReportTemplate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FinalReports

open Crossing CellAddresses CellAddressViews CellAddressPhysical CellAddressCircuit ParseBatchSort
open VPVNP.VerifierNetwork CellPacketGeometry.LiveWords CellPacketGeometry.SiteWords
open DiagonalTallyCellReports Inherited
open scoped Classical

variable {s m n C g digits w : ℕ} {E I Orig : Type}

variable {σ : Type*} [Fintype σ] [Fintype E]

variable {D d k : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → Fin C) (state : N.Site → Site)

/-- Passing from the physical finite cell IDs to their natural numerals
preserves all three measured bank widths. -/
theorem bank_sizes (c : Fin C) :
    guessedSize N (fun v => (cell v).val) c.val = guessedSize N cell c ∧
    siteSize N (fun v => (cell v).val) c.val (fun v => (state v).size) =
      siteSize N cell c (fun v => (state v).size) ∧
    suppliedSize N (fun v => (cell v).val) c.val = suppliedSize N cell c := by
  refine ⟨?_,?_,?_⟩
  · let a : N.InsideEdge (fun v => (cell v).val) c.val ≃ N.InsideEdge cell c :=
      Equiv.subtypeEquivRight fun i => by simp only [Fin.val_inj]
    unfold guessedSize
    convert! Fintype.sum_equiv a (fun e => N.width e.val) (fun e => N.width e.val) (fun _ => rfl) using 1 <;>
      exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)
  · let a : {v : N.Site // (cell v).val = c.val} ≃ {v : N.Site // cell v=c} :=
      Equiv.subtypeEquivRight fun _ => Fin.val_inj
    unfold siteSize
    convert! Fintype.sum_equiv a (fun v => (state v.val).size) (fun v => (state v.val).size) (fun _ => rfl) using 1 <;>
      exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)
  · let a : Boundary N (fun v => (cell v).val) c.val ≃ Boundary N cell c :=
      { toFun := fun e => ⟨⟨e.val.val,fun he => e.val.property (congrArg Fin.val he)⟩,
          e.property.imp (fun h => Fin.ext h) (fun h => Fin.ext h)⟩
        invFun := fun e => ⟨⟨e.val.val,fun he => e.val.property (Fin.ext he)⟩,
          e.property.imp (congrArg Fin.val) (congrArg Fin.val)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let b := Equiv.subtypeEquivRight (p := fun u => (cell (N.attach u)).val = c.val)
      (q := fun u => cell (N.attach u)=c) (fun _ => Fin.val_inj)
    unfold suppliedSize
    convert! Fintype.sum_equiv (Equiv.sumCongr a b) (suppliedWidth N (fun v => (cell v).val) c.val)
      (suppliedWidth N cell c) (fun i => by cases i <;> rfl) using 1 <;>
      exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)

variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
  (F : Fields s m n C d k w σ) {x : σ → Bool}
  (h : Represents N cell (fun v => (state v).size) siteID edgeID portID F x)
  (fit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
  (T : Template E I Orig s C) (rest : Frame σ (E × Fin w)) (owner : Fin s → Fin C)
  (localWords : Fin s → I → ℕ) (anchor : Fin s → Fin s)

include h fit

end Packing.FinalReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionGateOrder
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Shortening Shortening.PublicCapacity Placement
open scoped Classical

/-- Source list in static physical rectangle order. -/
def selected {m np extra : ℕ} (keep : Row m np extra → Bool) : List (Row m np extra) :=
  ((List.finRange ((m*2+np)+m*extra)).filter fun i => keep (ordinal.symm i)).map ordinal.symm

variable {D np extra : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    {s : Shape} (old : Rows s N) (portID : P ↪ Fin np)

/-- The publicly ordered nonempty old incidences, prior to encoding their strided copies. -/
noncomputable def oldRows (v : N.Site) : List (Placement.Row N v) :=
  (ordered N old.edge portID v).filter fun r => decide (0 < width N v r)

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionGatePhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Shortening Shortening.PublicCapacity ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D np extra C C' d d' k k' w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} {s : Shape} {σ : Type*} [Fintype σ]
variable (old : Rows s N) (route : N.WireRoutes) (fit : ∀ e, route.interior e ≤ extra)
variable (portID : P ↪ Fin np)
variable (oldF : CellAddressCircuit.Fields s.sites s.edges np C d k w σ)
variable (newF : CellAddressCircuit.Fields (s.sites+extra*s.edges) ((extra+1)*s.edges) np C' d' k' w σ)
variable (work extent : Fin s.sites → Fin w → σ) (present : Fin ((extra+1)*s.edges) → σ)

variable {x : σ → Bool}

variable (prior : N.Site → Site)
variable (oldData : Views.EndpointData N oldF old.site old.edge portID x)
variable (newData : Views.EndpointData (N.subdivide route) newF (old.subdivide route extra fit).site
  (old.subdivide route extra fit).edge portID x)
variable (oldFit : ∀ v, incoming N v < 2^w) (newFit : ∀ v, incoming (N.subdivide route) v < 2^w)
variable (live : ∀ i, x (present i) = true ↔ i ∈ Set.range (old.subdivide route extra fit).edge)
variable (shape : ∀ e, route.interior e = 0 ∨ route.interior e = extra)
variable (hw : ∀ v, value (x ∘ work (old.site v)) = (prior v).work)
variable (he : ∀ v, value (x ∘ extent (old.site v)) = (prior v).size)

variable (j : (e : N.Edge) × Fin (route.interior e))

def starts : CellSparse.Record → ℕ × ℕ
  | .equal _ _ l r => (l.base,r.base)
  | _ => (0,0)

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionGateOwners
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Shortening Shortening.PublicCapacity ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D np extra C C' d d' k k' w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} {s : Shape} {σ : Type*} [Fintype σ]
variable (old : Rows s N) (route : N.WireRoutes) (fit : ∀ e, route.interior e ≤ extra)
variable (portID : P ↪ Fin np)
variable (oldF : CellAddressCircuit.Fields s.sites s.edges np C d k w σ)
variable (newF : CellAddressCircuit.Fields (s.sites+extra*s.edges) ((extra+1)*s.edges) np C' d' k' w σ)
variable (work extent : Fin s.sites → Fin w → σ) (present : Fin ((extra+1)*s.edges) → σ)
local notation3 (prettyPrint := false) "G" => N.subdivide route
local notation3 (prettyPrint := false) "rows" => old.subdivide route extra fit
variable {x : σ → Bool} (oldData : Views.EndpointData N oldF old.site old.edge portID x)
variable (newData : Views.EndpointData (N.subdivide route) newF (old.subdivide route extra fit).site (old.subdivide route extra fit).edge portID x)
variable (live : ∀ i, x (present i) = true ↔ i ∈ Set.range (old.subdivide route extra fit).edge)
variable (shape : ∀ e, route.interior e = 0 ∨ route.interior e = extra)
local notation3 (prettyPrint := false) "ins" => inputs oldF newF work extent present

/-- Fixed rectangle name of an actual interior hop equality. -/
def nameRelay (j : (e : N.Edge) × Fin (route.interior e)) : Row s.edges np extra :=
  .inr (old.edge j.1,j.2.castLE (fit j.1))

/-- The true rows installed at a given site after one physical subdivision. -/
def Candidate : (G).Site → Row s.edges np extra → Prop
  | .inl v,t => ∃ r : Placement.Row N v, 0 < Placement.width N v r ∧ .inl (nameOld old portID v r) = t
  | .inr j,t => t = nameRelay (np:=np) old route fit j

/-- Physical owner test applied to the same public enable and destination-pointer pins as the emitter. -/
noncomputable def selectedAt (siteKey : ℕ) (r : Row s.edges np extra) : Bool :=
  (ins).eval x (r,.inl ()) && decide (value (fun j => (ins).eval x (r,.inr (.inl j))) = siteKey)

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFinalTieActive
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity Subdivision CellAddressCircuit ParseBatchSort
open scoped Classical

variable {ns m np C d k w : ℕ} {σ : Type*} (F : CellAddressCircuit.Fields ns m np C d k w σ)
variable (occupied : Fin m → σ) (portUsed : Fin np → Bool)

/-- The final row enable test on the physical directory, independently of its width. -/
noncomputable def enabled (x : σ → Bool) : Subdivision.Gates.Old m np → Bool
  | .inl (e,side) => x (occupied e) && (side || decide
      (value (x ∘ F.ptr (Layer.edgeEnd e true)) ≠ value (x ∘ F.ptr (Layer.edgeEnd e false))))
  | .inr u => portUsed u

/-- The actual sparse site code that owns the final absolute binding record. -/
def owner (x : σ → Bool) (r : Subdivision.Gates.Old m np) : ℕ := value (x ∘ F.ptr (Subdivision.Gates.oldEnd r))

/-- Present, nonduplicated physical row with a particular final-site pointer. -/
noncomputable def atKey (x : σ → Bool) (key : ℕ) (r : Subdivision.Gates.Old m np) : Bool :=
  enabled F occupied portUsed x r && decide (owner F x r = key)

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
variable (rows : Rows ⟨ns,m⟩ N) (portID : P ↪ Fin np)
variable {x : σ → Bool} (data : Views.EndpointData N F rows.site rows.edge portID x)
variable (used : ∀ i, x (occupied i) = true ↔ i ∈ Set.range rows.edge)
variable (ports : ∀ i, portUsed i = true ↔ i ∈ Set.range portID)

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkReturn
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.PublicCapacity PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {k oldV rootV newV w : ℕ}

/-- Read an assigned work or extent word without any gates. -/
noncomputable def assignedColumn {Geo : Type} [Fintype Geo] {V w : ℕ} (extent : Bool) :
    Frame (WithWidths Geo V w) (Fin V × Fin w) := Frame.initial fun z => .inr (z.1,extent,z.2)

variable (geom : Frame ((Fin k × X) ⊕ Y) Z) (h : newV = rootV)

variable (x : Fin k × WithWidths X oldV w → Bool) (y : WithWidths Y rootV w → Bool)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryPrivateNamedRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Parallel

open Shortening.Adaptive

end Packing.Inherited.Parallel

namespace PackedHistoryCircuit.Normalized.SourcePath

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Packing Packing.Inherited
open Epoch Epoch.Round
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {p : SourcePath b e h H ν}
    {V E cap : ℕ → ℕ} {Extra : ℕ → Type*}
    {keep : ∀ j, p.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0 < k}
    {nodes : ∀ i : Fin b, p.Node last high V E w k i}
    (r : p.NamedRun last high V E w cap keep hk nodes) (port : P ↪ Fin np)
    (seeds : ∀ i : Fin b, ((Cube D → Deck (p.asPath.depth last high (i.val+1)+1)) × (p.pattern i).bins.Bin) → ℕ)

/-- The real serializer's site rows, the nested exterior rows, and the public seed numbering. -/
noncomputable def NamedRun.privateSiteRows : r.program.SiteRows where
  nSite i _ _ := V (i.val+1)
  sites i c q := (r.directory i c q).sites
  nPort := Parallel.nestedCapacity k np
  ports := Parallel.nestedPorts k port
  seeds := seeds

end PackedHistoryCircuit.Normalized.SourcePath

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedNamedPortSave
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicRelative Shortening.PublicParallel
open Shortening.StaticRows Shortening.CombiningStep Shortening.PublicEndpoints Packing Inherited CellAddressCircuit
open DirectoryCircuit
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

variable {D m b k np last high w : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e)
local notation3 (prettyPrint := false) "st" => r.program.stage i c

local notation3 (prettyPrint := false) "sd" => (r.directorySeed i).toEmbedding
local notation3 (prettyPrint := false) "seedN" => Fintype.card (Shortening.PublicDenseReceipt.Seed (path.pattern i).bins (path.asPath.depth last high (i.val+1)))
local notation3 (prettyPrint := false) "old" => CutCircuit.denseRows (raw fun j => (c j).val.placed).layout (st).slot

local notation3 (prettyPrint := false) "es" => outputRows e (st).input (st).label (st).perm (st).orient (0,false) q old sd

variable {σ : Type} {C d a : ℕ} (F : Fields (V (i.val+1)) (E (i.val+1)) np C d a w σ)
    (ports : Port k P (i.val+1) ↪ Fin np) {x : σ → Bool}

/-- The physical output cable name in the preallocated successor rectangle.
Only its type needs the equality of the selected row count and the static
parallel input capacity. -/
noncomputable def resultCableRows : ((st).result e q).pack.layout.Edge ↪ Fin (edgeCapacity e (k*E i.val) seedN) :=
  (es).trans (finCongr (congrArg (fun a => edgeCapacity e a seedN) (r.installed i c).capacity)).toEmbedding

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedNamedBoxRoster
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Shortening Shortening.Adaptive Shortening.StaticRows Shortening.PublicParallel Epoch Epoch.Round
open Cover Packing Packing.Inherited Packing.Inherited.BoxRoster CellSparse Diagonal.ExternalSew Diagonal.CellEntries
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

universe u
variable {D m b k : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
    {V E cap : ℕ → ℕ} {w : ℕ} {Extra : ℕ → Type u}
    {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b, src.Node last high V E w k i}
    (r : src.NamedRun last high V E w cap keep hk nodes)
/-- Exact number of complete public template populations at each inner level. -/
noncomputable def rosterSeeds (src : SourcePath b e h H ν) (last high : ℕ) (i : Fin b) : ℕ :=
  Fintype.card (Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (i.val+1)))

variable (rows : r.program.SiteRows) (number : e.Entry → ℕ)
variable (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val) (rosterSeeds src last high i))
variable (base : Fin (V 0) → List (List Factor))

/-- Publicly fixed factor arrays on the consecutive named rectangles. The
initial array may contain the supplied opaque original factors. -/
noncomputable abbrev boxRoster : (j : ℕ) → Fin (V j) → List (List Factor) := BoxRoster.steps (b := b) (k := k) (V := V) e number (rosterSeeds src last high) rect base

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPrivateScalarHistory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.SeedIntervals Packing Packing.Inherited
  InheritedProfile InheritedBank PhysicalEpochs
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

namespace EnrichedOuter

universe u

variable {S} {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ} {shape : ℕ → PublicCapacity.Shape}
    {W : ℕ → Type} [∀ j, Fintype (W j)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start}

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w)

/-- The geometry certificate on the installed crossing stages of an enriched epoch. -/
abbrev Measures : Prop := ∀ i c, Nonempty ((E.F.stage i c).Measurements S.positiveFanIn S.saving S.tolerance
  (S.source.pattern i).mean (S.source.pattern i).motion)

variable (rows : E.F.SiteRows) (number : e.Entry → ℕ)
    (c : Fin (fan S) → Admissible good t) (old : ∀ j, Site.Programs (c j).val.pack.layout)

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)

variable (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)

end Machine
end EnrichedOuter
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenHookSaved
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.HookTape

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile InheritedHook FrozenTape BankSite BankJoint BankPacket CellSparse DirectoryCircuit
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open scoped Classical

variable {D m old binBits w : ℕ} [NeZero D] {S : Type} [Fintype S] {σ : Type*} [Fintype σ]
variable (pop : PublicPopulation.Pins (Fin old) σ binBits w) (binCode : S ↪ Fin (2^binBits))
variable (perm : Fin D → Equiv.Perm S)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))

variable {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {n sites np C d h : ℕ} (seed : S ↪ Fin n)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (occupied : Fin (edgeCapacity e old n) → σ)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin old)
variable (bin : p.layout.Edge → Option S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)

noncomputable abbrev dense_C351 := densePack p slot
noncomputable abbrev which_C351 := CutCircuit.denseBin p.layout slot bin
noncomputable abbrev priorID_C351 := CutCircuit.denseRows p.layout slot
noncomputable abbrev orient_C351 := positive ∘ (Names.denseSlot p.layout slot).symm
variable (q : Counts e (dense_C351 p slot) (which_C351 p slot bin) perm)
noncomputable abbrev G_C351 := (output e (dense_C351 p slot) (which_C351 p slot bin) perm (orient_C351 p slot positive) first q).layout
variable (oldSite : (dense_C351 p slot).layout.Site ↪ Fin sites) (portID : P ↪ Fin np)
variable (cell : (G_C351 perm e p slot bin positive first q).Site → Fin C)
variable (aux : (G_C351 perm e p slot bin positive first q).Site → ℕ)

end Packing.Inherited.HookTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenHookSection
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.HookTape

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile InheritedHook FrozenTape BankSite BankJoint BankPacket CellSparse DirectoryCircuit
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open scoped Classical

variable {D m old binBits w : ℕ} [NeZero D] {S : Type} [Fintype S] {σ : Type*} [Fintype σ]
variable (pop : PublicPopulation.Pins (Fin old) σ binBits w) (binCode : S ↪ Fin (2^binBits))
variable (perm : Fin D → Equiv.Perm S)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))

variable {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {n sites np C d h : ℕ} (seed : S ↪ Fin n)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (occupied : Fin (edgeCapacity e old n) → σ)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin old)
variable (bin : p.layout.Edge → Option S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)

variable (q : Counts e (dense_C352 p slot) (which_C352 p slot bin) perm)

variable (oldSite : (dense_C352 p slot).layout.Site ↪ Fin sites) (portID : P ↪ Fin np)
variable (cell : (G_C352 perm e p slot bin positive first q).Site → Fin C)
variable (aux : (G_C352 perm e p slot bin positive first q).Site → ℕ)

local notation3 (prettyPrint := false) "p₀" => dense_C352 p slot
local notation3 (prettyPrint := false) "b₀" => which_C352 p slot bin
local notation3 (prettyPrint := false) "old₀" => priorID_C352 p slot
local notation3 (prettyPrint := false) "or₀" => orient_C352 p slot positive
local notation3 (prettyPrint := false) "G₀" => G_C352 perm e p slot bin positive first q
local notation3 (prettyPrint := false) "sID" => siteRows e p₀ oldSite seed
local notation3 (prettyPrint := false) "eID" => outputRows e p₀ b₀ perm or₀ first q old₀ seed

/-- Actual terminal hook suffix of a sewn site, empty at each other site kind. -/
noncomputable def records (v : (G₀).Site) : List Record :=
  match v with
  | .inr ⟨a,.inr (.inl t)⟩ => InheritedProfile.hookRows e p₀ b₀ perm or₀ first q a sID eID portID
      (fun a => (binCode a).val) t
  | _ => []

/-- One physical receipt on the genuine saved precursor and sewn successor.
Population widths, profile histogram entries, edge occupancy and stable
addresses are all observations of the concrete input assignment. -/
structure SourceData (x : σ → Bool) (prior payload : (p₀).layout.Site → ℕ) (M B : ℕ) : Prop where
  /-- Real predecessor bin labels, occupied slots and their widths. -/
  population : PublicPopulation.Represents pop p.layout bin slot binCode x
  /-- Width of each actual old cable. -/
  widths : ∀ z,value (x ∘ pop.width (slot z)) = p.layout.width z
  /-- Simultaneous upper bound on actual old bin populations. -/
  bins : ∀ a,count p.layout bin a ≤ B
  /-- Actual successor owner, incidence and width columns. -/
  geometry : Represents G₀ cell aux sID eID portID F x
  /-- Every successor edge and only a true successor edge is enabled. -/
  enabled : ∀ k,x (occupied k) = true ↔ k ∈ Set.range eID
  /-- Both the per-seed multiplicity and each accepted histogram component. -/
  histogram : ∀ a i,value (fun k => counts.eval x (a,i,k)) = i.elim (blocks (p₀).layout b₀ perm m a) (q a).val
  /-- Expanded record capacity on each actual successor tile. -/
  capacity : ∀ c,localRecords G₀ true (Sum.elim prior (fun _ => 0))
    (Sum.elim payload (fun z => bankUses e (blocks (p₀).layout b₀ perm m z.1) (q z.1).val z.2))
    (fun v => cell v = c) ≤ M
  /-- The fixed word width covers the intrinsic profile fields and the old clipped ordinal. -/
  room : sourceRoom e first M B < 2^w

end Packing.Inherited.HookTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFinalTieFrozen
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical Shortening.PublicCapacity
open FrozenTape Subdivision VPVNP.VerifierNetwork ParseBatchSort
open scoped Classical

variable {s : Shape} {np C d k w : ℕ} {σ : Type*} [Fintype σ]
variable (F : CellAddressCircuit.Fields s.sites s.edges np C d k w σ) (work : Fin s.sites → Fin w → σ)
variable (occupied : Fin s.edges → σ) (portUsed : Fin np → Bool) (one : 1 < 2^w)

local notation3 (prettyPrint := false) "f" => numeric F work occupied portUsed

/-- Wiring all numeric outputs into an immutable nine-field tape. -/
noncomputable def codeTape := NineWords.adapt (f)

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (rows : Rows s N) (ports : P ↪ Fin np) (cell : N.Site → Fin C) (state : N.Site → Site)
variable {x : σ → Bool} (rep : Represents N cell (fun u => (state u).size) rows.site rows.edge ports F x)
variable (fit : ∀ c, guessedSize N cell c+siteSize N cell c (fun u => (state u).size)+suppliedSize N cell c < 2^w)
variable (size : ∀ v, (state v).incoming = incoming N v)
variable (hw : ∀ v, value (x ∘ work (rows.site v)) = (state v).work)
variable (used : ∀ i, x (occupied i) = true ↔ i ∈ Set.range rows.edge)
variable (live : ∀ i, portUsed i = true ↔ i ∈ Set.range ports)

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFinalTieWork
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity ParseBatchSort VPVNP.VerifierNetwork
open CellAddressCircuit CellAddressPhysical CellAddresses Word Subdivision.Gates
open scoped Classical

variable {s m np C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m np C d k w σ)

noncomputable def workSource : Frame σ (Fin s × Bool × Fin w) :=
  (Views.frame F).withInput.select fun z =>
    if z.2.1 then .inr (.inr (.inr (2,z.1)),z.2.2) else .inl (F.auxWidth z.1 z.2.2)

/-- Recover all work widths from the full extents and virtual incidence markers on the same geometry. -/
theorem recover :
    ∃ f : Frame σ (Fin s × Fin w), f.size ≤ (Views.frame F).size+1+s*3*(100*(w+1)^2) ∧
      ∀ x i, value (fun j => f.eval x (i,j)) =
        value (x ∘ F.auxWidth i) - value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j)) := by
  let expr : WidthExpr Bool := .binary .sub (.field false) (.field true)
  obtain ⟨f,hs,he⟩ := WorkWords.exists_words (workSource F) id (fun _ => expr)
  refine ⟨f,?_,?_⟩
  · simpa [workSource,expr,WidthExpr.nodes] using hs
  · intro x i
    let a := fun t => value (fun j => (workSource F).eval x (i,t,j))
    have ha : a false = value (x ∘ F.auxWidth i) := by simp [a,workSource,Function.comp_def]
    have hb : a true = value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j)) := by simp [a,workSource]
    have fit : expr.Fits w a := ⟨value_lt _,value_lt _,(Nat.sub_le _ _).trans_lt (value_lt _)⟩
    have eval : expr.eval a = a false-a true := rfl
    exact (he x i fit).trans (eval.trans (congrArg₂ Nat.sub ha hb))

/-- Raw geometry pins retained beside the recovered site work words. -/
def retained : Fields s m np C d k w (σ ⊕ (Fin s × Fin w)) where
  sites := F.sites
  cells := F.cells
  owner u j := .inl (F.owner u j)
  ptr u j := .inl (F.ptr u j)
  edgeWidth u j := .inl (F.edgeWidth u j)
  auxWidth u j := .inl (F.auxWidth u j)
  portWidth u j := .inl (F.portWidth u j)

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (state : N.Site → Site)
    (sites : N.Site ↪ Fin s) (edges : N.Edge ↪ Fin m) (ports : P ↪ Fin np)
    {x : σ → Bool}

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkPortPath
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Shortening Shortening.Adaptive
open scoped Classical

/-- Concatenate argument directories in the stage's child order. -/
def PortTable.parallel {P : Type} (p : PortTable P) (fan sites : ℕ) : PortTable (Fin fan × P) :=
  ⟨fan*p.count,Parallel.portRows fan p.row,p.fields.parallel fan sites⟩

/-- Fixed header for each of the recursively nested internal-stage argument types. -/
def PortTable.path {P : Type} (p : PortTable P) (fan : ℕ) (sites : ℕ → ℕ) :
    (j : ℕ) → PortTable (Port fan P j)
  | 0 => p
  | j+1 => (p.path fan sites j).parallel fan (sites j)

/-- Reindex the root's port labels by their row-major leaf, preserving its
physical slot header for the next outer epoch. -/
def PortTable.flatten {P : Type} {k : ℕ} (b : ℕ) (p : PortTable (Port k P b)) : PortTable (Fin (k^b) × P) :=
  ⟨p.count,Flat.portRows b p.row,p.fields⟩

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkSewnStage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
set_option maxHeartbeats 900000

variable {s m n C d k w : ℕ} {σ τ : Type} [Fintype σ] [Fintype τ]
variable (F : Fields s m n C d k w σ) (source : Frame τ σ)

noncomputable abbrev oldExtent := Frame.initial fun z : Fin s × Fin w => F.auxWidth z.1 z.2

/-- The stored old extent and the live singleton incidence sum of the newly
sewn network feed a binary adder at each sparse site row. -/
noncomputable def sewnExtent : Frame τ (Fin s × Fin w) :=
  (exists_extent F (oldExtent F)).choose.subst source

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable (cell : N.Site → Fin C) (state : N.Site → Site)
variable (runs : N.Site → List SewnField.Interval) (x : τ → Bool)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyReportAllocation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyAllocation

/-- The pre-task reservations supply exactly the listed task/geometry control fields.
Other independently installed control scalars are read from the underlying layout. -/
def BeforeTasks.controls (a : BeforeTasks) (previous : ℕ → ℕ) : ℕ → ℕ
  | 7 => a.tailWidths | 11 => a.four | 12 => a.supplement | 13 => a.bound.supplementStride
  | 14 => a.counters | 15 => a.merged | 16 => 1+a.bound.gadgets*(1+a.bound.countWidth)
  | 17 => a.six | 18 => a.ranges | 19 => a.bundleTable | i => previous i

/-- The six post-task supplemental input controls are length-only scalar words. -/
def AfterTasks.controls (a : AfterTasks) (fieldWidth bodyCap : ℕ) (previous : ℕ → ℕ) : ℕ → ℕ
  | 22 => a.bound.countWidth | 23 => fieldWidth | 24 => bodyCap | 25 => a.packed
  | 26 => a.refs | 27 => a.bound.gadgets | i => previous i

/-- The post-task frame pointers share the existing vertex triples in slot 78 and the
immutable recipe, ID lookup, and literal addresses already installed by cube setup. -/
def AfterTasks.frameFields (a : AfterTasks) (previous : ℕ → ℕ) : ℕ → ℕ
  | 34 => a.localBase | 44 => a.descriptors | 45 => a.lookupRows | 71 => a.ids
  | 80 => a.lookupRefs | i => previous i

end DiagonalTallyAllocation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenVirtualMeasured
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Stage

open Cover Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Packing Packing.Inherited Packing.InheritedHook Packing.InheritedBank Packing.DirectoryCircuit
open CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork Epoch Epoch.Round
open scoped Classical

variable {D m k d d' sites n np C pbits kbits bbits w : ℕ} [NeZero D]
variable {I P K Bin : Type} [Fintype I] [Fintype P] [Fintype Bin] [Field K] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin d' child) (e : PaidIdentity K D m)
variable (q : s.Index e) (data : ∀ i, RecordData (child i).pack.layout)
abbrev Seed_C372 (I Bin : Type) (d' : ℕ) := (I → Deck (d'+1)) × Bin
variable {σ : Type*} [Fintype σ]
variable (pop : PublicPopulation.Pins (Fin s.rowCount) σ bbits w) (col : Columns σ s.rowCount D w)
variable (code : Seed_C372 I Bin d' ↪ Fin (2^bbits)) (seed : Seed_C372 I Bin d' ≃ Fin n)
variable (oldSite : (raw child).layout.Site ↪ Fin sites) (portID : Fin k × P ↪ Fin np)
variable (dummy : Fin (edgeCapacity e s.rowCount n) → SiteShape e s.input (Seed_C372 I Bin d'))
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e s.rowCount n) np C pbits kbits w σ)
variable (literal : Bool → σ) (counts : Frame σ (Seed_C372 I Bin d' × Option (Fin e.count) × Fin w))
variable (occupied : Fin (edgeCapacity e s.rowCount n) → σ)

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenMeasuredNode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Stage

open Cover Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Packing Packing.Inherited Packing.InheritedHook Packing.InheritedBank Packing.DirectoryCircuit
open Epoch Epoch.Round CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m k d d' sites n np C pbits kbits bbits C₀ db₀ kb₀ w : ℕ} [NeZero D]
variable {I P K Bin : Type} [Fintype I] [Fintype P] [Fintype Bin] [Field K] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin d' child) (e : PaidIdentity K D m)
variable (q : s.Index e) (data : ∀ i, RecordData (child i).pack.layout)
variable {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] (S : FrozenTape.Schema R B)
abbrev Seed_C373 (I Bin : Type) (d' : ℕ) := (I → Deck (d'+1)) × Bin
variable (pop : PublicPopulation.Pins (Fin s.rowCount) σ bbits w) (col : Columns σ s.rowCount D w)
variable (code : Seed_C373 I Bin d' ↪ Fin (2^bbits)) (seed : Seed_C373 I Bin d' ≃ Fin n)
variable (oldSite : (raw child).layout.Site ↪ Fin sites) (portID : Fin k × P ↪ Fin np)
variable (dummy : Fin (edgeCapacity e s.rowCount n) → SiteShape e s.input (Seed_C373 I Bin d'))
variable (oldF : Fields sites s.rowCount np C₀ db₀ kb₀ w σ)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e s.rowCount n) np C pbits kbits w σ)
variable (literal : Bool → σ) (counts : Frame σ (Seed_C373 I Bin d' × Option (Fin e.count) × Fin w))
variable (cut : Frame σ ((Fin s.rowCount × Band D) × CutCircuit.Result × Fin w))
variable (carried : Frame σ (FrozenTape.Pins R B pbits)) (work extent : Fin sites → Fin w → σ)
variable (ports : Fin np → Bool) (occupied : Fin (edgeCapacity e s.rowCount n) → σ)
variable (states : (raw child).layout.Site → Site) (name : Seed_C373 I Bin d' → ℕ) (position : e.Entry → ℕ)

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkCompiledTree
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords EnrichedOuter
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}

local notation "bounds" => boundaryShape S start
local notation "outer" => Boundary.Pins S start bounds w
local notation "aug" => (fun t => WithWidths (outer t) (Shape.sites (bounds t)) w)
local notation "sites" => (fun t j => Shape.sites (before S start t j))
local notation "edges" => (fun t j => Shape.edges (before S start t j))
local notation "inner" => (fun t j => WithWidths
  (S.source.StatePins S.last (S.high (offset S start t)) (sites t) (edges t) w j) (sites t j) w)

variable (C : Compiled bits deep budget cap w)

/-- The fixed batched subdivision and width-augmented source nodes on every active processor
rectangle. The outer return uses the minimizing frame of the same compilation. -/
structure WidthFrames (C : Compiled bits deep budget cap w) where
  /-- Subdivision frame that converts the width-augmented outer children to the inner leaf inputs. -/
  pre : ∀ t, t<T → Frame (Fin (fan S) × aug t) (Fin (fan S) × inner t 0)
  /-- Crossing-round circuits on the width-augmented inner states and their count pins. -/
  innerStep : ∀ t, t<T → Steps S.fanIn S.rounds (inner t) (Count S start t (fun _ => w))

variable {C} (frames : WidthFrames C)

variable (rows : ∀ t ht, (C.machine t ht).F.SiteRows) (number : e.Entry → ℕ)
    (invariant : ∀ t (a : Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) t), Site.Programs a.val.pack.layout → Prop)

theorem transferChoice {α I : Type*} (program : α → Type*) (test : ∀ a : α, program a → I → Prop)
    {a b : ProfileSum α} (h : a=b) (p : ∀ q : b.Index, program (b.term q)) (z : b.Index → I)
    (ok : ∀ q, test (b.term q) (p q) (z q)) :
    ∀ q : a.Index, test (a.term q)
      ((Eq.mpr (congrArg (fun r : ProfileSum α => ∀ q : r.Index, program (r.term q)) h) p) q)
      (z (Equiv.cast (congrArg ProfileSum.Index h) q)) := by
  subst b; exact ok

variable {σ : Type} [Fintype σ] (base : Frame σ (Boundary.OuterWidthPins S start (boundaryShape S start) w 0)) (x : σ → Bool)
    (seed : Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) 0) (old : Site.Programs seed.val.pack.layout)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNodeEnumeration
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Node

open Crossing Shortening Shortening.SeedIntervals StaticRows DirectoryCircuit CellAddressCircuit VPVNP.VerifierNetwork
open scoped Classical

variable {D m n s old np C C' d d' k k' w : ℕ} [NeZero D] {K : Type*} [Field K]
    {e : PaidIdentity K D m} {first : Fin D × Bool} {hm : 0 < m}
    {A : Type} {left right : Fintype A} {seed : A ↪ Fin n}
    {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] {S : Schema R B}
    {carried : Frame σ (Pins R B d')} {oldF : Fields s old np C d k w σ}
    {newF : Fields (siteCapacity e s n) (edgeCapacity e old n) np C' d' k' w σ}
    {cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w)}
    {work extent : Fin s → Fin w → σ} {before : Fin old → σ} {used : Fin np → Bool}
    {after : Fin (edgeCapacity e old n) → σ} {x : σ → Bool} {V : Type*} {key : V ↪ ℕ} {states : V → Site}

/-- A count frame at the specified seed enumeration. Its wires keep their original names. -/
abbrev CountFrame {A σ : Type*} [Fintype σ] (f : Fintype A) (j w : ℕ) : Type _ := by
  letI := f
  exact Frame σ (A × Option (Fin j) × Fin w)

end Packing.Inherited.FrozenTape.Node

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNamedEmit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.PublicDenseReceipt
open Shortening.StaticRows Epoch Epoch.Round Packing Packing.DirectoryCircuit Packing.CellAddressCircuit
open Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 600000
set_option maxRecDepth 4000

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (S : Format) (header : WorkWords.Ports np) (leaf : P ↪ Fin np)

local notation3 (prettyPrint := false) "A" i => Shortening.PublicDenseReceipt.Seed (path.pattern i).bins
  (path.asPath.depth last high (Fin.val i+1))
local notation3 (prettyPrint := false) "geo" j => path.StatePins last high V E w j
local notation3 (prettyPrint := false) "ww" j => WithWidths (geo j) (V j) w
local notation3 (prettyPrint := false) "child" => S.Output (geo i.val) (V i.val) w w
local notation3 (prettyPrint := false) "input" => ((Fin k × child) ⊕ Words (A i) e.count w)
local notation3 (prettyPrint := false) "O" => r.operands i
local notation3 (prettyPrint := false) "ctx" => Shared.Context input (O).Pin (ww (i.val+1)) (k*E i.val) w

variable (rect : ∀ j : Fin b,V (j.val+1)=siteCapacity e (k*V j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (edgeRect : ∀ j : Fin b,E (j.val+1)=edgeCapacity e (k*E j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (fits : ∀ j : Fin b,V (j.val+1) ≤ 2^w) (hm : 0 < m)

/-- The complete shared prepared context used by the record emitters. -/
noncomputable def sourceWith (next : Frame
      ((Fin k × S.Output (path.StatePins last high V E w i.val) (V i.val) w w) ⊕
        Words (ProgramSchemas.Seeds path last high i) e.count w)
      (WithWidths (path.StatePins last high V E w (i.val+1)) (V (i.val+1)) w ⊕ Unit)) : Frame input ctx :=
  Shared.source (O) (geoPin (path := path) (last := last) (high := high) (V := V) (E := E) (w := w) (k := k) i S)
    next

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteCandidatePortNames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Shortening.Adaptive Packing Inherited EnrichedOuter

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The physical port directory used by the inherited private evaluator
of the selected program on its true flattened terminal. -/
def fieldIncomingPorts (tiles t : ℕ) :=
  Flat.portRows t (privatePorts S (Function.Embedding.refl (Fin tiles)) t)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenMeasuredFixed
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Stage

open Cover Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Packing Packing.Inherited Packing.InheritedHook Packing.InheritedBank Packing.DirectoryCircuit
open Epoch Epoch.Round CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m k d d' sites n np C pbits kbits bbits C₀ db₀ kb₀ w : ℕ} [NeZero D]
variable {I P K Bin : Type} [Fintype I] [Fintype P] [Fintype Bin] [Field K] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin d' child) (e : PaidIdentity K D m)
variable (q : s.Index e) (data : ∀ i, RecordData (child i).pack.layout)
variable {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] (S : FrozenTape.Schema R B)
abbrev NamedSeed (I Bin : Type) (d' : ℕ) := (I → Deck (d'+1)) × Bin
variable {rows : ℕ} (cap : s.rowCount = rows)

variable (pop : PublicPopulation.Pins (Fin rows) σ bbits w) (col : Columns σ rows D w)
variable (code : NamedSeed I Bin d' ↪ Fin (2^bbits)) (seed : NamedSeed I Bin d' ≃ Fin n)
variable (oldSite : (raw child).layout.Site ↪ Fin sites) (portID : Fin k × P ↪ Fin np)
variable (dummy : Fin (edgeCapacity e rows n) → SiteShape e (densePack (raw child) (s.slot.trans (finCongr cap).toEmbedding)) (NamedSeed I Bin d'))
variable (oldF : Fields sites rows np C₀ db₀ kb₀ w σ)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e rows n) np C pbits kbits w σ)
variable (literal : Bool → σ) (counts : Frame σ (NamedSeed I Bin d' × Option (Fin e.count) × Fin w))
variable (cut : Frame σ ((Fin rows × Band D) × CutCircuit.Result × Fin w))
variable (carried : Frame σ (FrozenTape.Pins R B pbits)) (work extent : Fin sites → Fin w → σ)
variable (ports : Fin np → Bool) (occupied : Fin (edgeCapacity e rows n) → σ)
variable (states : (raw child).layout.Site → Site) (name : NamedSeed I Bin d' → ℕ) (position : e.Entry → ℕ)

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI

end


