-- Prove2me | Definitions.hex_4a.hex_f9.Def_BorderPacket433D03
-- name    : BorderPacket433D03
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T20:06:06.902599+00:00
-- url     : https://prove2.me/theorems/4af907e5-2242-55da-a8d8-321527f21206
-- title:
--   Returned memory and staged outputs of a frozen source
-- statement:
--   The staged output records the geometry and saved history of the numbered terminal. The placement and delivery invariants describe the words, fields and routing image in the returned memory. Adapted from OpenAI under Apache 2.0 for Lean 4.33.1.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/TransmissionHistoryReadback.lean

import Mathlib
import Definitions.hex_29.hex_51.Def_BorderPacket433D03Part
import Definitions.hex_50.hex_33.Def_BorderPacket433D02
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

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
-- OAI.Computability.BorderVNP.PackedHistoryRoutingFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction TeamContraction.ProcessorSlots GeometryAdvice
open Packing RoutingOutputs DiagonalResidueRAM

variable {w d : ℕ} (arena : StartupArena) (team : Fin arena.teams) (slot : ℕ) (p : ReferencePacket w d)
local notation "B" => arena.operands team slot p
variable {f : BroadcastFrame} {A : AdviceLayout}
variable {bits : List Bool} {bank : Bank w} {saved after : Memory w}

/-- The actual ordinary and extended frame words survive every returning guessed pin
and profile evaluation. The needed address separation follows from the allocated arena. -/
theorem resident_frames {F : Pins.ProcessorFields (arena.operands team slot p).layout} {pub : Arg → Word w} (guess : ℕ → Bool) (base : (pub 0).val = arena.frame)
    (boot : JointHeader.BootHeaderState F f A p pub bits bank saved)
    (resident : ∀ j < arena.next, after j = Pins.preparedMemory (B).layout guess saved (B).layout.count j) :
    (∀ i : Fin 31, after ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) ∧
      (∀ i : Fin 81, after ((pub 0).val+31+i.val) = p.extension i) := by
  have clear := (arena_pin_clear arena team slot p).2.1
  have past : arena.frame+112 ≤ arena.next := by
    unfold StartupArena.next StartupArena.hbase StartupArena.ibase StartupArena.broadcastBase StartupArena.dense
    omega
  have keep (i : ℕ) (hi : i < 112) : after ((pub 0).val+i) = saved ((pub 0).val+i) := by
    rw [base]
    exact (resident _ ((Nat.add_lt_add_left hi _).trans_le past)).trans (PinClear.read clear guess saved i hi)
  refine ⟨fun i => (keep i.val (by have := i.isLt; omega)).trans (boot.core i),fun i => ?_⟩
  simpa only [Nat.add_assoc] using (keep (31+i.val) (by have := i.isLt; omega)).trans
    (by simpa only [Nat.add_assoc] using boot.extension i)

/-- Install the actual delivery directory parameters in the five unclaimed extension
fields read by the directory setup. The code uses one plus the last of these fields. -/
def directoryFields (old : Fin 81 → Word w) (D : Directory.Layout) (i : Fin 81) : Word w :=
  match i.val+31 with
  | 66 => word w D.entries
  | 67 => word w D.sites
  | 68 => word w D.block
  | 69 => word w D.description
  | 70 => word w (D.fields-1)
  | _ => old i

/-- Exact routing operands and all unrelated extension values after the signed prefix. -/
structure RoutingFrame (head origin edges cells entries live : ℕ) (old : Fin 81 → Word w) (mem : Memory w) : Prop where
  header : Header head origin edges cells entries (readings mem)
  control : readings mem (head+92) = controlsBase origin edges cells entries live
  other (i : Fin 81) (free : i.val+31 ∉ [64,65,87,92,96,97,98,99,100,101,104,105,106,107,108]) :
    mem (head+31+i.val) = old i

/-- The five scalar fields read by the public delivery directory at startup. -/
structure DirectoryHeader (D : Directory.Layout) (head : ℕ) (mem : Memory w) : Prop where
  entries : readings mem (head+66) = D.entries
  sites : readings mem (head+67) = D.sites
  block : readings mem (head+68) = D.block
  description : readings mem (head+69) = D.description
  fields : readings mem (head+70) = D.fields-1

/-- The postcondition exposed by every genuine returning chosen profile path. -/
def BootResidence {k : ℕ} {F : Pins.ProcessorFields (arena.operands team slot p).layout}
    (f : BroadcastFrame) (A : AdviceLayout) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (bits : List Bool) (initial : Memory w) (bank : Bank w) (guess : Fin k → Bool) (after : Memory w) : Prop :=
  ∃ trace z saved, Runs pub mac JointHeader.bootHeader bank initial trace z saved ∧
    JointHeader.BootHeaderState F f A p pub bits z saved ∧
    ∀ j < arena.next, after j = Pins.preparedMemory (arena.operands team slot p).layout
      (Pins.extendGuess guess) saved (arena.operands team slot p).layout.count j

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteProfileInputs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots Packing

variable {w d : ℕ} {P : Pins.Layout}

/-- Physical inputs for one team at the routing scheduler entry. -/
structure ProfileRouteInputs (F : Pins.ProcessorFields P) (f : BroadcastFrame)
    (pub : Arg → Word w) (guess : ℕ → Bool) (m : Memory w) : Prop where
  physical : F.ContainsInput m
  substituted : Pins.SubstitutionAt P guess m
  broadcast : f.At (readings pub) (readings m)

variable {f : BroadcastFrame} {pub : Arg → Word w} {guess : ℕ → Bool} {m after : Memory w}

variable (a : StartupArena) (team : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d)
local notation "L" => PacketOperands.layout (a.operands team slot packet)

/-- The original processor tapes end exactly at the boot frame, and the entire
substitution bank and 112-word frame precede the first available scratch word. -/
theorem routeInput_room (F : Pins.ProcessorFields L) :
    F.header.length = a.frame ∧ a.frame+112 ≤ a.next ∧
      a.frame+112 ≤ (L).ibase ∧ (L).ibase+(L).count ≤ a.next := by
  have stride : (L).stride = a.stride := by
    change a.literal+(a.teams-1)*a.link+a.literal = 2*a.literal+(a.teams-1)*a.link
    omega
  refine ⟨by rw [F.header_length,stride]; rfl,?_⟩
  change a.frame+112 ≤ a.frame+112+a.copied+a.header+a.count+a.count ∧
    a.frame+112 ≤ a.frame+112+a.copied+a.header ∧
    a.ibase+a.count ≤ a.ibase+a.count+a.count
  omega

variable {F : Pins.ProcessorFields (a.operands team slot packet).layout}
variable {A : AdviceLayout} {bits : List Bool} {z : Bank w} {saved : Memory w}

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBundleRoutingReturn
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open RoutingISA ParseBatchSort PackedHistogram CellPacketGeometry CellAddressCircuit
open VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open GeometryAdvice GeometryFrameEncoding DiagonalResidueRAM

variable {σ : Type*} [Fintype σ] {s m n d k w J A o b u W : ℕ} (banks : CellBanks.Layout)
variable (F : Fields s m n banks.cells d k w σ)

/-- The two dense sort banks for the true original site rows, with no extra native calls. -/
noncomputable def headerBanks (b : ℕ) (old : Fin J → Fin s) (desc gap : ℕ)
    (shape : Fin J → Shape) (valid : Frame σ Unit) : Frame σ (Fin (2^b+2^b) × Fin w) :=
  (geometry (source banks.cells b (geometryHeaders F old desc (bankConfig banks gap valid) shape))).select Sum.inl

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteSewnTileSourcePartition
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts

open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

variable {D R r t pins link inner n V groups copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V)

local notation "g" => blockWidth (r*n) V
local notation "literalWidth" => G.program.length+t
local notation "groupLane" => groupedLane G V hV groups copies count
local notation "room" => gridRoom G hV
local notation "free" => freeLane hg room
local notation "owner" => BlockHosts.groupOwner (N := FineView.layout N groupLane) (V := V) h

local notation "tm" => teamBlocks groups copies count

variable {ae ap be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (oldPort : (Fin groups × Fin V) ↪ Fin ap)
    (edge : (N.Edge ⊕ Cables R r (G.program.length+t) link (blockWidth (r*n) V)) ↪ Fin be)
    (port : FreeBlock R V ↪ Fin bp) (v : N.Site)

local notation "piece₀" => fragment G hV count N h hg oldEdge oldPort edge port v

/-- The affine descriptors of one retained tile in one original copy, with the actual
post-sewing source pointer for its free, linked, or clamped lanes. -/
noncomputable def copyRoster (small : g ≤ link) (a : Attached N v) (i : Fin copies) : List Interval :=
  (TileRuns.runs (r:=r) (w:=literalWidth) ((tm).symm (a.val.1,i)) a.val.2.val hg small).map (piece₀ a i)

local notation "copyList" => copyRoster G hV count N h hg oldEdge oldPort edge port v

/-- The complete per-site raw roster before suppression of zero-width reservations. Each
old cable appears once at this host, and each attached original tile contributes its
true per-copy descriptors with their old and new physical ordinals. -/
noncomputable def siteRoster (small : g ≤ link) : List Interval :=
  (Finset.univ.toList.map (wireInterval N groupLane h.bundle (fun _ : FreeBlock R V => g) owner oldEdge oldPort edge port v)) ++
    (Finset.univ.toList.flatMap fun a : Attached N v =>
      (copyIntervals copies g (copyList small a)).map (atOffset (portStart N oldEdge oldPort v a)))

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnTileRoster
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment.Tile

/-- What one physical fragment contributes at the requested site. -/
def pick {n w : ℕ} (y : Pin n w → Bool) (v : ℕ) (j : Fin n) : Option Interval :=
  if active y j then if (parse y j).site=v then some (parse y j).run else none else none

end Packing.SewnField.Fragment.Tile

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Fragment.Tile CellAddressCircuit VPVNP.VerifierNetwork
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
set_option quotPrecheck false

variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)

variable (oldEdge : N.Edge ↪ Fin old) (oldPort : (Fin groups × Fin V) ↪ Fin (groups*V))

variable {σ : Type*} [Fintype σ] {w : ℕ} (f : Inputs σ (groups*V) (old+4*(R+1)*V) ((R+1)*V) w)
    (x : σ → Bool) (owner : N.Site → ℕ) (cols : TileColumns G hV count N h hg small oldEdge oldPort f x owner)
    (v : N.Site) (a : Attached N v) (i : Fin copies)

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteBottomPaidDictionary
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FiniteBottom

open Crossing Shortening Inherited BottomGridBank
open scoped Classical

variable (F : Type*) [Field F] [Fintype F] {E : Type*}

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa)
variable (T : N.Tables F) (copies capFine : ℕ) (fit : ∀ v, GridBoxes.stride N cell v ≤ capFine)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "birth" => finiteBorn N cell position pack width owner lane aligned siteID edgeID portID channelID groupID

/-- The genuine bottom pack at the input of a normalized history. -/
noncomputable abbrev bottomPack : Pack D A (fun a => copies*width a) F :=
  ⟨BottomRepeat.wide G copies,repeatedTable N cell position pack width owner lane aligned T copies⟩

/-- The private lineages begin at the actual sparse field directories and
carry their concrete incidence sizes. -/
noncomputable def bottomPrograms : Site.Programs (BottomRepeat.wide G copies) :=
  fun v => Site.Lineage.start (birth v T copies capFine (fit v)) rfl

end Packing.FiniteBottom

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnRecordImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField Crossing ParseBatchSort VPVNP.VerifierNetwork Diagonal.ExternalSew FiniteDiagonal
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

variable {σ V : Type*} [Fintype σ] {s n w : ℕ}
    (code : Fin s ↪ Fin (2^w)) (raw : Frame σ (Fragment.Pin n w)) (col : Amounts s w → σ)
    (x : σ → Bool) (site : V ↪ Fin s) (prior : V → Site) (size : V → ℕ)
    (source : ∀ v : V, Fin (prior v).incoming → Option (Fin (size v)))

variable (owned : ∀ a ∈ (Fragment.list (raw.eval x)), ∃ v : V, a.site = (code (site v)).val)
    (cover : ∀ v : V, SewnField.Covers (Fragment.siteRuns ((code (site v)).val) (Fragment.list (raw.eval x))) (source v))
    (unique : ∀ v : V, Fragment.UniqueCover (prior v).incoming (Fragment.siteRuns ((code (site v)).val) (Fragment.list (raw.eval x))))
    (widths : ∀ (v : V) (b : Bool), value (fun j => x (col (site v,b,j))) = if b then (prior v).size else (prior v).work)
    (fit : ∀ v : V, (prior v).size + size v < 2^w) (one : 1 < 2^w)

variable {R B : Type*} [Fintype R] [Fintype B] (S : Schema R B) (hist : Frame σ (Pins R B w))

/-- Preserve the entire accumulated selected history and append the real sewing operands. -/
noncomputable def complete := appendFrame hist (tape code raw col)

section Directory
variable {D : ℕ} {A P U Free Cable : Type} [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {oldWidth : A → ℕ} (N : Network D A oldWidth) (lane : P ↪ Σ a, Fin (oldWidth a))
    {cw : Cable → ℕ} (bundle : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = bundle.layout.attach f)
    {ne np : ℕ} (edge : (N.Edge ⊕ Cable) ↪ Fin ne) (port : U ↪ Fin np)
    {K : Type*} [Field K] {T : N.Tables K} (dir : FieldSiteDirectory N T) (loc : ∀ v, (dir.site v).Local)
    (names : N.Site ↪ Fin s)

end Directory

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankWeightedHistory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Epoch.Round

/-- The chosen storage cost and the separate expanded work at each physical site. -/
def Site.Programs.weightedFields {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    (pr : Site.Programs N) (weight : Site → ℕ) : RecordData N :=
  ⟨fun v => weight (pr v).program,fun v => (pr v).program.expandedLoad⟩

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited PhysicalEpochs
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2300000
set_option maxRecDepth 3000

universe u

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ} {e : PaidIdentity K D m}
    {S : SiteSchedule e} {start T : ℕ} {shape : ℕ → PublicCapacity.Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {good : ∀ t, State S start P bits shape W t → Prop} {deep : S.floor+1+S.drop*T ≤ start}
    {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)
    (weight : Site → ℕ) (F : ℕ) (ex : Bool)

local notation3 (prettyPrint := false) "Fields" => fun {Q : Type} [Fintype Q] {bw : Q → ℕ} {N : Network D Q bw} (pr : Site.Programs N) =>
  pr.weightedFields weight

/-- A capacity certificate on the exact installed program of one outer epoch. -/
abbrev StepCapacity : Prop := ∀ n hn (c : Fin (fan S) → Admissible good n) (old : ∀ j, Site.Programs (c j).val.pack.layout) B,
  (∀ j, SiteCap (c j).val.route (Fields (old j)) ex B) → ∀ q,
  SiteCap ((M n hn).term c q).val.route (Fields ((M n hn).privatePrograms (rows n hn) c old number q)) ex (F*B)

variable (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkCompilationReturn
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {start T t w : ℕ} {budget V E cap : ℕ → ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)

variable (rows : A.epoch.F.SiteRows)
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout) (number : e.Entry → ℕ) (q : A.epoch.F.Hist (A.epoch.run c).flat)

/-- The precise last-stage programs before relabelling the ports and returning the site routes. -/
noncomputable def rootPrivate :=
  let F := A.epoch.F
  let flat := (A.epoch.run c).flat
  let nested := nestedPrivatePrograms (fun z => (A.epoch.view 0 z).pack) S.rounds flat
    (A.epoch.installedPrivatePrograms rows c old)
  F.replayPrivatePrograms A.epoch.saveNames rows number S.rounds le_rfl (leavesEquiv S.fanIn _ S.rounds flat) nested q

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankFullProgramFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening
open scoped Classical

/-- Full stored one-copy program and the separately charged expanded work at
each physical site. -/
def Site.Programs.fullFields {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    (pr : Site.Programs N) : Epoch.Round.RecordData N :=
  ⟨fun v => (pr v).program.staticNodes,fun v => (pr v).program.expandedLoad⟩

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized.Stage

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Epoch.Round
open scoped Classical

variable {D m k d d' : ℕ} [NeZero D] {I P K Bin : Type} [Fintype P] [Fintype I] [Fintype Bin] [Field K]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin d' child) (e : PaidIdentity K D m)
    (q : s.Index e) (old : ∀ j, Site.Programs (child j).pack.layout) (data : ∀ j, RecordData (child j).pack.layout)
    {ns ne np : ℕ} (sites : (s.result e q).pack.layout.Site ↪ Fin ns) (edges : (s.result e q).pack.layout.Edge ↪ Fin ne)
    (ports : Fin k × P ↪ Fin np) (seeds : ((I → Deck (d'+1)) × Bin) → ℕ) (number : e.Entry → ℕ)

end PackedHistoryCircuit.Normalized.Stage

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited InheritedBank Epoch.Round
open scoped Classical
attribute [local instance] portFintype

variable {D m k rounds : ℕ} [NeZero D] {I P K : Type} [Fintype P] [Fintype I] [Field K] {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin rounds → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPublicBottom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FiniteBottom

open Crossing Inherited BottomGridBank BottomReports CellAddresses GridBoxes CellSparse
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable {F : Type*} [Field F] [Fintype F] (table : N.Tables F) (copies capFine cap : ℕ)


end Packing.FiniteBottom

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Cover Crossing BorderVNP.Epoch Shortening Packing Packing.DeckGrid Packing.PhysicalEpochs
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction GridPlacement Shortening.PreparedBins
open ParseBatch ParseBatchVerifier Prewire VPVNP Inherited BottomGridBank BottomReports
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] [Fintype K] {e : PaidIdentity K D m}
    (S : SiteSchedule e) {R r t pins link inner n g d : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {len : Fin n} {state : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ns ne np : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns)
    (edgeID : (W.routedFine position).Edge ↪ Fin ne) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
    (table : (W.routedFine position).Tables K) (copies : ℕ)

/-- Use the routed grid's equality instance in the public incidence directories. -/
noncomputable local instance finiteSeedDeckEq {q l : ℕ} : DecidableEq (Fin q → Deck (l+2)) := Classical.decEq _

local notation "axes" => Fintype.card (Cube D)
local notation "V₀" => GridHosts.tileCount axes d
local notation "width₀" => fun _ : Fin V₀ => GridHosts.inputBlockWidth r n axes d
local notation "lane₀" => GridHosts.wiredLane G V₀ Fintype.card_pos
local notation "pack₀" => routedPacking position W.route (fun _ => le_rfl)

local notation "fineCap" => 3*seedSiteCapacity n r axes d
local notation "channels" => Shortening.PublicCapacity.Rows.edge (groupedGridRows G axes d order position copies)
local notation "groups" => Equiv.toEmbedding (Equiv.refl (Fin V₀))

/-- The finite-field seed table on the schedule's published repeated grid. -/
noncomputable abbrev finiteSeedPack :=
  FiniteBottom.bottomPack K (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) table copies

/-- Actual finite-field bottom lineages with the seed frame's channel and group row names. -/
noncomputable abbrev finiteSeedPrograms :=
  FiniteBottom.bottomPrograms K (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) siteID edgeID portID channels groups table copies fineCap (W.seed_stride_le position)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryHistoryFeeds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Packing.Inherited FrozenTape VPVNP.VerifierNetwork Crossing LiveWords CellSparse Packet
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {a C cap k w d t q : ℕ} {R B U V E Orig σ : Type}
variable [Fintype R] [Fintype B] [Fintype U] [Fintype V] [Fintype E] [Fintype σ]

/-- The common public source buffer before the site-owner lookup and three stable sorts. -/
abbrev Bundle (R B U V E : Type) (a d t k w : ℕ) :=
  Pins R B d ⊕ (Pins U V t ⊕ ((Fin a × Column k w) ⊕ ((E × Fin w) ⊕ Bool)))

/-- Direct physical pin selection for the joined upstream buffers. -/
def access : Access R B U V E (Bundle R B U V E a d t k w) a d t k w where
  history := Sum.inl
  binding z := .inr (.inl z)
  table s col := .inr (.inr (.inl (s,col)))
  field e := .inr (.inr (.inr (.inl e)))
  valid := .inr (.inr (.inr (.inr true)))
  zero := .inr (.inr (.inr (.inr false)))

/-- Actual producers, all on the same terminal branch. Their finite row and
field layouts remain fixed before this branch is evaluated. -/
structure Feeds (σ R B U V E : Type) [Fintype σ] [Fintype R] [Fintype B] [Fintype U] [Fintype V] [Fintype E]
    (a d t k w : ℕ) where
  /-- The chronological site-program producer after public sewing. -/
  history : Frame σ (Pins R B d)
  /-- The absolute terminal wire and port binding producer. -/
  binding : Frame σ (Pins U V t)
  /-- The public cell and two relocation prefixes for each site. -/
  table : Frame σ (Fin a × Column k w)
  /-- The upstream report, pointer, and private-size field producer. -/
  field : Frame σ (E × Fin w)
  /-- The upstream validity bit, shared with the final geometry output. -/
  valid : σ

variable (F : Feeds σ R B U V E a d t k w)

def flag (good : σ) (b : Bool) : Expr σ := if b then .input good else .const false

/-- Evaluate all the actual producers, retaining one shared constant false for
leading zeroes and unused operands. This is composed outside the two source consumers. -/
noncomputable def Feeds.frame : Frame σ (Bundle R B U V E a d t k w) :=
  parallelFrame F.history (parallelFrame F.binding (parallelFrame F.table (parallelFrame F.field
    ((Frame.initial (id : σ → σ)).step (flag F.valid)))))

local notation3 (prettyPrint := false) "A₀" => (access : Access R B U V E (Bundle R B U V E a d t k w) a d t k w)

variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))
variable (hd : d≤q) (ht : t≤q) (room : a<2^q) (croom : C<2^k)
variable (hs : ∀ r, S.width r ≤ w) (hl : ∀ u, L.width u ≤ w)
local notation3 (prettyPrint := false) "T₀" => template S L boxes sh lh priv rep
variable (base : Fin (roster a S L).length → Fin (C+1)) (pointer : Orig → (template S L boxes sh lh priv rep).Fields)
variable (pad : (roster a S L).length < 2^q) (dest H : ℕ)

/-- The complete terminal packet output circuit. The two source consumers use
the same retained history, binding, field and cell-prefix buffers. -/
noncomputable def Feeds.ordered : Frame σ (GeometryFrameEncoding.Outputs
    (Total (T₀).publicDepth (T₀).chunkDepth) w) := by
  let up := source (cap := cap) S L A₀ hd ht room croom hs hl
  let keys := anchors S L A₀ hd ht room
  let outer := Template.orderedFrame (template S L boxes sh lh priv rep) up keys base pointer pad dest H
  exact Frame.subst outer F.frame

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryOrderedBuffer
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open PackedHistogram ParseBatchSort Packing.Word Packing.BankPacket VPVNP.VerifierNetwork GeometryFrameEncoding

variable {σ E I Orig : Type} [Fintype σ] [Fintype E] [Fintype I] {s C q k w : ℕ}
variable (T : Template E I Orig s C) (up : Frame σ (Base s k w E I)) (anchors : Frame σ (Fin s × Fin q))
variable (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields) (pad : s<2^q) (dest H : ℕ) (x : σ → Bool)
variable (owner : Fin s → Fin C) (anchor : Fin s → Fin s) (linked : ∀ i, owner (anchor i)=owner i)

noncomputable abbrev runtimeArgs (e : E) := value fun j : Fin w => up.eval x (.inl (.inr (.inl (e,j))))
noncomputable abbrev runtimeFields (i : Fin s) (e : I) := value fun j : Fin w => up.eval x (.inr (i,e,j))
noncomputable abbrev branchDirectory := (T.directory owner (runtimeArgs up x) (runtimeFields up x)).regroup anchor

variable (wide : 2^T.recordDepth ≤ 2^(w+k)) (keysFit : C<2^k)
variable (actual : ∀ i : Fin s, value (fun j : Fin q => anchors.eval x (i,j))=(anchor i).val)
variable (keys : ∀ i : Fin s, value (fun j : Fin k => up.eval x (.inl (.inl (i,j))))=(owner i).val)
variable (boxFit : ∀ c : Fin C, ((branchDirectory T up x owner anchor).cellBoxes c).length<2^w)
variable (rowFit : ∀ c : Fin C, ((branchDirectory T up x owner anchor).cellRecords c).length<2^w)
variable (fits : ∀ z : T.RowPin, ((tape (T.format z.1))[z.2.val]).Fits w (runtimeFields up x z.1))
variable (lit : ∀ i : Fin T.atoms.length, ∀ n, T.atoms[i.val].2=.literal n → n<2^w)

end CellPacketGeometry.LiveWords

namespace CellPacketGeometry.History.Native

open Packing.Inherited FrozenTape VPVNP.VerifierNetwork LiveWords CellSparse Packet GeometryFrameEncoding

variable {a C cap k w d t q : ℕ} {R B U V E Orig σ : Type}
variable [Fintype R] [Fintype B] [Fintype U] [Fintype V] [Fintype E] [Fintype σ]

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnPhysicalOperands
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew

end Packing.SewnField

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Fragment.Tile CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
set_option quotPrecheck false

variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "w₀" => G.program.length+t

local notation "room" => tile_room_C322 G hV

local notation "params" => (⟨R,r,w₀,link,g,V⟩ : FieldExport.Params)
variable (oldEdge : N.Edge ↪ Fin old) (oldPort : (Fin groups × Fin V) ↪ Fin (groups*V))

variable {σ : Type} [Fintype σ] {s C k w : ℕ} (F : Fields s old (groups*V) C w k w σ)
    (name : ℕ → ℕ → ℕ) (present : Fin old → σ)
local notation "B" => FieldExport.fields F params name
local notation "tileRows" => Fragment.Tile.slot count old hg small room
local notation "cables" => WireFragments.sewnFrame F params name present
local notation "tiles" => Fragment.Tile.physicalFrame F B Sum.inl id le_rfl (Sum.inr false) tileRows

/-- The actual two-pass raw operand source on the common old and sewn field pins. Its
shape depends on the public geometry and copy counts, before any slot valuation. -/
noncomputable def physicalOperands : Frame (σ ⊕ Bool) (Fragment.Pin (2*old + 6*(R+1)*V) w) :=
  Fragment.joinFrame cables tiles

variable (siteID : N.Site ↪ Fin s) (x : σ ⊕ Bool → Bool)

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnTerminalHistory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
set_option quotPrecheck false

variable {Z Geo : Type} [Fintype Z] [Fintype Geo] {s n w : ℕ} (S : Format)
    (code : Fin s ↪ Fin (2^w)) (raw : Frame Z (Fragment.Pin n w))

abbrev Joined (Z Geo : Type) (s w : ℕ) (S : Format) := Z ⊕ S.Output Geo s w w

noncomputable def rawFrame : Frame (Joined Z Geo s w S) (Fragment.Pin n w) :=
  raw.subst (Frame.initial Sum.inl)

def oldAmount (z : Amounts s w) : Joined Z Geo s w S := .inr (.inl (.inr z))

noncomputable def earlier : Frame (Joined Z Geo s w S) (Pins S.Rows S.Payload w) :=
  Frame.initial fun z => .inr (.inr z)

/-- Append the sewn record bytes at the native terminal on its shared current and saved banks. -/
noncomputable def terminalHistory : Frame (Z ⊕ S.Output Geo s w w) (Pins (S.Rows ⊕ Row n) (S.Payload ⊕ Payload n w) w) :=
  complete code (rawFrame S raw) (oldAmount S) (earlier S)

variable {V : Type} (site : V ↪ Fin s) (prior : V → Site) (size : V → ℕ)
    (source : ∀ v, Fin (prior v).incoming → Option (Fin (size v)))

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankWiredSeedState
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Cover Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Packing Packing.DeckGrid Packing.PhysicalEpochs
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction GridPlacement Shortening.PreparedBins
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar Inherited BottomGridBank BottomReports DeckGrid.WiredWitness

open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 2400000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {R r t pins link inner n g d : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {key : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np) (copies : ℕ)

/-- Use the routed grid's equality instance in the signed seed incidence directory. -/
noncomputable local instance wiredSeedDeckEq {q l : ℕ} : DecidableEq (Fin q → Deck (l+2)) := Classical.decEq _

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d

local notation "channels" => Shortening.PublicCapacity.Rows.edge (groupedGridRows G axes d order position copies)
local notation "groups" => Equiv.toEmbedding (Equiv.refl (Fin tiles))
local notation "L₀" => seedBundle G axes d order position copies
local notation3 (prettyPrint := false) "born" v => W.seedBorn position tag siteID edgeID portID channels groups v copies

/-- The signed fine program stores its staged verifier rules and native grammar
report suffix at the very beginning of each routed lineage. -/
noncomputable def wiredSeedPrograms : Site.Programs L₀ := fun v => Site.Lineage.start (born v) rfl

variable {w : ℕ} (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (words : Pins S (d+1) (SelectedSchedule.boundary S (d+1)) w 0 → Bool)

/-- Present the signed verifier's native lineages in the saved seed state's
layer-zero port enumeration. -/
noncomputable abbrev wiredSeedStatePrograms :
    Site.Programs (seedState S G d order position copies table words).pack.layout :=
  changePrivateInstance _ (wiredSeedPrograms W position tag siteID edgeID portID copies)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryHistoryBus
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Packing.Inherited FrozenTape VPVNP.VerifierNetwork ParseBatchSort CellSparse LiveWords

variable {a C cap k w d t q : ℕ} {R B U V E σ A : Type}
variable [Fintype R] [Fintype B] [Fintype U] [Fintype V] [Fintype E] [Fintype σ]
variable (F : Feeds σ R B U V E a d t k w) (S : Schema R B) (L : Schema U V)
variable (x : σ → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
variable (siteID : A ↪ Fin a) (state : A → Site) (binding : A → List Record)
variable (historic : S.Image (F.history.eval x) (siteID.trans Fin.valEmbedding) state)
variable (final : L.Section (F.binding.eval x) (siteID.trans Fin.valEmbedding) binding)
variable (hd : d≤q) (ht : t≤q) (room : a<2^q) (croom : C<2^k)
variable (hs : ∀ r, S.width r ≤ w) (hl : ∀ u, L.width u ≤ w)

/-- Public operand numerals from the genuine source-field producer. -/
noncomputable def Feeds.arguments (e : E) : ℕ := value (fun j => F.field.eval x (e,j))

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryHistoryOutput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Crossing Shortening Packing Packing.Inherited FrozenTape VPVNP.VerifierNetwork ParseBatchSort
open CellSparse Packet LiveWords SiteWords Packing.BankPacket

/-- The two checked static marker capacities together with a real physical
forward permutation and its complete per-cell RAM image. -/
def Published {A O E : Type} {c : ℕ} (G : SiteWords.Directory A O c) (p d dest H : ℕ)
    (pointer : O → E) (arg : E → ℕ) (mem : ℕ → ℕ) : Prop :=
  ∃ hf : c+G.words.length+c≤2^p, ∃ hs : c+(CellPacketGeometry.Schema.coords (G.referenceRows pointer).length).length+c≤2^d,
  ∃ π : Equiv.Perm (Fin (2^p)), CellPacketGeometry.Schema.Buffers G hf hs dest H
    (fun i => ((G.referenceRows pointer).get i).2) (fun i => ((G.referenceRows pointer).get i).1) arg mem π

variable {a C cap k w d t q : ℕ} {R B U V E Orig σ : Type}
variable [Fintype R] [Fintype B] [Fintype U] [Fintype V] [Fintype E] [Fintype σ]
variable (F : Feeds σ R B U V E a d t k w) (S : Schema R B) (L : Schema U V)
variable (boxes : Fin a → List (Source.Box Orig)) (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ u, (L.tags u).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))
variable (x : σ → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
variable {D n p : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → ℕ) (sid : N.Site ↪ Fin a) (edges : N.Edge ↪ Fin n) (ports : P ↪ Fin p) (state : N.Site → Site)

variable (hd : d≤q) (ht : t≤q) (room : a<2^q) (keysFit : C+1<2^k)
variable (hs : ∀ r, S.width r≤w) (hl : ∀ u, L.width u≤w)
variable (baseOwner : Fin (roster a S L).length → Fin (C+1))
variable (pointer : Orig → (template S L boxes sh lh priv rep).Fields)
variable (pad : (roster a S L).length < 2^q) (dest H : ℕ)

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkWrapped
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {start T t w : ℕ} {budget V E cap : ℕ → ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}

local notation "outer" => Pins S start shape w
local notation "child" => WithWidths (outer t) (Shape.sites (shape t)) w

local notation "stagePins" => S.source.StatePins S.last (S.high (offset S start t)) V E w
local notation "stages" => (fun j => WithWidths (stagePins j) (V j) w)

/-- Full geometric words, live work and extent, and zeros in all vacant width slots of the
actual physical boundary state. -/
structure WidthReads (a : State S start P bits shape outer t) (programs : Site.Programs a.pack.layout)
    (z : child → Bool) : Prop where
  geometry : z ∘ Sum.inl = a.words
  covers : ∀ b, WorkWords.Covers a.rows.site
    (fun v => if b then (programs v).program.size else (programs v).program.work) (assignedColumn b) z

namespace Compilation

variable (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)
    (preFrame : Frame (Fin (fan S) × OuterWidthPins S start shape w t) (Fin (fan S) × InnerWidthPins S start t V E w 0))
    (step : Steps S.fanIn S.rounds (InnerWidthPins S start t V E w) (Count S start t (fun _ => w)))

variable (rows : A.epoch.F.SiteRows) (number : e.Entry → ℕ)
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t) (old : ∀ i, Site.Programs (c i).val.pack.layout)
    (q : A.epoch.F.Hist (A.epoch.run c).flat) (x : Fin (fan S) × OuterWidthPins S start shape w t → Bool)

/-- The last inner traversal has read the whole assigned root and its true replayed programs. -/
structure RootWidthReads (y : stages S.rounds → Bool) : Prop where
  geometry : y ∘ Sum.inl = ((A.returned c).run.root q).val.words
  covers : ∀ b, WorkWords.Covers (((A.returned c).run.root q).val.names.sites)
    (fun v => let p := (A.rootPrivate rows c old number q v).program
              if b then p.size else p.work) (assignedColumn b) y

end Compilation
end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedNamedWidthRead
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited Packing.Inherited.WorkWords InheritedBank
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop}
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
local notation3 (prettyPrint := false) "At" j => NamedState.Admissible (src.NamedGood last high V E w cap keep) j
local notation3 (prettyPrint := false) "Words" j => WithWidths (src.StatePins last high V E w j) (V j) w

/-- The full assigned geometry, both physical widths, static port addresses
and genuine expanded load at the scheduled inner state. -/
structure WidthRead (bound : ℕ → ℕ) (j : ℕ) (a : At j) (old : Site.Programs a.val.placed.pack.layout)
    (y : (Words j) → Bool) : Prop where
  /-- The geometry subarray is the named state's assigned valuation. -/
  geometry : y ∘ Sum.inl = a.val.words
  /-- Both columns cover every occupied row and give zero on every vacant row. -/
  widths : ∀ b, Covers a.val.names.sites (fun v => if b then (old v).program.size else (old v).program.work)
    (assignedColumn b) y
  /-- The recursively nested port table uses the actual layout and owner names. -/
  ports : (header.nested k V j).Reads a.val.placed.pack.layout a.val.names.sites (Parallel.nestedPorts k leaf j)
  /-- The actual placed programs meet the expanded record bound at this level. -/
  capacity : RecordsWithin a.val.placed old.bankFields true (bound j)

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNamedRead
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited Packing.Inherited.FrozenTape
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (header : WorkWords.Ports np) (leaf : P ↪ Fin np) (bound : ℕ → ℕ) (j : ℕ) (S : Format)
    (a : NamedState.Admissible (path.NamedGood last high V E w cap keep) j)
    (programs : Site.Programs a.val.placed.pack.layout)
    (y : S.Output (path.StatePins last high V E w j) (V j) w w → Bool)

/-- The complete saved public valuation and its actual family of private programs. -/
structure Read : Prop where
  /-- True selected geometry, both private width columns, original port attachments and tile loads. -/
  widths : WidthRead header leaf bound j a programs (y ∘ Sum.inl)
  /-- All and only the actual site programs' public marked record fields at their saved names. -/
  tape : S.schema.Image (y ∘ Sum.inr) (a.val.names.sites.trans Fin.valEmbedding) (fun v => (programs v).program)

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNamedWidths
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open ParseBatchSort Shortening.PublicParallel WorkWords VPVNP.VerifierNetwork
open scoped Classical

variable {σ : Type*} {k V w : ℕ}

/-- A work or extent bit at the public flat site row, selected from the
corresponding child's shared geometry-and-width input rectangle. -/
def childWidth {Geo : Type} (pin : Fin k → WithWidths Geo V w → σ) (extent : Bool)
    (z : Fin (k*V)) (bit : Fin w) : σ :=
  let a := finProdFinEquiv.symm z
  pin a.1 (.inr (a.2,extent,bit))

end Packing.Inherited.FrozenTape

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows Shortening.PublicParallel
open Packing Packing.Inherited Packing.Inherited.WorkWords Packing.Inherited.FrozenTape
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop}
variable (i : Fin b) (c : Fin k → NamedState.Admissible (src.NamedGood last high V E w cap keep) i.val)
variable (old : ∀ j,Site.Programs (c j).val.placed.pack.layout)
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np) (bound : ℕ → ℕ)
variable {σ : Type*} (x : σ → Bool)
variable (pin : Fin k → WithWidths (src.StatePins last high V E w i.val) (V i.val) w → σ)
variable (previous : ∀ j, WidthRead header leaf bound i.val (c j) (old j) (x ∘ pin j))
include previous

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalSewnSelectedAux
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Crossing Cover Cover.AddressCircuit Packing Packing.CellAddressCircuit
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport VPVNP.VerifierNetwork
open Packing.Inherited.FrozenTape
open scoped Classical

variable {I X Geo Move : Type} [Fintype I] [Fintype X] [Fintype Geo] [Fintype Move]
    {q d V E C b w n reserve : ℕ} (enum : Fin q ≃ I)
    (number : (I → Deck (d+1)) ≃ Fin C) (cf : C ≤ 2^b)
    (fmt : Format) (read : RouteRows.Pins Move q (d+1) V E w → Geo)
    (p : Params) (vf : V ≤ 2^w) (host width : Fin n → ℕ) (name : ℕ → ℕ → ℕ)

local notation "Γ" => (X ⊕ Fin reserve) ⊕ fmt.Output Geo V w w
local notation "Z" => Wires Move q d V E w b
local notation3 (prettyPrint := false) "route₀" =>
  (Retained.Terminal.route (X := X) (Geo := Geo) (reserve := reserve) (a := V) (w := w) (d := w) fmt).select read
local notation3 (prettyPrint := false) "width₀" =>
  Retained.Terminal.width (X := X) (Geo := Geo) (reserve := reserve) (a := V) (w := w) (d := w) fmt true

/-- Terminal site owners and retained extents are read from the same
augmented output, using one shared lookup for all the routed site names. -/
noncomputable def frozenPrimary : Frame Γ Z := boundFrame enum number cf route₀ width₀

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryTerminalFeeds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.Terminal

open Crossing Shortening Shortening.PublicCapacity Packing Packing.Inherited FrozenTape
open CellSparse Packet CellAddressCircuit CellAddressPhysical CellAddresses VPVNP.VerifierNetwork ParseBatchSort
open PackedHistoryCircuit.Retained

variable {s : Shape} {n C d k w t : ℕ} {Z H R B E Orig : Type}
variable [Fintype Z] [Fintype H] [Fintype R] [Fintype B] [Fintype E]
variable (F : Fields s.sites s.edges n C d k w Z) (occupied : Fin s.edges → Z) (portUsed : Fin n → Bool)
variable (boxes : Fin s.sites → List (Source.Box Orig))
variable (old : Frame (Z ⊕ H) (Pins R B t)) (fields : Frame (Z ⊕ H) (E × Fin w)) (valid : Z)

/-- Use the chronological, already post-sewn program together with the
absolute final bindings and the physical cell, bit, and box prefix scans. -/
noncomputable def feeds : Feeds (Z ⊕ H) R B (FinalTies.Row s.edges n)
    (FinalTies.Row s.edges n × Fin 9 × Fin w) E s.sites t d k w where
  history := old
  binding := lift (FinalTies.terminalTape F occupied portUsed)
  table := lift ((TerminalTable.bank F boxes).select fun z => TerminalTable.pin z.1 z.2)
  field := fields
  valid := .inl valid

variable (z : Z → Bool) (h : H → Bool) (cp : 0<C)

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (rows : Rows s N) (ports : P ↪ Fin n) (cell : N.Site → Fin C) (state : N.Site → Site)
variable (rep : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z)
variable (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)

end CellPacketGeometry.History.Native.Terminal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometrySignedFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.SignedFields

open Crossing Packing Packing.Inherited FrozenTape CellSparse Packet CellAddresses CellAddressPhysical
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork FinalReports

variable {a m n C k w d entries : ℕ} {σ O : Type} [Fintype σ]
variable (F : Fields a m n C d k w σ) (boxes : Fin a → List (Source.Box O)) (entry : Fin entries → Fin a)
variable (arena stride gap desc g digits : ℕ)

noncomputable def view : Frame (σ ⊕ TerminalTable.Outputs a m n C k w) (CellAddressViews.View a m n C × Fin w) :=
  Frame.initial (Sum.inr ∘ Sum.inl)

/-- Both real report fields and source addresses read a single terminal
address bank. The finite-field variant can transpose the two report indices. -/
noncomputable def frame : Frame σ (Spare.Field C g digits (Fin entries) × Fin w) :=
  (Spare.fields view (OpaqueSlots.fromBank F entry arena stride gap desc)).subst (TerminalTable.bank F boxes).withInput

/-- The pointer column alone, useful for comparison with the actual returned
original site metadata. -/
noncomputable def pointers : Frame σ (Fin entries × Fin w) :=
  (OpaqueSlots.fromBank F entry arena stride gap desc).subst (TerminalTable.bank F boxes).withInput

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (state : N.Site → Site) (sid : N.Site ↪ Fin a) (edges : N.Edge ↪ Fin m) (ports : P ↪ Fin n)
variable (x : σ → Bool) (physical : Represents N cell (fun v => (state v).size) sid edges ports F x)
variable (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)

end CellPacketGeometry.History.Native.SignedFields

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometrySignedReports
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.SignedFields

open Crossing Packing Packing.Inherited FrozenTape CellSparse Packet CellAddresses CellAddressPhysical
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork FinalReports DiagonalTallyCellReports
open PackedHistoryCircuit.Retained

variable {a m n C k w d entries cap t q : ℕ} {σ H R B U V : Type} [Fintype σ] [Fintype H]
variable (F : Fields a m n C d k w σ) (boxes : Fin a → List (Source.Box (Fin entries))) (entry : Fin entries → Fin a)
variable (arena stride gap desc g digits : ℕ)

/-- Expose the signed real and spare report fields and all genuine original
pointers on the same two-bus input as the final site programs. -/
noncomputable def liveFrame : Frame (σ ⊕ H) (Spare.Field C g digits (Fin entries) × Fin w) :=
  lift (frame F boxes entry arena stride gap desc g digits)

@[simp] theorem liveFrame_size :
    (liveFrame (H := H) F boxes entry arena stride gap desc g digits).size =
      (frame F boxes entry arena stride gap desc g digits).size := by simp [liveFrame]

variable (x : σ → Bool) (h : H → Bool)

variable (S : Schema R B) (L : Schema U V) (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ u, (L.tags u).length≤cap)
variable (y : Pins R B t → Bool) (z : Pins U V q → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C)
variable (state : N.Site → Site) (sid : N.Site ↪ Fin a) (edges : N.Edge ↪ Fin m) (ports : P ↪ Fin n)
variable (physical : Represents N cell (fun v => (state v).size) sid edges ports F x)
variable (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c<2^w)

end CellPacketGeometry.History.Native.SignedFields

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteProfileDataFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing Packing.RoutingOutputs DiagonalResidueRAM GeometryAdvice CubeHeaderInstall

variable {w d : ℕ}

/-- The four data compiler inputs at the returned private-slot memory. The selected
substitution and broadcast have already run. Their writes cannot change the ordinary
pin fields or the three physical directory pointers. -/
theorem slotted_dataFrame (task : SignedTaskArena.Layout) (start : StartupArena)
    (team : Fin start.teams) (slot : ℕ) (packet : ReferencePacket w d) (other : Arg → Word w)
    (origin edges cells entries desc gap : ℕ) {f : BroadcastFrame} {A : AdviceLayout} {bits : List Bool}
    {z : Bank w} {saved profile slotted : Memory w} (guess : ℕ → Bool)
    (room : start.next ≤ origin) (nextFit : start.next < 2^w) (outFit : task.cube.records < 2^w)
    (host : (packet.extension (41 : Fin 81)).val = task.cube.hostDirectory) :
    let B := start.operands team slot packet
    let args := core (withDemandBase (task.routeBank start.frame other) start.next) origin edges cells
    let pub := B.bank args
    B.Fits w → ∀ {F : Pins.ProcessorFields B.layout},
      JointHeader.BootHeaderState F f A packet pub bits z saved →
      (∀ j < start.next, profile j = Pins.preparedMemory B.layout guess saved B.layout.count j) →
      (privateLayout start.frame origin edges cells entries desc gap).Image (readings profile) entries (readings slotted) →
      Pins.Frame B.layout (readings pub) (readings slotted) ∧
      readings slotted (start.frame+8) = start.next ∧ readings slotted (start.frame+12) = task.cube.records ∧
      readings slotted (start.frame+72) = task.cube.hostDirectory := by
  intro B args pub fit F boot resident place
  have base : (pub 0).val = start.frame := B.frameBase_word args fit
  obtain ⟨ordinary,extended⟩ := resident_frames start team slot packet guess base boot resident
  have low := (routeInput_room start team slot packet F).2.1
  have kept (k : ℕ) (hk : k < 112) : slotted (start.frame+k) = profile (start.frame+k) :=
    Fin.ext (private_before_ends place _ (by dsimp [bases]; omega))
  have written (i : Fin 31) : slotted ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1)) := by
    have h := kept i.val (by have := i.isLt; omega)
    rw [← base] at h
    exact h.trans (ordinary i)
  have frameEq (i : ℕ) (hi : i < 31) :
      frameField (readings pub) (readings slotted) i = frameField (readings pub) (readings saved) i :=
    congrArg Fin.val ((written ⟨i,hi⟩).trans (boot.core ⟨i,hi⟩).symm)
  have field8 := written 8
  have field12 := written 12
  have field72 := extended (41 : Fin 81)
  rw [base] at field8 field12 field72
  refine ⟨(boot.frame.congr frameEq).pins,?_,?_,?_⟩
  · refine (congrArg Fin.val field8).trans ?_
    change (B.bank args 9).val = start.next
    rw [B.bank_passthrough args 9 (by decide) (by decide)]
    change (withDemandBase _ start.next 9).val = start.next
    rw [withDemandBase,Function.update_self,word_val _ _ nextFit]
  · refine (congrArg Fin.val field12).trans ?_
    change (B.bank args 13).val = task.cube.records
    rw [B.bank_passthrough args 13 (by decide) (by decide)]
    change (withDemandBase (task.routeBank start.frame other) start.next 13).val = _
    rw [withDemandBase,Function.update_of_ne (by decide : (13 : Arg) ≠ 9)]
    exact Nat.mod_eq_of_lt outFit
  · have h : profile (start.frame+72) = packet.extension 41 := by simpa only [Nat.add_assoc,show 31+(41 : Fin 81).val = 72 by decide] using field72
    exact (congrArg Fin.val ((kept 72 (by decide)).trans h)).trans host

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteJointPacket
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA CubeHeaderInstall Packing RoutingOutputs GeometryAdvice

variable {w : ℕ}

/-- The complete placement and demand operands on an otherwise supplied reference. -/
def routingExtension (old : Fin 81 → Word w) (D : Directory.Layout) (origin edges cells : ℕ) : Fin 81 → Word w :=
  controlsExtension (directoryFields old D) origin edges cells D.entries (D.teams*D.sites)

/-- The one literal vector used by the chosen reader in the signed profile, cube
and sparse report. The initial length-dependent values include the task windows,
report arena, host and pair directories, and the originally supplied fields. -/
noncomputable def signedProfileExtension (task : SignedTaskArena.Layout) (old : Fin 81 → Word w)
    (D : Directory.Layout) (origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell : ℕ) :
    Fin 81 → Word w :=
  jointFields (task.cube.extension (routingExtension (task.extension raw team subtotalWidth old) D origin edges cells))
    fresh profile gates outputs width off ell task.cube.header.d task.cube.n task.cube.header.blocks
    task.cube.b task.cube.h task.cube.s

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalEnrichedSewnTagModels
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch Inherited
open scoped BigOperators Classical BorderVNP.Epoch.Cube

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

universe u

variable {D m start T : ℕ} [NeZero D] {K E : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r t pins link inner n copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {deep : S.floor+1+S.drop*T ≤ start} (count : (fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (GridHosts.tileCount axes gridDepth))
      (fun _ => copies*GridHosts.inputBlockWidth r n axes gridDepth) shape W j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)

local notation "tiles" => GridHosts.tileCount axes gridDepth
local notation "block" => GridHosts.inputBlockWidth r n axes gridDepth
local notation "params" => fieldSewParams G axes gridDepth
local notation "state" q => Subtype.val (ProfileSum.term (packHistory bottom (Machine.epoch M) T) q)
local notation "network" q => Pack.layout (flattenPack T (EnrichedOuter.State.pack (state q)))
local notation "hosts" q => enrichedBlockHosts G axes gridDepth order position count M bottom installed q
local notation "sewn" q => enrichedSewnLayout G axes gridDepth order position count M bottom installed q

variable {np : ℕ} (oldPort : (Fin ((fan S)^T) × Fin (GridHosts.tileCount axes gridDepth)) ↪ Fin np)
variable (hp : (fieldSewParams G axes gridDepth).Valid) (q : (packHistory bottom M.epoch T).Index)
variable (progs : Site.Programs (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout)

/-- The retained program on each actual sewn host. Its last stage uses the
native old-edge, new-wire and grouped free-port directories. -/
noncomputable def enrichedSewnPrograms : Site.Programs (sewn q) :=
  let h := hosts q
  let room := GridHosts.gridRoom G (show 0 < tiles from Fintype.card_pos)
  let lane := GridHosts.groupedLane G tiles Fintype.card_pos ((fan S)^T) copies count
  SewnField.sewnPrograms (network q) lane h.bundle (fun _ : FreeBlock R tiles => block)
    (freeLane hp.block room) h.groupOwner (h.groupAligned hp.block room) (state q).rows.edge oldPort
    (FieldExport.mergedEdges params hp (state q).rows.edge) finProdFinEquiv.toEmbedding progs

variable {Team Param Gadget Hidden : Type} [Fintype Team] [Fintype Param] {exp : ℕ}
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (base : Hidden → Tracked Team Param Gadget exp bottom.val.pack.layout)

/-- Enumerate the nested original team owners of the tagged terminal. -/
noncomputable local instance teamFinite {j : ℕ} : Fintype (Port (fan S) Team j) := Replay.batchFinite (fan S) Team j

attribute [-instance] teamFinite
attribute [local instance] BorderVNP.Epoch.Round.portFintype

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkSelected
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords Packing.PhysicalEpochs EnrichedOuter
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

variable {D m np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
variable (C : Compiled bits deep budget cap w) (p : WorkWords.Ports np) (port : P ↪ Fin np)
variable (ranges : WidthRanges S start T w)
variable (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
variable (number : e.Entry → ℕ) (B : ℕ)

/-- The static exterior header and the true expanded budget on a state reached by the
outer recursion. -/
def WidthInvariant (t : ℕ)
    (a : Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) t) (pr : Site.Programs a.val.pack.layout) : Prop :=
  (p.outer S start t).Reads a.val.pack.layout a.val.rows.site (privatePorts S port t) ∧
    SiteCap a.val.route pr.bankFields true (S.publicProgramFactor^t*B)

variable {σ : Type} [Fintype σ]
    (base : Frame σ (Boundary.OuterWidthPins S start (boundaryShape S start) w 0)) (x : σ → Bool)
    (seed : Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) 0) (old : Site.Programs seed.val.pack.layout)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNativeInputs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.PublicDenseReceipt
open Shortening.StaticRows Epoch Epoch.Round Packing Packing.DirectoryCircuit Packing.CellAddressCircuit
open Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1600000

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

variable (rect : ∀ j : Fin b,V (j.val+1)=siteCapacity e (k*V j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (fits : ∀ j : Fin b,V (j.val+1) ≤ 2^w) (hm : 0 < m)
variable (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e) (old : ∀ j,Site.Programs (c j).val.placed.pack.layout)
    (y : Fin k → S.Output (path.StatePins last high V E w i.val) (V i.val) w w → Bool) (next : Frame
      ((Fin k × S.Output (path.StatePins last high V E w i.val) (V i.val) w w) ⊕
        Words (ProgramSchemas.Seeds path last high i) e.count w)
      (WithWidths (path.StatePins last high V E w (i.val+1)) (V (i.val+1)) w ⊕ Unit))
    (bound : ℕ → ℕ) (previous : ∀ j, Read header leaf bound i.val S (c j) (old j) (y j))
local notation3 (prettyPrint := false) "st" => r.program.stage i c

local notation3 (prettyPrint := false) "words" => (fun z : Fin k × geo i.val => (c z.1).val.words z.2)

/-- Canonical old child arrays and actual histogram words used in the physical node. -/
noncomputable def assignment : input → Bool :=
  Sum.elim (fun z => y z.1 z.2) (NamedReceipt.word (st) (r.fits i c) q)

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSignedBundleOutput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open Crossing Packing Packing.BottomReports RoutingISA VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM
open RoutingISA.Evaluator GeometryFrameEncoding ParseBatchSort Packing.CellAddressCircuit
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

variable {Γ : Type} [Fintype Γ] {o extra w : ℕ}

/-- Consecutive output words from two frames over the same public input.
Adding the second field preserves every address of the first. -/
noncomputable def appendWords (first : Frame Γ (Fin o × Fin w)) (second : Frame Γ (Fin extra × Fin w)) :
    Frame Γ (Fin (o+extra) × Fin w) :=
  (parallelFrame first second).select fun z =>
    Fin.addCases (fun i => Sum.inl (i,z.2)) (fun i => Sum.inr (i,z.2)) z.1

end PackedHistoryCircuit.Retained

namespace PackedHistoryCircuit

open Crossing Packing Packing.BottomReports RoutingISA VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM
open RoutingISA.Evaluator GeometryFrameEncoding ParseBatchSort Packing.CellAddressCircuit
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

variable {X Y V Z : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype Z]
    {reserve active o w J s m n d k b : ℕ} (hist : Frame (X ⊕ Y) (V ⊕ Unit)) (ord : Y ≃ Fin active)
    (fit : active≤reserve) (x : X → Bool) (word : Fin reserve → Bool)
    (first : Frame ((X ⊕ Fin reserve) ⊕ V) (Fin o × Fin w)) (src : Frame ((X ⊕ Fin reserve) ⊕ V) Z)
    (banks : CellBanks.Layout) (F : Fields s m n banks.cells d k w Z)
    (old : Fin J → Fin s) (desc gap : ℕ) (shape : Fin J → BundleSort.Shape) (valid : Frame Z Unit)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteEmitterInputs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical TeamContraction Transmission Packing.Directory

variable {w R : ℕ}

/-- The true slotted input directory and geometric allocation for the native data writer. -/
structure SlottedWriter (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (pins : Pins.Layout) (pub : Arg → Word w) (slotted : Memory w) (base : ℕ) {I : Type*} [Fintype I]
    (cell : I → Fin ar.cells) (id : I ↪ ℕ) (width : I → ℕ) where
  pinFrame : Pins.Frame pins (readings pub) (readings slotted)
  pointers : readings slotted ((pub 0).val+8)=base ∧ readings slotted ((pub 0).val+12)=ar.records ∧
    readings slotted ((pub 0).val+72)=ar.hostDirectory
  rawStart : (pub 0).val+112 ≤ base
  rawEnd : base+(D.directory pp lp).length*7 ≤ ar.header.header
  teams : D.teams = pins.teams
  fields : 0 < D.fields
  tailRoom : D.entries*D.description ≤ D.teams*D.processors*(D.literal/2)
  active : 0 < pins.teams
  processors : D.processors = pins.processors
  literal : D.literal = pins.literal
  tapeRoom : pins.processors*pins.stride ≤ ar.pairBase
  substituteRoom : pins.ibase+pins.count ≤ ar.pairBase
  /-- The typed slot of every compact delivery in its actual receiving-cell bank. -/
  placement : BankPlacement D pp lp I cell id width
  destinations : D.DestinationBounds
  slabs : ∀ c, DataSlabs.size cell width c ≤ ar.cellStride

variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pub : Arg → Word w} {slotted data : Memory w} {base controls team : ℕ}
variable {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
variable {owner : ℕ → Fin (R+1)} {pins : Pins.Layout} {input : ℕ → ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {width : I → ℕ}

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedSlottedNetwork
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank
open scoped Classical BigOperators

theorem placedSize {A : Type*} [Fintype A] {C E : ℕ}
    (sc : A → Fin C) (sw : A → ℕ) (old : Fin E → Fin C) (gap desc : ℕ) (c : Fin C) :
    DataSlabs.size (Sum.elim (Sum.elim sc id) old)
        (Sum.elim (Sum.elim sw (fun _ : Fin C => gap)) (fun _ : Fin E => desc)) c =
      DataSlabs.size sc sw c + gap + ∑ j, if old j=c then desc else 0 := by
  rw [← reservedSize sc sw gap c]
  change (∑ v : (A ⊕ Fin C) ⊕ Fin E, if Sum.elim (Sum.elim sc id) old v = c
    then Sum.elim (Sum.elim sw (fun _ => gap)) (fun _ => desc) v else 0) = _
  rw [Fintype.sum_sum_type]
  rfl

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1400000 in
/-- The reached physical scalar and packet frames plus the retained terminal
geometry determine the writer's real pointers and all receiving slots.
Its size counts the descriptions delivered to the specified cell. -/
noncomputable def signedSlottedWriter {D s p depth k b w d : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {σ : Type*} [Fintype σ] (task : SignedTaskArena.Layout) (dir : Directory.Layout)
    (N : Network D P bits) (cell : N.Site → Fin task.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (F : Fields s task.cube.cables p task.cube.cells depth k b σ) (x : σ → Bool)
    (net : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x) (ids : ∀ c, (F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ t, bits (live t)=dir.block) (arena : StartupArena) (u : Fin arena.teams)
    (slot : ℕ) (packet : ReferencePacket w d) (other : Arg → Word w) (origin gap : ℕ)
    {f : BroadcastFrame} {advice : AdviceLayout} {hdr : List Bool} {z : Bank w} {saved profile mid : Memory w}
    (guess : ℕ → Bool) :
    let B := arena.operands u slot packet
    let args := core (withDemandBase (task.routeBank arena.frame other) arena.next) origin task.cube.cables task.cube.cells
    let pub := B.bank args
    let pl := privateLayout arena.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
    let lo := (bases origin task.cube.cables task.cube.cells dir.entries).livePairs
    let sc := Sum.elim (fun v : SuppliedWord N cell => v.1) (id : Fin task.cube.cells → Fin task.cube.cells)
    let sw := Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)
    let si := reserveID (C := task.cube.cells) (suppliedID N cell edgeID portID)
    B.Fits w → arena.next ≤ origin → arena.next < 2^w → task.cube.records < 2^w →
    (packet.extension (41 : Fin 81)).val = task.cube.hostDirectory →
    arena.next+7*dir.candidates ≤ task.cube.header.header →
    dir.teams=arena.teams → dir.processors=arena.processors → dir.literal=arena.literal → 0<dir.fields →
    dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2) → dir.DestinationBounds →
    (∀ c, suppliedSize N cell c+gap+(∑ j, if cell (original j)=c then dir.description else 0) ≤ task.cube.cellStride) →
    ∀ {fields : Pins.ProcessorFields B.layout}, JointHeader.BootHeaderState fields f advice packet pub hdr z saved →
    (∀ j < arena.next, profile j=Pins.preparedMemory B.layout guess saved B.layout.count j) →
    Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings profile) →
    pl.Fits w (readings profile) → pl.Image (readings profile) dir.entries (readings mid) →
    SlottedWriter task.cube dir (Directory.ISA.placement (readings mid) pl.raw) (Directory.ISA.placement (readings mid) lo)
      B.layout pub mid arena.next (Sum.elim sc (cell ∘ original)) (numbered si)
      (Sum.elim sw (fun _ => dir.description)) := by
  intro B args pub pl lo sc sw si fits originLo nextFit recordsFit host rawRoom dt dp dl fieldsPos tail bound
    cap fields boot resident img fit place
  have base : (pub 0).val=arena.frame := B.frameBase_word args fits
  have pointers := slotted_dataFrame task arena u slot packet other origin task.cube.cables task.cube.cells dir.entries
    dir.description gap guess originLo nextFit recordsFit host fits boot resident place
  have placed := img.networkPlacement N cell aux siteID edgeID portID F net ids wireFit dir original live liveWidth
    arena.frame origin gap (readings profile) (readings mid) place fit
  have sep := task.cube.separated
  have headLow : task.cube.header.header ≤ task.cube.packetEnd := by
    unfold CubeArena.Layout.packetEnd CubeHeaderInstall.bankStop CubeHeaderInstall.Inputs.packetBase; omega
  have upto : arena.next ≤ task.cube.pairBase := by omega
  have lower : arena.frame+112 ≤ arena.next := by
    dsimp only [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]; omega
  refine ⟨pointers.1,?_,?_,?_,dt,fieldsPos,tail,Nat.zero_lt_of_lt u.isLt,dp,dl,?_,?_,placed,bound,?_⟩
  · rw [base]
    exact pointers.2
  · rw [base]; exact lower
  · have len := dir.directory_length_le (Directory.ISA.placement (readings mid) pl.raw) (Directory.ISA.placement (readings mid) lo)
    omega
  · have layout : B.layout.stride = arena.stride := by
      dsimp only [B, StartupArena.operands, Pins.Layout.stride, Pins.Layout.offset, StartupArena.stride]; omega
    rw [layout]
    exact (show arena.frame ≤ arena.next by omega).trans upto
  · change arena.ibase+arena.count ≤ task.cube.pairBase
    exact (show arena.ibase+arena.count ≤ arena.next by unfold StartupArena.next StartupArena.hbase; omega).trans upto
  · intro c
    rw [placedSize, dataSlabs_size]
    exact cap c

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalSignedGridEmitterCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Cover Cover.AddressCircuit Crossing Packing Packing.Inherited Packing.SewnField
open Packing.CellAddressCircuit Packing.Inherited.FrozenTape TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Shortening.PublicCapacity VPVNP.VerifierNetwork PackedHistoryCircuit.Normalized.SelectedSchedule
open GeometryFrameEncoding CellPacketGeometry CellPacketGeometry.LiveWords CellPacketGeometry.History
open CellPacketGeometry.History.Native CellSparse.Packet Packing.RoutingOutputs
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5200

variable {I X Geo Move : Type} [Fintype I] [Fintype X] [Fintype Geo] [Fintype Move]
    {R r t pins link inner n tiles groups copies : ℕ} {Edge : Type}
    (G : Wiring R r t pins link inner n Edge) (htiles : 0 < tiles) (mult : groups*copies=R+1)
    (hg : 0<blockWidth (r*n) tiles) (small : blockWidth (r*n) tiles ≤ link)
    (shape : Shape) {q d C b w J reserve : ℕ} (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C)
    (cf : C ≤ 2^b) (fmt : Format) (read : RouteRows.Pins Move q (d+1) shape.sites shape.edges w → Geo)
    (vf : shape.sites ≤ 2^w) (host width : Fin (groups*tiles) → ℕ) (mark : ℕ → ℕ → ℕ)

local notation "live" => (R+1)*tiles
local notation "p" => (⟨R,r,G.program.length+t,link,blockWidth (r*n) tiles,tiles⟩ : FieldExport.Params)
local notation3 (prettyPrint := false) "F" => TerminalCells.fields (Move:=Move) (q:=q) (d:=d) (E:=shape.edges)
  vf cf host width
local notation3 (prettyPrint := false) "B" => FieldExport.fields F p mark
local notation3 (prettyPrint := false) "primary" => frozenPrimary (X:=X) (reserve:=reserve) enum number cf fmt read
local notation3 (prettyPrint := false) "source" => stagedSource B (FieldExport.withSewnFields primary)
local notation3 (prettyPrint := false) "saved" => Retained.Terminal.saved (X:=X) (reserve:=reserve) (Geo:=Geo)
  (a:=shape.sites) (w:=w) (d:=w) fmt

variable (present : Fin shape.edges → Wires Move q d shape.sites shape.edges w b)
local notation3 (prettyPrint := false) "raw" => Grid.physicalOperands G htiles mult hg small F mark present
local notation3 (prettyPrint := false) "past" => stagedHistory (s:=shape.sites) (w:=w)
  (Sewn.terminalHistory (Geo:=Geo) fmt (F).sites raw)

variable {L native v cap qa : ℕ} (extend : w ≤ native) (owner : b ≤ native)
    (old : Fin J → Fin shape.sites) (controls : Fin v → Fin (2^native))
    (boxes : Fin shape.sites → List (Source.Box (Fin J))) (arena stride gap desc g digits : ℕ)
    (occupied : Fin (shape.edges+4*(R+1)*tiles) → StagedWires (Wires Move q d shape.sites shape.edges w b) shape.sites w)
    (portUsed : Fin ((R+1)*tiles) → Bool) (valid : StagedWires (Wires Move q d shape.sites shape.edges w b) shape.sites w)

local notation3 (prettyPrint := false) "schema₀" => fmt.schema.append (Sewn.schema (2*shape.edges+6*(R+1)*tiles) w)
local notation3 (prettyPrint := false) "final₀" => FinalTies.tieSchema (shape.edges+(p).slots) live native
local notation3 (prettyPrint := false) "priv₀" => FinalReports.Spare.priv (C:=C) (g:=g) (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "report₀" => FinalReports.Spare.reports (C:=C) (g:=g) (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "fields₀" => Fields.widenWidths (stagedFields B) extend (Sum.inr false)
local notation3 (prettyPrint := false) "feed₀" => Terminal.feeds (s:=⟨shape.sites,shape.edges+(p).slots⟩)
  fields₀ occupied portUsed boxes past (SignedFields.liveFrame fields₀ boxes old arena stride gap desc g digits) valid
variable (hs : ∀ j, ((fmt.schema.append (Sewn.schema (2*shape.edges+6*(R+1)*tiles) w)).tags j).length≤cap)
  (hf : ∀ j, ((FinalTies.tieSchema (shape.edges+4*(R+1)*tiles) ((R+1)*tiles) native).tags j).length≤cap)
  (depth : w≤qa) (sites : shape.sites<2^qa) (cells : C<2^b)
  (sw : ∀ j, (fmt.schema.append (Sewn.schema (2*shape.edges+6*(R+1)*tiles) w)).width j≤native)
  (fw : ∀ j, (FinalTies.tieSchema (shape.edges+4*(R+1)*tiles) ((R+1)*tiles) native).width j≤native)
local notation3 (prettyPrint := false) "tpl₀" => template schema₀ final₀ boxes hs hf priv₀ report₀

variable (base : Fin (roster shape.sites (fmt.schema.append (Sewn.schema (2*shape.edges+6*(R+1)*tiles) w))
    (FinalTies.tieSchema (shape.edges+4*(R+1)*tiles) ((R+1)*tiles) native)).length → Fin (C+1))
  (pointer : Fin J → (template (fmt.schema.append (Sewn.schema (2*shape.edges+6*(R+1)*tiles) w))
    (FinalTies.tieSchema (shape.edges+4*(R+1)*tiles) ((R+1)*tiles) native) boxes hs hf
    (FinalReports.Spare.priv (C:=C) (g:=g) (digits:=digits) (E:=Fin J)) FinalReports.Spare.reports).Fields)
  (pad : (roster shape.sites (fmt.schema.append (Sewn.schema (2*shape.edges+6*(R+1)*tiles) w))
    (FinalTies.tieSchema (shape.edges+4*(R+1)*tiles) ((R+1)*tiles) native)).length < 2^qa) (dest header : ℕ)
local notation3 (prettyPrint := false) "packet₀" => (feed₀).ordered schema₀ final₀ boxes hs hf priv₀ report₀ depth depth
  sites cells sw fw base pointer pad dest header

/-- The single native terminal emission frame. Its routing inputs and saved
initial verifier were fixed before the public histogram word is supplied. -/
noncomputable abbrev signedGridEmitter :
    Frame ((X ⊕ Fin reserve) ⊕ fmt.Output Geo shape.sites w w)
      (Fin (signedGridOutputCount (shape.edges+(p).slots) C J live v (Total (tpl₀).publicDepth (tpl₀).chunkDepth)) × Fin native) :=
  Retained.emitter fields₀ owner old id (Retained.privateControls fields₀ old controls packet₀) source saved

variable (fieldSource : Frame
  (StagedWires (Wires Move q d shape.sites shape.edges w b) shape.sites w ⊕ fmt.Output Geo shape.sites w w)
  (FinalReports.Spare.Field C g digits (Fin J) × Fin native))

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSignedEmitter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open TerminalCells FieldExport GridHosts Diagonal.ExternalSew.RowTrace Packing.CellAddressCircuit Packing.SewnField
open scoped Classical BorderVNP.Epoch.Cube
open CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.History.Native CellPacketGeometry.LiveWords
open Packing.CellAddresses Packing.CellAddressPhysical Packing.RoutingOutputs CellSparse.Packet
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator ParseBatchSort
attribute [local instance] portFintype
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d T copies : ℕ}
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (σ : Type) [Fintype σ] {reserve : ℕ}
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d

local notation "w" => 60*logWidth r n
local notation "sh" => boundaryShape S (d+1) T
local notation "fmt" => Boundary.seedFormat G order position copies
local notation3 (prettyPrint := false) "epochFmt" => ProgramSchemas.epoch S (d+1) w fmt T
local notation "offs" => flatOffset (compiledOffset S (d+1)) T
local notation "J" => (fan S)^T * tiles
local notation "g₁" => inputBlockWidth r n axes d
variable {R rTime rPins ell rInner : ℕ} {Wire : Type}
    (actual : Wiring R r rTime rPins ell rInner n Wire) (count : (fan S)^T*copies=R+1)
    {cells k packetWidth : ℕ} (cellNumber : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r n)) (cf : cells ≤ 2^k)
    (hg : 0 < inputBlockWidth r n (Fintype.card (Cube D)) d) (short : inputBlockWidth r n (Fintype.card (Cube D)) d ≤ ell)
    (extend : 60*logWidth r n ≤ packetWidth)
    (dir : Directory.Layout) (number : e.Entry → ℕ) (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (ownerFits : k ≤ packetWidth)
local notation3 (prettyPrint := false) "publicDir" => {dir with sites := tiles, entries := J}
local notation3 (prettyPrint := false) "boxes₁" => scheduledBoxes publicDir rfl number sitePos
local notation3 (prettyPrint := false) "old₁" => (originalPins sitePos offs : Fin J → Fin (sh).sites)
local notation3 (prettyPrint := false) "schema₁" => (epochFmt).schema.append (Sewn.schema (2*(sh).edges+6*(R+1)*tiles) w)
local notation3 (prettyPrint := false) "final₁" => FinalTies.tieSchema ((sh).edges+4*(R+1)*tiles) ((R+1)*tiles) packetWidth

variable {qbits tagCap control : ℕ} (arena stride gap desc gadgets digits : ℕ) (controls : Fin control → Fin (2^packetWidth))
    (hs : ∀ j, (((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).tags j).length≤tagCap) (hf : ∀ j, ((FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth).tags j).length≤tagCap)
    (keyFits : 60*logWidth r n≤qbits) (sitesFit : (boundaryShape S (d+1) T).sites<2^qbits)
    (keysFit : cells+1<2^k) (sw : ∀ j, ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).width j≤packetWidth)
    (pad : (roster (boundaryShape S (d+1) T).sites ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))) (FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth)).length<2^qbits) (dest hdr : ℕ)

local notation3 (prettyPrint := false) "priv₁" => FinalReports.Spare.priv (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "reports₁" => FinalReports.Spare.reports (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "tpl₁" => template schema₁ final₁ boxes₁ hs hf priv₁ reports₁

/-- The complete signed terminal emitter before choosing private verifier
assignments, a chart, a history index or any return from the native RAM.
Original ports use their static row ordinals, the spare cell is the default
owner, and each original key points to its signed descriptor-address column. -/
noncomputable abbrev frozenPacketEmitter :
    Frame ((σ ⊕ Fin reserve) ⊕ (epochFmt).Output (Boundary.Pins S (d+1) (boundaryShape S (d+1)) w T) (sh).sites w w)
      (Fin (signedGridOutputCount ((sh).edges+4*(R+1)*tiles) cells J ((R+1)*tiles) control
        (Total (tpl₁).publicDepth (tpl₁).chunkDepth)) × Fin packetWidth) :=
  signedGridEmitter (X := σ) (reserve := reserve) (Move := allowedMoves (Cube D) S.budget)
    actual (show 0 < tiles from Fintype.card_pos) count hg short sh (factorEnum D) cellNumber cf epochFmt id
    vf (@groupRow ((fan S)^T) tiles offs) (fun _ => copies*g₁) (attachedName offs copies) FinalTies.routePresent
    extend ownerFits old₁ controls boxes₁ arena stride gap desc gadgets digits
    (fun i => OAI.Computability.BorderVNP.PackedHistoryCircuit.TerminalCells.oldWire (FinalTies.sewnPresent (fieldSewParams actual axes d) FinalTies.routePresent i))
    (fun _ => true) (.inr true) hs hf keyFits sitesFit (Nat.lt_trans (Nat.lt_succ_self cells) keysFit)
    sw (fun _ => le_rfl) (fun _ => Fin.last cells) (fun j => .inl (.inr j)) pad
    (Retained.packetBase dest ((sh).edges+4*(R+1)*tiles) cells J ((R+1)*tiles) control) hdr

local notation3 (prettyPrint := false) "first" => frozenPacketEmitter (reserve := reserve) S G order position σ actual count
  cellNumber vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits controls hs hf keyFits sitesFit keysFit
  sw pad dest hdr
local notation3 (prettyPrint := false) "o₁" => signedGridOutputCount ((sh).edges+4*(R+1)*tiles) cells J ((R+1)*tiles)
  control (Total (tpl₁).publicDepth (tpl₁).chunkDepth)
local notation3 (prettyPrint := false) "pre" => TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := axes)
  (d := EnrichedOuter.depth S (d+1) T) (E := (sh).edges) vf cf (@groupRow ((fan S)^T) tiles offs) (fun _ => copies*g₁)
local notation3 (prettyPrint := false) "raw" => FieldExport.fields pre (fieldSewParams actual axes d) (attachedName offs copies)
local notation3 (prettyPrint := false) "route₀" => Retained.Terminal.route (X := σ) (reserve := reserve) epochFmt
local notation3 (prettyPrint := false) "extent₀" => Retained.Terminal.width (X := σ) (reserve := reserve) epochFmt true
local notation3 (prettyPrint := false) "primary" => withSewnFields (boundFrame (factorEnum D) cellNumber cf route₀ extent₀)
local notation3 (prettyPrint := false) "signedSource" => stagedSource raw primary
local notation3 (prettyPrint := false) "signedFields" => Fields.widenWidths (stagedFields raw) extend (Sum.inr false)

variable (bankLayout : CellBanks.Layout) (bundleBits : ℕ)
    (shapes : Fin ((fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d) → BottomReports.BundleSort.Shape)
local notation3 (prettyPrint := false) "banks" => ({ bankLayout with cells := cells } : CellBanks.Layout)
local notation3 (prettyPrint := false) "valid" => VPVNP.VerifierNetwork.Frame.initial (fun _ : Unit => Sum.inr true)
local notation3 (prettyPrint := false) "headers" => BottomReports.BundleSort.headerBanks banks signedFields bundleBits old₁
  desc gap shapes valid

/-- The complete geometry output consumed by the signed public preparation.
The existing cell packet keeps every address. The following two contiguous
banks give the native six-word bundle scanner its sorted payload and inverse
marker ranks. Their shape and their inputs are fixed before the public guess. -/
noncomputable abbrev frozenPacketWithBundles :
    Frame ((σ ⊕ Fin reserve) ⊕ (epochFmt).Output (Boundary.Pins S (d+1) (boundaryShape S (d+1)) w T) (sh).sites w w)
      (Fin (o₁+(2^bundleBits+2^bundleBits)) × Fin packetWidth) :=
  Retained.appendWords first ((headers).subst signedSource)

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenCompiledHistory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords Packing.PhysicalEpochs FrozenTape EnrichedOuter
open InheritedBank VPVNP.VerifierNetwork

open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3500

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}

local notation3 (prettyPrint := false) "admitted" => Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
    (shape := boundaryShape S start) (w := w) budget)

/-- The complete state read at one attained physical boundary. Its saved width columns and
immutable rows describe the same executable program at the same physical site. -/
structure TapeReads (base : Format) {t : ℕ} (a : admitted t) (p : Site.Programs a.val.pack.layout)
    (y : ProgramSchemas.outerPins S start w base t → Bool) : Prop where
  widths : Boundary.WidthReads a.val p (y ∘ Sum.inl)
  tape : (ProgramSchemas.epoch S start w base t).schema.Image (y ∘ Sum.inr)
    (a.val.rows.site.trans Fin.valEmbedding) (fun v => (p v).program)

variable (C : Compiled bits deep budget cap w) (base : Format) (t : ℕ) (ht : t<T)

variable (c : Fin (fan S) → Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
    (shape := boundaryShape S start) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout)
    (x : Fin (fan S) × ProgramSchemas.outerPins S start w base t → Bool)
    (y : ProgramSchemas.stagePins S start w base t S.rounds → Bool)

variable (header : WorkWords.Ports (CoverScale.sites (Cube D) start))
    (leaf : P ↪ Fin (CoverScale.sites (Cube D) start)) (wr : WidthRanges S start T w) (hm : 0 < m)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ) (B : ℕ)

variable {σ : Type} [Fintype σ] (f : Frame σ (ProgramSchemas.outerPins S start w base 0)) (input : σ → Bool)
    (seed : Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) 0) (initial : Site.Programs seed.val.pack.layout)
    (small : (PortTable.mk _ leaf header).Widths bits w) (room : 2*(S.publicProgramFactor^T*B) < 2^w)
    (hook : HookRoom S T w B) (basePorts : header.Reads seed.val.pack.layout seed.val.rows.site leaf)
    (baseCap : SiteCap seed.val.route initial.bankFields true B) (startRead : TapeReads base seed initial (f.eval input))

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalBootedProfilePublication
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

open CellMacro.Generator RoutingISA.CompactMachine PackedHistoryCircuit

variable {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin task.cube.cells) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (origin gap : ℕ)
    (f : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands u slot packet).layout)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (v : Fin g → Bool)
    (postPin : Bank w) (pinMem : Memory w) (preRegs : Bank w) (prePlace : Memory w) (usedPin profCost : ℕ)

local notation "B" => a.operands u slot packet
local notation "loc" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local notation "tabs" => bases origin task.cube.cables task.cube.cells dir.entries

local notation3 (prettyPrint := false) "sc" => Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells)
local notation "sw" => Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)
local notation "si" => reserveID (C := task.cube.cells) (suppliedID N cell edgeID portID)

set_option maxRecDepth 5500
set_option maxHeartbeats 2200000

/-- A returned placement followed by the directory writer, at the same pin
and geometry memory. The receipts carry the real routing and label tables. -/
def PublishedPin : Prop :=
    ∃ (epoch : Returns epochPlacement pub mac postPin pinMem)
      (published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2)
      (mid lastMem : Memory w),
      let pp := Directory.ISA.placement (readings mid) (loc).raw
      let lp := Directory.ISA.placement (readings mid) (tabs).livePairs
      let rows := dir.directory pp lp
      let lab := LabelIndex.layout a.frame (readings lastMem)
      epoch.val.2.2=mid ∧ published.val.2.2=lastMem ∧
      epoch.val.1.flatMap TeamRAM.Event.choices=[] ∧ published.val.1.flatMap TeamRAM.Event.choices=[] ∧
      usedPin+traceCost epoch.val.1+traceCost published.val.1 ≤
        profCost+deliveryScanTicks dir.entries dir.teams dir.sites ∧
      lastMem=Directory.ISA.publish mid a.frame a.next rows ∧ (loc).Fits w (readings prePlace) ∧
      (loc).Image (readings prePlace) dir.entries (readings mid) ∧
      ProfileRouteInputs fields f pub (Pins.extendGuess v) lastMem ∧ BootPins pub f packet.extension hdr lastMem ∧
      fields.header.length=(pub 0).val ∧ (∀ count,TablePointers (task.cube.table a.frame count) (readings lastMem)) ∧
      (∃ writer : SlottedWriter task.cube dir pp lp (B).layout pub mid a.next (Sum.elim sc (cell ∘ original))
        (numbered si) (Sum.elim sw (fun _ => dir.description)), ∀ key,
        writer.placement.key key = key.elim Sum.inr (fun j => Sum.inl (Sum.inl (suppliedPort N cell (live j))))) ∧
      (∃ (count : lab.cells=task.cube.cells) (ep : Endpoints lab (readings lastMem))
        (edges : N.CrossingEdge cell ↪ Fin lab.cableCount) (del : Fin rows.length ≃ Fin lab.deliveryCount)
        (recv : Fin rows.length → Fin task.cube.cells), (∀ i,(recv i).val=rows[i.val].cell) ∧
        RowPlacement (networkRows N cell recv (fun i => rows[i.val].width)) (fromTables lab (readings lastMem) ep)
          (finCongr count.symm) (edges.sumMap del.toEmbedding)) ∧
      ∃ scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) pub mac preRegs prePlace,
        scan.val.2=published.val.2 ∧ traceCost scan.val.1≤deliveryScanTicks dir.entries dir.teams dir.sites

section Physical

variable {R r t link inner n : ℕ} {Edge : Type} {gen : Fragment CellMacro.Generator.IO}
    {G : Wiring R r t d link inner n Edge} {pubs : Fin (R+1) → Arg → Word w}
    {registers : Fin (R+1) → RoutingISA.Bank w} {args : Fin (R+1) → UnitAddresses}
    {pin : Fin d → Bool} {wire : Exterior R r link → Bool} {teamID : Fin (R+1)}
    (run : BootedPinStart gen G pubs registers args pin wire teamID)

variable {s k b depth : ℕ} {σ : Type} [Fintype σ] (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (F : Fields s task.cube.cables p task.cube.cells depth k b σ) (x : σ → Bool)
    (net : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x) (ids : ∀ c, (F.cells c).val=c.val)
    (wireFit : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^b)
    (liveWidth : ∀ j,bits (live j)=dir.block)
    (other : Arg → Word w) (old : Fin 81 → Word w) (extent raw team subtotalWidth fresh reserve gates outputs width off ell : ℕ)
    (A : AdviceLayout) (guess : Fin (G.pinLayout teamID (args teamID).ibase (args teamID).hbase (args teamID).starbase).guessWidth → Bool)

end Physical
end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end


