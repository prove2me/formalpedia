-- Prove2me | Definitions.hex_1e.hex_55.Def_BorderChosen433D01
-- name    : BorderChosen433D01
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T18:25:59.368475+00:00
-- url     : https://prove2.me/theorems/1e55f3c0-c11e-511d-86ee-56a2f7ff5a3e
-- title:
--   Report allocation and the storage of tagged histories
-- statement:
--   The definitions record the allocation and ancestry of reports and the storage needed for a tagged history. They specify inherited fields, bottom reports, subdivision pointers and the row data for replaying enriched stages. Adapted from OpenAI’s Lean development under Apache 2.0.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/DiagonalTaggedHistoryStorage.lean

import Definitions.hex_eb.hex_3d.Def_BorderChosen433D01C

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.BorderVNP.Cube.Physical.VertexIndex
end OAI.Computability.BorderVNP.Cube.Physical.VertexIndex
namespace OAI.Computability.BorderVNP.Diagonal.ExternalSew.FieldExport
end OAI.Computability.BorderVNP.Diagonal.ExternalSew.FieldExport
namespace OAI.Computability.BorderVNP.Diagonal.ExternalSew.Fragments
end OAI.Computability.BorderVNP.Diagonal.ExternalSew.Fragments
namespace OAI.Computability.BorderVNP.Packing.BankSite
end OAI.Computability.BorderVNP.Packing.BankSite
namespace OAI.Computability.BorderVNP.Packing.CellAddressCircuit
end OAI.Computability.BorderVNP.Packing.CellAddressCircuit
namespace OAI.Computability.BorderVNP.Packing.CellAddressPhysical
end OAI.Computability.BorderVNP.Packing.CellAddressPhysical
namespace OAI.Computability.BorderVNP.Packing.GridPlacement
end OAI.Computability.BorderVNP.Packing.GridPlacement
namespace OAI.Computability.BorderVNP.RoutingISA.TypedTaskBuilder
end OAI.Computability.BorderVNP.RoutingISA.TypedTaskBuilder
namespace OAI.Computability.VPVNP.BooleanTranscript
end OAI.Computability.VPVNP.BooleanTranscript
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
-- OAI.Computability.BorderVNP.CellPacketGeometryCounts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ E : Type*} [Fintype σ] [Fintype E] {s C k w N M : ℕ}

/-- A tag is either a moving original site or a hardwired cell. -/
abbrev Owner (s C : ℕ) := Fin s ⊕ Fin C

/-- The numeric sources in the sparse public tape. -/
inductive Atom (E : Type*) (C : ℕ)
  | field (field : E)
  | literal (n : ℕ)
  | boxes (c : Fin C)
  | rows (c : Fin C)

/-- Original site-location pins, upstream evaluated scalar words, and validation. -/
abbrev Input (s k w : ℕ) (E : Type*) := (Fin s × Fin k) ⊕ ((E × Fin w) ⊕ Unit)

noncomputable def scalar {T : Type*} (w n : ℕ) : Fin w → Expr T := PackedHistogram.fixed (Fin.ofNat (2^w) n)

/-- Number of designated entries in all sites owned by this cell. -/
def total (owner : Fin s → Fin C) (n : Fin s → ℕ) (c : Fin C) :=
  ∑ j, if owner j = c then n j else 0

abbrev Stage (s C k w : ℕ) (E : Type*) :=
  Input s k w E ⊕ ((Fin C × Fin w) ⊕ (Fin C × Fin w))

noncomputable def atomBit (z : Atom E C) (j : Fin w) : Expr (Stage s C k w E) :=
  match z with
  | .field e => .input (.inl (.inr (.inl (e,j))))
  | .literal n => scalar w n j
  | .boxes c => .input (.inr (.inl (c,j)))
  | .rows c => .input (.inr (.inr (c,j)))

/-- Numerical value of one of the four word sources. -/
def Atom.eval (owner : Fin s → Fin C) (boxes rows : Fin s → ℕ) (field : E → ℕ) : Atom E C → ℕ
  | .field e => field e
  | .literal n => n
  | .boxes c => total owner boxes c
  | .rows c => total owner rows c

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryGateBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open VPVNP.VerifierNetwork PackedHistogram ParseBatchSort Packing.Word
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

namespace LiveWords

/-- Gate overhead of one batched histogram, including its padding and return sort. -/
def histogramBudget (s C k w : ℕ) :=
  let b := Nat.clog 2 (s+C)
  2^b * ((k+1+w) + ((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) +
    w*(60*k+16*w+33) + b^2*(24*(w+b)+1))

end LiveWords

namespace Schema

end Schema
end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedState
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse
open scoped Classical

/-- A site-local private area, current incident area and persistent public row blocks.
The newest block is consed onto a shared list; older blocks are stored only once. -/
structure Site where
  /-- Size of the private and previously staged portion. -/
  work : ℕ
  /-- Number of bits in the current canonical incidence words of this site. -/
  incoming : ℕ
  /-- Opaque one-copy local tables, independent of movement and subsequent histograms. -/
  boxes : List (List Factor)
  /-- Newest-first history of concrete, site-local sparse record blocks. -/
  layers : List (List Record)

/-- Whole size of the intrinsic site-local bank, before final placement in a cell. -/
def Site.size (s : Site) : ℕ := s.work + s.incoming

/-- A compressed equality interval between two adjacent generations of the site's inputs. -/
structure Slice where
  /-- Start within the previous generation's concatenated incidence words. -/
  oldStart : ℕ
  /-- Start within the next generation's concatenated incidence words. -/
  newStart : ℕ
  /-- Number of consecutive bits tied by this single public record. -/
  width : ℕ
  deriving DecidableEq

/-- One equality row on two actual ranges in the persistent site-local bank. -/
def Slice.record (s : Site) (p : Slice) : Record :=
  .equal 1 p.width ⟨s.work+p.oldStart,0,1⟩ ⟨s.size+p.newStart,0,1⟩

/-- A retained site acquires exactly its old incidence words as private staging, and
shares all prior table and row data. -/
def Site.retain (s : Site) (newInput : ℕ) (cuts : List Slice) : Site :=
  ⟨s.size,newInput,s.boxes,(cuts.map (Slice.record s)) :: s.layers⟩

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTaggedHistoryStorage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Packing
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ}

/-- An actual renumbering of a layout. Vacant slots may be present in the
saved array, provided a word assignment on the saved rows is uniquely
determined by its bits on the occupied rows. -/
structure Storage (N M : Network D P bits) where
  /-- The physical host address of every original site. -/
  site : N.Site ≃ M.Site
  /-- The occupied saved row for every original cable. -/
  edge : N.Edge ↪ M.Edge
  src : ∀ e, M.src (edge e) = site (N.src e)
  dst : ∀ e, M.dst (edge e) = site (N.dst e)
  width : ∀ e, M.width (edge e) = N.width e
  attach : ∀ p, M.attach p = site (N.attach p)
  position : ∀ v, M.position (site v) = N.position v
  /-- The complete original cable words determined by the saved rows. -/
  assignment : M.Assignment ≃ N.Assignment
  bit : ∀ (a : M.Assignment) e j, assignment a e j = a (edge e) (Fin.cast (width e).symm j)

namespace Storage

variable {N M L : Network D P bits}

/-- Save real cables in designated public rows, with zero-width dummy loops
in any remaining slots. -/
noncomputable def rows (N : Network D P bits) {r : ℕ}
    (number : N.Edge ↪ Fin r) (dummy : Fin r → N.Site) :
    Storage N (Names.layout N number dummy) where
  site := Equiv.refl _
  edge := ⟨Names.slot N number, fun {e f} h => number.injective (Fin.ext <|
    (Names.cableName_slot N number dummy e).symm.trans <|
      (congrArg (SeedIntervals.cableName (Names.layout N number dummy)) h).trans
        (Names.cableName_slot N number dummy f))⟩
  src := Names.src_slot N number dummy
  dst := Names.dst_slot N number dummy
  width := Names.width_slot N number dummy
  attach _ := rfl
  position _ := rfl
  assignment := Names.assignmentEquiv N number dummy
  bit _ _ _ := rfl

/-- The actual dense presentation ordered by its stable public row numbers. -/
noncomputable def dense (N : Network D P bits) {r : ℕ} (number : N.Edge ↪ Fin r) :
    Storage N (Names.denseLayout N number) :=
  rows N (Names.denseRank N number).toEmbedding (fun i => N.src ((Names.denseRank N number).symm i))

variable (s : Storage N M)

section TrackedStorage

variable {P : Type} {bits : P → ℕ} {N M : Network D P bits} (s : Storage N M)
    {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {b : ℕ}

end TrackedStorage
end Storage

universe u

open Shortening.Adaptive

variable {m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {A : ℕ → Type u} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}

/-- The explicit saved layout at every attained step of this adaptive program. -/
abbrev ProgramStorage (F : Adaptive.Program (B := B) e view) :=
  ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.step i c).Index e),
    Storage ((F.step i c).result e q).pack.layout (view (i.val+1) (F.advance i c q)).pack.layout

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTaggedHistory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Replay

open Crossing Shortening Adaptive Packing PlacedStep
open scoped BigOperators Classical

universe u

variable {k steps exp D m : ℕ} [NeZero D] {I P Team Param Gadget E : Type}
    [Fintype I] [Fintype Team] [Fintype Param] [Field E]
    {bits : P → ℕ} {A : ℕ → Type u} {B : Fin steps → Type} [∀ i, Fintype (B i)]
    {depth : ℕ → ℕ} {e : PaidIdentity E D m}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) E I (depth n)}

/-- The batch type of a node consists of the child index followed by its
previous batch type. Its enumeration matches the real parallel composition. -/
@[instance_reducible] def batchFinite (k : ℕ) (T : Type) [Fintype T] : (n : ℕ) → Fintype (Port k T n)
  | 0 => inferInstanceAs (Fintype T)
  | n+1 =>
    letI : Fintype (Port k T n) := batchFinite k T n
    inferInstanceAs (Fintype (Fin k × Port k T n))

/-- Row-major enumeration of the original batches after these packing stages. -/
local instance {n : ℕ} : Fintype (Port k Team n) := batchFinite k Team n

variable (F : Adaptive.Program (B := B) e view) (save : ProgramStorage F) (pos : e.Entry → Gadget)

end Diagonal.CellEntries.Replay

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTaggedHistoryDense
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PlacedPack

open Crossing Cover Epoch Packing CombiningStep
open scoped BigOperators Classical

variable {D d r : ℕ} {P I : Type} [Fintype I] {bits : P → ℕ} {K : Type*}
    (p : PlacedPack D P bits K I d) (number : p.pack.layout.Edge ↪ Fin r)

/-- Every external tensor entry survives the actual dense save. -/
theorem dense_tensor [CommSemiring K] (x : Ports bits) :
    (p.dense number).pack.tensor x = p.pack.tensor x :=
  Names.value_denseLayout p.pack.layout number p.pack.table x

/-- Original endpoint coordinates at the stable live row. -/
theorem dense_endpoints (c : p.pack.layout.Edge) :
    (p.dense number).pack.layout.src (Names.denseSlot p.pack.layout number c) = p.pack.layout.src c ∧
    (p.dense number).pack.layout.dst (Names.denseSlot p.pack.layout number c) = p.pack.layout.dst c :=
  ⟨Names.src_slot p.pack.layout _ _ c, Names.dst_slot p.pack.layout _ _ c⟩

/-- The dense row keeps the original integral bit width. -/
theorem dense_width (c : p.pack.layout.Edge) :
    (p.dense number).pack.layout.width (Names.denseSlot p.pack.layout number c) = p.pack.layout.width c :=
  Names.width_slot p.pack.layout _ _ c

/-- The physical charge and chosen midpoint are carried at the saved row. -/
theorem dense_marks (c : p.pack.layout.Edge) :
    (p.dense number).charged (Names.denseSlot p.pack.layout number c) = p.charged c ∧
    (p.dense number).midpoint (Names.denseSlot p.pack.layout number c) = p.midpoint c := by
  exact ⟨congrArg p.charged ((Names.denseSlot p.pack.layout number).symm_apply_apply c),
    congrArg p.midpoint ((Names.denseSlot p.pack.layout number).symm_apply_apply c)⟩

/-- The charged length on the quotient host is preserved cable by cable. -/
theorem dense_length : (p.dense number).length = p.length := by
  unfold length chargedLength
  refine (Fintype.sum_equiv (Names.denseSlot p.pack.layout number) _ _ fun c => ?_).symm
  rw [(p.dense_marks number c).1, p.dense_width number c,
    (p.dense_endpoints number c).1, (p.dense_endpoints number c).2]
  rfl

/-- The positive-length and charged test with the actual chosen midpoint
selects exactly the old cable at each tile. -/
theorem dense_occupies (t : I → Deck (d+1)) (c : p.pack.layout.Edge) :
    (p.dense number).occupies t (Names.denseSlot p.pack.layout number c) ↔ p.occupies t c := by
  unfold occupies
  rw [(p.dense_marks number c).1, (p.dense_endpoints number c).1,
    (p.dense_endpoints number c).2, (p.dense_marks number c).2]
  rfl

/-- Each tile retains its exact integral population of positive-length
charged widths, including all boundary midpoint choices. -/
theorem dense_population (t : I → Deck (d+1)) :
    testedWidth (p.dense number).pack.layout.width ((p.dense number).occupies t) =
      testedWidth p.pack.layout.width (p.occupies t) := by
  unfold testedWidth
  refine (Fintype.sum_equiv (Names.denseSlot p.pack.layout number) _ _ fun c => ?_).symm
  rw [p.dense_occupies number t c, p.dense_width number c]

/-- The physical concentration read by the next round is identical. -/
theorem dense_concentration : (p.dense number).concentration = p.concentration := by
  unfold concentration
  simp_rw [p.dense_population number]

end Shortening.PlacedPack

namespace Shortening.Adaptive.Program

open Crossing

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    (e : PaidIdentity K D m)
    (good : ∀ n, PlacedPack D (Port k P n) (width bits k n) K I (depth n) → Prop)
    (step : ∀ (i : Fin b) (c : Fin k → Prepared good i.val),
      PlacedStep m (B i) (depth (i.val+1)) (fun j => (c j).val))
    (size : ∀ (i : Fin b) (c : Fin k → Prepared good i.val), (step i c).Index e → ℕ)
    (number : ∀ (i : Fin b) (c : Fin k → Prepared good i.val) (q : (step i c).Index e),
      ((step i c).result e q).pack.layout.Edge ↪ Fin (size i c q))
    (closed : ∀ (i : Fin b) (c : Fin k → Prepared good i.val) (q : (step i c).Index e),
      good (i.val+1) (((step i c).result e q).dense (number i c q)))

end Shortening.Adaptive.Program

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FragmentRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Cube.HostScatter Diagonal.ExternalSew.Fragments VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Bind the actual frame and indirect control words once. Register 14 counts
occupied output records, 15 is the local pass index. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,.constant 3 3,.constant 4 4,.constant 5 7,
  readFrame 6 62 63 6,readFrame 7 62 63 7,readFrame 8 62 63 8,readFrame 9 62 63 9,
  readFrame 10 62 63 87,readFrame 11 62 63 72,readFrame 12 62 63 92,
  .constant 25 28,.binary .add 25 12 25,.load 13 25,.copy 14 0,
  .binary .mul 16 2 7,.binary .add 16 10 16]

/-- Store one accepted interval and advance the occupied count. -/
def appendQuad : Code := .block [
  .binary .mul 24 2 20,.binary .add 24 11 24,.binary .add 24 24 1,.load 24 24,.binary .add 24 24 21,
  .binary .mul 25 4 14,.binary .add 25 13 25,
  .store 25 20,.binary .add 25 25 1,.store 25 21,.binary .add 25 25 1,.store 25 24,
  .binary .add 25 25 1,.store 25 22,.binary .add 14 14 1]

/-- Read the width, both cells, and the public within-cell offset for the
selected endpoint. Internal cables and width-zero padding produce no output. -/
def cableStep (side : Bool) : Code := .block [
  .binary .mul 26 3 15,.binary .add 26 6 26,.load 20 26,.binary .add 26 26 1,.load 27 26,
  .binary .add 26 26 1,.load 22 26,
  .ifEq 20 27 .nop (.ifEq 22 0 .nop (.block [
    (if side then .copy 20 27 else .nop),.binary .mul 26 2 15,.binary .add 26 10 26,
    (if side then .binary .add 26 26 1 else .nop),.load 21 26,appendQuad])),
  .binary .add 15 15 1]

/-- Check whether a populated row begins in the actual cell's supplied bank.
Private site tapes lie beyond it. -/
def dataStep : Code := .block [
  .binary .mul 26 5 15,.binary .add 26 8 26,.binary .add 26 26 4,.load 20 26,
  .binary .add 26 26 1,.load 21 26,.binary .add 26 26 1,.load 22 26,
  .binary .add 26 16 20,.load 27 26,
  .ifLt 21 27 (.ifEq 22 0 .nop appendQuad) .nop,.binary .add 15 15 1]

/-- Publish the actual length after all three ordered passes. -/
def finish : Code := .block [.constant 25 29,.binary .add 25 12 25,.store 25 14]

/-- The fixed sparse external argument source program. -/
def program : Code := setup.seq ((FragmentBucket.forEach 15 7 (cableStep false)).seq
  ((FragmentBucket.forEach 15 7 (cableStep true)).seq ((FragmentBucket.forEach 15 9 dataStep).seq finish)))

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridInitial
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open BorderVNP.Packing BorderVNP.Packing.GridPlacement Finset
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)

/-- The physical fine sites other than the attached external leaves. -/
abbrev OtherSite := {v : N.Site // v ∉ Set.range N.attach}

/-- Number the distinct input leaves in the prescribed order and then the other sites. -/
noncomputable def siteOrder {n : ℕ} (input : P ≃ Fin n) (inject : Function.Injective N.attach) :
    N.Site ≃ Fin n ⊕ Fin (Fintype.card N.OtherSite) :=
  (Equiv.Set.sumCompl (Set.range N.attach)).symm.trans
    (((Equiv.ofInjective N.attach inject).symm.trans input).sumCongr (Fintype.equivFin _))

variable {G : Type} [Group G] [Fintype G]

/-- Public block placement for the fine sites after choosing the external and tile orders. -/
noncomputable def initialPlace {n : ℕ} (input : P ≃ Fin n) (inject : Function.Injective N.attach)
    (order : Fin (Fintype.card G) ≃ G) (v : N.Site) : G :=
  order ((initialAddress (Fintype.card_pos (α := G)) n (Fintype.card N.OtherSite)
    (N.siteOrder input inject v)).1)

end Crossing.Network

namespace ParseBatch.Layout

open Finset
open scoped Classical
variable {X W T : Type} [Fintype X] [Fintype W] [Fintype T] (L : Layout X W T)

/-- Distinct public input pins of the fanout network occupy distinct leaf sites. -/
theorem distinct_input_leaves : Function.Injective L.network.attach :=
  fun _ _ h => Sum.inl.inj (Sum.inl.inj (Sum.inr.inj h))

end ParseBatch.Layout

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSparseExteriorNative
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Native

open VPVNP.BurstRAM RationalHitting.StackLanguage CellPacketEncode

/-- The quotient loop writes a prefix-free gap count in little-endian order. -/
def gap : Code := .seq (.whileLt 0 16 (digit false)) CellPacketCopy.appendOne

/-- The live data is a prefix-free word even when it is empty. -/
def value : Code := .seq (CellPacketCopy.copy true) CellPacketCopy.appendOne

/-- Read one actual descriptor, determine the gap since the previous interval,
advance the descriptor address, and remember the new exclusive logical end. -/
def loadSpan : Code := .block [.load 27 21,.binary .add 21 21 1,.load 14 21,
  .binary .add 21 21 1,.load 28 21,.binary .add 21 21 1,.binary .add 15 14 28,
  .binary .sub 16 27 26,.binary .add 26 27 28]

/-- Emit one continuation marker, one gap and one actual live interval. -/
def span : Code := .seq loadSpan (.seq (emit false 1) (.seq gap value))

/-- Address the raw report tail and compute the final gap count. -/
def loadTail : Code := .block [.copy 14 24,.binary .add 15 24 25,.binary .sub 16 23 26]

/-- Terminate the interval list and transport the report bits in their original order. -/
def finish : Code := .seq loadTail (.seq (emit false 0) (.seq gap (CellPacketCopy.copy false)))

/-- Initialize the constants and empty logical prefix. -/
def initRegs : Code := .block [.constant 0 0,.constant 1 1,.constant 18 2,.constant 26 0]

/-- The complete exterior pass for one owned cell. -/
def write : Code := .seq initRegs (.seq (.whileLt 21 22 span) finish)

end RoutingISA.SparseExterior.Native

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSparseExteriorPrivate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Private

open CellSparse.Packet.Native ExactQuantumFactoring.BitStackProgram
open RationalHitting.StackLanguage (codeWord)

def readWord (dst : Register) : Program Register :=
  .seq (.push .input true) (readScalarCode dst (fun b => [b]))

def zeros : Program Register := .loop (.counter 0) (.push .output false) (.push .output false)

/-- Consume the framed binary gap and append that many zero bits to the private
reversed dense bank. Its work may depend on the restored size. -/
def gap : Program Register := .seq (readWord .digits) (.seq (countCode 0) zeros)

def live : Program Register := .seq gap (readWord .output)
def last : Program Register := .seq gap (reverseMove .input .output)

/-- Consume live fragments until the final trailing-zero marker. The remaining
raw report suffix is moved verbatim, and all temporary counters are cleared. -/
def scan : Program Register := .loop .input last live

/-- Actual private cost allowance, including the final raw-report move. -/
def cost (width : ℕ) (tail : List Bool) : ℕ → List Span → ℕ
  | pos,[] => 32*((width-pos)+1)^2+2*tail.length+3
  | pos,s::ss => 32*((s.start-pos)+1)^2+7*(s.bits.length+1)+2+cost width tail s.stop ss

end RoutingISA.SparseExterior.Private

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSparseExteriorRestore
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Private

open CellSparse.Packet.Native CellMacro.Generator VPVNP.RAMTape ExactQuantumFactoring.BitStackProgram

def port : Register → IO ⊕ Register
  | .input => .inl .env
  | k => .inr k

/-- The original `env` port holds the compact external suffix at entry and the
dense logical input at return. All other ports and private registers are framed. -/
def restore : Fragment IO where
  Scratch := Register
  body := (PrivateProcedure.lower (.seq scan (reverseMove .output .input))).onPorts port

end RoutingISA.SparseExterior.Private

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankBoxTags
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidPhysical

open Crossing Shortening Shortening.CombiningStep Shortening.SeedIntervals
open Diagonal.CellEntries
open scoped Classical

variable {D m : ℕ} [NeZero D] {E : Type*} [Field E] (e : PaidIdentity E D m)
    {P : Type*} {bits : P → ℕ} {Param Gadget : Type*} (src : Pack D P bits (Entry Param Gadget))
    (field : src.layout.Tables E) {A : Type} [Fintype A] (bin : src.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (positive : src.layout.Edge → Bool) (first : Fin D × Bool)
    (q : ProfileCounts e (blocks src.layout bin perm m))

theorem observed_ids {n : ℕ} (ids : Fin n → ℕ) :
    (List.ofFn fun i => (false,some (ids i))).filterMap Prod.snd = List.ofFn ids := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.ofFn_succ,ih]

end Packing.PaidPhysical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedStaging
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse
open scoped Classical

/-- A complete site-local finite bank, extended by zero outside its allocated extent. -/
def bits {a b : ℕ} (work : Fin a → Bool) (input : Fin b → Bool) (k : ℕ) : Bool :=
  if h : k < a+b then Fin.append work input ⟨k,h⟩ else false

theorem bits_left {a b : ℕ} (work : Fin a → Bool) (input : Fin b → Bool) (i : Fin a) :
    bits work input i.val = work i := by
  rw [bits,dite_eq_left (i.isLt.trans_le (Nat.le_add_right _ _))]
  exact Fin.append_left work input i

theorem bits_right {a b : ℕ} (work : Fin a → Bool) (input : Fin b → Bool) (i : Fin b) :
    bits work input (a+i.val) = input i := by
  rw [bits,dite_eq_left (Nat.add_lt_add_left i.isLt a)]
  exact Fin.append_right work input i

/-- Evidence that the static interval list copies precisely the named old input from
the new incidence array. Many lanes can share one compressed record. -/
structure Covers (old next : ℕ) (cuts : List Slice) (read : Fin old → Fin next) : Prop where
  /-- Each clipped interval stays inside the old input. -/
  oldFit : ∀ p ∈ cuts, p.oldStart+p.width ≤ old
  /-- Each canonical source slice stays inside the new input. -/
  newFit : ∀ p ∈ cuts, p.newStart+p.width ≤ next
  /-- Every lane in the interval denotes the specified physical source. -/
  agrees : ∀ p (hp : p ∈ cuts) (i : Fin p.width),
    (read ⟨p.oldStart+i.val,(Nat.add_lt_add_left i.isLt _).trans_le (oldFit p hp)⟩).val = p.newStart+i.val
  /-- Every old lane occurs in at least one emitted row. -/
  covers : ∀ k : Fin old, ∃ p ∈ cuts, ∃ i : Fin p.width, p.oldStart+i.val = k.val

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteSewnFieldRuns
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open scoped Classical

/-- One interval of the old incidence word, either copied with unit stride
from a new public interval or pinned to zero throughout. -/
structure Interval where
  /-- First occupied lane in the predecessor word. -/
  oldStart : ℕ
  /-- Number of consecutive old lanes represented by this descriptor. -/
  width : ℕ
  /-- First new source lane, or a zero clamp for this entire interval. -/
  source : Option ℕ

def start {α : Type*} [DecidableEq α] (label : ℕ → α) : ℕ → ℕ
  | 0 => 0
  | j+1 => if label (j+1) = label j then start label j else j+1

theorem start_le {α : Type*} [DecidableEq α] (label : ℕ → α) (k : ℕ) : start label k ≤ k := by
  induction k with
  | zero => rfl
  | succ k ih => unfold start; split <;> omega

def slope {old next : ℕ} (read : Fin old → Option (Fin next)) (k : ℕ) : Option ℤ :=
  if h : k < old then (read ⟨k,h⟩).map (fun j => (j.val : ℤ)-k) else none

def runStart {old next : ℕ} (read : Fin old → Option (Fin next)) (k : Fin old) : Fin old :=
  ⟨start (slope read) k.val,(start_le _ k.val).trans_lt k.isLt⟩

def interval {old next : ℕ} (read : Fin old → Option (Fin next)) (k : Fin old) : Interval :=
  ⟨(runStart read k).val,k.val+1-(runStart read k).val,(read (runStart read k)).map Fin.val⟩

/-- Exactly the final lane of each maximal consecutive constant translation
contributes a row, in increasing order of that lane. Zero-clamped runs have a single absent translation. -/
noncomputable def intervals {old next : ℕ} (read : Fin old → Option (Fin next)) : List Interval :=
  ((Finset.univ.filter (fun k : Fin old => ∀ j : Fin old, runStart read j = runStart read k → j ≤ k)).sort).map
    (interval read)

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteSewnFieldStaging
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open CellSparse Inherited
open scoped BigOperators Classical

/-- Absolute sparse equality or zero descriptor for this interval of the old input. -/
def Interval.record (s : Site) (p : Interval) : Record :=
  match p.source with
  | none => .zero 1 p.width ⟨s.work+p.oldStart,0,1⟩
  | some j => .equal 1 p.width ⟨s.work+p.oldStart,0,1⟩ ⟨s.size+j,0,1⟩

/-- The prior program is retained and its prior input is now uniquely
staged by the physical sewn interval rows. -/
def stage (s : Site) (n : ℕ) (runs : List Interval) : Site :=
  ⟨s.size,n,s.boxes,(runs.map (Interval.record s)) :: s.layers⟩

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse BankPacket Word

/-- Whether a stored public word is copied, shifted in the local bit bank, or
shifted in the merged one-copy box directory. -/
inductive Kind where | plain | bitAddress | boxID
  deriving DecidableEq

def plain (xs : List ℕ) := xs.map (fun n => (Kind.plain,n))

def port (p : Port) : List (Kind × ℕ) :=
  [(.bitAddress,p.base),(.plain,p.copyStride),(.plain,p.laneStride)]

def route (r : Route) : List (Kind × ℕ) := plain [r.term,r.lanes] ++ port r.original ++ port r.compact

/-- Annotate the actual packet fields of one frozen local row. -/
def marked : Record → List (Kind × ℕ)
  | .zero n w p => plain [0,n,w] ++ port p
  | .equal n w p q => plain [1,n,w] ++ port p ++ port q
  | .box i b n d => [(.plain,2),(.boxID,i),(.bitAddress,b),(.plain,n),(.plain,d)]
  | .profile n s w h rs => plain [3,n] ++ port s ++ plain [w] ++ plain (h.length :: h) ++
      ((.plain,rs.length) :: rs.flatMap route)

variable {I : Type*}

def rawCode (xs : List (WidthExpr I)) := xs.map (fun v => (Kind.plain,v))

def portCode (p : PortCode I) : List (Kind × WidthExpr I) :=
  [(.bitAddress,p.base),(.plain,p.copyStride),(.plain,p.laneStride)]

def routeCode (r : RouteCode I) : List (Kind × WidthExpr I) :=
  rawCode [r.term,r.lanes] ++ portCode r.original ++ portCode r.compact

/-- Tags and expressions emitted by the same circuit that creates a seed packet. -/
def markedCode : RecordCode I → List (Kind × WidthExpr I)
  | .zero n w p => rawCode [.const 0,n,w] ++ portCode p
  | .equal n w s t => rawCode [.const 1,n,w] ++ portCode s ++ portCode t
  | .box i b n d => [(.plain,.const 2),(.boxID,i),(.bitAddress,b),(.plain,n),(.plain,d)]
  | .profile n s w h rs => rawCode [.const 3,n] ++ portCode s ++ rawCode [w] ++
      rawCode (.const h.length :: h) ++ ((.plain,.const rs.length) :: rs.flatMap routeCode)

/-- The compiled seed packet's plain numeric operands are exactly the projection of
the frozen, tagged program. -/
theorem markedCode_words (r : RecordCode I) : (markedCode r).map Prod.snd = r.words := by
  cases r with
  | zero | equal | box => rfl
  | profile n s w h rs =>
    simp only [markedCode,RecordCode.words,rawCode,List.map_append,List.map_map,Function.comp_def,
      List.map_cons,List.map_nil,List.map_flatMap]
    congr 2
    simp

/-- Evaluating the annotated program produces exactly the tags of the real local record.
Thus a previously generated seed site can later be retained without reparsing a private box. -/
theorem markedCode_eval (r : RecordCode I) (x : I → ℕ) :
    (markedCode r).map (fun w => (w.1,w.2.eval x)) = marked (r.read x) := by
  cases r with
  | zero | equal | box => rfl
  | profile n s w h rs =>
    simp only [markedCode,RecordCode.read,marked,plain,rawCode,List.map_append,List.map_map,
      List.map_cons,List.map_nil,List.map_flatMap,List.flatMap_map,List.length_map,Function.comp_def,WidthExpr.eval]
    congr 2

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryBankPlaced
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket

open Word Inherited CellSparse

variable {I : Type*}

/-- The final offsets move the first bit of the port and preserve its internal layout. -/
def PortCode.placed (off : WidthExpr I) (p : PortCode I) : PortCode I :=
  {p with base := .binary .add off p.base}

/-- Both ends of each compact route live in the site's final bit bank. -/
def RouteCode.placed (off : WidthExpr I) (r : RouteCode I) : RouteCode I :=
  {r with original := r.original.placed off,compact := r.compact.placed off}

/-- Shift the cell-local bit addresses and the merged box ID of a frozen record. -/
def RecordCode.placed (off idx : WidthExpr I) : RecordCode I → RecordCode I
  | .zero n w p => .zero n w (p.placed off)
  | .equal n w p q => .equal n w (p.placed off) (q.placed off)
  | .box i b n d => .box (.binary .add idx i) (.binary .add off b) n d
  | .profile n p w h rs => .profile n (p.placed off) w h (rs.map (RouteCode.placed off))

/-- Each scalar of the marked public history incurs at most one addition at final placement. -/
def placedWord (off idx : WidthExpr I) : Kind × WidthExpr I → WidthExpr I
  | (.plain,a) => a
  | (.bitAddress,a) => .binary .add off a
  | (.boxID,a) => .binary .add idx a

end Packing.BankPacket

namespace Packing.BankJoint

open BankPacket Crossing Shortening.StaticRows CellSparse Word

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)

end Packing.BankJoint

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

/-- Scalar input sizes, all fixed before decoding a geometry history. -/
structure Layout where
  /-- First free address after the immutable cube tables. -/
  start : ℕ
  /-- Number of geometric cable slots. -/
  cables : ℕ
  /-- Upper bound on raw literal delivery rows. -/
  deliveries : ℕ
  /-- Number of possible receiving cells. -/
  cells : ℕ
  /-- Address stride between two compressed external streams. -/
  stride : ℕ

/-- Capacity for both cable ends, all literal delivery spans and a terminal word. -/
def Layout.capacity (l : Layout) := 2*l.cables+l.deliveries+1

/-- Absolute address of each physical region, in allocation order. -/
def Layout.quads (l : Layout) := l.start

/-- Two grouping prefix words per cell, after the four-word emitted descriptors. -/
def Layout.pairs (l : Layout) := l.quads+4*l.capacity

/-- Compacted logical-start, actual-source and width triples. -/
def Layout.triples (l : Layout) := l.pairs+2*l.cells

/-- Grouped insertion cursors for the stable bucket pass. -/
def Layout.cursors (l : Layout) := l.triples+3*l.capacity

/-- One variable-length compressed output at each fixed-stride start. -/
def Layout.external (l : Layout) := l.cursors+l.cells

/-- Actual compressed bit count for each owned cell. -/
def Layout.counts (l : Layout) := l.external+l.cells*l.stride

/-- First subsequent memory reservation. -/
def Layout.limit (l : Layout) := l.counts+l.cells+1

end RoutingISA.FragmentArena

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

variable (a : S)

/-- A physical origin or terminal, excluding the paid one-copy sites. -/
def profileNode : Unit ⊕ (Fin D × Bool) → TemplateSite e
  | .inl u => .inl u
  | .inr t => .inr (.inl t)

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewAncestry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Packing Adaptive CellEntries
open scoped Classical

variable {D : ℕ} {P : Type} {bits : P → ℕ}

/-- The concrete map on original vertices together with the attachment
of every original external port in the retained network. -/
structure Retains (N M : Network D P bits) where
  /-- Address of an original vertex after the layout operation. -/
  site : N.Site ↪ M.Site
  attach : ∀ p, M.attach p = site (N.attach p)

namespace Retains

variable {N M L : Network D P bits}

/-- The original vertex and port addresses. -/
def id (N : Network D P bits) : Retains N N := ⟨.refl _, fun _ => rfl⟩

/-- Compose two stages of the address history. -/
def trans (s : Retains N M) (t : Retains M L) : Retains N L :=
  ⟨s.site.trans t.site,fun p => (t.attach p).trans (congrArg t.site (s.attach p))⟩

/-- The saved live-row layout carries its actual vertex renumbering. -/
def store (s : Storage N M) : Retains N M := ⟨s.site.toEmbedding,s.attach⟩

/-- Initial or inter-epoch geodesic subdivision keeps all old attachments. -/
def subdivide (N : Network D P bits) (routes : N.WireRoutes) : Retains N (N.subdivide routes) :=
  ⟨⟨Sum.inl, Sum.inl_injective⟩,fun _ => rfl⟩

/-- Parallel composition retains each child's address under its own copy number. -/
def parallel {k : ℕ} {N M : Fin k → Network D P bits} (r : ∀ i, Retains (N i) (M i)) :
    Retains (Network.parallel N) (Network.parallel M) :=
  ⟨(Function.Embedding.refl (Fin k)).sigmaMap (fun i => (r i).site),
    fun p => congrArg (Sigma.mk p.1) ((r p.1).attach p.2)⟩

variable {k m d d' : ℕ} [NeZero D] {I B : Type} [Fintype I] [Fintype B] {E : Type*} [Field E]
    (e : PaidIdentity E D m) {child : Fin k → PlacedPack D P bits E I d}

end Retains

universe u

variable {k m steps : ℕ} [NeZero D] {I E : Type} [Fintype I] [Field E]
    {A : ℕ → Type u} {B : Fin steps → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity E D m}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) E I (depth n)}
    (F : Adaptive.Program (B := B) e view) (save : ProgramStorage F)

/-- Flattening changes the public names of the ports in both networks;
the retained hosts have the same addresses. -/
def Retains.flat {R : Type*} {n : ℕ} {source target : Pack D (Port k P n) (width bits k n) R}
    (r : Retains source.layout target.layout) :
    Retains (flattenPack n source).layout (flattenPack n target).layout :=
  ⟨r.site,fun z => r.attach ((portEquiv k P n).symm z)⟩

section FlatNames

variable {k : ℕ} {X R : Type*} (leaf : X → Pack D P bits R)

/-- The nested disjoint union of the initial sites has the same row-major
leaf numbers as the flat physical array. -/
def originalNames : (n : ℕ) → (flat : Fin (k^n) → X) →
    (parallelLeaves leaf n (leavesEquiv k X n flat)).layout.Site ≃
      (parallelPacks fun i => leaf (flat i)).layout.Site
  | 0, flat => (Equiv.uniqueSigma fun i : Fin 1 => (leaf (flat i)).layout.Site).symm
  | n+1, flat =>
    (Equiv.sigmaCongrRight fun i : Fin k => originalNames n (fun j => flat (copyIndex k n (i,j)))).trans
      (Equiv.sigmaAssocProd.symm.trans (Equiv.sigmaCongrLeft (β := fun i => (leaf (flat i)).layout.Site) (copyIndex k n)))

omit [NeZero D] in
/-- The nested parallel attachment maps to the original host of that flat
leaf, including when many different slots occupy the same vertex. -/
theorem originalNames_attach (n : ℕ) (flat : Fin (k^n) → X) (p : Port k P n) :
    originalNames leaf n flat ((parallelLeaves leaf n (leavesEquiv k X n flat)).layout.attach p) =
      (parallelPacks fun i => leaf (flat i)).layout.attach (portEquiv k P n p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases p with ⟨i,p⟩
    let a := fun j => flat (copyIndex k n (i,j))
    exact congrArg (fun z : (j : Fin (k^n)) × (leaf (a j)).layout.Site =>
      (⟨copyIndex k n (i,z.1),z.2⟩ : (parallelPacks fun l => leaf (flat l)).layout.Site))
      (ih a p)

/-- The site map from the original flat input packs to the identically
ordered public ports of the flattened tree. -/
def flatOriginal (n : ℕ) (flat : Fin (k^n) → X) :
    Retains (parallelPacks fun i => leaf (flat i)).layout
      (flattenPack n (parallelLeaves leaf n (leavesEquiv k X n flat))).layout where
  site := (originalNames leaf n flat).symm.toEmbedding
  attach z := by
    let eqv := originalNames leaf n flat
    apply eqv.injective
    change eqv ((parallelLeaves leaf n (leavesEquiv k X n flat)).layout.attach ((portEquiv k P n).symm z)) =
      eqv (eqv.symm ((parallelPacks fun i => leaf (flat i)).layout.attach z))
    rw [eqv.apply_symm_apply]
    exact (originalNames_attach leaf n flat _).trans (congrArg _ ((portEquiv k P n).apply_symm_apply z))

end FlatNames

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridLanes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open BorderVNP.Shortening Finset
open scoped Classical
variable {D : ℕ} {P : Type} [Fintype P] (N : Network D P (fun _ => 1))

theorem degree_eq (v : N.Site) : N.bitDegree v =
    (univ.filter fun e => N.src e = v).card + (univ.filter fun e => N.dst e = v).card +
      (univ.filter fun p => N.attach p = v).card := by
  unfold bitDegree
  simp only [card_eq_sum_ones,sum_filter]
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr]
  conv_lhs => arg 2; rw [Fintype.sum_prod_type_right,Fintype.sum_bool]
  simp only [Bool.false_eq_true,ite_false,ite_true]
  rw [Nat.add_comm (∑ a : P, _) _, Nat.add_comm (∑ e : N.Edge, _) (∑ e : N.Edge, _)]
  congr 1

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBottomReports
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse

/-- Number of entries with a weighted unary source. -/
def count : List Factor → ℕ
  | [] => 0
  | .unary _ _ :: fs => count fs + 1
  | _ :: fs => count fs

/-- The private equality table checking a selected wire against its staged use. -/
def compareUse (wire staged : ℕ) : Factor := .truth [wire, staged] [true,false,false,true]

/-- Stored factors with all weighted checks made relative to the current box copy. -/
def stage : ℕ → List Factor → List Factor
  | _, [] => []
  | next, .unary wire _ :: fs => compareUse wire next :: stage (next+1) fs
  | next, f :: fs => f :: stage next fs

/-- The sparse sidecar records the source label and its relative staging address.
The label is the original unary tag and is never used as a bank address here. -/
def sidecar : ℕ → List Factor → List (Port × ℕ)
  | _, [] => []
  | next, .unary _ tag :: fs => (tag,next) :: sidecar (next+1) fs
  | next, _ :: fs => sidecar next fs

/-- The bottom metadata has the same number of factors after staging. -/
@[simp] theorem stage_length (next : ℕ) (fs : List Factor) :
    (stage next fs).length = fs.length := by
  induction fs generalizing next with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [stage,ih]

/-- Only the designated weighted entries appear on the sidecar. -/
@[simp] theorem sidecar_length (next : ℕ) (fs : List Factor) :
    (sidecar next fs).length = count fs := by
  induction fs generalizing next with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [sidecar,count,ih]

/-- The physical stride includes the reserved report region in every copy. -/
def bottomStride (originalStride publicCap : ℕ) := originalStride + publicCap

/-- Relative staged bit of the original box, translated to this cell's local bank. -/
def stagedPort (base stride rel : ℕ) : Port := ⟨base+rel,stride,1⟩

/-- Consecutive compact report bits for the copies of one listed original source. -/
def usePort (cursor : ℕ) : Port := ⟨cursor,1,1⟩

/-- Reading a compact use port advances one bit per copy. -/
@[simp] theorem usePort_atBit (cursor copy : ℕ) : (usePort cursor).atBit copy 0 = cursor+copy := by
  simp [usePort,Port.atBit]

/-- The staged port reads the relative lane in the physical copy of its box. -/
@[simp] theorem stagedPort_atBit (base stride rel copy lane : ℕ) :
    (stagedPort base stride rel).atBit copy lane = base+copy*stride+rel+lane := by
  simp [stagedPort,Port.atBit,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalGridHosts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.GridHosts

open Cover Crossing Packing Packing.DeckGrid TeamContraction ParseBatch.Prewire

variable {R r t pins link inner n : ℕ} {Edge : Type}
    (G : Wiring R r t pins link inner n Edge)

/-- The live processor rows fit inside the full paper slot envelope. -/
theorem publicRoom : r * publicWidth G ≤ r*n :=
  Nat.mul_le_mul_left r ((Nat.le_add_right (publicWidth G) inner).trans G.fits)

/-- The exact live-slot embedding of one processor array into the actual grid
words, including all the unused lanes at the end of the full slot envelope. -/
def wiredLane (V : ℕ) (hV : 0 < V) :
    (Fin r × Fin (publicWidth G)) ↪ (Σ _ : Fin V, Fin (blockWidth (r*n) V)) :=
  ((finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (publicRoom G))).trans
    (leafSlot hV (r*n))).trans (Equiv.sigmaEquivProd _ _).symm.toEmbedding

variable {D : ℕ} (q depth : ℕ)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

end Diagonal.ExternalSew.GridHosts

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalGridInput
section

/-- Compatibility for the natural-number instances of the later Mathlib lemma. -/
theorem Finset.sum_le_sum_of_injOn {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} {f : α → ℕ} {g : β → ℕ}
    (i : α → β) (hi : Set.InjOn i (s : Set α)) (hsub : s.image i ⊆ t)
    (hle : ∀ x ∈ s, f x ≤ g (i x))
    (hpos : ∀ y ∈ t, y ∉ s.image i → 0 ≤ g y) :
    s.sum f ≤ t.sum g := by
  calc
    s.sum f ≤ s.sum (fun x => g (i x)) := Finset.sum_le_sum hle
    _ = (s.image i).sum g := (Finset.sum_image hi).symm
    _ ≤ t.sum g := Finset.sum_le_sum_of_subset_of_nonneg hsub hpos

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.GridHosts

open Crossing Packing TeamContraction ParseBatch.Prewire

variable {R r t pins link inner n V : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (hV : 0 < V) (groups copies : ℕ) (h : groups*copies = R+1)

end Diagonal.ExternalSew.GridHosts

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicSubdivisionRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Epoch Cover Crossing CombiningStep PublicEndpoints PublicParallel Adaptive Packing
open scoped Classical

variable {D m : ℕ} {P : Type*} {bits : P → ℕ}

/-- An ordered run of at most `limit` pieces of each physical edge is stored
in the rectangle for that edge's public ID. -/
def stripe {E : Type*} {n limit : ℕ} (row : E ↪ Fin n)
    (length : E → ℕ) (fits : ∀ e, length e ≤ limit) :
    (Σ e, Fin (length e)) ↪ Fin (limit*n) where
  toFun z := Fin.cast (Nat.mul_comm n limit) (flat (row z.1) (Fin.castLE (fits z.1) z.2))
  inj' := by
    rintro ⟨e,i⟩ ⟨f,j⟩ he
    have h := finProdFinEquiv.injective (Fin.cast_injective _ he)
    obtain rfl : e=f := row.injective (congrArg Prod.fst h)
    obtain rfl : i=j := Fin.ext (congrArg (fun v => v.2.val) h)
    rfl

namespace Rows

variable {s : Shape} {N : Network D P bits}

/-- Embed an actual wire subdivision at the precise capacities of the public
recurrence. Source and destination sides of an old cable use the same stripe. -/
def subdivide (old : Rows s N) (r : Network.WireRoutes N) (extra : ℕ)
    (fits : ∀ e, r.interior e ≤ extra) : Rows (s.subdivide extra) (N.subdivide r) where
  site := (old.site.sumMap (stripe old.edge r.interior fits)).trans finSumFinEquiv.toEmbedding
  edge := stripe old.edge (fun e => r.interior e+1) (fun e => Nat.succ_le_succ (fits e))

/-- The route compiler needs at most the fixed number of equality sites from
the move catalog. This includes inactive and zero-width cables. -/
theorem route_interior_le {I : Type*} [Fintype I] {K : Type*} {d : ℕ} {L : ℝ}
    {p : Pack D P bits K} (s : SiteRoutes p I d L) (h : ℝ) (e : p.layout.Edge) :
    (s.routes h).interior e ≤ ⌈L/h⌉₊ := by
  simp [SiteRoutes.routes]
  split <;> omega

/-- Actual equality-subdivided input pack of the new epoch, on these same
reserved site and cable rectangles. -/
noncomputable def siteRoutes {I : Type*} [Fintype I] {K : Type*} [CommSemiring K] {d : ℕ} {L : ℝ}
    {p : Pack D P bits K} (old : Rows s p.layout) (r : SiteRoutes p I d L) (h : ℝ) :
    Rows (s.subdivide ⌈L/h⌉₊) (r.subdivided h).layout :=
  old.subdivide (r.routes h) _ (route_interior_le r h)

/-- Port flattening at a rounded epoch boundary preserves the exact layout
numbers, including the physical row of every original private box. -/
def flatten {k b : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
    {p : Pack D (Port k P b) (width bits k b) K} (old : Rows s p.layout) :
    Rows s (flattenPack b p).layout := ⟨old.site,old.edge⟩

end Rows
end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryRouteRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Crossing Cover Cover.AddressCircuit Epoch
open Shortening.PublicEndpoints Shortening.PublicSegments VPVNP.VerifierNetwork
open scoped Classical

/-- Per-cable occupancy and one-hot moves, followed by the charge mask, site
address bank, and stable endpoint and width columns. -/
abbrev Pins (Move : Type*) (q l V E w : ℕ) :=
  (Fin E × (Unit ⊕ Move)) ⊕ Raw (ProductSlots q l) V E w w

variable {D q d w : ℕ} {P : Type*} {K : Type*} {bits : P → ℕ} {I : Type*} [Fintype I] {L : ℝ}
    (enum : Fin q ≃ I) (p : Pack D P bits K) (r : SiteRoutes p I d L) {s : Shape}
    (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)

/-- A public physical boundary represents the chosen integral motion of each
nonlocal cable and all stable names and pointers of the routed pack. -/
structure Ready (x : Pins (allowedMoves I L) q (d+1) s.sites s.edges w → Bool) : Prop where
  /-- Dynamic source, target and width values for all rows, including holes. -/
  names : PublicEndpoints.Represents p.layout row.site row.edge dummy (fun j => x (.inr (.inr j)))
  /-- The old site position supplies the reduced integral origin, in the specified factor order. -/
  origins : ∀ v j, x (.inr (.inr (.inl (row.site v,j)))) =
    productWires (d+1) (fun i => (r.origin v (enum i) : Deck (d+1))) j
  /-- Every original cable has its public row, including a real wire of width zero. -/
  present : ∀ i, x (.inl (i,.inl ())) = true ↔ i ∈ Set.range row.edge
  /-- The subdivision decision for each real cable is exactly the chosen site routing. -/
  active : ∀ e, x (.inr (.inl (row.edge e))) = r.active e
  /-- A vacant stripe receives no subdivisions. -/
  hole : ∀ i, i ∉ Set.range row.edge → x (.inr (.inl i)) = false
  /-- The finite move selector identifies the exact integral motion on each active cable. -/
  move : ∀ e (he : r.active e) t, x (.inl (row.edge e,.inr t)) = decide (t = r.step e he)

/-- A shared endpoint lookup, together with the original route row inputs. -/
noncomputable def endpoints (q d V E w : ℕ) (Move : Type*) [Fintype Move] (fit : V ≤ 2^w) :
    Frame (Pins Move q d V E w) (Pins Move q d V E w ⊕ ((Fin E × Bool) × ProductSlots q d)) :=
  (((PublicEndpoints.join (ProductSlots q d) w fit).select Sum.inr).subst
    (Frame.initial fun j => .inr (.inr j))).withInput

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistorySubdivisionPointers
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Crossing Cover Cover.AddressCircuit Epoch
open ParseBatchSort BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

/-- Row-major hop ID in the stripe reserved for each old edge. -/
def edgeIndex (E extra : ℕ) : Fin E × Fin (extra+1) ≃ Fin ((extra+1)*E) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm E (extra+1)))

/-- Public fields of one reserved subdivision cable. The two flag bits are
occupancy (true) and the geodesic charge (false). -/
abbrev CableBit (w : ℕ) := Bool ⊕ (Fin w ⊕ Bool × Fin w)

/-- A cable endpoint is an old dynamic pointer or a new static equality-site ID. -/
inductive Pointer
  | old (source : Bool)
  | equality (id : ℕ)

/-- The ordered endpoints of a charged hop, retained frozen wire, or unused stripe.
Unused slots point at the original source at both ends. -/
def pointer (V extra e j : ℕ) (active source : Bool) : Pointer :=
  if active then
    if source then
      if j=0 then .old true else .equality (V+extra*e+(j-1))
    else
      if j=extra then .old false else .equality (V+extra*e+j)
  else .old (if j=0 then source else true)

variable {M : Type*} [Fintype M] {q l V E w extra : ℕ}
abbrev X := Pins M q l V E w

def ptrExpr (e : Fin E) (j : Fin w) : Pointer → Expr (X (M := M) (q := q) (l := l) (V := V) (E := E) (w := w))
  | .old side => .input (.inr (.inr (.inr (e,.inr (side,j)))))
  | .equality n => .const (n.testBit (w-1-j.val))

def bitExpr (e : Fin E) (j : Fin (extra+1)) :
    CableBit w → Expr (Pins M q l V E w) :=
  let active : Expr _ := .input (.inr (.inl e))
  let width (bit : Fin w) : Expr _ := .input (.inr (.inr (.inr (e,.inl bit))))
  fun field => match field with
    | .inl true => if j.val=0 then .input (.inl (e,.inl ())) else active
    | .inl false => active
    | .inr (.inl bit) => if j.val=0 then width bit else .and active (width bit)
    | .inr (.inr (side,bit)) => mux active (ptrExpr e bit (pointer V extra e.val j.val true side))
      (ptrExpr e bit (pointer V extra e.val j.val false side))

/-- Parallel Boolean writer for all cable fields of the next sparse layout. -/
noncomputable def cableFrame (M : Type*) [Fintype M] (q l V E w extra : ℕ) :
    Frame (Pins M q l V E w) (Fin ((extra+1)*E) × CableBit w) :=
  (Frame.initial id).step (fun a => bitExpr ((edgeIndex E extra).symm a.1).1 ((edgeIndex E extra).symm a.1).2 a.2)

/-- Evaluate one pointer from the stored old address or its fixed new ID. -/
def Pointer.value (x : Pins M q l V E w → Bool) (e : Fin E) : Pointer → ℕ
  | .old side => Shortening.PublicEndpoints.address (fun j => x (.inr (.inr j))) e side
  | .equality n => n % (2^w)

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalMoveFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Terminal

open Cover Cover.AddressCircuit Epoch Crossing Shortening StackFrame RationalHitting
open ParseBatchVerifier
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped Classical

/-- Old charge and the two product deck words. True selects the source end. -/
abbrev CableIn (q l : ℕ) := Unit ⊕ (Bool × ProductSlots q l)

/-- The physical inputs to the move-name circuit. -/
def cableInput {q l : ℕ} (charge : Bool) (src dst : Fin q → Deck l) : CableIn q l → Bool :=
  Sum.elim (fun _ => charge) (fun j => productWires l (if j.1 then src else dst) j.2)

def bitEqual {X : Type*} (a b : X) : Expr X :=
  .or (.and (.input a) (.input b)) (.and (.not (.input a)) (.not (.input b)))

/-- One shared equality bit comparing all product-coordinate wires. -/
noncomputable def equalWords (q l : ℕ) : Frame (ProductSlots q l ⊕ ProductSlots q l) Unit :=
  (Frame.initial id).step fun _ => every fun i : Fin (Fintype.card (ProductSlots q l)) =>
    let t := (Fintype.equivFin (ProductSlots q l)).symm i
    bitEqual (.inl t) (.inr t)

variable {I : Type} [Fintype I] {q : ℕ} (enum : Fin q ≃ I) (L : ℝ)

/-- Exact charge and first-move semantics at canonical deck addresses. -/
structure MoveSemantics (d : ℕ) (f : Frame (CableIn q (d+1)) (Unit ⊕ ↥(allowedMoves I L))) : Prop where
  /-- The old charge survives precisely when the addresses differ. -/
  charge : ∀ b (x y : I → Deck (d+1)),
    f.eval (cableInput b (x ∘ enum) (y ∘ enum)) (.inl ()) = (b && decide (x ≠ y))
  /-- The move index is one-hot at the first alignment. -/
  first : ∀ b (x y : I → Deck (d+1)) t, f.eval (cableInput b (x ∘ enum) (y ∘ enum)) (.inr t) = true ↔
    y = x * reduceMove d t.val ∧ ∀ j ∈ SiteRoutes.alignedIndices L d x y, Fintype.equivFin _ t ≤ j

end PackedHistoryCircuit.Terminal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalSiteFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Terminal

open Cover Cover.AddressCircuit Shortening Shortening.Catalog Shortening.PublicRelative Epoch
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped Classical

variable {I : Type} [Fintype I] {q a : ℕ} (enum : Fin q ≃ I) (S : Finset (HyperbolicHost I))

/-- Stored relative catalog tag and tile coordinates at a lifted site. -/
noncomputable def liftRow (l : ℕ) (x : HyperbolicHost I) (hx : normalize x ∈ S) :
    ↥S ⊕ ProductSlots q l → Bool :=
  Sum.elim (fun t => decide (t=(⟨normalize x,hx⟩ : ↥S))) (tileWord enum l x)

/-- Geometric interpretation of the modular output on all attained rows. -/
def MovesSite {g : I → Cover.Frame.SL} (l : ℕ)
    (f : Frame (↥S ⊕ ProductSlots q (l+2*a)) (ProductSlots q l)) : Prop :=
  ∀ x (hx : normalize x ∈ S), f.eval (liftRow enum S (l+2*a) x hx) =
    tileWord enum l (motion (Equiv.refl I) g x)

/-- The quotient point represented by a tile and a relative position. -/
noncomputable def pointFromTile (l : ℕ) (z : UpperHalfPlane) : Deck l → Surface l :=
  Quotient.lift (fun b : gamma 1 => projectPoint l (gammaSL 1 b • z)) (by
    intro a b h
    have h' := QuotientGroup.leftRel_apply.mp h
    have hc : b.val * a.val⁻¹ ∈ gamma l := (gammaNormal _).mem_comm h'
    let c : gamma l := ⟨_,hc⟩
    apply Quotient.sound
    refine ⟨c,?_⟩
    change gammaSL 1 (b*a⁻¹) • (gammaSL 1 a • z) = _
    simp [mul_smul])

end PackedHistoryCircuit.Terminal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalCandidate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Terminal

open Cover Cover.AddressCircuit Shortening Epoch Catalog PublicRelative PublicSegments PublicEndpoints Crossing
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

/-- Terminal input columns in the public history circuit's ordinary wire order. -/
abbrev Input (Data : Type*) (V E w : ℕ) := Fin E ⊕ Raw Data V E w w

variable {D q lev V E w a : ℕ} {Data P : Type} [Fintype Data] {R : Type*} {bits : P → ℕ}
  (enum : Fin q ≃ Cube D) (S : Finset (HyperbolicHost (Cube D)))

/-- The relative tag and product address are read from the shared geometry column. -/
def fromField {l : ℕ} (hl : lev+1=l) :
    ↥S ⊕ ProductSlots q l → FieldBit (↥S) (Cube D) (lev+1) :=
  Sum.elim Sum.inl (fun j => .inr (enum j.1, cast (congrArg (fun n => StackFrame.Slots (width n)) hl.symm) j.2))

variable {d : ℕ} (hl : lev+1=d+2+2*a)
  (field : FieldBit (↥S) (Cube D) (lev+1) → Data) {g : Cube D → Cover.Frame.SL}
  (hg : ∀ i, Cover.Frame.Clears (g i) a)

/-- The moved quotient address used by the terminal width objective. -/
noncomputable def addressAfter (v : SurfaceHost (Cube D) (lev+1)) : Cube D → Deck (d+2) :=
  productAddress (d+1) (productMotion (d+2) (Equiv.refl _) hg (levelCast hl v))

variable {p : PlacedPack D P bits R (Cube D) lev} (dir : Normalized.Directory p V E)

/-- Exact wires of a full candidate, prior to the global comparison of scores. -/
structure CandidateRows (L : ℝ) (y : RouteRows.Pins (allowedMoves (Cube D) L) q (d+2) V E w → Bool) : Prop where
  /-- The same stored addresses and widths, including holes. -/
  names : PublicEndpoints.Represents p.pack.layout dir.sites dir.cables dir.dummy (fun j => y (.inr (.inr j)))
  /-- Candidate tile coordinates at every physical vertex. -/
  origins : ∀ v j, y (.inr (.inr (.inl (dir.sites v,j)))) =
    productWires (d+2) (addressAfter hl hg (p.site v) ∘ enum) j
  /-- Stable occupancy of all physical cable names. -/
  present : ∀ i, y (.inl (i,.inl ())) = true ↔ i ∈ Set.range dir.cables
  /-- Charge mask after the endpoint test. -/
  active : ∀ e, y (.inr (.inl (dir.cables e))) = (p.charged e && decide
    (addressAfter hl hg (p.site (p.pack.layout.src e)) ≠ addressAfter hl hg (p.site (p.pack.layout.dst e))))
  /-- Padding is never charged. -/
  hole : ∀ i, i ∉ Set.range dir.cables → y (.inr (.inl i)) = false
  /-- Move selection agrees with the exact product group equality and fixed list order. -/
  moves : ∀ e t, let src := addressAfter hl hg (p.site (p.pack.layout.src e))
                 let dst := addressAfter hl hg (p.site (p.pack.layout.dst e))
                 y (.inl (dir.cables e,.inr t)) = true ↔
                   dst = src * reduceMove (d+1) t.val ∧
                     ∀ j ∈ SiteRoutes.alignedIndices L (d+1) src dst, Fintype.equivFin _ t ≤ j

end PackedHistoryCircuit.Terminal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalArgmin
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalArgmin

open RouteRows PackedDeckScore ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {Move : Type*} {q d V E w m : ℕ}

/-- Total width of the cables marked active in a candidate route directory. -/
def score (x : Pins Move q d V E w → Bool) : ℕ :=
  ∑ i : Fin E, if x (.inr (.inl i)) then
    value (fun j => x (.inr (.inr (.inr (i,.inl j))))) else 0

def masked (ij : Fin E × Fin w) : Expr (Pins Move q d V E w) :=
  .and (.input (.inr (.inl ij.1))) (.input (.inr (.inr (.inr (ij.1,.inl ij.2)))))

/-- Compute the full-width score from the active bit and the width bits of each row. -/
noncomputable def scoreFrame (Move : Type*) [Fintype Move] (q d V E w : ℕ) :
    Frame (Pins Move q d V E w) (Fin (sumBits (Fin E) w)) :=
  (sumFrame (Fin E) w).subst ((Frame.initial id).step masked)

/-- Per-candidate cost for masking and summing all cable widths. -/
def scoreCost (E w : ℕ) : ℕ :=
  E*w*3 + 300*(E+1)*(2*Nat.clog 2 (E+1)+w+1)^3

/-- Selection cost on already generated candidate directories. It is linear
in the site and cable counts up to powers of the address and word widths. -/
def cost (Move : Type*) [Fintype Move] (m q d V E w : ℕ) : ℕ :=
  1 + m*scoreCost E w + m*((15*sumBits (Fin E) w+3)*m+1) +
    (m + Fintype.card (Pins Move q d V E w))*(4*m+1)

end PackedHistoryCircuit.TerminalArgmin

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedReportWriter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.Writer

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM CellSparse

/-- Consecutive scalar stores, advancing the packet cursor in register 28. -/
def push : List Reg → Code
  | [] => .nop
  | r :: rs => .seq (.store 28 r) (.seq (.binary .add 28 28 42) (push rs))

/-- The count and the loop's small constants. -/
def setup : Code := .block [.constant 40 0, .load 41 20, .constant 42 1,
  .constant 43 0, .constant 44 3]

/-- Read the third word of the current sidecar position and rebase its report lane. -/
def readLane : Code := .block [.binary .add 45 40 42, .binary .mul 45 45 44,
  .binary .add 45 20 45, .load 46 45, .binary .add 46 25 46]

/-- A tagged equality record, with both three-word ports in packet order. -/
def equalRegs : List Reg := [42,21,42,46,26,42,24,42,42]

/-- Advance to the next source and its block of use guesses. -/
def advance : Code := .block [.binary .add 24 24 21, .binary .add 29 29 42,
  .binary .add 40 40 42]

/-- Emit one equality for the entire bundle of copies. -/
def body : Code := .block [readLane, push equalRegs, advance]

/-- Rebase the unused suffix and measure its length. -/
def tailLane : Code := .block [.binary .sub 47 27 41, .binary .add 46 19 41,
  .binary .add 46 25 46]

/-- A tagged zero record with its three-word port. -/
def zeroRegs : List Reg := [43,21,47,46,26,42]

/-- Emit a single zero record. A zero-length suffix has a valid empty check. -/
def finish : Code := .block [tailLane,push zeroRegs,.binary .add 29 29 42]

/-- Fixed native report writer. The input pointer and all other caller registers
below 40 except the three output cursors are preserved. -/
def program : Code := .block [setup,.whileLt 40 41 body,finish]

/-- Chronological effect of consecutive scalar stores. -/
def write (m : ℕ → ℕ) (a : ℕ) : List ℕ → ℕ → ℕ
  | [] => m
  | x :: xs => write (Function.update m a x) (a+1) xs

/-- Words before and after the emitted packet survive every store. -/
theorem write_outside (m : ℕ → ℕ) (a : ℕ) (xs : List ℕ) (j : ℕ)
    (outside : j < a ∨ a+xs.length ≤ j) : write m a xs j = m j := by
  induction xs generalizing a m with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at outside
    rw [write, ih _ _ (by omega), Function.update_of_ne (by omega : j ≠ a)]

end Packing.BottomReports.Writer

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBundleCopy
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BundleDirectory

open VPVNP.BurstRAM RoutingISA RoutingISA.CellPacket
open BottomReports.Writer (write write_outside)

/-- Copy one scalar and advance both physical addresses. -/
def copyStep : Code := .block [.load 53 50,.store 52 53,.binary .add 50 50 63,.binary .add 52 52 63]

/-- Copy the half-open sorted section, omitting its markers. -/
def copySection : Code := .whileLt 50 51 copyStep

end Packing.BundleDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridPadding
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPadding

open Crossing CellSparse
open scoped Classical
variable {D H : ℕ} {P Q : Type} {bits : P → ℕ} [Fintype Q] {N : Network D P bits}
variable {src dst : Q → N.Site} (packing : N.ChannelPacking src dst H) (v : N.Site)

/-- All local public cable bits, prior to dropping the privately used addresses. -/
abbrev LocalLane := {q : Q // src q = v ∨ dst q = v} × Fin H

/-- A padding test is needed precisely for a lane that carries no fine wire bit. -/
def unused (l : LocalLane (H := H) (src := src) (dst := dst) v) : Prop :=
  (l.1.val,l.2) ∉ Set.range packing.address

/-- Store a unary truth-table guard for the bit zero. -/
def zeroFactor (addr : ℕ) : Factor := .truth [addr] [true,false]

/-- The privately stored padding portion of a single site's box. Only the bit
addresses, not the original fine wire directory, need to be read by the checker. -/
noncomputable def factors (addr : LocalLane (H := H) (src := src) (dst := dst) v → ℕ) : List Factor :=
  ((Finset.univ.filter (unused packing v)).toList).map (fun l => zeroFactor (addr l))

end Packing.GridPadding

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACellControlRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellControlRows

open TypedTaskBuilder Packing.Directory.ISA VPVNP.BurstRAM

def indirect (r : Reg) (k : Word 8) : Code :=
  .block [.constant 63 k,.binary .add 62 61 63,.load r 62]

/-- Fetch the shared bases and initialize the global and compact ordinals. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,.constant 3 4,.constant 4 6,
  readFrame 5 62 63 0,readFrame 6 62 63 15,readFrame 7 62 63 72,
  readFrame 8 62 63 87,readFrame 60 62 63 7,.binary .mul 60 2 60,.binary .add 8 8 60,
  readFrame 9 62 63 65,readFrame 59 62 63 1,readFrame 60 62 63 67,.binary .mul 60 59 60,
  .binary .mul 60 2 60,.binary .add 9 9 60,
  readFrame 61 62 63 92,indirect 10 18,indirect 11 11,indirect 12 12,indirect 13 13,
  indirect 14 14,indirect 15 15,indirect 16 16,indirect 17 17,.copy 18 0,.copy 19 0]

/-- Read the real cell, its range of original bundles, and the four fixed supplemental operands. -/
def gather : Code := .block [
  .copy 22 18,.binary .mul 32 2 18,.binary .add 33 7 32,.load 21 33,
  .binary .add 33 33 1,.load 23 33,.binary .add 33 8 18,.load 24 33,.binary .add 33 9 18,.load 25 33,
  .binary .add 33 10 32,.load 26 33,.binary .add 33 33 1,.load 27 33,
  .binary .mul 28 13 18,.binary .add 28 12 28,.binary .add 29 14 32,.binary .add 30 15 18,.copy 31 16]

/-- Set the current compact output cursor and copy one fixed group of fields. -/
def pushAt (stride base : Reg) (rs : List Reg) : Code :=
  .seq (.block [.binary .mul 20 stride 19,.binary .add 20 base 20]) (pushWords rs)

/-- Write both compact owned rows, advancing the local cursor once. -/
def emit : Code :=
  .seq (pushAt 4 17 [22,23,24,25,26,27]) (.seq (pushAt 3 11 [28,29,30,31]) (.binary .add 19 19 1))

/-- One iteration always advances its public cell cursor. -/
def commit : Code := .seq (.ifEq 21 5 emit .nop) (.binary .add 18 18 1)

/-- One gather followed by the ownership branch. -/
def body : Code := .seq gather commit

/-- Return the actual compact owned-cell count to the shared frame. -/
def finish : Code := .block [.publicWord 62 0,.constant 63 90,.binary .add 62 62 63,.store 62 19]

/-- Complete deterministic pre-sidecar producer. -/
def program : Code := .seq setup (.seq (.whileLt 18 6 body) finish)

end RoutingISA.CellControlRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryRectangles
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Crossing Shortening.PublicCapacity Shortening.Adaptive Packing TeamScales Filter VPVNP.VerifierNetwork

variable {D m k b : ℕ} {K : Type*} [Field K] (paid : PaidIdentity K D m)

/-- The actual gate and count-field bounds on the bottom, both boundaries of every
epoch, and every combined child tuple. They use the specified seed numbers at
each level and include the raw joined children in the inner node's rectangle. -/
structure RectangleWork {T : ℕ} {σ : Type} [Fintype σ] {O : ℕ → Type} {W G : ℕ → ℕ → Type}
    [∀ t, Fintype (O t)] [∀ t j, Fintype (W t j)] [∀ t j, Fintype (G t j)]
    (extra V L C exp : ℕ) (seeds : ℕ → ℕ → ℕ) (init : Shape) (f : Frame σ (O 0))
    (inner : ∀ t, t<T → Steps k b (W t) (G t))
    (pre : ∀ t, t<T → Frame (Fin (k^b) × O t) (Fin (k^b) × W t 0))
    (post : ∀ t, t<T → Frame ((Fin (k^b) × O t) ⊕ W t b) (O (t+1))) : Prop where
  /-- Fixed bottom bundle geometry. -/
  leaf : f.size+1 ≤ rowWork C V L exp init
  /-- Input subdivision reads this epoch's original site pack. -/
  start : ∀ t ht, (pre t ht).size ≤ rowWork C V L exp (epochRows paid k b extra seeds init t)
  /-- The seam motion uses the final sewn directory at this epoch. -/
  finish : ∀ t ht, (post t ht).size ≤ rowWork C V L exp (epochRows paid k b extra seeds init (t+1))
  /-- The actual gate count and literal count-field size of every internal round. -/
  round : ∀ t (ht : t<T) j (hj : j<b),
    let old := epochRows paid k b extra seeds init t
    let sub := (combineRows paid k (seeds t) (old.subdivide extra) j).parallel k
    (inner t ht j hj).size + (2*k+4) ≤ rowWork C V L exp sub ∧ Fintype.card (G t j) ≤ rowWork C V L exp sub

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundRecordTree
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Shortening BorderVNP.Shortening.Adaptive Finset
open scoped Classical

attribute [local instance] portFintype

/-- The per-tile bound on one physical placed pack, including the additive unit. -/
def RecordsWithin {D d : ℕ} {P I : Type} [Fintype P] [Fintype I] {bits : P → ℕ} {R : Type*}
    (p : PlacedPack D P bits R I d) (data : RecordData p.pack.layout) (ex : Bool) (cap : ℕ) : Prop :=
  ∀ t, 1+localRecords p.pack.layout ex data.prior data.payload (fun v => productAddress d (p.site v) = t) ≤ cap

namespace InitialSites

variable {D d : ℕ} {P I : Type} [Fintype I] {R : Type*} [CommSemiring R] {bits : P → ℕ}
  {p : PlacedPack D P bits R I d} {L δ : ℝ} {hδ : 0 < δ}

/-- Subdivision retains the original vertex records and places zero extra records on each new equality box. -/
def installedData (s : InitialSites p L hδ) (data : RecordData s.pack.layout) : RecordData p.pack.layout :=
  cast (congrArg (fun z : PlacedPack D P bits R I d => RecordData z.pack.layout) s.realizes.symm)
    ⟨Sum.elim data.prior (fun _ => 0),Sum.elim data.payload (fun _ => 0)⟩

end InitialSites

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] [Fintype P] {bits : P → ℕ}
  {states : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
  {e : PaidIdentity K D m} (F : Program (B := B) e view)

end Epoch.Round

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundTrackedRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open BorderVNP.Shortening BorderVNP.Shortening.Adaptive BorderVNP.Cover BorderVNP.Crossing Finset
open scoped Classical

attribute [local instance] portFintype

variable {I P : Type} [Fintype I] {D d : ℕ} {K : Type*} {bits : P → ℕ}

/-- Transfer record fields when the physical pack is stored with an equal representation. -/
def transferData {p y : PlacedPack D P bits K I d} (h : p = y) (data : RecordData p.pack.layout) :
    RecordData y.pack.layout := h ▸ data

end Epoch.Round

namespace Shortening.Adaptive.Program

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round Finset
open scoped Classical

attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] [Fintype P] {bits : P → ℕ}
  {states : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
  {e : PaidIdentity K D m} (F : Program (B := B) e view)

end Shortening.Adaptive.Program

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundDenseReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round BorderVNP.Packing
open BorderVNP.Shortening BorderVNP.Shortening.Adaptive Finset
open scoped Classical

attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] [Fintype P] {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ j, A j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
    (F : Program (B := B) e view)

/-- Transfer the sewn fields through the second public ordering at save time. -/
noncomputable def saveData (S : F.SaveNames) (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (r : ∀ j, RecordData (view i.val (c j)).pack.layout) :
    RecordData (view (i.val+1) (F.advance i c q)).pack.layout :=
  transferData (S.stored i c q).symm
    ⟨(F.stage i c).resultPrior e q (fun j => (r j).prior),
      (F.stage i c).resultPayload e q (fun j => (r j).payload)⟩

/-- The actual ordinal in a normalized public profile tree above a flat input subarray. -/
abbrev FlatHist (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0) :=
  (F.system.histories n hn (leavesEquiv k _ n flat)).Index

/-- Stored physical pack on the original history ordinal. -/
noncomputable def flatPack (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0) (q : F.FlatHist n hn flat) :=
  view n ((F.system.layer n).state ((F.system.histories n hn (leavesEquiv k _ n flat)).term q))

set_option maxHeartbeats 2000000 in
/-- Evaluate the sewn public and expanded record maps on the exact selected dense histogram,
then store them using that histogram's actual second row numbering. -/
noncomputable def replayRecords (S : F.SaveNames) :
    ∀ (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
      (_fields : ∀ i, RecordData (view 0 (flat i)).pack.layout) (q : F.FlatHist n hn flat),
      RecordData (F.flatPack n hn flat q).pack.layout
  | 0, _, _, fields, _ => fields 0
  | n+1, hn, flat, fields, q => by
    let i : Fin b := ⟨n,by omega⟩
    let sub (j : Fin k) (x : Fin (k^n)) := flat (copyIndex k n (j,x))
    let c (j : Fin k) := (F.system.layer n).state
      ((F.system.histories n (by omega) (leavesEquiv k _ n (sub j))).term (q.1 j))
    let r (j : Fin k) := replayRecords S n (by omega) (sub j) (fun x => fields (copyIndex k n (j,x))) (q.1 j)
    exact F.saveData S i c q.2 r

end PackedHistoryCircuit.Normalized.Program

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

/-- Public constructor and fixed arities of the canonical compact record. -/
inductive Shape where
  | zero | equal | box
  | profile (hist routes : ℕ)
  deriving DecidableEq

def routeTags : List Kind := [.plain,.plain,.bitAddress,.plain,.plain,.bitAddress,.plain,.plain]

/-- There is one address at the selector and two per route in a profile.
All other public scalar roles, including histogram entries, are immutable. -/
def Shape.tags : Shape → List Kind
  | .zero => [.plain,.plain,.plain,.bitAddress,.plain,.plain]
  | .equal => [.plain,.plain,.plain,.bitAddress,.plain,.plain,.bitAddress,.plain,.plain]
  | .box => [.plain,.boxID,.bitAddress,.plain,.plain]
  | .profile h r => [.plain,.plain,.bitAddress,.plain,.plain,.plain,.plain] ++
      List.replicate h .plain ++ [.plain] ++ (List.replicate r routeTags).flatten

/-- One public format decoder, evaluated only on the immutable relocation
tags. It does not inspect any numerical operands, including private strings. -/
def decodeShape (tags : List Kind) : Shape :=
  if tags[1]? = some .boxID then .box
  else if tags[2]? = some .bitAddress then
    let r := (tags.count .bitAddress-1)/2
    .profile (tags.length-8-8*r) r
  else if tags.length=6 then .zero else .equal

end Packing.BankPacket.Stored

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTableBoundSites
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep
  InheritedProfile CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Only the finitely many site types of the fixed paid identity enter this bound.
The constant eight includes the original degree-three gates and all staged unary rows. -/
noncomputable def tableLimit : ℕ := max 8 (Finset.univ.sup fun a : Fin e.count =>
  Finset.univ.sup fun v : (e.net a).Site => max (PaidBox.arity e a v) (2^PaidBox.arity e a v))

variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (binName : S → ℕ) (position : e.Entry → ℕ)

noncomputable abbrev L_C302 := (output e p bin perm positive first q).layout

variable {ns ne np : ℕ} (siteID : (L_C302 e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L_C302 e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

end Packing.Inherited

namespace Packing.Inherited

open Crossing CellSparse
open scoped Classical

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenDenseExecution
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Epoch.Round Cover Cover.Frame Shortening Packing Catalog Adaptive
open scoped Classical Topology BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

namespace SiteSchedule

variable {e} (S : SiteSchedule e)

end SiteSchedule

variable {e} (S : SiteSchedule e) {d : ℕ} {P : Type} {bits : P → ℕ}

namespace SiteMachine

variable {S} (M : SiteMachine S d P bits)

end SiteMachine

namespace SiteExecution

variable {S} [Fintype P] {M : SiteMachine S d P bits}
    {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
    (run : SiteExecution S M input route)

/-- Enumerate the true stored dense histograms at their finite output ordinals. -/
noncomputable def enum := (Fintype.equivFin (M.F.Hist run.flat)).symm

/-- Ordinary flat site packs with the calibrated potential and tensor sum, from these same histograms. -/
noncomputable def expansion : Shortening.SiteExpansion (outputDepth := d+1) S.positiveFanIn input route S.weight S.error where
  terms := Fintype.card (M.F.Hist run.flat)
  pack j := flattenPack S.rounds (M.F.terminal run.flat (run.enum j)).pack
  routes j := (run.out (run.enum j)).routes.flatten
  tensor x := (run.tensor x).trans
    (run.enum.sum_comp (fun i => (flattenPack S.rounds (M.F.terminal run.flat i).pack).tensor x)).symm
  bound j := run.bound (run.enum j)

end SiteExecution
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalPhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Terminal

open Cover Cover.AddressCircuit Shortening Epoch Epoch.Round Catalog PublicRelative PublicSegments
open PublicEndpoints PublicCapacity Crossing
open scoped Classical

variable {D q d lev V E w a : ℕ} {P : Type} {R : Type*} {bits : P → ℕ}
  {enum : Fin q ≃ Cube D} {hl : lev+1=d+2+2*a}
  {g : Cube D → Cover.Frame.SL} {hg : ∀ i, Cover.Frame.Clears (g i) a}
  {p : PlacedPack D P bits R (Cube D) lev} {dir : Normalized.Directory p V E} {L : ℝ}
  {y : RouteRows.Pins (allowedMoves (Cube D) L) q (d+2) V E w → Bool}

/-- The same reserved sparse rows, now interpreted as rows of the site pack. -/
def boundaryRows (dir : Normalized.Directory p V E) : Rows ⟨V,E⟩ p.pack.layout :=
  ⟨dir.sites,dir.cables⟩

end PackedHistoryCircuit.Terminal

namespace PackedHistoryCircuit.RouteRows

open Cover Cover.AddressCircuit Shortening Shortening.Adaptive Shortening.PublicCapacity
open scoped Classical

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBundleDirectoryISA
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BundleDirectory

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA

/-- Read one fixed field of the tally-control directory. -/
def controlField (dst : Reg) (k : Word 8) : Code :=
  .block [.constant 63 k,.binary .add 62 60 63,.load dst 62]

/-- Load C, N, both input banks, both output banks, and the scalar constants. -/
def setup : Code := .block [readFrame 31 62 63 15,readFrame 34 62 63 66,
  readFrame 60 62 63 92,controlField 35 18,controlField 36 19,
  controlField 32 20,controlField 33 21,.constant 37 6,.binary .mul 34 37 34,
  .binary .add 34 31 34,.binary .add 34 33 34,.copy 52 36,.constant 38 0,.constant 39 0,
  .constant 63 1]

/-- Read the two ranks and skip the left marker to obtain a half-open copy range. -/
def openSection : Code := .block [.binary .add 40 33 38,.load 40 40,
  .binary .add 41 34 38,.load 41 41,.binary .add 50 32 40,.binary .add 50 50 63,
  .binary .add 51 32 41]

/-- Write bundle ordinals (one per six scalar words), then advance to the next cell. -/
def closeSection : Code := .block [.store 35 39,.binary .add 35 35 63,
  .binary .sub 39 52 36,.binary .div 39 39 37,.store 35 39,
  .binary .add 35 35 63,.binary .add 38 38 63]

/-- Both pointer words are written even if the selected range is empty. -/
def cellStep : Code := .block [openSection,copySection,closeSection]

/-- Length-independent native compaction after the marked sort's physical return. -/
def program : Code := .seq setup (.whileLt 38 31 cellStep)

end Packing.BundleDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATypedPrivateClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open Filter TeamScales CellMacro CellMacro.Generator CellSparse CompactMachine VPVNP.BurstRAM

theorem small_width {n : ℕ} (hn : 1 ≤ n) (x : ℝ) (hx : x ≤ 1) : width n x ≤ n := by
  have h := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (n:ℝ) by exact_mod_cast hn) hx)
  simpa only [width,Real.rpow_one,Nat.floor_natCast] using h

theorem compact_digits {n r M E : ℕ} (hr : 1 ≤ r) (hM : M ≤ n) (hE : E ≤ n) :
    (4*(M+E+1)^3).size+1 ≤ 10*(logWidth r n+1) := by
  have le : 4*(M+E+1)^3 ≤ 32*(n+2)^3 := by
    have a := Nat.pow_le_pow_left (show M+E+1 ≤ 2*(n+2) by omega) 3
    rw [mul_pow] at a
    omega
  have h := size_of_polynomial_field le
  have d := size_le_logWidth n r hr
  norm_num [show (32:ℕ).size=6 by decide] at h
  omega

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistorySubdivisionSiteInput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Crossing Cover Cover.AddressCircuit Epoch
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

/-- Row-major numbering of the old sites and the reserved equality sites. -/
def siteIndex (V E extra : ℕ) : Fin V ⊕ (Fin E × Fin extra) ≃ Fin (V+extra*E) :=
  ((Equiv.refl (Fin V)).sumCongr (finProdFinEquiv.trans (finCongr (Nat.mul_comm E extra)))).trans finSumFinEquiv

/-- Input pins after the single endpoint lookup has been shared. -/
abbrev Joined (Move : Type*) (q l V E w : ℕ) :=
  Pins Move q l V E w ⊕ ((Fin E × Bool) × ProductSlots q l)

variable {I : Type*} [Fintype I] {L h : ℝ} {q V E d w : ℕ}

/-- Select the source origin and the fixed hop slot from a row's finite move
field. Retained vertices use the origin template and their own site address. -/
noncomputable def originBit (site : Fin V ⊕ (Fin E × Fin ⌈L/h⌉₊)) :
    Option (Hop I L h) ⊕ ProductSlots q (d+1) → Expr (Joined (allowedMoves I L) q (d+1) V E w) :=
  match site with
  | .inl v => Sum.elim (fun t => .const (decide (t=none))) (fun j => .input (.inl (.inr (.inr (.inl (v,j))))))
  | .inr (e,j) => Sum.elim (fun t => match t with
      | none => .const false
      | some (m,i) => if i.val=j.val then .input (.inl (.inl (e,.inr m))) else .const false)
    (fun bit => .input (.inr ((e,true),bit)))

/-- Public input selection for one reserved row of the next site's catalog table. -/
noncomputable def originFrame (site : Fin V ⊕ (Fin E × Fin ⌈L/h⌉₊)) :
    Frame (Joined (allowedMoves I L) q (d+1) V E w) (Option (Hop I L h) ⊕ ProductSlots q (d+1)) :=
  (Frame.initial id).step (originBit site)

variable {D : ℕ} {P : Type*} {K : Type*} {bits : P → ℕ}
    (enum : Fin q ≃ I) (p : Pack D P bits K) (r : SiteRoutes p I d L) {s : Shape}
    (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)
    {x : Pins (allowedMoves I L) q (d+1) s.sites s.edges w → Bool}
    (ready : Ready enum p r row dummy x) (fit : s.sites ≤ 2^w)

include ready

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistorySubdivisionSites
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Shortening.PublicRelative Shortening.Catalog
open Crossing Cover Cover.AddressCircuit Epoch StackFrame RationalHitting
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {I : Type} [Fintype I] {q : ℕ} (enum : Fin q ≃ I) {L h : ℝ}

/-- A missing hop key denotes the original site. A present key identifies the
end of the preceding subdivision hop. -/
noncomputable def template : Option (Hop I L h) → HyperbolicHost I
  | none => productOrigin I
  | some t => hopPosition t 1

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryRecordPositions
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket.Stored

open CellSparse Word Inherited
variable {I : Type*}

def portAt (f : ℕ → WidthExpr I) (i : ℕ) : PortCode I := ⟨f i,f (i+1),f (i+2)⟩

def routeAt (f : Fin 8 → WidthExpr I) : RouteCode I :=
  ⟨f 0,f 1,⟨f 2,f 3,f 4⟩,⟨f 5,f 6,f 7⟩⟩

/-- Each stored scalar is connected at its literal packet ordinal. In a
profile the histogram starts at seven and each complete route has eight fields. -/
def Shape.code (s : Shape) (f : ℕ → WidthExpr I) : RecordCode I :=
  match s with
  | .zero => .zero (f 1) (f 2) (portAt f 3)
  | .equal => .equal (f 1) (f 2) (portAt f 3) (portAt f 6)
  | .box => .box (f 1) (f 2) (f 3) (f 4)
  | .profile h n => .profile (f 1) (portAt f 2) (f 5) (List.ofFn fun j : Fin h => f (7+j.val))
      (List.ofFn fun i : Fin n => routeAt (fun j => f (8+h+i.val*8+j.val)))

/-- A fixed physical scalar pin of the immutable tagged row, with zero outside
its public extent. -/
def fieldOf (ts : List Kind) (pin : Fin ts.length → I) (n : ℕ) : WidthExpr I :=
  if h : n<ts.length then .field (pin ⟨n,h⟩) else .const 0

/-- A complete schema for a row coming from the chronological native history
tape. It depends only on immutable relocation tags and the actual stored pins. -/
def fromTags (ts : List Kind) (pin : Fin ts.length → I) : RecordCode I :=
  (decodeShape ts).code (fieldOf ts pin)

end Packing.BankPacket.Stored

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEnrichedStages
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Cover.Frame Epoch Hecke Shortening Shortening.Adaptive Shortening.Framed Packing Catalog Physical
open scoped Classical BorderVNP.Epoch.Cube

variable {D m b k d old : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ}

namespace SourceTemplate

end SourceTemplate

namespace SourcePath

variable (p : SourcePath b e h H ν) (last high : ℕ) {A : ℕ → Type*}
    (view : ∀ j, A j → PlacedPack D (Port k P j) (width bits k j) K (Cube D) (p.asPath.depth last high j))
    (hk : 0 < k)

/-- Consequences for the same stage computed on an enriched child tuple.
The destination names may be those chosen by the serializer on each branch. -/
structure InstalledStage (i : Fin b) (c : Fin k → A i.val)
    (sel : (p.pattern i).SelectionAt (p.stepDepth last high i) (fun j => view i.val (c j)) hk)
    (dir : CableSlots (raw fun j => view i.val (c j)))
    (s : Stage m (p.pattern i).bins.Bin (p.asPath.depth last high (i.val+1)) (fun j => view i.val (c j))) : Prop where
  /-- Literal selection, input cable names, placement and estimates. -/
  receipt : (p.pattern i).ReceiptAt (p.stepDepth last high i) (fun j => view i.val (c j)) hk sel dir s
  /-- The public input rectangle has the prescribed size. -/
  capacity : s.rowCount = dir.rows
  /-- The input row of every occupied cable is preserved. -/
  slots : ∀ x, (s.slot x).val = (dir.number x).val
  /-- Measured shortening on the actual selected step. -/
  measure : Nonempty (Stage.Measurements s hk H ν (p.pattern i).mean (p.pattern i).motion)
  /-- Local record growth on each attainable histogram. -/
  records : s.RecordFactor e (p.pattern i).record
  /-- The actual dense cable order stays in the successor catalog. -/
  saved : ∀ (q : s.Index e) (rows : ℕ) (slot : (s.result e q).pack.layout.Edge ↪ Fin rows),
    PlacedAt (p.catalog (i.val+1)) h ((s.result e q).dense slot)

end SourcePath

namespace NamedState

variable {lev V E w : ℕ → ℕ} {W : ℕ → Type} [∀ j, Fintype (W j)] {Extra : ℕ → Type*}
    {B : Fin b → Type} [∀ i, Fintype (B i)]
    {good : ∀ j, At (D := D) (K := K) (lev := lev) (V := V) (E := E) (W := W)
      (Extra := Extra) (k := k) (bits := bits) j → Prop}
    (stage : ∀ (i : Fin b) (c : Fin k → Admissible good i.val), Stage m (B i) (lev (i.val+1))
      (fun j => (c j).val.placed))
    (room : ∀ i c a, (stage i c).matched a < 2^w i.val)
    (kernel : Steps k b W (Pin (Cube D) B lev e.count w))
    (names : ∀ i c (q : (stage i c).Index e), Directory ((stage i c).result e q) (V (i.val+1)) (E (i.val+1)))
    (extra : ∀ i c, (stage i c).Index e → Extra (i.val+1))
    (closed : ∀ i c q, good (i.val+1) (save e stage room kernel names extra i c q))

end NamedState
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEnrichedRecordClosure
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch Epoch.Round Shortening Packing
open scoped Classical BorderVNP.Epoch.Cube

namespace Stage

variable {D m k d d' V E C : ℕ} [NeZero D] {K : Type*} [Field K]
    {B P : Type} [Fintype B] [Fintype P] {bits : P → ℕ}
    {child : Fin k → PlacedPack D P bits K (Cube D) d} (s : Stage m B d' child)
    (e : PaidIdentity K D m) (hist : s.Index e) (dir : Directory (s.result e hist) V E)

/-- The record fields actually sewn from the children and saved under the
selected destination cable directory. -/
noncomputable def namedSaveFields (data : ∀ i, RecordData (child i).pack.layout) :
    RecordData ((s.result e hist).dense dir.cables).pack.layout where
  prior := s.resultPrior e hist (fun i => (data i).prior)
  payload := s.resultPayload e hist (fun i => (data i).payload)

end Stage

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkParallel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Shortening.PublicParallel ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {σ : Type*} [Fintype σ] {w : ℕ}
variable {fan V : ℕ}

/-- Concatenate the site words at the input of the next normalized stage.
The preceding frame has already shared all child computations. -/
noncomputable def parallelRows (children : Frame σ (Fin fan × Fin V × Fin w)) : Frame σ (Fin (fan*V) × Fin w) :=
  children.select fun z => let i := finProdFinEquiv.symm z.1; (i.1,i.2,z.2)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNormalizedEnriched
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SiteSchedule

open Crossing Epoch Epoch.Round Cover Shortening Packing Catalog Adaptive VPVNP.VerifierNetwork
open scoped Classical
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {A : ℕ → Type*} {view : S.GeometricView d P bits A} (F : S.EnrichedProgram d view)
    (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget)

namespace EnrichedExecution

variable {F input route} (run : EnrichedExecution F input route)

/-- Public number of an actual enriched terminal histogram. -/
noncomputable def enum := (Fintype.equivFin (F.Hist run.flat)).symm

variable {w : ℕ → ℕ} (room : F.Fits w) {W : ℕ → Type} [∀ i, Fintype (W i)]
    (rep : Represents A W) (step : Steps S.fanIn S.rounds W
      (Physical.Pin (Cube D) (fun i => (S.source.pattern i).bins.Bin) (S.level d) e.count w))
    (ok : LocalCorrect (F.codec room) rep step) {X V : Type} [Fintype X] [Fintype V]
    (pre : Frame X (Fin (S.fanIn^S.rounds) × W 0)) (post : Frame (X ⊕ W S.rounds) V)
    (x : X → Bool) (start : ∀ i, rep 0 (fun j => pre.eval x (i,j)) (run.flat i))

end EnrichedExecution
end PackedHistoryCircuit.Normalized.SiteSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNormalizedOuter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Crossing Epoch Epoch.Round Cover Shortening Packing Catalog Adaptive PublicCapacity VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

variable {S} {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W : ℕ → Type}
    {good : ∀ t, State S start P bits shape W t → Prop}

variable (deep : S.floor+1+S.drop*T ≤ start)

variable [∀ j, Fintype (W j)]

namespace Epoch

variable {deep} {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch deep ht good V w) (c : Fin (fan S) → Admissible good t)

/-- The true stored successor, including every assigned post-frame output bit. -/
noncomputable def term (q : E.F.Hist (E.run c).flat) : Admissible good (t+1) :=
  ⟨_,E.closed c q⟩

/-- Every complete inner histogram appears once with its actual routed pack. -/
noncomputable def choice : ProfileSum (Admissible good (t+1)) :=
  ⟨E.F.Hist (E.run c).flat,inferInstance,E.term c⟩

end Epoch
end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNormalizedBoundary
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Catalog Adaptive PublicCapacity
open Shortening.PublicSegments Shortening.PublicRelative Shortening.PreparedBins
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- All boundary route columns at the actual outer depth, including holes and active moves. -/
noncomputable abbrev Pins (start : ℕ) (shape : ℕ → Shape) (w t : ℕ) :=
  RouteRows.Pins (allowedMoves (Cube D) S.budget) (Fintype.card (Cube D)) (depth S start t+1)
    (shape t).sites (shape t).edges w

variable {S} {start : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {w : ℕ}

/-- The actual assigned route columns and the expanded physical record cap on each tile.
The witness keeps the same prior and payload fields when this pack enters a subdivision. -/
structure Good (budget : ℕ → ℕ) (t : ℕ) (a : State S start P bits shape (Pins S start shape w) t) : Prop where
  ready : RouteRows.Ready (factorEnum D) a.pack a.route a.rows a.dummy a.words
  expanded : ∃ r : RecordData a.pack.layout, ∀ tile, localRecords a.pack.layout true r.prior r.payload
    (fun v => reduceMove (depth S start t) (a.route.origin v) = tile) ≤ budget t

variable {budget : ℕ → ℕ} {t T : ℕ} (deep : S.floor+1+S.drop*T ≤ start)
    (ht : t<T) (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDenseFactory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PhysicalEpochs.Factory

open Crossing Cover Epoch Epoch.Round Shortening
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}

namespace Dense

variable (S : PackedHistoryCircuit.Normalized.SiteSchedule e)

end Dense

/-- Physical outer factory using the real normalized histogram expansion.
No change of scalar field or replacement of the sorted cable order occurs. -/
noncomputable def ofDenseSchedule {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
    (program : Dense.Programs S) : Factory D K where
  L := S.budget
  hL := S.budget_pos
  generators := S.generators
  stages := S.rounds
  stages_pos := S.rounds_pos
  k := S.fanIn
  k_two := S.fanIn_two
  drop := S.drop
  floor := S.floor
  weight := S.weight
  weight_pos := S.weight_pos
  E := S.error
  E_pos := S.error_pos
  choose d hd _ _ _ input route := (program.run d hd _ _ input route).expansion

end Packing.PhysicalEpochs.Factory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryBoundaryBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.PublicCapacity Crossing Cover Packing TeamScales
open scoped Classical

/-- Upper bounds on the costs emitted by the two boundary compiler theorems.
These numeric functions refer to the incoming and outgoing site/cable shapes,
so the size proof applies to the same gate lists used for semantic execution. -/
def startCost (q interiors A a copies depth w : ℕ) (s : Shape) : ℕ :=
  1+copies*(300*(s.sites+2*s.edges+1)*
    (Nat.clog 2 (s.sites+2*s.edges)+w+Fintype.card (Cover.AddressCircuit.ProductSlots q (depth+1))+1)^3 +
    1+(s.subdivide interiors).sites*A*(depth+2)^a+(s.subdivide interiors).edges*(2+3*w)*8)

/-- Cost of the finite minimizing motion circuit and its output route rows. -/
def finishCost (B b depth w : ℕ) (s : Shape) : ℕ :=
  (s.sites+s.edges+1)*B*(depth+w+Nat.clog 2 (s.sites+2*s.edges+1)+3)^b

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalRoutingFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Crossing Cover Cover.AddressCircuit Shortening Shortening.PublicCapacity
open Shortening.PublicEndpoints Packing.CellAddressCircuit Packing.CellAddressPhysical
open Diagonal.ExternalSew.FieldExport ParseBatchSort VPVNP.VerifierNetwork

open scoped Classical

/-- One original site number per bottom bundle and tile, in row-major order. -/
def groupRow {groups tiles : ℕ} (offset : Fin groups → ℕ) (j : Fin (groups*tiles)) : ℕ :=
  let z : Fin groups × Fin tiles := finProdFinEquiv.symm j
  offset z.1+z.2.val

/-- The static selector for an original private description. The clipping
case makes the table total on arbitrary schedules. True bundle/tile pairs
are always within the terminal rectangle by retained-row ancestry. -/
def originalPins {groups tiles V : ℕ} (pos : 0<V) (offset : Fin groups → ℕ) (i : Fin (groups*tiles)) : Fin V :=
  if h : groupRow offset i < V then ⟨groupRow offset i,h⟩ else ⟨0,pos⟩

variable {D q d V E n C w b : ℕ} {I : Type} {Move σ : Type*} [Fintype I] [Fintype Move] [Fintype σ]
    (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C)

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEnrichedNamedPath
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath

open Crossing Cover Cover.Frame Epoch Epoch.Round Shortening Shortening.Adaptive Packing Physical
open Shortening.PublicRelative Shortening.PreparedBins NamedKernel
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u v
variable {D m b k : ℕ} [NeZero D] {K : Type u} [Field K] {P : Type} {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} (p : SourcePath b e h H ν) (last high : ℕ) (V E : ℕ → ℕ) (w : ℕ)

/-- A named physical pack carrying its whole assigned state and any retained local payload. -/
noncomputable abbrev NamedAt (P : Type) (bits : P → ℕ) (k : ℕ) (Extra : ℕ → Type v) (j : ℕ) :=
  NamedState.At (D := D) (K := K) (lev := p.asPath.depth last high) (V := V) (E := E)
    (W := p.StatePins last high V E w) (Extra := Extra) (k := k) (bits := bits) j

variable [Fintype P] {Extra : ℕ → Type v} (cap : ℕ → ℕ)

/-- Admissibility of the literal named input, with expanded records for the
next count bound. The parameter allows further invariants on the actual
payload and full assigned pin vector. -/
structure NamedGood
    (keep : ∀ j, p.NamedAt last high V E w P bits k Extra j → Prop)
    (j : ℕ) (x : p.NamedAt last high V E w P bits k Extra j) : Prop where
  /-- The selected physical node's sites, charged segments and true midpoints. -/
  placed : Catalog.PlacedAt (p.catalog j) h x.placed
  /-- The stored bits encode the named directory, including cable occupancy. -/
  reads : x.names.Reads (p.catalog j) (segmentField (factorEnum D) (p.catalog j) rfl) x.words
  /-- The current layer's per-tile bound pays for all cable widths. -/
  expanded : ∃ r, RecordsWithin x.placed r true (cap j)
  /-- Further facts retained about this particular assigned state. -/
  retained : keep j x

end PackedHistoryCircuit.Normalized.SourcePath

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkPorts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows Shortening.PublicParallel Shortening.PublicCapacity
open Shortening.Adaptive Cover Epoch Epoch.Round PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

/-- Public exterior pointer and width columns, independent of the selected histogram. -/
structure Ports (n : ℕ) where
  /-- Site row stored as the attachment pointer for each port slot. -/
  host : Fin n → ℕ
  /-- Width in bits of the port at each slot, including zero-width vacant slots. -/
  width : Fin n → ℕ

/-- Physical correctness of the static port columns, including unoccupied
slots. The host field of an empty port is irrelevant to the virtual scan. -/
structure Ports.Reads {n V D : ℕ} (p : Ports n) {P : Type} {bits : P → ℕ}
    (N : Network D P bits) (sites : N.Site ↪ Fin V) (id : P ↪ Fin n) : Prop where
  attach : ∀ a, p.host (id a) = (sites (N.attach a)).val
  size : ∀ a, p.width (id a) = bits a
  hole : ∀ i, i ∉ Set.range id → p.width i = 0

/-- The fixed port header of a parallel/sewn stage. The child pointer
offsets use the entire public site rectangle, including holes. -/
def Ports.parallel {n : ℕ} (p : Ports n) (k V : ℕ) : Ports (k*n) where
  host i := let z := finProdFinEquiv.symm i; z.1.val*V+p.host z.2
  width i := p.width (finProdFinEquiv.symm i).2

variable {D m k V E n np d lev : ℕ} [NeZero D] {K Bin P : Type} [Field K] [Fintype Bin] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K (Cube D) d}
variable (e : PaidIdentity K D m) (s : Stage m Bin lev child) (q : s.Index e)
variable (names : ∀ i, (child i).pack.layout.Site ↪ Fin V)
variable (seed : ((Cube D → Deck (lev+1)) × Bin) ↪ Fin n)
variable (pdir : Directory (s.result e q) (siteCapacity e (k*V) n) E)
variable (p : Ports np) (id : P ↪ Fin np)

variable {s₀ : Shape} (N : Network D P bits) (rows : Rows s₀ N) (route : N.WireRoutes)
    (extra : ℕ) (fits : ∀ e, route.interior e ≤ extra)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankEpochFactors
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing InheritedBank
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- One uniform factor for a complete outer epoch of genuinely stored public site programs. -/
noncomputable def SiteSchedule.publicProgramFactor := 1040*S.bankRecordFactor

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNormalizedTransport
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Adaptive PublicCapacity

variable {q w a b : ℕ} {inner outer : Shape}

/-- Read the same route column after rewriting its depth and rectangle. -/
def returnedPin {Move : Type*} (hlev : a = b) (hshape : outer = inner) :
    RouteRows.Pins Move q (b+1) outer.sites outer.edges w →
    RouteRows.Pins Move q (a+1) inner.sites inner.edges w := by
  subst b; subst outer; exact id

variable {D : ℕ} {P I : Type} [Fintype I] {K : Type*} {bits : P → ℕ} {p : Pack D P bits K} {L : ℝ}

/-- Keep every real row number when the scheduled rectangle is rewritten. -/
def returnedRows (hshape : outer = inner) (rows : Rows inner p.layout) : Rows outer p.layout := hshape ▸ rows

/-- Keep the physical dummy endpoint attached to each vacant scheduled row. -/
def returnedDummy (hshape : outer = inner) (dummy : Fin inner.edges → p.layout.Site) :
    Fin outer.edges → p.layout.Site := hshape ▸ dummy

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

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

/-- A public site state together with its work and extent words. -/
abbrev WithWidths (Geo : Type) (V w : ℕ) := Geo ⊕ (Fin V × Bool × Fin w)

def geometryPin : (Fin k × X) ⊕ Y → (Fin k × WithWidths X oldV w) ⊕ WithWidths Y rootV w :=
  Sum.map (fun z => (z.1,.inl z.2)) Sum.inl

variable (geom : Frame ((Fin k × X) ⊕ Y) Z) (h : newV = rootV)

/-- Execute the terminal placement on the geometric inputs. Both width columns of its root
are returned at their scheduled row numbers by aliasing the root inputs. -/
noncomputable def returnFrame :
    Frame ((Fin k × WithWidths X oldV w) ⊕ WithWidths Y rootV w) (WithWidths Z newV w) :=
  (geom.subst (Frame.initial geometryPin)).withInput.select
    (Sum.elim Sum.inr (fun z => .inl (.inr (.inr (Fin.cast h z.1,z.2)))))

variable (x : Fin k × WithWidths X oldV w → Bool) (y : WithWidths Y rootV w → Bool)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSelectedScheduleRanges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Cover.AddressCircuit Epoch Packing Shortening PublicCapacity Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The next public rectangle follows the literal template allocation. -/
theorem before_next (start t j : ℕ) : before S start t (j+1) =
    ((before S start t j).parallel S.fanIn).sew e (seedCount S start t j) := rfl

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSelectedEpochOffset
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Shortening PublicCapacity Packing Diagonal Filter TeamScales
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The scheduled kernel operates at the same depth as its physical
enriched program, at every inner stage including the terminal boundary. -/
theorem level_offset {start T t : ℕ} (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T) (j : ℕ) :
    S.level (EnrichedOuter.offset S start t) j = stageLevel S start t j := by
  let word := fun i => (S.source.pattern i).word
  change Adaptive.Levels.level word (S.high (EnrichedOuter.offset S start t)-S.drop) S.last j =
    Adaptive.Levels.level word (start-S.drop*(t+1)) S.last j
  rw [SiteSchedule.high,Nat.add_sub_cancel]
  exact congrArg (fun d => Adaptive.Levels.level word d S.last j) (EnrichedOuter.levels S deep ht).2.1

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSelectedRecordRanges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Epoch.Round Packing Shortening Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The local record multiplier incurred by the actual input subdivision. -/
noncomputable def subdivisionRecords :=
  1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius))

/-- Common per-stage multiplier in the prepared path's calibrated epoch bound. -/
noncomputable def combiningRecords := 1+∑ i, (S.source.pattern i).record*S.fanIn

theorem record_pos : 1 ≤ S.recordFactor := by
  unfold SiteSchedule.recordFactor Epoch.Round.epochRecordFactor
  change 0 < _
  positivity

/-- Bound on localRecords in the outer boundary state, which omits the extra unit used by RecordsWithin. -/
noncomputable def boundaryBudget (base t : ℕ) := S.recordFactor^t*(1+base)-1

/-- Per-tile RecordsWithin capacity at a physical inner state. -/
noncomputable def innerCap (base t j : ℕ) := (combiningRecords S)^j*subdivisionRecords S*(1+boundaryBudget S base t)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryScheduleBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Packing Shortening PublicCapacity Diagonal TeamScales Filter VPVNP.VerifierNetwork
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The actual reserved rectangle at the boundary below outer level t. -/
noncomputable def boundary (start t : ℕ) : Shape :=
  epochRows e S.fanIn S.rounds (interiors S) (seedCount S start) (bottom (D := D) start) t

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenScheduledRange
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Cover Cover.AddressCircuit Epoch Crossing Shortening Shortening.StaticRows Shortening.PublicDenseReceipt
open PackedHistoryCircuit PackedHistoryCircuit.Normalized.SelectedSchedule PublicCapacity TeamScales
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- Fixed address-width multiplier for interval, histogram, and site-local writer passes. -/
noncomputable def writerWidth :=
  140 + Nat.clog 2 (bins S) + 90*Fintype.card (Cube D)*66 + Nat.clog 2 (e.count+1)

end Packing.Inherited.FrozenTape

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

/-- A length-only port header with its public argument enumeration. -/
structure PortTable (P : Type) where
  /-- Number of allocated rows in the argument directory, including vacant rows. -/
  count : ℕ
  /-- Assign each argument its distinct public directory row. -/
  row : P ↪ Fin count
  /-- Stored attachment pointer and bit width for every allocated row. -/
  fields : Ports count

/-- Static width words, including the unique zero width at each unused row. -/
structure PortTable.Widths {P : Type} (p : PortTable P) (bits : P → ℕ) (w : ℕ) : Prop where
  live : ∀ a, p.fields.width (p.row a) = bits a
  holes : ∀ i, i ∉ Set.range p.row → p.fields.width i = 0
  fit : ∀ i, p.fields.width i < 2^w

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSelectedEpochNodeFrames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Cover.Frame Epoch Shortening Shortening.Adaptive Shortening.PublicDenseReceipt
open Packing PublicCapacity Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

universe u v
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The template's seed count is exactly the size of the scheduled directory,
including the relative bin tag. -/
theorem stageSeeds_offset {start T t : ℕ} (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T)
    (i : Fin S.rounds) :
    S.source.stageSeeds S.last (S.high (EnrichedOuter.offset S start t)) i = seedCount S start t i := by
  have hl := level_offset S deep ht (i.val+1)
  simp only [SourcePath.stageSeeds,Seed,Fintype.card_prod,seedCount,dite_eq_left i.isLt]
  change Fintype.card (Cube D → Deck (S.level (EnrichedOuter.offset S start t) (i.val+1)+1)) * _ = _
  rw [hl]

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACubeArenaRate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube BorderVNP.Cube.Tally Filter

variable {ι : Type*} {scale : ι → ℕ}

/-- A single exponent bounds the scalar on every length in the specified family. -/
def Poly (scale f : ι → ℕ) := ∃ e : ℕ, ∀ i, f i ≤ (scale i+2)^e

/-- Scalar bounds on the public input sizes. The packet, singleton, pair-view,
owner, address, and receiving-cell allocations are computed from these. -/
structure LengthBounds (scale : ι → ℕ) (H : ι → CubeHeaderInstall.Inputs)
    (cells cables maxRows teams stride : ι → ℕ) : Prop where
  /-- High-water address of the preceding geometry computation. -/
  address : Poly scale (fun i ↦ (H i).header)
  /-- Coordinate alphabet size. -/
  symbols : Poly scale (fun i ↦ (H i).d)
  /-- Number of coordinate rows. -/
  axes : Poly scale (fun i ↦ (H i).a)
  /-- Padded block count. -/
  blocks : Poly scale (fun i ↦ (H i).blocks)
  /-- Maximum declared row word. -/
  cap : Poly scale (fun i ↦ (H i).cap)
  /-- Allocated final cell rows. -/
  cellCount : Poly scale cells
  /-- Public geometric cable capacity. -/
  cableCount : Poly scale cables
  /-- Capacity of the native transmission directory. -/
  rowCount : Poly scale maxRows
  /-- Number of teams. -/
  teamCount : Poly scale teams
  /-- Length-only upper bound on one receiving-cell address range. -/
  cellWidth : Poly scale stride

end RoutingISA.CubeArena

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

/-- Length-only ceilings for the two private scratch partitions of a processor. -/
structure Bounds where
  /-- Total number of global cells, bounding the owned subset as well. -/
  cells : ℕ
  /-- Total number of retained one-copy site descriptions. -/
  bundles : ℕ
  /-- Upper bound on marked one-copy positions in a single retained description. -/
  marked : ℕ
  /-- Bound on the expanded marked copies among all cells of the processor. -/
  uses : ℕ
  /-- Fixed gadget coordinate count. -/
  gadgets : ℕ
  /-- Width of each cell gadget count. -/
  countWidth : ℕ
  /-- Bound on actual owned cube vertices. -/
  vertices : ℕ
  /-- Fixed number of bit references for a cube lookup. -/
  cubeWidth : ℕ
  /-- Upper bound on supplemental checker words in any one cell. -/
  supplementStride : ℕ

/-- The per-cell controls and true supplemental sources precede typed private task windows. -/
structure BeforeTasks where
  /-- First address available after the earlier geometry and receive banks. -/
  start : ℕ
  /-- Length-only maxima. -/
  bound : Bounds

/-- One width word per global cell. -/
def BeforeTasks.tailWidths (a : BeforeTasks) := a.start

/-- Reserved contiguous supplemental row stream of every global cell. -/
def BeforeTasks.supplement (a : BeforeTasks) := a.tailWidths+a.bound.cells

/-- Two returned scalar counters per global cell. -/
def BeforeTasks.counters (a : BeforeTasks) := a.supplement+a.bound.cells*a.bound.supplementStride

/-- Merged count scratch for typed calls. -/
def BeforeTasks.merged (a : BeforeTasks) := a.counters+2*a.bound.cells

/-- Compact four-word supplemental headers for the owned cells. -/
def BeforeTasks.four (a : BeforeTasks) := a.merged+a.bound.cells

/-- Independent six-word scanner headers for the owned cells. -/
def BeforeTasks.six (a : BeforeTasks) := a.four+4*a.bound.cells

/-- Two first/past bundle ordinals per global cell. -/
def BeforeTasks.ranges (a : BeforeTasks) := a.six+6*a.bound.cells

/-- The stable six-word list of genuine bottom bundles. -/
def BeforeTasks.bundleTable (a : BeforeTasks) := a.ranges+2*a.bound.cells

/-- First free word for later typed task windows. -/
def BeforeTasks.limit (a : BeforeTasks) := a.bundleTable+6*a.bound.bundles

/-- The lookup and tally partitions start after the typed call windows, earlier packet
vertex triples and immutable finite cube tables. -/
structure AfterTasks where
  /-- First fresh address after all previous input banks. -/
  start : ℕ
  /-- Length-only maxima. -/
  bound : Bounds

/-- Two begin/end reference words for each owned vertex. -/
def AfterTasks.lookupRows (a : AfterTasks) := a.start

/-- Gather references to actual incident physical packet bits. -/
def AfterTasks.lookupRefs (a : AfterTasks) := a.lookupRows+2*a.bound.vertices

/-- One chosen cube table ID per owned vertex. -/
def AfterTasks.ids (a : AfterTasks) := a.lookupRefs+a.bound.vertices*a.bound.cubeWidth

/-- The real packed count and three-word metadata rows for each original bundle. -/
def AfterTasks.packed (a : AfterTasks) := a.ids+a.bound.vertices+1

/-- Actual physical bit references for cell count and use operands. -/
def AfterTasks.refs (a : AfterTasks) := a.packed+a.bound.bundles*(1+3*a.bound.marked)+1

/-- The five-word descriptor array, also reserving the subsequent cube suffix. -/
def AfterTasks.descriptors (a : AfterTasks) :=
  a.refs+(a.bound.cells*a.bound.gadgets*a.bound.countWidth+a.bound.uses)+1

/-- Upper bound for the true cell-plus-cube operand count. -/
def Bounds.operands (b : Bounds) := b.cells*b.gadgets+b.uses+b.vertices

/-- Lowest permitted start of the generated scatter records. -/
def AfterTasks.fresh (a : AfterTasks) := a.descriptors+5*a.bound.operands+1

/-- Fixed address of the local subtotal bank, independently of the actual count.
The compiled alignment routine puts the generated records immediately before it. -/
def AfterTasks.localBase (a : AfterTasks) := a.fresh+2*a.bound.operands

/-- One scalar ceiling suffices for the allocation proof; separately bounded geometric
dimensions retain their own concrete values in the actual address formulas. -/
structure Bounds.Le (b : Bounds) (K : ℕ) : Prop where
  /-- Global cell count. -/
  cells : b.cells ≤ K
  /-- Retained bottom-bundle count. -/
  bundles : b.bundles ≤ K
  /-- Maximum one-copy marked count. -/
  marked : b.marked ≤ K
  /-- Actual expanded marked-copy ceiling. -/
  uses : b.uses ≤ K
  /-- Gadget alphabet cardinality. -/
  gadgets : b.gadgets ≤ K
  /-- Count bit width. -/
  countWidth : b.countWidth ≤ K
  /-- Owned-vertex ceiling. -/
  vertices : b.vertices ≤ K
  /-- Fixed lookup digit width. -/
  cubeWidth : b.cubeWidth ≤ K
  /-- Per-cell supplemental address stride. -/
  supplementStride : b.supplementStride ≤ K

end DiagonalTallyAllocation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyAlign
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyMaterialize

/-- Frame word 34 initially names the length-only local subtotal bank. Move the record
start back by two words per actual operand. Subsequent allocation restores the fixed
subtotal pointer by adding exactly this runtime record length. -/
def alignTallies : Code := .block [readFrame 48 60 61 34,readFrame 49 60 61 35,
  .binary .add 49 49 49,.binary .sub 48 48 49,writeFrame 48 60 61 34]

end DiagonalTallyRAM

namespace DiagonalTallyAllocation

open DiagonalTallyRAM

end DiagonalTallyAllocation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSeedRouteHeader
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch Packing Shortening Diagonal EnrichedOuter TeamScales
open VPVNP VPVNP.VerifierNetwork TeamContraction TeamContraction.ProcessorSlots
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
variable {n r d T copies headerFactor Q : ℕ}

/-- A uniform reserved profile length depending only on the external length and processor count. -/
noncomputable def profileReserve (r n : ℕ) : ℕ := ⌊(r:ℝ)*(n:ℝ)^(92/100:ℝ)⌋₊

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

namespace Diagonal

open Filter TeamScales Crossing Epoch TeamContraction.ProcessorSlots
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule PackedHistoryCircuit.Normalized.EnrichedOuter
open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical

universe u
variable {D m : ℕ} [NeZero D] {F : Type u} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
variable {extra E dlog Q A B j : ℕ}

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalChosenTallyCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing PackedHistoryCircuit.Normalized Branch ResidueIndex ResidueBox
open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BigOperators

universe u

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E d Q A B j : ℕ}

/-- Exact field widths required by the residue reader at one calibrated
length. The data are uniform over every subsequent matrix and path choice. -/
def ReaderTallyInputsAt {K : Type*} [Field K] (cube : FixedCube K)
    {scales : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{u} scales (E+1) d Q A B j) (n : ℕ) : Prop :=
    ∀ k : ℕ, n = k+1 →
      let r := stretch b.ρ n
      let size := stretch b.σ n
      let R := b.physical.teamsPred n+1
      let h := pairedTableParameters (k+1) size
      let ξ := (scales.τ:ℝ)/5
      let symbols := Cube.alphabet scales.α n
      ∀ W : ℝ, W ≤ (R*exterior ξ r n : ℕ) →
      let blocks := blocksFor W (cube.h*cube.b) (symbols^(cube.pred+1))
      ∀ (Gadget : Type) (deg : ℕ)
        (t : Tally (Fin R) (Fin h) Gadget (Nat.clog 2 (r*(2*k+1)+1)))
        (payload : ℕ), payload ≤ (r*n+1)^2 →
        (∀ g, (∑ team, t.counts team g) ≤ payload + Fintype.card (Packet cube.pred symbols blocks × Vertex (cube.pred+1))) →
        Fits (radius (batchDegree R h r k) deg) (parameterShift t.exponents) ∧
        (∀ i, t.exponents i < 2^b.physical.tally n) ∧
        (∀ g, (∑ team, t.counts team g) < 2^b.physical.multBits n) ∧
        (∀ g, (∑ team, t.counts team g) < 2^b.physical.tally n)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAScheduleClockPhases
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

/-- Length-only charges at the five boundaries of the signed evaluation
branch. The core covers the physical startup, branch, pins and routed data. -/
structure PhaseCharges where
  /-- Startup, pins, branch and route work combined. -/
  core : ℕ
  /-- Public geometry, demand directories and the grouping schedule. -/
  before : ℕ
  /-- Owned cube work, cell arguments, and the private call probes. -/
  argumentsCalls : ℕ
  /-- Post-call packet IDs and aligned tally work. -/
  finish : ℕ
  /-- Staged final matrix entry, including the lead-team test. -/
  reader : ℕ

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAScheduleClockWindows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open TeamScales Filter

/-- History-independent integer windows at the exact points used by the
signed body. The two uses of the batch-sized residue allowance bound the
rectangular tally work and the lead reader independently. -/
def uniformWindows (r R X P L K fixed F H : ℕ) : PhaseCharges :=
  ⟨2048*(X+(R+1)^3+2*P+r+1),
    4096*P+K*L,
    (8192+fixed)*P+(1400001000+2*F)*L,
    65*P+(64+2*F+128*H)*L+r,r⟩

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSelectedPhaseWindows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Packing Cover Epoch PackedHistoryCircuit.Normalized TeamScales
open RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock

variable {D m : ℕ} [NeZero D] {L : Type*} [Field L] {e : PaidIdentity L D m} {S : SiteSchedule e}
    {a extra : ℕ} (s : EpochScales S a extra)

/-- The five signed phase windows at the actual team count and per-team batch size.
Each window is shared by all substitutions and profile branches at that length. -/
noncomputable def EpochScales.signedWindows (degree K fixed F H n r : ℕ) : PhaseCharges :=
  let R := teams s.α s.τ (epochCopies S) n
  let ξ := (s.τ:ℝ)/5
  uniformWindows r R (exterior ξ r n) ⌈publicWork a s.α r n R⌉₊
    ⌈localWork a degree s.α ξ r n R⌉₊ K fixed F H

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedProfilePlacement
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing ExternalSew PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule RoutingISA GeometryAdvice GeometryAdviceRate
open TeamContraction TeamContraction.ProcessorSlots VPVNP
open scoped Classical BorderVNP.Epoch.Cube

/-- The signed reference reader uses the dedicated one-bit field per processor. -/
def signedBootStripe (start : ℕ) : Stripe := ⟨start,0,0,0⟩

universe u
variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra}

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryGateCeiling
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Cover Packing PackedHistoryCircuit VPVNP.VerifierNetwork GeometryAdviceRate
open PackedHistoryCircuit.Normalized.SelectedSchedule

/-- Public pre-lowering gate allowance depending only on the selected batch,
input length and fixed polynomial of the emitter. -/
noncomputable def geometryGateBudget (U degree r n : ℕ) : ℕ :=
  ⌊((U:ℝ)+8)*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^degree⌋₊

/-- Actual reserved number of AND/NOT gate records in the physical packet. -/
noncomputable def geometryGateCeiling (U degree r n : ℕ) := 4*geometryGateBudget U degree r n

variable {X Y V : Type*} [Fintype X] [Fintype Y] [Fintype V]

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalChargedFrozenOutput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Epoch Packing DeckGrid PackedHistoryCircuit Packing.Inherited FrozenTape
open ExternalSew TeamContraction PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales Filter
open _root_.OAI.Computability.BorderVNP.Cube VPVNP TeamContraction.ProcessorSlots
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m} {S : SiteSchedule e}


/-- The public descriptor directory of the selected signed startup. Its site
and entry counts are the original grid size and full replicated bundle count. -/
noncomputable def JointSchedule.signedStartupDirectory {a x e₀ deg Q a₀ b₀ j : ℕ} {scale : EpochScales S a x}
    (b : JointSchedule scale e₀ deg Q a₀ b₀ j) (n desc : ℕ) : Directory.Layout :=
  let r := stretch b.ρ n
  let sites := CoverScale.sites (Cube D) (CoverScale.initialDepth (Cube D) r n)
  freeDirectory (b.physical.teamsPred n) r (literal scale.α n) (b.physical.link n)
    sites (blockWidth (r*n) sites) ((epochCopies S)^epochs scale.τ n*sites) desc

end Diagonal

end BorderVNP
end Computability
end OAI

end


