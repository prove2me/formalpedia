-- Prove2me | Definitions.hex_13.hex_0a.Def_BorderPacket433D01
-- name    : BorderPacket433D01
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T19:48:58.916489+00:00
-- url     : https://prove2.me/theorems/130a6399-3273-5327-a386-c726c580d248
-- title:
--   Geometry and addresses for routing a signed packet
-- statement:
--   Cell and site ranges, packet record layouts, routing messages and transmission addresses encode the geometry and control data used by the signed packet emitter. Adapted from OpenAI under Apache 2.0 for Lean 4.33.1.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/CellPacketGeometryHistoryTemplate.lean

import Definitions.hex_a0.hex_ef.Def_BorderPacket433D01Bridge
import Definitions.hex_81.hex_61.Def_BorderCalendar433D03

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
-- OAI.Computability.BorderVNP.TransmissionDataAddresses
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open Function

/-- Absolute destination of one packed demand lane in fixed-stride cell banks. -/
def Layout.deliveredAt (d : Layout) (pp lp : ℕ → ℕ × ℕ) (origin stride : ℕ)
    (b : d.PopulatedBit pp lp) : ℕ :=
  let r := (d.directory pp lp)[b.1.val]
  origin+r.cell*stride+r.slot+b.2.val

namespace BankPlacement

variable {d : Layout} {pp lp : ℕ → ℕ × ℕ} {A : Type*} [Fintype A] {cells : ℕ}
    {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (place : BankPlacement d pp lp A cell id width)

include place

end BankPlacement
end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewOrdinal
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FourSlot

/-- The stable exterior directory is appended after the fixed old cable rectangle. -/
def appendedSlot (old teams sites : ℕ) (x : Fin teams × Fin sites × (Bool×Bool)) : Fin (old+4*teams*sites) :=
  Fin.natAdd old (slotOrdinal teams sites x)

/-- Each physical nonempty interval has its actual unique row in the appended
directory. All reserved probe positions fit even when no interval occupies them. -/
def pieceOrdinal {R r literal stride link g : ℕ} (old sites : ℕ) (hg : 0 < g)
    (small : g ≤ link) (fit : literal+R*link ≤ stride) (room : r*stride ≤ sites*g) :
    Pieces (fieldStart (R := R) (r := r) literal stride link) g link ↪ Fin (old+4*(R+1)*sites) where
  toFun c := appendedSlot old (R+1) sites (index sites hg fit room c)
  inj' := by
    intro a b eq
    apply index_injective sites hg small fit room
    apply (slotOrdinal (R+1) sites).injective
    apply Fin.ext
    have h := congrArg Fin.val eq
    change old+_ = old+_ at h
    exact Nat.add_left_cancel h

end Diagonal.ExternalSew.FourSlot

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

/-- The processor ordinals fit into the actual rounded number of tile words. -/
theorem gridRoom {V : ℕ} (hV : 0 < V) :
    r * publicWidth G ≤ V * blockWidth (r*n) V :=
  (publicRoom G).trans ((ceilDiv_le_iff_le_mul hV).mp le_rfl)

variable {D : ℕ} (q depth : ℕ)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The physical grouped address records the outer team group, the true tile
ordinal and the bottom copy's slice followed by the original lane. -/
theorem groupedLane_coordinates {V : ℕ} (hV : 0 < V) (groups copies : ℕ)
    (h : groups*copies = R+1) (p : PublicPort R r (G.program.length+t) link) :
    let a := groupedLane G V hV groups copies h p
    let g := blockWidth (r*n) V
    a.1.1.val = p.1.val / copies ∧ a.1.2.val = (teamOrdinal p).val / g ∧
      a.2.val = p.1.val % copies * g + (teamOrdinal p).val % g := by
  refine ⟨rfl,rfl,?_⟩
  change (teamOrdinal p).val % blockWidth (r*n) V + blockWidth (r*n) V * (p.1.val % copies) =
    p.1.val % copies * blockWidth (r*n) V + (teamOrdinal p).val % blockWidth (r*n) V
  ac_rfl

end Diagonal.ExternalSew.GridHosts

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FieldExport

open Crossing Packing.CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

/-- Physical probe address for one candidate ordinal. -/
def Params.key (p : Params) (j : Fin p.slots) := (FourSlot.slotOrdinal (p.R+1) p.sites).symm j

/-- Parameter-only arithmetic for the actual clipped candidate. -/
def Params.record (p : Params) (j : Fin p.slots) : FourSlot.Row :=
  let x := p.key j
  FourSlot.row p.R p.processors p.literal (2*p.literal+p.R*p.link) p.link p.g
    x.1.val x.2.1.val x.2.2.1 x.2.2.2

/-- The raw public site pointer. A dead slot has a canonical zero word. -/
def Params.pointer (p : Params) (name : ℕ → ℕ → ℕ) (j : Fin p.slots) (high : Bool) :=
  let r := p.record j
  if r.live then
    if high then name r.partner r.remote else name (p.key j).1.val (p.key j).2.1.val
  else 0

/-- No unused exterior candidate contributes any cable bits. -/
def Params.width (p : Params) (j : Fin p.slots) :=
  let r := p.record j
  if r.live then r.width else 0

variable {σ : Type*} {s old n C d k w : ℕ} (F : Fields s old n C d k w σ)

/-- Append the sparse exterior columns, retain the true dynamic internal cable and
site columns, and expose exactly one compressed free block per team and site. -/
def fields (p : Params) (name : ℕ → ℕ → ℕ) :
    Fields s (old+p.slots) ((p.R+1)*p.sites) C d k w (σ ⊕ Bool) where
  sites := F.sites
  cells := F.cells
  owner v j := .inl (F.owner v j)
  auxWidth v j := .inl (F.auxWidth v j)
  ptr
    | .inl (.inl i) => Sum.elim (fun u j => .inl (F.ptr (.inl (.inl u)) j))
        (fun u => constPins d (p.pointer name u false)) (finSumFinEquiv.symm i)
    | .inl (.inr i) => Sum.elim (fun u j => .inl (F.ptr (.inl (.inr u)) j))
        (fun u => constPins d (p.pointer name u true)) (finSumFinEquiv.symm i)
    | .inr i => let a : Fin (p.R+1) × Fin p.sites := finProdFinEquiv.symm i
                constPins d (name a.1.val a.2.val)
  edgeWidth i := Sum.elim (fun u j => .inl (F.edgeWidth u j)) (fun u => constPins w (p.width u))
    (finSumFinEquiv.symm i)
  portWidth _ := constPins w p.g

end Diagonal.ExternalSew.FieldExport

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewFieldImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FieldExport

open Crossing Packing.CellAddressCircuit Packing.CellAddressPhysical ParseBatchSort RoutingISA
open scoped Classical

/-- Site and internal-cable columns of a sparse pack, independent of how its
external slots are grouped or subsequently sewn. -/
structure CoreColumns {D s m n C d k w : ℕ} {P : Type*} {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
    {σ : Type*} (F : Fields s m n C d k w σ) (x : σ → Bool) : Prop where
  /-- Original site placement words. -/
  owner : ∀ v, value (x ∘ F.owner (siteID v)) = (F.cells (cell v)).val
  /-- Old source pointers. -/
  src : ∀ e, value (x ∘ F.ptr (.inl (.inl (edgeID e)))) = (F.sites (siteID (N.src e))).val
  /-- Old destination pointers. -/
  dst : ∀ e, value (x ∘ F.ptr (.inl (.inr (edgeID e)))) = (F.sites (siteID (N.dst e))).val
  /-- Cable width register in each occupied row. -/
  edge : ∀ e, value (x ∘ F.edgeWidth (edgeID e)) = N.width e
  /-- Staging width at each site. -/
  stage : ∀ v, value (x ∘ F.auxWidth (siteID v)) = aux v
  /-- No cable lanes in a vacant old row. -/
  edgeHole : ∀ i ∉ Set.range edgeID, value (x ∘ F.edgeWidth i) = 0
  /-- No staging words in an absent site row. -/
  stageHole : ∀ i ∉ Set.range siteID, value (x ∘ F.auxWidth i) = 0

/-- The actual layout underlying `BlockHosts.grouped`, with one free block per
team and site and the union of old and true exterior cables. -/
noncomputable abbrev finalLayout {D : ℕ} (p : Params) {P : Type} {N : Network D P (fun _ => 1)}
    {phys : PublicPort p.R p.processors p.literal p.link ≃ P} (h : BlockHosts N phys p.g) :=
  h.bundle.layout.packExternal (fun _ : FreeBlock p.R p.sites => p.g) h.groupOwner

end Diagonal.ExternalSew.FieldExport

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewFieldFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FieldExport

open Crossing Packing.CellAddressCircuit Packing.CellAddressPhysical VPVNP.VerifierNetwork

/-- Add the sewn-field pins to a true public history frame. The dynamic internal
data is shared, and only two additional constant Boolean gates are needed. -/
noncomputable def withSewnFields {σ γ : Type*} [Fintype σ] [Fintype γ]
    (source : Frame γ σ) : Frame γ (σ ⊕ Bool) := (constants σ).subst source

end Diagonal.ExternalSew.FieldExport

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNormalizedBits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open VPVNP.VerifierNetwork Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m start T : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
variable {W : ℕ → Type} [∀ t, Fintype (W t)] {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)]
variable {w : ℕ → ℕ → ℕ} {good : ∀ t, EnrichedOuter.State S start P bits shape W t → Prop}
variable {deep : S.floor+1+S.drop*T ≤ start} (M : Machine deep good V w)

/-- The true inner count word on the active branch of the public outer epoch. -/
noncomputable def epochBits {n : ℕ} (hn : n<T) (c : Fin (fan S) → Admissible good n) :
    (M.epoch n c).Index → Guess S start w n → Bool :=
  let same : M.epoch n c = (M n hn).choice c := dite_eq_left hn
  ((M n hn).run c).word (M n hn).room ∘ Equiv.cast (congrArg ProfileSum.Index same)

theorem epochBits_injective {n : ℕ} (hn : n<T) (c : Fin (fan S) → Admissible good n) :
    Function.Injective (M.epochBits hn c) := by
  unfold epochBits
  exact ((M n hn).run c).word_injective (M n hn).room |>.comp (Equiv.cast _).injective

variable (bottom : Admissible good 0)

/-- The joint guess assignment in tree order for the actual pack-history index. -/
noncomputable def packBits :
    (n : ℕ) → n ≤ T → (packHistory bottom M.epoch n).Index → Slot (fan S) (Guess S start w) n → Bool
  | 0, _, _, z => z.elim
  | n+1, hn, q, .inl (i,z) => packBits n (Nat.le_of_succ_le hn) (q.1 i) z
  | n+1, hn, q, .inr z => M.epochBits (Nat.lt_of_succ_le hn)
      (fun i => (packHistory bottom M.epoch n).term (q.1 i)) q.2 z

theorem packBits_injective (n : ℕ) (hn : n ≤ T) : Function.Injective (M.packBits bottom n hn) := by
  induction n with
  | zero => intro q q' _; exact Subsingleton.elim (α := PUnit) q q'
  | succ n ih =>
    rintro ⟨c,u⟩ ⟨d,v⟩ eq
    have hc : c = d := funext fun i =>
      ih (Nat.le_of_succ_le hn) (funext fun j => congrFun eq (.inl (i,j)))
    subst d
    have hu := M.epochBits_injective hn (fun i => (packHistory bottom M.epoch n).term (c i))
      (a₁ := u) (a₂ := v) (funext fun j => congrFun eq (.inr j))
    subst v
    rfl

theorem term_cast {A : Type*} {p q : ProfileSum A} (h : p = q) (i : p.Index) :
    q.term (Equiv.cast (congrArg ProfileSum.Index h) i) = p.term i := by cases h; rfl

/-- Checking the native transcript accepts and reconstructs the state of the
same history at every subtree. -/
theorem packBits_correct {X : Type*} [Fintype X] (f : Frame X (W 0)) (x : X → Bool)
    (initial : f.eval x = bottom.val.words) (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom M.epoch n).Index) :
    flag M.steps n hn (repeatLeaf (fan S) f n) x (M.packBits bottom n hn q) = true ∧
    output M.steps n hn (repeatLeaf (fan S) f n) x (M.packBits bottom n hn q) =
      ((packHistory bottom M.epoch n).term q).val.words := by
  induction n with
  | zero => exact ⟨flag_zero M.steps f x _, (output_zero M.steps f x _).trans initial⟩
  | succ n ih =>
    let h := Nat.lt_of_succ_le hn
    let c (i : Fin (fan S)) := (packHistory bottom M.epoch n).term (q.1 i)
    let y (i : Fin (fan S)) := output M.steps n h.le (repeatLeaf (fan S) f n) x (M.packBits bottom n h.le (q.1 i))
    have reps (i) : represents (good := good) n (y i) (c i) := (ih h.le (q.1 i)).2
    have same : M.epoch n c = (M n h).choice c := dite_eq_left h
    let j := Equiv.cast (congrArg ProfileSum.Index same) q.2
    have root := (M.correct.valid n h c y (M.epochBits h c q.2) reps).mpr ⟨j,rfl⟩
    have next := M.correct.next n h c y (M.epochBits h c q.2) j reps rfl
    refine ⟨(flag_succ M.steps n hn _ x _).mpr ⟨fun i => (ih h.le (q.1 i)).1,root⟩,?_⟩
    exact (funext (output_succ M.steps n hn _ x _)).trans
      (next.trans (congrArg (fun a : Admissible good (n+1) => a.val.words) (term_cast same q.2)))

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeBootPinStart
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open PackedHistoryCircuit BorderVNP.Cube CellMacro.Generator JointHeader Routing
open scoped Classical

section Boot

variable {R r t d link inner n w : ℕ} {Edge : Type}
    (gen : Fragment IO) (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w)
    (reg : Fin (R+1) → Bank w) (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (u : Fin (R+1))

variable {gen G pub reg args pin ext u}
variable (B : BootedPinStart gen G pub reg args pin ext u)

/-- Actual ticks spent at entry to the positive evaluation branch. -/
def BootedPinStart.used : ℕ := traceCost B.trace+2

variable {dim box lanes selectors symbols : ℕ}
    (id : TableEntry dim box lanes selectors symbols → ℕ)

variable (gen G pub reg args pin ext u)

end Boot

section Installed

variable {dim box lanes selectors symbols R r w d link n ec a : ℕ}

end Installed

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenDirectoryPublication
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

/-- Install the cell and cable rectangles of the selected frozen geometry in
the arena before computing any of its absolute addresses. -/
def Layout.withNetwork (task : Layout) (cells cables : ℕ) : Layout :=
  {task with cube := {task.cube with cells := cells, cables := cables}}

end RoutingISA.SignedTaskArena

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open TerminalCells FieldExport GridHosts Diagonal.ExternalSew.RowTrace Packing.CellAddressCircuit Packing.SewnField
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {state : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)

local notation3 (prettyPrint := false) "source" => plan.frozenStart G order position σ

variable (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ)

local notation3 (prettyPrint := false) "compiled" => plan.compiled

variable {reserve : ℕ} (widths : ℕ → ℕ)
    (ord : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j))
    (fit : broadcastWidth (fan S) widths T ≤ reserve)

variable {R rTime rPins ell rInner : ℕ} {Wire : Type}
    (actual : Wiring R r rTime rPins ell rInner n Wire) (count : (fan S)^T*copies=R+1)
    {cells k packetWidth : ℕ} (cellNumber : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r n)) (cf : cells ≤ 2^k)
    (hg : 0 < inputBlockWidth r n (Fintype.card (Cube D)) d) (short : inputBlockWidth r n (Fintype.card (Cube D)) d ≤ ell)
    (pw : copies*inputBlockWidth r n (Fintype.card (Cube D)) d < 2^(60*logWidth r n))
    (extend : 60*logWidth r n ≤ packetWidth) (room : 15*(S.publicProgramFactor^T*initialMass (D:=D) n r d copies headerFactor) < 2^(60*logWidth r n))
    (hook : Compiled.HookRoom S T (60*logWidth r n) (initialMass (D:=D) n r d copies headerFactor))
    (q : (packHistory (plan.frozenLeaf G order position W tag sites edges ports table x) plan.compiled.machine.epoch T).Index)

open VPVNP.BurstRAM RoutingISA RoutingISA.Pins RoutingISA.CompactMachine RoutingISA.Evaluator
open ProcessorSlots Packing.CellAddresses Packing.RoutingOutputs Packing.CellAddressPhysical CellMacro.Generator Diagonal DiagonalResidueRAM

variable (template : SignedTaskArena.Layout) (desc : ℕ)

variable {pinCount hTime hInner hw : ℕ} {hwEdge : Type} {gen : Fragment CellMacro.Generator.IO}
    {native : Wiring R r hTime pinCount ell hInner n hwEdge} {pubs : Fin (R+1) → Arg → Word hw}
    {registers : Fin (R+1) → RoutingISA.Bank hw} {args : Fin (R+1) → UnitAddresses}
    {pin : Fin pinCount → Bool} {wire : Exterior R r ell → Bool} {u : Fin (R+1)}
    (node : BootedPinStart gen native pubs registers args pin wire u)

variable (a : StartupArena) (ua : Fin a.teams) (slot : ℕ) (packet : ReferencePacket hw pinCount) (headerBits : List Bool)
    (pf : Pins.ProcessorFields (a.operands ua slot packet).layout) (advice : AdviceLayout)
    (other : Arg → Word hw) (old : Fin 81 → Word hw)
    (origin gap bufferExtent raw team subtotalWidth fresh reserve₀ gates outputs width off stripe : ℕ)
    (guess : Fin (native.pinLayout u (args u).ibase (args u).hbase (args u).starbase).guessWidth → Bool)

set_option maxHeartbeats 3800000
set_option maxRecDepth 9000

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end


