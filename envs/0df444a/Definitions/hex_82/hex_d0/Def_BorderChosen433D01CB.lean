-- Prove2me | Definitions.hex_82.hex_d0.Def_BorderChosen433D01CB
-- name    : BorderChosen433D01CB
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T18:22:17.974476+00:00
-- url     : https://prove2.me/theorems/82d0c8c2-0a01-51e6-a5bd-4e4e928a1080
-- title:
--   Site traversal times and charges for packed banks
-- statement:
--   The definitions provide the endpoint timing, traversal order and packet inputs of a site. The bank charges bound the resources used by the sites, feeders and tiles of a packed layer. Adapted from OpenAI’s Lean development under Apache 2.0.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/PackedBankCharges.lean

import Definitions.hex_d9.hex_4f.Def_BorderChosen433D01CA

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
-- OAI.Computability.BorderVNP.DiagonalExternalFreeGroups
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Packing.Directory Function

variable {R r w link V g : ℕ}

/-- Directory dimensions of the two free fields, with one supplied word per original
team and site and the real processor spacing. -/
def freeDirectory (R r w link V g entries desc : ℕ) : Packing.Directory.Layout :=
  { teams := R+1, processors := r, literal := w, link := link, fields := 2, sites := V,
    block := g, entries := entries, description := desc }

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionSiteAdvice
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine TeamTapeHandoff RoutingISA RoutingISA.Pins

variable {p reg k routines m g R r w a : ℕ} {Q Γ : Type} [Fintype Q]
variable (physical : VPVNP.UniversalMachine.Program)
variable (P : TeamOpcode.Program p reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

/-- Absolute advice-bit offset of an arbitrary physically installed interpreter. -/
noncomputable def adviceOffsetWith (r k reg w n : ℕ) : ℕ :=
  (programPrefix physical).length + cutWidth n + setupWidth (w+1) n + prefixCapacity r k reg w n

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckScoreSum
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckScore

open PackedHistogram ParseBatchLookup ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {I σ : Type*} [Fintype I] [Fintype σ] {w : ℕ}

theorem zeros (k : ℕ) : value (fun _ : Fin k => false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [value] using ih

end PackedDeckScore

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteClockPhases
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TrustedClock

open VPVNP RAMTape BurstRAM

variable {K J Q S : Type}

/-- Predicate on all successor labels of one instruction, for both values of every
choice and all possible symbols read by a pop. -/
def successors (good : Q → Prop) : StackOp K Q → Prop
  | .push _ _ q | .goto q => good q
  | .pop _ f => ∀ b, good (f b)
  | .choose l r => good l ∧ good r
  | .halt _ => True

theorem successor_rename (ports : K → J) (labels : Q → S) (good : S → Prop)
    (op : StackOp K Q) : successors good (op.rename ports labels) ↔ successors (good ∘ labels) op := by
  cases op <;> rfl

theorem all_successors (ports : K → J) (labels : Q → S) {good : S → Prop} (h : ∀ q, good (labels q))
    (op : StackOp K Q) : successors good (op.rename ports labels) := by
  rw [successor_rename]
  cases op <;> simp only [successors,Function.comp_apply] <;> aesop

theorem step_next [DecidableEq K] {C : StackCode K Q} {q s q' t} (step : StackStep C q s q' t)
    {good : Q → Prop} (h : successors good (C q)) : good q' := by
  cases step with
  | push eq => simpa only [eq,successors] using h
  | goto eq => simpa only [eq,successors] using h
  | pop eq =>
    rw [eq] at h
    exact h _

variable {p r k a m g : ℕ} {Γ : Type} (P : TeamOpcode.Program p r k a)
variable (lib : Fin a → Macro Q Γ m g)

/-- Once initialization finishes the processor can visit the loop, final frame,
sorter and terminal states. None of these can enter the frame startup again. -/
def afterStartup : Processor.Label P Q m g → Prop
  | .block (.startup _ _) => False
  | .block _ | .close _ _ | .sort _ _ | .reject => True
  | _ => False

theorem step_lift_row {K J Q R : Type} [DecidableEq K] [DecidableEq J] {src : StackCode K Q}
    {target : StackCode J R} {q s q' s'} (step : StackStep src q s q' s') (ports : K → J)
    (inj : Function.Injective ports) (label : Q → R) (outer : Stacks J)
    (row : target (label q) = (src q).rename ports label) :
    StackStep target (label q) (installStacks ports outer s) (label q') (installStacks ports outer s') := by
  cases step with
  | push eq =>
    rw [eq,StackOp.rename] at row
    simpa only [installStacks_at inj,installStacks_update inj] using
      (StackStep.push (s := installStacks ports outer s) row)
  | pop eq =>
    rw [eq,StackOp.rename] at row
    simpa only [Function.comp_apply,installStacks_at inj,installStacks_update inj] using
      (StackStep.pop (s := installStacks ports outer s) row)
  | goto eq => exact .goto (row.trans (by simp [eq]))

end TeamSite.TrustedClock

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyCubeSuffix
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCubeSuffix

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM
open DiagonalTallyPacketEmit (written written_before written_at written_step)

/-- Read the old count and public addresses, prepare the suffix cursor and directory
addresses, and compute the final count. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,.constant 3 3,.constant 4 5,
  readFrame 5 62 63 35,readFrame 6 62 63 46,readFrame 7 62 63 44,readFrame 8 62 63 71,
  readFrame 9 62 63 81,readFrame 10 62 63 95,.publicWord 11 0,.constant 12 82,
  .binary .add 11 11 12,.binary .add 12 11 1,.binary .mul 13 4 5,.binary .add 13 7 13,
  .copy 14 6,.binary .add 15 5 6,.copy 16 0]

/-- Write the five words for a single vertex, including a dynamic ID pointer and
the directory word serving as a one-element vector of literal-bit addresses. -/
def step : Code := .block [.binary .mul 19 4 16,.binary .add 20 13 19,.binary .add 18 8 16,
  .store 20 10,.binary .add 20 20 1,.store 20 18,.binary .add 20 20 1,.store 20 11,
  .binary .add 20 20 1,.store 20 12,.binary .add 20 20 1,.store 20 9,.binary .add 16 16 1]

/-- Write every cube operand and install the total cell-plus-cube record count. -/
def appendCubeOperands : Code := .block [setup,.whileLt 16 14 step,writeFrame 15 62 63 35]

variable {w : ℕ}

end DiagonalTallyCubeSuffix

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteEndpointTimes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff TeamSiteConsistency

variable {w p r k a teams : ℕ}

/-- The final elapsed word stores the total charge of the concatenated native path. -/
theorem EndpointRows.last_elapsed {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {first final : Frame w r}
    {rows : List (List (TeamRAM.Event w))} {out : List (Frame w r)}
    (checked : EndpointRows P pub lib H limit cap first rows out) (last : out.getLast? = some final) :
    final.elapsed.val = first.elapsed.val + cost rows.flatten := by
  induction rows generalizing first out with
  | nil =>
    have eq : out = [] := checked
    simp [eq] at last
  | cons es rest ih =>
    cases out with
    | nil => simp at last
    | cons next fs =>
      have here := checked.1.elapsed_cost.1
      cases fs with
      | nil =>
        have e : next = final := by simpa using last
        subst final
        cases rest with
        | nil => simpa [cost] using here
        | cons => exact False.elim checked.2
      | cons f fs =>
        have hz := ih checked.2 (by simpa only [List.getLast?_cons_cons] using last)
        simp [hz,here,cost,Nat.add_assoc]

/-- Testing only the actual final halt bit recovers the complete canonical final frame
and exact total time when the initial public timestamp is zero. -/
theorem EndpointRows.final_frame {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {first final : Frame w r}
    {rows : List (List (TeamRAM.Event w))} {out : List (Frame w r)}
    (checked : EndpointRows P pub lib H limit cap first rows out) (zero : first.elapsed = 0)
    (last : out.getLast? = some final) (halt : final.halted = true) :
    out.getLast? = some (.accepted (packed w (cost rows.flatten))) := by
  have he := checked.last_elapsed last
  rw [zero,Fin.val_zero,Nat.zero_add] at he
  cases final with
  | live => contradiction
  | accepted t =>
    change t.val = cost rows.flatten at he
    have word : t = packed w (cost rows.flatten) := by
      apply Fin.ext
      rw [packed_val (he ▸ t.isLt),he]
    exact word ▸ last

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteTimedBoundary
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP BurstRAM RAMTape TeamPrivateFragment
variable {p reg k routines m g : ℕ} {Q Γ : Type}
local notation "Bank" => Stacks (TeamClocked.Port (Layout.Port reg k ((m+1)*g)))

/-- The only additional state needed when a real burst has placed its probe values on
the usual private input stack. The private-template stack is the output of the trusted
site initialization and the three extra scratch stacks start empty. -/
def MeterReady (b : Bank) (N : ℕ) : Prop :=
  b (.tally .fuel) = List.replicate N true ∧ b (.reader .tmp) = [] ∧
    b (.reader .input) = [] ∧ b (.reader .size) = []

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionReferencePacket
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins

variable {w d : ℕ}

/-- Number of packed bits preceding the reference index. -/
def ReferencePacket.offset (p : ReferencePacket w d) : ℕ := w * (p.entry.length+81)

/-- The entry data and extension words precede the unmodified reference-index bits. -/
def ReferencePacket.bits (p : ReferencePacket w d) : List Bool :=
  (p.entry ++ List.ofFn p.extension).flatMap wordBits ++ List.ofFn p.reference

variable {pc reg k routines m g R r a : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

/-- Pin one real literal bit per processor to the corresponding packet position.
Outside the packet the designated position is canonically zero. -/
def SiteData.withPacket (pack : Fin (R+1) → ReferencePacket w d) : SiteData R r reg k w a :=
  { S with advice := fun u j => (pack u).bits[j.val]?.getD false }

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACompactFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactFrame

open VPVNP.BurstRAM ExactQuantumFactoring

theorem frame_length (bs : List Bool) :
    (frameBits bs).length = 2 * bs.length + 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [frameBits, CellMacro.FieldDecoder.frame] at ih ⊢; omega

end RoutingISA.CompactFrame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedPacketRowModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA Physical Physical.Owned Physical.VertexIndex VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

/-- Inputs of the native callback along one strict symbol row. All per-packet fields refer to
the globally indexed physical packet. -/
structure PacketRowData (n d blocks b h K s : ℕ) where
  /-- Grouping coordinate. -/
  axis : Fin (n+1)
  /-- Increasing symbol pair of this row. -/
  pair : Symbols d
  /-- Whether this team is at the upper group. -/
  high : Bool
  /-- Absolute packet-bank base. -/
  base : ℕ
  /-- Packet-bank stride. -/
  stride : ℕ
  /-- Next incoming selector bit address at row entry. -/
  selector : ℕ
  /-- Next incoming crossing bit address at row entry. -/
  crossing : ℕ
  /-- Common selection encoded in the public routed prefix. -/
  select : Packet n d blocks → Selector n K h
  /-- Assigned physical demand words. -/
  demand : Packet n d blocks → Ends n → Fin (h*b) → Bool
  /-- Assigned physical supply words at the selected edge widths. -/
  supply : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool

namespace PacketRowData

variable {n d blocks b h K s w : ℕ} (D : PacketRowData n d blocks b h K s)

end PacketRowData

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicEndpointSemantics
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints

open Crossing Packing.Names ParseBatchSort
open scoped Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {S E k w : ℕ} (site : N.Site ↪ Fin S) (rows : N.Edge ↪ Fin E) (dummy : Fin E → N.Site)
variable {B : Type*}

theorem storedSite_occupied (e : N.Edge) (side : Bool) :
    storedSite N site rows dummy (rows e) side = site (if side then N.src e else N.dst e) := by
  cases side
  · exact congrArg site (dst_slot N rows dummy e)
  · exact congrArg site (src_slot N rows dummy e)

variable [Fintype B]

variable {x : Inputs B S E k w → Bool}

end Shortening.PublicEndpoints

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep PublicEndpoints
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable {nSites nEdges nSeeds k w : ℕ} {B : Type*} [Fintype B]
variable (oldSite : p.layout.Site ↪ Fin nSites) (oldEdge : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)

variable (fit : siteCapacity e nSites nSeeds ≤ 2^k)
variable {x : Inputs B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) k w → Bool}
variable (h : Represents (output e p bin perm positive first q).layout
  (siteRows e p oldSite seed) (edgeRows e p bin perm oldEdge seed) dummy x)

include h

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryTableReservation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryFrameEncoding.Table

open VPVNP BooleanTranscript VPVNP.BurstRAM DiagonalResidueRAM
open VPVNP.Ref (read_reindex)

variable {σ : Type*} {o b n : ℕ}

def appendFalse (p : BooleanTranscript.Program σ n) : (extra : ℕ) → BooleanTranscript.Program σ (n+extra)
  | 0 => p
  | k+1 => (appendFalse p k).snoc (.and (.const false) (.const false))

/-- Pad only the physical AND/NOT table. The selected references keep their
original numerical gate indices. -/
def reserve (t : Table σ o b) (ceiling : ℕ) : Table σ o b :=
  let extra := ceiling-t.size
  ⟨t.size+extra,appendFalse t.program extra,t.valid.reindex (Fin.castAdd extra),
    fun i j => (t.bit i j).reindex (Fin.castAdd extra)⟩

end GeometryFrameEncoding.Table

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamContractionSpelling
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP RAMTape TeamSiteConsistency TeamContraction.Wires TeamSite TeamSiteEvents
open scoped BigOperators Classical

variable {R teams t d link inner n p regs pub a e w m g : ℕ} {Q Γ : Type}
variable {P : TeamOpcode.Program p regs pub a} {lib : Fin a → Macro Q Γ m g}
variable {G : Wiring R teams t d link inner n (Edge teams regs w e (w+1))}
variable {pin : Fin d → Bool} {ext : Exterior R teams link → Bool} {team : Fin (R+1)}

/-- Exactly the histories without an absorbed zero in any real processor have nonzero weight. -/
theorem rawWeight_ne_zero_iff (z : RawHistory teams regs w e) :
    z.weight ≠ 0 ↔ ∀ j, (chunkSign (some false) (z.blocks j)).isSome = true := by
  rw [rawWeight_prod,Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, forall_const]
  apply forall_congr'
  intro j
  cases chunkSign (some false) (z.blocks j) with
  | none => decide
  | some b => cases b <;> decide

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteTraversalSort
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteTraversal

open VPVNP RAMTape TeamTapeHandoff TeamContraction.Wires TeamSiteConsistency TeamTapeSorting
open TeamSite TeamTapeInputRoute.Verify TeamEventRecords
open BurstRAM (Word)
open RAMSerialization (WordRecord)
open TeamRAM (Event)

variable {w r k e d W p pub a m g : ℕ} {Q Γ : Type}

theorem valid_same (hw : 2 ≤ W) (hc : 2^d*2^e < 2^W) (f : Fields d e W)
    (v : Word d) (xs ys : Word d → List (WordRecord W)) (eq : xs v = ys v) :
    valid hw hc f (rowInput e xs) v ↔ valid hw hc f (rowInput e ys) v := by
  have blocks : RAMSort.block (2+e) v.val (wire (rowInput e xs)) =
      RAMSort.block (2+e) v.val (wire (rowInput e ys)) := by
    funext i
    simp [RAMSort.block, wire, rowInput, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt i.isLt,
      Nat.mul_comm v.val, Nat.mod_eq_of_lt i.isLt, v.isLt,eq]
  simp only [valid,blocks]

/-- The local memory post-pass and the complete physical sorting array agree exactly
on this owner's data. The time equality follows by counting charges along the shared
predecessor frames. -/
theorem sorted_iff_global (hw : 2 ≤ w+1) (hc : 2^(Nat.clog 2 r)*2^e < 2^(w+1))
    (input : Fin r → List Bool) (links : Edge r k w e (w+1) → Bool) (blocks : Fin r → List (Event w))
    (j : Fin r) (f : Frame w k) (elapsed : f.elapsed.val+1 = 1+blockOffset blocks j) :
    sorted hw hc input links j f (blocks j) ↔
      ownerValid hw hc (edgeEquiv links).2 (array e input blocks) (primary j) (secondary j) := by
  let slots := TeamTapeInputEmit.records (w+1) (TeamTapeInputEmit.rowStart input j) (input j) ++
    TeamEventRecords.historySlots (f.elapsed.val+1) (blocks j)
  let xs (v : Word (Nat.clog 2 r)) := if v = primary j then slots else []
  let ys := padRows (realRows input blocks)
  have main : xs (primary j) = ys (primary j) := by
    simp [xs,slots,ys,padRows,realRows,primary,elapsed]
  have other (u : Word (Nat.clog 2 r)) (hu : secondary j = some u) : xs u = ys u := by
    unfold secondary at hu
    split at hu <;> try contradiction
    cases hu
    have notReal : ¬ j.val+r < r := by omega
    have neq : (⟨j.val+r,by assumption⟩ : Word (Nat.clog 2 r)) ≠ primary j := by
      intro h
      have hh := congrArg Fin.val h
      change j.val+r = j.val at hh
      have := j.isLt
      omega
    simp [xs,ys,padRows,notReal,neq]
  change (valid hw hc _ (rowInput e xs) _ ∧ ∀ u, secondary j = some u → valid hw hc _ (rowInput e xs) u) ↔
    valid hw hc _ (rowInput e ys) _ ∧ ∀ u, secondary j = some u → valid hw hc _ (rowInput e ys) u
  apply and_congr (valid_same hw hc _ _ _ _ main)
  exact forall_congr' fun u => imp_congr_right fun hu => valid_same hw hc _ _ _ _ (other u hu)

end TeamSiteTraversal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeBudgetValue
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction Pins
open scoped BigOperators Classical

variable {w : ℕ}

/-- Returning native histories satisfying all three paper resource cutoffs on the current RAM image. -/
abbrev BoundedReturns (c : Code) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (ticks burst clock : ℕ) := {p : Returns c pub mac s m // Within ticks burst clock p.val.1}

/-- On any actual RAM image, the exact chronological choice blocks uniquely identify
every bounded return, including its final registers and memory. -/
instance finiteBoundedReturns (c : Code) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (ticks burst clock : ℕ) : Finite (BoundedReturns c pub mac s m ticks burst clock) := by
  let := OAI.Computability.BorderVNP.TeamContraction.tapesFinite ticks clock
  let key (x : BoundedReturns c pub mac s m ticks burst clock) : OAI.Computability.BorderVNP.TeamContraction.Tapes ticks clock :=
    ⟨x.val.val.1.map TeamRAM.Event.choices, by
      constructor
      · rw [List.length_map]
        have h := x.property.cost
        rw [RAMBuckets.cost_eq_length_add_probes] at h
        omega
      · intro b hb
        obtain ⟨e,he,rfl⟩ := List.mem_map.mp hb
        exact x.property.choices e he⟩
  apply Finite.of_injective key
  intro a b he
  have tapes : a.val.val.1.map TeamRAM.Event.choices = b.val.val.1.map TeamRAM.Event.choices := congrArg Subtype.val he
  have hr := a.val.property.execute
  rw [tapes,b.val.property.execute] at hr
  have same := (Option.some.inj hr).symm
  obtain ⟨_,ht,hm⟩ := a.val.property.eq_of_shared_events b.val.property (congrArg (· ++ []) same)
  exact Subtype.ext (Subtype.ext (Prod.ext same (Prod.ext ht hm)))

/-- Actual signed continuation value at a specified tick, burst and private-choice cutoff. -/
noncomputable def boundedValue (c : Code) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (ticks burst clock : ℕ) : ℤ :=
  letI := Fintype.ofFinite (BoundedReturns c pub mac s m ticks burst clock)
  ∑ p : BoundedReturns c pub mac s m ticks burst clock, pathWeight p.val.val.1

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPacket
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket

open Word CellSparse ParseBatchSort VPVNP.VerifierNetwork

variable {I : Type*} (x : I → ℕ)

/-- The arithmetic word list serializes exactly one real typed packet record. -/
theorem RecordCode.words_eval (r : RecordCode I) :
    r.words.map (WidthExpr.eval x) = Packet.record (r.read x) := by
  cases r with
  | zero | equal | box => rfl
  | profile n s w h rs =>
    simp only [words,read,Packet.record,Packet.vector,Packet.fieldList,List.map_append,
      List.map_cons,List.map_nil,WidthExpr.eval,List.length_map,List.map_flatMap,List.flatMap_map]
    congr 2

/-- Executing the flat tape gives the exact record-count word and payload of the typed packet. -/
theorem tape_eval (rows : List (RecordCode I)) :
    (tape rows).map (WidthExpr.eval x) = Packet.fieldList Packet.record (rows.map (RecordCode.read x)) := by
  simp only [tape,Packet.fieldList,List.map_cons,List.length_map,List.map_flatMap,List.flatMap_map,
    WidthExpr.eval]
  congr 1
  apply List.flatMap_congr
  intro r _
  exact r.words_eval x

variable [Fintype I]

end Packing.BankPacket

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionJointRate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM ResidueRates Diagonal Filter

/-- Number of new broadcast bits for the mode and all teams' rectangular count vectors. -/
def subtotalPrefix (teams : ℕ) (x : ReaderSizes) := 1+teams*((x.h+x.labels)*x.tally)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeSiteMacro
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open VPVNP.BurstRAM CellMacro.Generator CellDispatch TeamPrivateTape

/-- Finite control of the private machine running the fixed compact cell generator. -/
abbrev SiteControl (gen : Fragment IO) := CellMacro.StackTape.Control (Label (frontend gen)) (tapeCount gen)

/-- The literal finite-alphabet, multitape private routine in the format consumed
by the signed universal processor. Its architecture does not depend on input length. -/
noncomputable def siteMacro (gen : Fragment IO) :
    TeamSite.Macro (SiteControl gen) (Option Bool) (tapeCount gen) PrivateCell.symbolWidth where
  alphabet := PrivateCell.alphabet
  digit := some
  inputTape := tapePorts gen (.inl .env)
  table := tapeTable gen
  start := entry gen

/-- In the signed evaluator only routine zero is fetched. All eight physical routine
slots may therefore contain the same fixed finite machine. -/
noncomputable def siteLibrary (gen : Fragment IO) :
    Fin 8 → TeamSite.Macro (SiteControl gen) (Option Bool) (tapeCount gen) PrivateCell.symbolWidth := fun _ => siteMacro gen

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochNeighbors
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Cover Shortening Crossing Finset
open scoped Classical

variable {I T B : Type*} [Fintype I] [Group T] [Fintype T] [Fintype B]

omit [Fintype T] in
/-- The number of eligible donor addresses is uniform in the output tile. -/
theorem donorNeighbors_card (moves : Finset T) (o : T) :
    (donorNeighbors (B := B) moves o).card ≤ moves.card * Fintype.card B := by
  rw [donorNeighbors, card_product, card_univ]
  exact Nat.mul_le_mul_right _ card_image_le

omit [Fintype T] in
/-- A local move puts the donor in the destination's bounded list. -/
theorem mem_donorNeighbors (moves : Finset T) {m : T} (hm : m ∈ moves) {a : T × B} {o : T}
    (ho : o = a.1*m) : a ∈ donorNeighbors moves o :=
  mem_product.mpr ⟨mem_image.mpr ⟨m,hm,by rw [ho,mul_inv_cancel_right]⟩,mem_univ _⟩

/-- Each donor can enter at most one output tile per move. -/
theorem donorNeighbors_fanOut (moves : Finset T) (a : T × B) :
    (univ.filter fun o => a ∈ donorNeighbors moves o).card ≤ moves.card := by
  apply (card_le_card (t := moves.image (fun m => a.1*m)) ?_).trans card_image_le
  intro o ho
  obtain ⟨m,hm,ha⟩ := mem_image.mp (mem_product.mp (mem_filter.mp ho).2).1
  exact mem_image.mpr ⟨m,hm,by rw [← ha,inv_mul_cancel_right]⟩

variable {d : ℕ}

/-- A single multiplicity bound works for the tile names of all nearby point
pairs in every cover, including product directions with zero components. -/
theorem exists_local_deck_moves (ρ : ℝ) :
    ∃ M : ℕ, ∀ d, ∃ moves : Finset (I → Deck (d+1)), moves.card ≤ M ∧
      ∀ x y : SurfaceHost I (d+1), dist x y ≤ ρ →
        ∃ m ∈ moves, productTileName d y = productTileName d x * m := by
  classical
  obtain ⟨_,base,_,_,h⟩ := finite_rounding_moves ρ
  refine ⟨base.card ^ Fintype.card I, ?_⟩
  intro d
  let project (f : I → ↥base) (i : I) : Deck (d+1) := ((f i).val : Deck (d+1))
  let moves := univ.image project
  refine ⟨moves,?_,?_⟩
  · exact card_image_le.trans (by simp)
  · intro x y hxy
    choose m hm he using fun i => h d (x i) (y i) ((PiLp.dist_apply_le x y i).trans hxy)
    let f (i : I) : ↥base := ⟨m i,hm i⟩
    exact ⟨project f,mem_image_of_mem _ (mem_univ f),funext he⟩

variable {D : ℕ}

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketFinishCount
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM

/-- Count the framed words by doubling the quotient of the payload length and comparing
the remainder with its complement. The full framed bit length need never fit in a register. -/
def countBurst : Code := .block [.constant 1 1, .binary .div 15 4 2, .binary .mod 16 4 2,
  .binary .sub 17 2 16, .binary .add 15 15 15, .binary .add 15 15 1,
  .ifLt 16 17 .nop (.binary .add 15 15 1)]

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketEncodeModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacketEncode

open RationalHitting.StackLanguage

/-- Sparse bitstream consumed by the generator's record scanner. -/
def packet (words : List ℕ) : List Bool := CellMacro.Generator.records (words.map Nat.bits)

/-- An enclosing self-delimiting field inserts a zero before every payload bit. -/
def tags (enclosed : Bool) (bs : List Bool) : List Bool :=
  if enclosed then pairWord bs else bs

@[simp] theorem tags_nil (enclosed : Bool) : tags enclosed [] = [] := by cases enclosed <;> rfl

@[simp] theorem tags_append (enclosed : Bool) (xs ys : List Bool) :
    tags enclosed (xs ++ ys) = tags enclosed xs ++ tags enclosed ys := by cases enclosed <;> simp [tags]

/-- The source, temporary quotient and remainder, and destination cursors are the only
registers changed after the constants have been initialized. -/
def Fixed (start finish : Reg → ℕ) : Prop :=
  ∀ j, j ≠ 14 → j ≠ 16 → j ≠ 17 → j ≠ 20 → finish j = start j

/-- Emit one bit into the unpacked scratch interval, optionally prefixing a zero tag. -/
def emit (enclosed : Bool) (r : Reg) : Code :=
  let write (v : Reg) : Code := .seq (.store 20 v) (.binary .add 20 20 1)
  if enclosed then .seq (write 0) (write r) else write r

/-- One native binary division and two writes of a tagged little-endian digit. -/
def digit (enclosed : Bool) : Code := .seq (.block [.binary .mod 17 16 18, .binary .div 16 16 18])
  (.seq (emit enclosed 0) (emit enclosed 17))

/-- Consume one source word and surround its tagged digits with the generator's two markers. -/
def record (enclosed : Bool) : Code :=
  .seq (.block [.load 16 14, .binary .add 14 14 1]) (.seq (emit enclosed 1)
    (.seq (.whileLt 0 16 (digit enclosed)) (emit enclosed 1)))

/-- Stream the entire source interval using a fixed finite instruction sequence. -/
def encoder (enclosed : Bool) : Code := .whileLt 14 15 (record enclosed)

end RoutingISA.CellPacketEncode

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketChunk
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open CellPacketEncode

/-- One compact packet source and its mathematical interpretation. The public directory
contains `descriptor`, which omits the private body and its length. -/
inductive Chunk
  | words (base : ℕ) (xs : List ℕ)
  | box (base headerWidth : ℕ) (payload : List Bool)

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketSources
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Source

open BorderVNP.RoutingISA.CellPacket
open BorderVNP.RoutingISA.CellPacketEncode (packet)
open BorderVNP.CellMacro.Generator (records records_append)

/-- All relative wire numbers and tables in one original site, including the factor count. -/
def boxBody (fs : List Factor) : List Bool := packet (fieldList factor fs)

/-- Public blocks include shape words, profile records and any fixed crossing boxes.
An original bottom box is named only by its private-delivery key. -/
inductive Part (Site : Type) where
  | publicWords (xs : List ℕ)
  | original (site : Site)

/-- Words specified by geometry, excluding the contents of original site boxes. -/
def Part.publicBuffer {Site : Type} : Part Site → List ℕ
  | .publicWords xs => xs
  | .original _ => []

/-- Native chunks in final stream order. Only public groups consume addresses from the
public word buffer. Every original box descriptor uses the common header width. -/
def chunks {Site : Type} (slot : Site → ℕ) (width : ℕ) (fs : Site → List Factor) :
    ℕ → List (Part Site) → List Chunk
  | _, [] => []
  | a, .publicWords xs :: ps => .words a xs :: chunks slot width fs (a + xs.length) ps
  | a, .original j :: ps => .box (slot j) width (boxBody (fs j)) :: chunks slot width fs a ps

/-- A box ordinal denotes either a fixed public crossing box or an original site box. -/
abbrev Box (Site : Type) := List Factor ⊕ Site

/-- Public words for a fixed box, or one opaque slice for an original site. -/
def boxPart {Site : Type} : Box Site → Part Site
  | .inl fs => .publicWords (fieldList factor fs)
  | .inr j => .original j

/-- The cell's canonical ordered chunk schedule. Box IDs in `rows` refer to indices
in `boxes`, independently of the processor or source-slot numbering. -/
def plan {Site : Type} (privateWires : ℕ) (boxes : List (Box Site)) (rows : List Record)
    (reports : List (List ℕ)) : List (Part Site) :=
  .publicWords [privateWires,boxes.length] :: boxes.map boxPart ++
    [.publicWords (fieldList record rows ++ fieldList vector reports)]

end CellSparse.Packet.Source

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketLoad
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM CellPacketEncode

/-- Read kind, source and length from consecutive table cells. The source end in register
15 is computed from the count; for a private box this is the end of the length header. -/
def loadChunk : Code := .block [
  .load 10 2, .binary .add 2 2 1, .load 14 2, .binary .add 2 2 1,
  .load 15 2, .binary .add 2 2 1, .binary .add 15 14 15]

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketCopy
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacketCopy

open VPVNP.BurstRAM CellPacketEncode

/-- Load and advance the input cursor, then write one raw or zero-prefixed bit. -/
def step (framed : Bool) : Code :=
  .seq (.block [.load 16 14, .binary .add 14 14 1]) (emit framed 16)

/-- Scan the half-open interval in registers 14 and 15. -/
def copy (framed : Bool) : Code := .whileLt 14 15 (step framed)

/-- End marker for an opaque field, emitted at the same cursor as its data. -/
def appendOne : Code := emit false 1

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

end RoutingISA.CellPacketCopy

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderInstallBoot
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM TeamContraction.JointHeader TeamContraction.ProcessorSlots

/-- The full packet bank and its end sentinel lie beyond both square row
arrays and the directional totals. -/
def bankStop (l : Inputs) (n bankWidth : ℕ) : ℕ :=
  l.packetBase + (l.d*l.d)^(n+1)*2*l.blocks*bankWidth

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzSubdivision
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Set Matrix UpperHalfPlane BorderVNP.Epoch

variable {I : Type*} [Fintype I]

/-- A level-independent integral carry from the start address to a slot of a catalogued hop. -/
noncomputable def hopCarry {L h : ℝ} (t : Hop I L h) (f : ℝ) : I → gamma 1 :=
  fun i => (Frame.toBaseTile ((hopPosition t f) i))⁻¹

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankCharges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCharges

open Crossing Crossing.Profile.Cell Shortening Shortening.CombiningStep Shortening.SeedIntervals
  Shortening.StaticRows Finset
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Bits of the actual padded origin/terminal assignment, or all allocated bits
and private factor visits of a repeated paid-term site. -/
noncomputable def volume (j : ℕ) (h : Fin e.count → ℕ) : TemplateSite e → ℕ
  | .inl _ => Fintype.card (Fin D × Bool) * (originLayout (Fin D × Bool) j e.count).stride
  | .inr (.inl _) => Fintype.card (Unit ⊕ Unit ⊕ Fin e.count) * (terminalLayout j m h).stride
  | .inr (.inr ⟨i,v⟩) => h i * (1 + 2*PaidBox.arity e i v)

theorem sparse_le (v : TemplateSite e) : sparse e v ≤ bound e :=
  (single_le_sum (fun z _ => Nat.zero_le (sparse e z)) (mem_univ v)).trans (Nat.le_add_right _ _)

theorem multiplier_le (v : TemplateSite e) : multiplier e v ≤ bound e :=
  (single_le_sum (fun z _ => Nat.zero_le (multiplier e z)) (mem_univ v)).trans (Nat.le_add_left _ _)

/-- Physical cost summed at just one end of each incident cable. -/
noncomputable def endAt {E V : Type*} [Fintype E] (w : E → ℕ) (endSite : E → V) (v : V) :=
  ∑ z, if endSite z = v then w z else 0

theorem endAt_sum {E V : Type*} [Fintype E] [Fintype V] (w : E → ℕ)
    (endSite : E → V) (test : V → Prop) :
    testedWidth (endAt w endSite) test = testedWidth w (fun z => test (endSite z)) := by
  unfold testedWidth endAt
  calc
    _ = ∑ v, ∑ z, if endSite z = v then (if test v then w z else 0) else 0 := by
      apply sum_congr rfl
      intro v _
      by_cases h : test v <;> simp [h]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      simp

theorem tested_add {E : Type*} [Fintype E] (f g : E → ℕ) (p : E → Prop) :
    testedWidth (fun x => f x + g x) p = testedWidth f p + testedWidth g p := by
  unfold testedWidth
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases h : p x <;> simp [h]

theorem tested_mul {E : Type*} [Fintype E] (c : ℕ) (f : E → ℕ) (p : E → Prop) :
    testedWidth (fun x => c * f x) p = c * testedWidth f p := by
  unfold testedWidth
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases h : p x <;> simp [h]

theorem sub_sum {I E : Type*} [Fintype I] [Fintype E] (f : I ↪ E) (w : E → ℕ) :
    ∑ i, w (f i) ≤ ∑ z, w z := by
  rw [← sum_map univ f w]
  exact sum_le_sum_of_subset (subset_univ _)

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
  {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

noncomputable abbrev L := (output e p bin perm positive first q).layout
noncomputable abbrev matched := blocks p.layout bin perm m

/-- Physical charge of the newly emitted sites alone. All variable hook ranges
and any retained input directories may be charged separately. -/
noncomputable def charge (ex : Bool) : (L e p bin perm positive first q).Site → ℕ
  | .inl _ => 0
  | .inr ⟨a,v⟩ => sparse e v + if ex then volume e (matched (m := m) p bin perm a) (q a).val v else 0

omit [Fintype P] in
theorem spoke_le (a : A) (u : Fin D × Bool) :
    let G := L e p bin perm positive first q
    matched (m := m) p bin perm a * Nat.clog 2 e.count ≤ endAt (fun z => recordCost true (G.width z))
      G.src (.inr ⟨a,.inl ()⟩) ∧
    matched (m := m) p bin perm a * Nat.clog 2 e.count ≤ endAt (fun z => recordCost true (G.width z))
      G.dst (.inr ⟨a,.inr (.inl u)⟩) := by
  let G := L e p bin perm positive first q
  let z : G.Edge := .inr (.inr ⟨a,.inl u⟩)
  have atEnd (get : G.Edge → G.Site) : G.width z ≤ endAt (fun z => recordCost true (G.width z)) get (get z) := by
    have h := single_le_sum (fun x _ => Nat.zero_le
      (if get x = get z then recordCost true (G.width x) else 0)) (mem_univ z)
    exact (Nat.le_add_left _ 1).trans (by simpa only [endAt,ite_true,recordCost] using h)
  exact ⟨atEnd G.src,atEnd G.dst⟩

omit [Fintype P] in
theorem feeders_le (a : A) (u : Fin D × Bool) :
    let G := L e p bin perm positive first q
    matched (m := m) p bin perm a * m ≤ endAt (fun z => recordCost true (G.width z))
      G.src (.inr ⟨a,.inr (.inl u)⟩) := by
  let G := L e p bin perm positive first q
  let v : G.Site := .inr ⟨a,.inr (.inl u)⟩
  let f : Fin e.count ↪ G.Edge := ⟨fun i => .inr (.inr ⟨a,.inr (.inl (i,u))⟩), by
    intro i k h
    have hk := congrArg (fun z : G.Edge => match z with
      | .inr (.inr ⟨_,.inr (.inl (t,_))⟩) => some t | _ => none) h
    exact Option.some.inj hk⟩
  let cost (z : G.Edge) := if G.src z = v then recordCost true (G.width z) else 0
  have hval (i : Fin e.count) : (q a).val i * m ≤ cost (f i) := by
    change _ ≤ if v = v then 1 + (q a).val i * m else 0
    simp
  rw [← profileCounts_total e (matched (m := m) p bin perm) q a, sum_mul]
  exact (sum_le_sum (s := univ) fun i _ => hval i).trans (sub_sum f cost)

omit [Fintype P] in
theorem volume_le (a : A) (v : TemplateSite e) :
    let G := L e p bin perm positive first q
    let u : G.Site := .inr ⟨a,v⟩
    volume e (matched (m := m) p bin perm a) (q a).val v ≤ bound e *
      (bankUses e (matched (m := m) p bin perm a) (q a).val v +
        endAt (fun z => recordCost true (G.width z)) G.src u +
        endAt (fun z => recordCost true (G.width z)) G.dst u) := by
  dsimp only
  let G := L e p bin perm positive first q
  let j := matched (m := m) p bin perm a
  let C := bound e
  rcases v with o | u | ⟨i,v⟩
  · cases o
    have hs := (spoke_le e p bin perm positive first q a first).1
    have hc := multiplier_le e (.inl ())
    rw [volume, originStride, ← Nat.mul_assoc (Fintype.card (Fin D × Bool)) (Fintype.card (Fin D × Bool))]
    apply Nat.mul_le_mul hc
    apply hs.trans
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  · let R := Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)
    let s := endAt (fun z => recordCost true (G.width z)) G.src (.inr ⟨a,.inr (.inl u)⟩)
    let d := endAt (fun z => recordCost true (G.width z)) G.dst (.inr ⟨a,.inr (.inl u)⟩)
    have hs : j*m ≤ s := feeders_le e p bin perm positive first q a u
    have hd : j*Nat.clog 2 e.count ≤ d := (spoke_le e p bin perm positive first q a u).2
    have hc : 2*R ≤ C := multiplier_le e (.inr (.inl u))
    change R * (terminalLayout j m (q a).val).stride ≤ C*(0+s+d)
    rw [terminalStride _ _ _ (profileCounts_total e _ q a), zero_add]
    have hslots : j*(Nat.clog 2 e.count + 2*m) ≤ 2*(s+d) := by
      rw [Nat.mul_add, Nat.mul_left_comm j 2]
      omega
    exact (Nat.mul_le_mul_left R hslots).trans
      ((by rw [← Nat.mul_assoc, Nat.mul_comm R 2] : R*(2*(s+d)) = (2*R)*(s+d)).le.trans
        (Nat.mul_le_mul_right _ hc))
  · have hc := multiplier_le e (.inr (.inr ⟨i,v⟩))
    rw [volume,Nat.mul_comm ((q a).val i)]
    exact Nat.mul_le_mul hc (by dsimp only [bankUses]; omega)

/-- For any tile test, the actual new record and bit budgets are bounded by a fixed
multiple of the corresponding physical local record count of the sewn output.
The expanded mode charges every box visit and its two allocated bit regions. -/
theorem tile_le (ex : Bool) (prior payload : p.layout.Site → ℕ)
    (test : (L e p bin perm positive first q).Site → Prop) :
    let G := L e p bin perm positive first q
    let hist := Sum.elim prior (fun _ => 0)
    let pay := Sum.elim payload (fun z => bankUses e (matched (m := m) p bin perm z.1) (q z.1).val z.2)
    testedWidth (charge e p bin perm positive first q ex) test ≤ bound e * localRecords G ex hist pay test := by
  let G := L e p bin perm positive first q
  let hist : G.Site → ℕ := Sum.elim prior (fun _ => 0)
  let pay : G.Site → ℕ := Sum.elim payload (fun z => bankUses e (matched (m := m) p bin perm z.1) (q z.1).val z.2)
  let boxes (v : G.Site) := boxCost ex (hist v) (pay v)
  let wc (z : G.Edge) := recordCost ex (G.width z)
  let mass (v : G.Site) := boxes v + endAt wc G.src v + endAt wc G.dst v
  have h (v : SiteShape e p A) : charge e p bin perm positive first q ex v ≤ bound e * mass v := by
    rcases v with old | ⟨a,v⟩
    · exact Nat.zero_le _
    · cases ex with
      | false =>
        simp only [charge, Bool.false_eq_true, ite_false, add_zero]
        apply (sparse_le e v).trans
        change bound e ≤ bound e * (1 + _ + _)
        exact Nat.le_mul_of_pos_right _ (by omega)
      | true =>
        have hvol := volume_le e p bin perm positive first q a v
        have hs := sparse_le e v
        let payloadHere := bankUses e (matched (m := m) p bin perm a) (q a).val v
        let c := fun z : G.Edge => recordCost true (G.width z)
        let s := endAt c G.src (.inr ⟨a,v⟩)
        let d := endAt c G.dst (.inr ⟨a,v⟩)
        refine (Nat.add_le_add hs hvol).trans_eq ?_
        change bound e + bound e*(payloadHere+s+d) = bound e*((0+(1+payloadHere))+s+d)
        ring
  have hm : testedWidth (charge e p bin perm positive first q ex) test ≤
      testedWidth (fun v => bound e * mass v) test := by
    apply sum_le_sum
    intro v _
    by_cases hv : test v <;> simp [hv,h v]
  rw [tested_mul] at hm
  apply hm.trans (Nat.mul_le_mul_left _ ?_)
  change testedWidth (fun v => boxes v + endAt wc G.src v + endAt wc G.dst v) test ≤ localRecords G ex hist pay test
  rw [tested_add,tested_add,endAt_sum,endAt_sum]
  exact Nat.le_add_right _ _

/-- An individual seed site's complete expanded charge is bounded by the
uniform tile cap at its own location. -/
theorem site_le {T : Type*} (tile : (L e p bin perm positive first q).Site → T)
    (prior payload : p.layout.Site → ℕ) (M : ℕ)
    (cap : ∀ t, localRecords (L e p bin perm positive first q) true
      (Sum.elim prior (fun _ => 0))
      (Sum.elim payload (fun z => bankUses e (matched (m := m) p bin perm z.1) (q z.1).val z.2))
      (fun v => tile v = t) ≤ M)
    (a : A) (v : TemplateSite e) :
    sparse e v + volume e (matched (m := m) p bin perm a) (q a).val v ≤ bound e * M := by
  let G := L e p bin perm positive first q
  let u : G.Site := .inr ⟨a,v⟩
  let c := charge e p bin perm positive first q true
  have ht := tile_le e p bin perm positive first q true prior payload (fun z => tile z = tile u)
  have hu := single_le_sum (fun z _ => Nat.zero_le (if tile z = tile u then c z else 0)) (mem_univ u)
  exact (by simpa only [testedWidth,ite_true] using hu : c u ≤ testedWidth c (fun z => tile z = tile u)).trans
    (ht.trans (Nat.mul_le_mul_left _ (cap (tile u))))

end Packing.BankCharges

end BorderVNP
end Computability
end OAI

end


