-- Prove2me | Definitions.hex_29.hex_51.Def_BorderPacket433D03Part
-- name    : BorderPacket433D03Part
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T20:00:21.392591+00:00
-- url     : https://prove2.me/theorems/2951109e-0bdd-5940-9c00-a8a8c9405117
-- title:
--   Public replay on returned banks
-- statement:
--   The safety and readback data specify how a returned bank retains the public words and supports replay of the original output. Adapted from OpenAI under Apache 2.0 for Lean 4.33.1.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/PackedBankPublicReplay.lean

import Mathlib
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
-- OAI.Computability.BorderVNP.TransmissionSafe
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- The initial physical routing arrays and their publicly allocated address bounds. -/
structure Schedule (f : BroadcastFrame) (width : Fin f.teams → Fin f.teams → ℕ)
    (pub : Arg → Word w) (m : Memory w) : Prop where
  /-- Values at the actual addresses of the seven frame fields. -/
  frame : f.At (readings pub) (readings m)
  /-- Physical input, frame and header-copy allocations fit the word width. -/
  fit : f.Fits w (readings pub 0)
  /-- The ordered prefix and oriented load tables encode the round-robin schedule. -/
  table : AddressTables fit.three width (readings pub) (readings m)
  /-- Allocated end of the cubic prefix array. -/
  triple : frameField (readings pub) (readings m) 17 + f.teams^3 ≤ 2^w
  /-- Allocated end of the square oriented-load array. -/
  pair : frameField (readings pub) (readings m) 18 + f.teams^2 ≤ 2^w
  /-- Both oriented lists and the broadcast fit into each incident physical block. -/
  capacity : ∀ v : Fin f.teams, v.val ≠ f.team → f.usedPrefix fit width v ≤ f.capacity

def remote : Role → Prop
  | .sendData | .receiveA | .receiveB => True
  | _ => False

def peerReg : Role → Reg
  | .receiveB => 9
  | _ => 10

def peerWord (r : Range w) : Role → Word w
  | .receiveB => r.teamA
  | _ => r.teamB

/-- The real decision tree chooses the opposite endpoint whenever it dispatches a
nonlocal role, including on the data sender and on both orientations of a shared bit. -/
theorem selected_remote {r : Range w} {self : Word w} {mode : Role}
    (sel : r.selected self = some (some mode)) (hr : remote mode) :
    r.teamA ≠ r.teamB ∧
      ((self = r.teamA ∧ peerWord r mode = r.teamB) ∨ (self = r.teamB ∧ peerWord r mode = r.teamA)) := by
  change (if r.kind = 0 then
    (if self = r.teamA then (if r.teamA = r.teamB then some (some .sharedHere) else some (some .receiveA))
     else (if self = r.teamB then some (some .receiveB) else some none))
    else if r.kind = 1 then
      (if self = r.teamA then (if r.teamA = r.teamB then some (some .dataHere) else some (some .sendData))
       else (if self = r.teamB then some (some .receiveB) else some none))
    else none) = some (some mode) at sel
  split_ifs at sel <;> simp_all [peerWord, remote]
  all_goals (subst mode; simp_all <;> grind)

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionAcross
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission

variable {R r t d link inner n w header : ℕ} {Edge : Type}
variable {G : Wiring R r t d link inner n Edge} {pin : Fin d → Bool}
variable {ext : Exterior R r link → Bool} {width : Fin (R+1) → Fin (R+1) → ℕ}

/-- A team memory at a read of a transmission or relay bit. Only the processor input,
the routing tables, and the fields naming these allocations need to survive. -/
structure TransferBank (G : Wiring R r t d link inner n Edge) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (width : Fin (R+1) → Fin (R+1) → ℕ)
    (w header : ℕ) (team : Fin (R+1)) where
  /-- Native public arguments. -/
  pub : Arg → Word w
  /-- The team's current native memory. -/
  mem : Memory w
  /-- Scratch base for the substituted row pin. -/
  ibase : ℕ
  /-- Scratch base for the original pin. -/
  hbase : ℕ
  /-- Advice pin base. -/
  starbase : ℕ
  /-- Scratch destination of the common prefix. -/
  dst : ℕ
  /-- The inputs at their actual processor addresses. -/
  physical : (G.processorFields team pin ext ibase hbase starbase).ContainsInput mem
  /-- The populated schedule and its capacity in the allocated physical link. -/
  schedule : Schedule (G.transferFrame team header dst) width pub mem

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PrivatePlacementNetwork
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.PrivateBank

open Crossing CellAddresses RoutingISA Function
open scoped Classical

theorem reserve_val {A : Type*} {M C : ℕ} (id : A ↪ Fin M) :
    ((reserveID (C := C) id).trans Fin.valEmbedding) = numbered id := by ext x; rfl

/-- One fixed reserved interval follows the true supplied words of each cell. It is
used only for address capacity; the machine never guesses or scans its unused suffix. -/
theorem reservedSize {A : Type*} [Fintype A] {C : ℕ} (sc : A → Fin C) (sw : A → ℕ) (gap : ℕ) (c : Fin C) :
    DataSlabs.size (Sum.elim sc id) (Sum.elim sw (fun _ : Fin C => gap)) c = DataSlabs.size sc sw c + gap := by
  simp only [DataSlabs.size, Fintype.sum_sum_type, Sum.elim_inl,Sum.elim_inr,id_eq]
  congr 1
  rw [Finset.sum_eq_single c]
  · exact ite_eq_left rfl
  · intro a _ h; exact ite_eq_right h
  · simp

variable {D C m n : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- The actual frame64 image from the native prefix pass, together with frame65's true
network-port offsets, gives separated absolute addresses for every private or live
data lane. This includes the complete crossing-incidence prefix and the fixed report
capacity before any private description. -/
noncomputable def networkPlacement (d : Layout) {w : ℕ} (l : PrivatePlacement.Layout)
    (before after : ℕ → ℕ) (image : l.Image before l.entries after) (fit : l.Fits w before)
    (entries : l.entries = d.entries) (desc : l.desc = d.description)
    (oldCell : Fin d.entries → Fin C) (owners : ∀ j : Fin d.entries, l.owner before j.val = (oldCell j).val)
    (live : (Fin d.teams × Fin d.sites) ↪ P) (liveWidth : ∀ k, bits (live k) = d.block)
    (counts : ∀ c : Fin C, before (l.supplied+c.val) = suppliedSize N cell c)
    (liveBase : ℕ) (separateRaw : l.raw+2*l.entries ≤ liveBase) (separateCounters : l.scratch+l.cells ≤ liveBase)
    (liveRows : ∀ k : Fin d.teams × Fin d.sites,
      let p := live k
      let c := cell (N.attach p)
      ISA.placement before liveBase (k.1.val*d.sites+k.2.val) =
        (c.val,CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) (.inr ⟨p,rfl⟩))) :
    let genuine := SuppliedWord N cell
    let sc := Sum.elim (fun x : genuine => x.1) (id : Fin C → Fin C)
    let sw := Sum.elim (supplyWidth N cell) (fun _ : Fin C => l.gap)
    let si := reserveID (C := C) (suppliedID N cell edgeID portID)
    BankPlacement d (ISA.placement after l.raw) (ISA.placement after liveBase) ((genuine ⊕ Fin C) ⊕ Fin d.entries)
      (Sum.elim sc oldCell) (numbered si) (Sum.elim sw fun _ => d.description) := by
  intro genuine sc sw si
  let keys : (Fin d.teams × Fin d.sites) ↪ genuine ⊕ Fin C :=
    (live.trans (suppliedPort N cell)).trans Embedding.inl
  apply ofNativeImage sc si sw oldCell keys liveWidth l before after image fit entries desc owners _ liveBase
    separateRaw separateCounters
  · intro k
    rw [liveRows k]
    congr 1
    change _ = DataSlabs.base (Sum.elim (fun x : genuine => x.1) id)
      ((reserveID (C := C) (suppliedID N cell edgeID portID)).trans Fin.valEmbedding)
      (Sum.elim (supplyWidth N cell) (fun _ => l.gap)) (.inl (suppliedPort N cell (live k)))
    rw [reserve_val,base_supplied]
    exact (dataSlabs_base N cell edgeID portID _ (.inr ⟨live k,rfl⟩)).symm
  · intro c
    rw [counts, reservedSize, dataSlabs_size]

end Packing.Directory.PrivateBank

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionLastWrite
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- The bank at a bit offset of the selected row, with its cursor in register 16. -/
def Range.bitBank (r : Range w) (team : Word w) (j : ℕ) : Bank w :=
  Function.update (r.bank team) 16 (Fin.ofNat _ j)

/-- Memory just before the bit handler reads its source, after all preceding rows
and the already processed slots of the current row. -/
def bitMemory (rows : ℕ → Range w) (team : Word w) (pub : Arg → Word w) (m : Memory w)
    (bits : ℕ → ℕ → Bool) (i : ℕ) (mode : Role) (j : ℕ) : Memory w :=
  rangeMemory mode pub ((rows i).bank team) (tableMemory rows team pub m bits i) (bits i) j

/-- A bit is the last physical writer of one consumer address in a table prefix. -/
structure LastWrite (rows : ℕ → Range w) (team : Word w) (count i : ℕ)
    (mode : Role) (j a : ℕ) : Prop where
  /-- The nominated writer belongs to the executed prefix. -/
  row_lt : i < count
  /-- The nominated offset is processed by its row. -/
  slot_lt : j < (rows i).width.val
  /-- The nominated role is the one selected on the executing team. -/
  selected : (rows i).selected team = some (some mode)
  /-- The nominated handler writes this address. -/
  hit : mode.writes ((rows i).bitBank team j) a
  /-- Later offsets of this row leave the address alone. -/
  laterBits : ∀ k, j < k → k < (rows i).width.val → ¬mode.writes ((rows i).bitBank team k) a
  /-- No selected role in any remaining row writes the address. -/
  laterRows : ∀ later, i < later → later < count → ∀ nextMode,
    (rows later).selected team = some (some nextMode) → ∀ k < (rows later).width.val,
      ¬nextMode.writes ((rows later).bitBank team k) a

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionMultiplicity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

/-- Admitted words have one position per locally shared slot and pass every physical
role check on the actual successive memories. -/
def PermittedWords (rows : ℕ → Range w) (pub : Arg → Word w) (m : Memory w) :=
  {b : Fin (choiceOffset rows (directoryFrame pub m 0) (directoryFrame pub m 13).val) → Bool //
    ∃ bits : ℕ → ℕ → Bool,
      (∀ i < (directoryFrame pub m 13).val, (rows i).allowed (directoryFrame pub m 0) pub
        (tableMemory rows (directoryFrame pub m 0) pub m bits i) (bits i)) ∧
      tableChoiceBits rows (directoryFrame pub m 0) bits (directoryFrame pub m 13).val = List.ofFn b}

/-- A native return, retaining the complete chronological trace, final registers and memory. -/
def TableReturn (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :=
  {z : List (TeamRAM.Event w) × Bank w × Memory w // Runs pub macros transmitRanges s m z.1 z.2.1 z.2.2}

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionSenderWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- The finite words indexed by the actual locally shared slots that pass every
remote source/link comparison. Intermediate memories are obtained by the canonical
decoder; the predicate contains no machine-run or permittedness hypotheses. -/
def SenderWords (rows : ℕ → Range w) (pub : Arg → Word w) (m : Memory w) :=
  let team := directoryFrame pub m 0
  let count := (directoryFrame pub m 13).val
  {b : Fin (choiceOffset rows team count) → Bool // ∀ i < count,
    (rows i).senderMatches team pub (tableMemory rows team pub m (decodeChoices rows team (List.ofFn b)) i)}

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionSenderStable
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- A protected address lies outside every destination interval actually written for
this descriptor and team. Unused destination fields are immaterial. -/
def Range.protectsCell (r : Range w) (self : Word w) (a : ℕ) : Prop :=
  ∀ mode, r.selected self = some (some mode) → ∀ d ∈ mode.destinations,
    (r.bank self d).val+r.width.val ≤ 2^w ∧
      (a < (r.bank self d).val ∨ (r.bank self d).val+r.width.val ≤ a)

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionHistoryReadback
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

/-- The inputs, native return and corresponding finite local choice word on one team.
The readback rules for two teams can thus use distinct memories and actual registers. -/
structure TeamHistory (w : ℕ) where
  /-- The directory popped by this team. -/
  rows : ℕ → Range w
  /-- Native public arguments. -/
  pub : Arg → Word w
  /-- Private routines of the surrounding processor. -/
  macros : TeamOpcode.Macros w 8
  /-- Memory at the start of transmission. -/
  initial : Memory w
  /-- Initial native registers. -/
  start : Bank w
  /-- The concrete returning trace, register bank and final memory. -/
  history : TableReturn pub macros start initial
  /-- The locally guessed word recovered from the return. -/
  word : SenderWords rows pub initial
  /-- The word is the return's actual chronological stream of guesses. -/
  stream : history.val.1.flatMap TeamRAM.Event.choices = List.ofFn word.val
  /-- The final memory is the checked directory fold. -/
  output : history.val.2.2 = tableMemory rows (directoryFrame pub initial 0) pub initial
    (decodeChoices rows (directoryFrame pub initial 0) (List.ofFn word.val)) (directoryFrame pub initial 13).val

namespace TeamHistory

variable {w : ℕ}

/-- Associate any native return with its word, using the checked scheduled equivalence
and its effect equations. In particular the equivalence may be the one supplied by
`image_sender_equiv` on the actual scheduler output. -/
def ofEquiv (rows : ℕ → Range w) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (E : SenderWords rows pub m ≃ TableReturn pub macros s m)
    (effects : ∀ b, (E b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b.val ∧
      (E b).val.2.2 = tableMemory rows (directoryFrame pub m 0) pub m
        (decodeChoices rows (directoryFrame pub m 0) (List.ofFn b.val)) (directoryFrame pub m 13).val)
    (z : TableReturn pub macros s m) : TeamHistory w where
  rows := rows
  pub := pub
  macros := macros
  initial := m
  start := s
  history := z
  word := E.symm z
  stream := by simpa using (effects (E.symm z)).1
  output := by simpa using (effects (E.symm z)).2

/-- The executing team as loaded from the physical frame. -/
abbrev team (h : TeamHistory w) := directoryFrame h.pub h.initial 0

/-- Number of rows the native loop actually scans. -/
abbrev count (h : TeamHistory w) := (directoryFrame h.pub h.initial 13).val

/-- Row and slot-indexed bits of the finite locally shared assignment. -/
abbrev bits (h : TeamHistory w) := decodeChoices h.rows h.team (List.ofFn h.word.val)

/-- Physical memory on entry to the indicated range. -/
abbrev before (h : TeamHistory w) (i : ℕ) := tableMemory h.rows h.team h.pub h.initial h.bits i

/-- The endpoint word at an actual bit-handling load, using the prefix memory after
all earlier rows and all earlier offsets of the current range. -/
def linkWord (h : TeamHistory w) (i : ℕ) (mode : Role) (peer : Reg) (j : ℕ) : Word w :=
  let mem := bitMemory h.rows h.team h.pub h.initial h.bits i mode j
  mem (endpointNat peer h.pub ((h.rows i).bitBank h.team j) mem)

end TeamHistory
end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPlacedImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- Exclusive upper bound on the initialized processor tapes, substituted input
words and the live scheduling arrays needed during every data transfer. -/
def TableLayout.readExtent (tab : TableLayout) (pins : Pins.Layout) : ℕ :=
  max (tab.ordinals+tab.count) (max (pins.processors*pins.stride) (pins.ibase+pins.count))

end RoutingISA

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Packing.Directory Function

variable {w : ℕ}

/-- Source team and physical source origin in each scheduled seven-column record. -/
structure SourceColumns (rows : ℕ → Range w) (d : Layout) (pp lp : ℕ → ℕ × ℕ) (pins : Pins.Layout) : Prop where
  /-- The source team is read from the packed demand. -/
  team : ∀ i : Fin (d.directory pp lp).length, (rows i).teamA.val = (d.directory pp lp)[i.val].team
  /-- Literal or substituted data at the actual processor-relative address. -/
  source : ∀ i : Fin (d.directory pp lp).length, (rows i).source.val = (d.directory pp lp)[i.val].sourceBase pins

/-- Field and writer facts at a real return of the complete data-plus-shared table. -/
structure PlacedImage (h : TeamHistory w) (d : Layout) (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → ℕ)
    (origin stride : ℕ) (pins : Pins.Layout) (cutoff : ℕ := origin) : Prop where
  /-- Actual consumer and tag columns. -/
  columns : DataColumns h.rows d pp lp owner origin stride
  /-- Actual sending team and source address. -/
  sources : SourceColumns h.rows d pp lp pins
  /-- The data prefix lies within the native loop count. -/
  count : (d.directory pp lp).length ≤ h.count
  /-- The start of the destination arena is a fitted address boundary. -/
  fits : cutoff ≤ 2^w
  /-- The consumer's absolute slot has its last writer at this data row. -/
  write : ∀ (i : Fin (d.directory pp lp).length) (j : Fin (d.directory pp lp)[i.val].width),
    LastWrite h.rows (h.rows i).teamB h.count i.val
      (if (h.rows i).teamA = (h.rows i).teamB then .dataHere else .receiveB) j.val
      (d.deliveredAt pp lp origin stride ⟨i,j⟩)
  /-- All processor and substituted inputs below the receiver arena survive. -/
  low : ∀ k < h.count, ∀ a < cutoff, (h.rows k).protectsCell h.team a

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPlacedBanks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Packing.Directory

variable {w : ℕ} {h : TeamHistory w} {d : Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → ℕ}
variable {origin stride cutoff : ℕ} {pins : Pins.Layout}

end RoutingISA.Transmission

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission

variable {R r t d link inner n w header : ℕ} {Edge : Type}
variable {G : Wiring R r t d link inner n Edge} {pin : Fin d → Bool}
variable {ext : Exterior R r link → Bool} {width : Fin (R+1) → Fin (R+1) → ℕ}
variable {u : Fin (R+1)}

/-- The public arguments and memory of a physical bank at the start of a returning
history, together with the two scalar address bounds needed to move it to any bit. -/
structure HistoryBank (G : Wiring R r t d link inner n Edge) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (width : Fin (R+1) → Fin (R+1) → ℕ)
    (header : ℕ) (u : Fin (R+1)) (h : TeamHistory w) (origin : ℕ) where
  /-- The true input and scheduling snapshot at transmission entry. -/
  initial : TransferBank G pin ext width w header u
  /-- Native public argument values match the recorded return. -/
  args : initial.pub = h.pub
  /-- The bank refers to the actual starting RAM. -/
  memory : initial.mem = h.initial
  /-- The complete processor tape precedes the writable receiver arena. -/
  input : (G.processorFields u pin ext initial.ibase initial.hbase initial.starbase).header.length ≤ origin
  /-- Routing-table and frame cells all precede the receiver arena. -/
  table : scheduleCeiling (readings initial.pub) (readings initial.mem) (R+1) ≤ origin

variable {H : TeamHistory w} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {owner : ℕ → ℕ} {origin stride cutoff : ℕ} {pins : Pins.Layout}

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoutingPlaced
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA

open scoped Classical

variable {D s m n C d k w J A : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}
variable (net : Represents N cell aux siteID edgeID portID F x)
variable (code : ∀ c, (F.cells c).val = c.val)
variable (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)

include net code fit in
/-- The source directory of original sites is read at the current retained vertex.
The count row and the live placement are exact network-supplied positions. -/
theorem Image.placed (original : Fin J → N.Site) (live : Fin A → P) (origin : ℕ) (mem : ℕ → ℕ)
    (img : Image F (siteID ∘ original) (portID ∘ live) x origin mem) :
    (∀ j : Fin J, Directory.ISA.placement mem (bases origin m C J).privatePairs j =
      ((cell (original j)).val,0)) ∧
    (∀ c : Fin C, mem ((bases origin m C J).supplied+c.val) = suppliedSize N cell c) ∧
    (∀ c : Fin C, mem ((bases origin m C J).counters+c.val) = 0) ∧
    ∀ i : Fin A, let p := live i; let c := cell (N.attach p)
      Directory.ISA.placement mem (bases origin m C J).livePairs i =
        (c.val,CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) (.inr ⟨p,rfl⟩)) := by
  refine ⟨?_,?_,img.counterAt,?_⟩
  · intro j
    exact (img.privateAt j).trans (Prod.ext ((net.owner _).trans (code _)) rfl)
  · intro c
    exact (img.suppliedAt c).trans (SuppliedOffsets.cell_size N cell aux siteID edgeID portID F net fit c)
  · intro i
    exact (img.liveAt i).trans (Prod.ext ((OAI.Computability.BorderVNP.Packing.CellAddressPhysical.portKey N cell aux siteID edgeID portID F net _).trans (code _))
      (SuppliedOffsets.port_base N cell aux siteID edgeID portID F net fit _))

/-- The layout the fixed private-prefix program reads for these arrays. -/
def privateLayout (head origin m C J desc gap : ℕ) : PrivatePlacement.Layout :=
  ⟨head,(bases origin m C J).privatePairs,J,desc,C,m,(bases origin m C J).ends,gap⟩

/-- The computed current owners, counts and live offsets are exactly the inputs of
the proved native bank allocation, in the true team-major grouped-port order. -/
noncomputable def Image.networkPlacement (dir : Directory.Layout) (original : Fin dir.entries → N.Site)
    (live : (Fin dir.teams × Fin dir.sites) ↪ P) (width : ∀ p, bits (live p) = dir.block)
    (head origin gap : ℕ) (before after : ℕ → ℕ)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin before) {W : ℕ}
    (run : (privateLayout head origin m C dir.entries dir.description gap).Image before dir.entries after)
    (room : (privateLayout head origin m C dir.entries dir.description gap).Fits W before) :=
  let b := bases origin m C dir.entries
  let l := privateLayout head origin m C dir.entries dir.description gap
  let facts := img.placed N cell aux siteID edgeID portID F net code fit original (live ∘ finProdFinEquiv.symm) origin before
  Directory.PrivateBank.networkPlacement N cell edgeID portID dir l before after run room rfl rfl (cell ∘ original)
    (fun i => by
      change before (b.privatePairs+2*i.val) = (cell (original i)).val
      simpa only [Directory.ISA.placement,Nat.mul_comm i.val 2] using congrArg Prod.fst (facts.1 i))
    live width
    (fun c => by simpa only [l,privateLayout,PrivatePlacement.Layout.supplied,bases,Nat.mul_comm 2 m] using facts.2.1 c)
    b.livePairs
    (by dsimp only [l,b,privateLayout,bases]; rw [Nat.mul_comm 2 dir.entries])
    (by dsimp only [l,b,privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]
        rw [Nat.mul_comm 2 m]; omega)
    (fun a => by
      let result (p : P) := ( (cell (N.attach p)).val,CellSlabs.start
        (suppliedRow N cell (cell (N.attach p)) edgeID portID) (suppliedWidth N cell (cell (N.attach p)))
        (.inr ⟨p,rfl⟩))
      have hp := facts.2.2.2 (finProdFinEquiv a)
      change Directory.ISA.placement before b.livePairs (finProdFinEquiv a).val =
        result (live (finProdFinEquiv.symm (finProdFinEquiv a))) at hp
      rw [Equiv.symm_apply_apply] at hp
      change Directory.ISA.placement before b.livePairs (a.1.val*dir.sites+a.2.val) = result (live a)
      simpa only [finProdFinEquiv_apply_val,Nat.mul_comm dir.sites,Nat.add_comm a.2.val] using hp)

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoutingChooserHeader
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open RoutingISA VPVNP.BurstRAM DiagonalResidueRAM Cube.LabelIndex

/-- The private placement writes after the cable triples, so it preserves the
public frame and the entire triple array at their original addresses. -/
theorem private_before_ends {head origin m C J desc gap i : ℕ} {before after : ℕ → ℕ}
    (run : (privateLayout head origin m C J desc gap).Image before i after) (a : ℕ)
    (lt : a < (bases origin m C J).ends) : after a = before a := by
  apply run.outside
  · intro j _
    dsimp [privateLayout,bases] at *
    omega
  · left
    dsimp [privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied] at *
    omega

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketDelivered
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Source

open VPVNP.BurstRAM
open BorderVNP.RoutingISA
open BorderVNP.RoutingISA.Transmission
open BorderVNP.Packing.Directory (Layout Row)

/-- A concrete scheduled transfer, with a protected literal source and a last writer
at the destination. A remote transfer also checks the two real relay endpoints. -/
inductive Receipt {w : ℕ} : TeamHistory w → TeamHistory w → ℕ → ℕ → Prop
  | localCopy (h : TeamHistory w) (i j dst : ℕ)
      (write : LastWrite h.rows h.team h.count i .dataHere j dst)
      (room : (h.rows i).source.val + j < 2^w)
      (protect : ∀ k ≤ i, (h.rows k).protectsCell h.team ((h.rows i).source.val+j)) :
      Receipt h h ((h.rows i).source.val+j) dst
  | relay (sender receiver : TeamHistory w) (i j dst : ℕ)
      (row : i < sender.count) (offset : j < (sender.rows i).width.val)
      (sending : (sender.rows i).selected sender.team = some (some .sendData))
      (received : LastWrite receiver.rows receiver.team receiver.count i .receiveB j dst)
      (wire : sender.before i ((sender.rows i).senderAddress sender.pub (sender.before i) j) =
        receiver.linkWord i .receiveB 9 j)
      (protect : ∀ k < i, (sender.rows k).protectsCell sender.team ((sender.rows i).source.val+j)) :
      Receipt sender receiver ((sender.rows i).source.val+j) dst

end CellSparse.Packet.Source

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionDeliveryReturns
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open Packing.Directory (Row)
open CellSparse.Packet.Source (Receipt)

variable {R r t d link inner n w : ℕ} {Edge : Type}
variable {G : Wiring R r t d link inner n Edge} {pin : Fin d → Bool}
variable {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}

/-- The actual team returns on one common native scheduling table. Scalar room for
the processor and substitution regions locates every source before the receiver
banks, independently of data values. -/
structure ReturnedDelivery (G : Wiring R r t d link inner n Edge) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (L : WireLayout (R+1) r link)
    (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1))
    (origin stride : ℕ) (H : Fin (R+1) → TeamHistory w) (pins : Fin (R+1) → Pins.Layout) where
  /-- Positive native word width. -/
  word : 0 < w
  /-- The common public table layout. -/
  table : TableLayout
  /-- Physical entry snapshots of the actual transfer program. -/
  bank : ∀ u, HistoryBank G pin ext L.width L.header u (H u) (table.readExtent (pins u))
  /-- Actual destination assignments and source words from the installed tables. -/
  placed : ∀ u, PlacedImage (H u) D pp lp (fun c => (owner c).val) origin stride (pins u) (table.readExtent (pins u))
  /-- The RAM snapshots at the true native relay comparisons. -/
  relay : ∀ v, TransferBank G pin ext L.width w L.header v
  /-- All relay comparisons hold, obtained by `TransferBank.checked_of_return`. -/
  checked : ∀ u v, ∀ p : Hop L.three L.width u v, RelayWordAgrees (readings (relay v).pub)
    (readings (relay v).mem) u v p.1 (p.2.val/(R+1-2))
  /-- Its four public columns, identical at every team. -/
  row : ℕ → TableRow
  /-- Actual before-scheduling RAM at each team. -/
  before : Fin (R+1) → ℕ → ℕ
  /-- The integer team dimension agrees with the chosen cluster. -/
  teams : R+1 = table.teams
  /-- The physical wire schedule uses the widths computed by the row loop. -/
  widths : L.width = tableWidth table row teams
  /-- The true scheduler arrays fit the RAM. -/
  allocated : table.Allocated w
  /-- Endpoint numbers and interval-width arithmetic fit their native words. -/
  rowsFit : table.RowsFit w row
  /-- The four public input columns are stored at their descriptor addresses. -/
  records : ∀ u, table.recordsMatch row (before u)
  /-- The actual scheduler memory image survives to transmission. -/
  image : ∀ u, table.Image row (before u) (readings (H u).initial)
  /-- Each history parses the real two-cursor table from this RAM. -/
  ranges : ∀ u, (H u).rows = tableRange table (H u).initial
  /-- Each native return scanned the complete common directory. -/
  fullCount : ∀ u, (H u).count = table.count
  /-- The placed data prefix lies within the scheduler's public row count. -/
  prefixCount : (D.directory pp lp).length ≤ table.count
  /-- Nonempty physical processor population. -/
  positive : 0 < D.processors
  /-- Actual processor count and literal width at the compiled data writer. -/
  dimensions : ∀ u, D.processors = (pins u).processors ∧ D.literal = (pins u).literal
  /-- The processor input region and substituted source array end before the receiver banks. -/
  sourceRoom : ∀ u, (pins u).processors*(pins u).stride ≤ origin ∧ (pins u).ibase+(pins u).count ≤ origin

variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionReceivedFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM

/-- The actual prepared substitution array, including every zero padding position. -/
def SubstitutionAt {w : ℕ} (L : Layout) (guess : ℕ → Bool) (m : Memory w) : Prop :=
  ∀ x < L.count, m (L.ibase+x) = if L.active x then Fin.ofNat _ (guess x).toNat else 0

end RoutingISA.Pins

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Pins Routing
open Packing.Directory (Row)

variable {R r t d link inner n w : ℕ} {Edge : Type}
variable {G : Wiring R r t d link inner n Edge} {pin : Fin d → Bool}
variable {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {ib hb sb : Fin (R+1) → ℕ}

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankInheritedValue
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep
open scoped Classical

variable {D ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (v : N.Site)

/-- A private program realizes the physical local table after summing all of its
old work bits for every cable and port input. -/
def Site.Models {R : Type*} [AddCommMonoid R] (s : Site) (hsize : s.incoming = Inherited.incoming N v)
    (weight : List (Bool × Option ℕ) → R) (table : N.Tables R) : Prop :=
  ∀ z x, s.value weight (fun k => inputWords N edgeID portID v z x (Fin.cast hsize k)) = table v z x

variable [NeZero D] {K : Type*} [Field K] {m : ℕ} (e : PaidIdentity K D m)
    (p : Pack D P bits K) {A : Type} [Fintype A] (bin : p.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)
    (q : Counts e p bin perm)

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteDiagonalCubeDirectories
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open Crossing Packing Packing.Inherited BorderVNP.Cube.Physical
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits} {F : Type*} [Field F]

/-- The inherited sparse directories realizing the actual field table of
one selected packed host. -/
structure FieldSiteDirectory (N : Network D P bits) (T : N.Tables F) where
  /-- Edge directory capacity. -/
  edgeCapacity : ℕ
  /-- External port directory capacity. -/
  portCapacity : ℕ
  /-- The actual numbered edge and port rows. -/
  edgeID : N.Edge ↪ Fin edgeCapacity
  /-- Public row number of each external port. -/
  portID : P ↪ Fin portCapacity
  /-- Sparse field site attached at each original position. -/
  site : N.Site → Inherited.Site
  /-- Every numbered scalar entry has a fixed field value. -/
  values : ℕ → F
  /-- Incident rows supply the precise width recorded at the site. -/
  incoming : ∀ v, (site v).incoming = Inherited.incoming N v
  /-- Field-valued site realizations, propagated through the genuine history. -/
  models : ∀ v, (site v).Models N edgeID portID v (incoming v) (fieldWeight values) T

namespace FieldSiteDirectory

variable {T : N.Tables F} (S : FieldSiteDirectory N T) (L : FieldPacketPlan N F)

end FieldSiteDirectory
end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryOrderedPins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open ParseBatchSort Packing.BankPacket Packing.Word VPVNP.VerifierNetwork SiteWords
variable {s C k w q b : ℕ} {σ E I Orig : Type} [Fintype σ] [Fintype E] [Fintype I]

noncomputable def withAnchors (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) :
    Frame σ (SiteSort.Input T.atoms.length T.chunkLabels.length T.recordSlots.length q k w T.Fields) :=
  (Crossing.parallelFrame (T.sourcePins up) anchors).select (Sum.map id (fun z => (T.recordSlots.get z.1,z.2)))

/-- The static source frame now includes the additional stable sort by real final
site ID. The source layout, capacity and selection pins are fixed once. -/
noncomputable def Template.orderedPins (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C)
    (fit : T.recordSlots.length ≤ 2^b) (pad : s < 2^q) :
    Frame σ (Schema.Pins T.atoms.length T.chunkLabels.length k w T.Fields) :=
  (SiteSort.frame (T.recordRoom baseOwner) fit ⟨s,pad⟩).subst (withAnchors T up anchors)

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankMergedLoad
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening CellSparse CellAddresses InheritedBank Finset
open scoped Classical

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits) (state : N.Site → Site)

variable (sites : List N.Site) (offset base : N.Site → ℕ) (bindRows : N.Site → List Record)

/-- Final assembled directory on the cell's actual stable site order. -/
def mergedSiteDirectory (reports : List (List ℕ)) : Directory :=
  Directory.mergeSites sites (fun v => (state v).boxes)
    (fun v => (state v).placedRows (offset v) (base v) ++ bindRows v) reports

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankSortedCell
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Crossing Shortening CellSparse InheritedBank CellAddresses BankBoxOrdinal
open scoped Classical

variable {V : Type} {s : ℕ} (row : V ↪ Fin s) (owner : Fin s → ℕ)

/-- Live site rows in increasing public ID order within the chosen cell. -/
noncomputable def sites (c : ℕ) : List V :=
  ((List.finRange s).filter fun i => owner i = c).filterMap (Function.partialInv row)

/-- Padded physical slot view: a live row contains its site's fragment, and an
unused row contributes no entries. -/
noncomputable def slots {α : Type*} (data : V → List α) (i : Fin s) := (Function.partialInv row i).elim [] data

/-- Stable public merged ordinal of the site's first private box. -/
noncomputable def firstBox (state : V → Site) (v : V) :=
  base owner (fun i => (slots row (fun u => (state u).boxes) i).length) (row v)

variable {D n p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin n)
  (portID : P ↪ Fin p) (state : N.Site → Site)

noncomputable abbrev off (v : N.Site) :=
  siteBase N cell (cell v) siteID (fun u => (state u).size) ⟨v,rfl⟩

/-- Final owner-local binding rows for a live site, in the real cable and port ID order. -/
noncomputable def binding (v : N.Site) :=
  Placement.ties N cell (cell v) siteID edgeID portID state ⟨v,rfl⟩

/-- Fully merged sparse directory built from the actual physical site's
stable prefixes, translated records and canonical incident-word bindings. -/
noncomputable def directory (c : ℕ) (reports : List (List ℕ)) : Directory :=
  mergedSiteDirectory N state (sites siteID owner c) (off N cell siteID state)
    (firstBox siteID owner state) (binding N cell siteID edgeID portID state) reports

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryBootPaths
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots JointHeader DiagonalResidueRAM

/-- The actual contiguous startup arena protects the input, the 112 frame words and the
entire common header from the subsequent substituted and live-copy writes. -/
theorem arena_pin_clear {w d : ℕ} (arena : StartupArena) (u : Fin arena.teams) (off : ℕ)
    (packet : ReferencePacket w d) :
    let L := (arena.operands u off packet).layout
    PinClear L 0 (L.processors*L.stride) ∧ PinClear L arena.frame 112 ∧
      PinClear L arena.broadcastBase arena.header := by
  intro L
  have str : L.stride = arena.stride := by
    change arena.literal+(arena.teams-1)*arena.link+arena.literal = 2*arena.literal+(arena.teams-1)*arena.link
    omega
  have iv : L.ibase = arena.frame+112+arena.copied+arena.header := rfl
  have hv : L.hbase = arena.frame+112+arena.copied+arena.header+arena.count := rfl
  have total : L.processors*L.stride = arena.frame := by rw [str]; rfl
  have bcast : arena.broadcastBase = arena.frame+112+arena.copied := rfl
  simp only [PinClear,total,bcast,iv,hv]; omega

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPositiveExteriorRoutes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type}
variable (G : Wiring R r t d link inner n Edge) (L : WireLayout (R+1) r link)
variable (tab : TableLayout) (row : ℕ → TableRow) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
variable (guess : Fin (R+1) → ℕ → Bool) (g : SharedRows.Layout)
variable {axes groups blocks K h : ℕ} (decl : LengthDeclaration axes groups)
variable (fixed : Block (R+1)) (header : List Bool) (len : header.length = L.header)

/-- Exterior assignments on which every block carries the specified exact list. -/
abbrev HeaderExterior (L : WireLayout (R+1) r link) (header : List Bool) :=
  {ext : Exterior R r link → Bool // ∀ b, JointHeader.observed L ext b = header}

set_option quotPrecheck false in
local notation "Raw" => {z : Symbols groups → List Bool // ∀ p, (z p).length = SharedRows.reserved blocks K h decl p}
set_option quotPrecheck false in
local notation "Admitted" x => {z : Symbols groups → List Bool // RouteWords (G:=G) (ext:=Subtype.val x) (L:=L)
  (D:=D) (pp:=pp) (lp:=lp) (guess:=guess) (tab:=tab) (row:=row) (g:=g) (blocks:=blocks) (K:=K) (h:=h) (decl:=decl) fixed z}

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnFragmentMaximal
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork

variable {n w old next : ℕ}

/-- Complete sparse maximal-run compiler, including physical sorting and clamp formatting. -/
noncomputable def maximal (n w : ℕ) : Frame (Pin n w) (Pin n w) :=
  ((canonical n w).subst (scan (pair w) n)).subst (sortedFrame n w)

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryRate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open ParseBatchSort Packing.BankPacket Packing.Word VPVNP.VerifierNetwork

variable {σ E I Orig : Type} [Fintype σ] [Fintype E] [Fintype I] {s C k w q u : ℕ}

omit [Fintype E] [Fintype I] in
/-- The least padding dimensions always fit their three genuine public arrays. -/
theorem Template.sort_rooms (T : Template E I Orig s C) :
    C+T.atoms.length+C ≤ 2^T.publicDepth ∧ C+(Schema.coords T.chunkLabels.length).length+C ≤ 2^T.chunkDepth ∧
      T.recordSlots.length ≤ 2^T.recordDepth := by
  refine ⟨Nat.le_pow_clog (by decide) _,?_,Nat.le_pow_clog (by decide) _⟩
  simpa [Schema.coords,List.length_flatMap,Template.chunkDepth,Nat.mul_comm] using
    Nat.le_pow_clog (by decide : 1 < 2) (C+3*T.chunkLabels.length+C)

/-- The site-ordered packet frame before it is joined to the terminal routing
outputs. Keeping its shared Boolean gates here allows the combined geometry to
be lowered into a single native table. -/
noncomputable def Template.orderedFrame (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields)
    (pad : s < 2^q) (dest H : ℕ) : Frame σ (GeometryFrameEncoding.Outputs (Total T.publicDepth T.chunkDepth) w) :=
  joint (Schema.source C T.publicDepth T.chunkDepth (T.orderedPins up anchors baseOwner T.sort_rooms.2.2 pad))
    (Schema.expression C T.chunkDepth T.sort_rooms.1 dest H (T.reference baseOwner pin))

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPublicNodes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep CellSparse InheritedBank
open scoped Classical

/-- Adding intervals costs only their public equalities and guards. The old
opaque table contents and one-copy sweeps are carried separately. -/
theorem Site.publicNodes_retain (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).publicNodes = s.publicNodes + 1034*cuts.length := by
  have h := s.staticNodes_retain n cuts
  simp only [Site.staticNodes,s.retain_blocks,show (s.retain n cuts).boxes = s.boxes from rfl] at h
  unfold publicNodes
  rw [show (s.retain n cuts).boxes = s.boxes from rfl]
  omega

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (binName : S → ℕ) (position : e.Entry → ℕ)

variable {ns ne np : ℕ} (siteID : (L_C301 e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L_C301 e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBundleSort
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open VPVNP.VerifierNetwork CellPacketGeometry PackedHistogram ParseBatchSort ParseBatchCounts
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

/-- Site-major, field-minor word ordinals before grouping by final cell. -/
def coords (N : ℕ) : List (Fin N × Fin 6) :=
  (List.finRange N).flatMap fun i => [(i,0),(i,1),(i,2),(i,3),(i,4),(i,5)]

/-- The source contributes six scalar lanes per bundle. -/
theorem coords_length (N : ℕ) : (coords N).length = 6*N := by
  unfold coords
  have h (xs : List (Fin N)) :
      (xs.flatMap fun i => ([(i,0),(i,1),(i,2),(i,3),(i,4),(i,5)] : List (Fin N × Fin 6))).length =
        6*xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]; omega
  simpa using h (List.finRange N)

/-- Coordinates of one live scalar lane in the padded rectangle. -/
def coord {N : ℕ} (i : Fin (6*N)) : Fin N × Fin 6 :=
  (coords N)[i.val]'(by rw [coords_length]; exact i.isLt)

/-- Dynamic key bits, six words at each original site row, and the geometry validity bit. -/
abbrev Pins (N k w : ℕ) := (Fin N × (Fin k ⊕ Fin 6 × Fin w)) ⊕ Unit

variable {σ : Type*} [Fintype σ] {C N b k w : ℕ}

noncomputable def field (C N b k w : ℕ) : Stable.Input b k w ⊕ Unit → Expr (Pins N k w)
  | .inl (i,.inl j) => OAI.Computability.BorderVNP.CellPacketGeometry.Schema.keyPin (fun (a : Fin (6*N)) q => .inl ((coord a).1,.inl q))
      (Markers.row C (6*N) i.val) j
  | .inl (i,.inr j) => OAI.Computability.BorderVNP.CellPacketGeometry.Schema.valuePin (fun (a : Fin (6*N)) q => .inl ((coord a).1,.inr ((coord a).2,q)))
      (Markers.row C (6*N) i.val) j
  | .inr _ => .input (.inr ())

/-- Insert the markers and padding before executing the public stable sort. -/
noncomputable def source (C b : ℕ) (up : Frame σ (Pins N k w)) : Frame σ (Stable.Input b k w ⊕ Unit) :=
  up.step (field C N b k w)

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBundleSortSource
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open PackedHistogram ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork Crossing RoutingISA
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

/-- Per-site owner, private relative slot and staging address, per-cell receive pointer, and validity. -/
abbrev Operands (N C k w : ℕ) :=
  (Fin N × (Fin k ⊕ Bool × Fin w)) ⊕ ((Fin C × Fin w) ⊕ Unit)

/-- Public copy and bank sizes used by the private bundle scanner. -/
structure Shape where
  /-- Number of packed copies at this original site. -/
  copies : ℕ
  /-- One-copy internal bank and incoming port dimensions. -/
  fine : ℕ
  /-- Width of the incoming port bank. -/
  incoming : ℕ
  /-- Reserved report lanes per copy. -/
  cap : ℕ

variable {σ : Type*} [Fintype σ] {N C k w : ℕ}

def recv (c : Fin C) (j : Fin w) : Expr (Operands N C k w) := .input (.inr (.inl (c,j)))
def request (i : Fin N) (j : Fin k) : Expr (Operands N C k w) := .input (.inl (i,.inl j))

noncomputable def pointers (codes : Fin C ↪ Fin (2^k)) :
    Frame (Operands N C k w) (Fin N × Fin w) :=
  PackedLookup.lookup (layout (Fin C) (Fin N)) codes recv request

abbrev Prepared (N C k w : ℕ) := Operands N C k w ⊕ (Fin N × Fin w)

def addPin (i : Fin N) : Fin w ⊕ Fin w → Expr (Prepared N C k w)
  | .inl j => .input (.inr (i,j))
  | .inr j => .input (.inl (.inl (i,.inr (false,j))))

noncomputable def fixedField (w n : ℕ) : Fin w → Expr (Prepared N C k w) := fixed (Fin.ofNat (2^w) n)

noncomputable def emit (shape : Fin N → Shape) : Pins N k w → Expr (Prepared N C k w)
  | .inl (i,.inl j) => .input (.inl (.inl (i,.inl j)))
  | .inl (i,.inr (f,j)) =>
    let h := shape i
    match f.val with
    | 0 => plugExpr (addPin i) (OAI.Computability.BorderVNP.Packing.Word.formula w Word.Op.add j)
    | 1 => fixedField w h.copies j
    | 2 => .input (.inl (.inl (i,.inr (true,j))))
    | 3 => fixedField w (bottomStride (h.fine+h.incoming) h.cap) j
    | 4 => fixedField w h.cap j
    | _ => fixedField w (h.fine+h.incoming) j
  | .inr _ => .input (.inl (.inr (.inr ())))

/-- Shared sparse pointer lookup followed by the six-word arithmetic and pin map. -/
noncomputable def headerFrame (codes : Fin C ↪ Fin (2^k)) (shape : Fin N → Shape)
    (up : Frame σ (Operands N C k w)) : Frame σ (Pins N k w) :=
  (((pointers codes).withInput.step (emit shape)).subst up)

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBundlePlacementPrefix
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open PackedHistogram ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork RoutingISA
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {N k w : ℕ}

abbrev Exponent (N : ℕ) := Nat.clog 2 N
def lane (i : Fin N) : Fin (2^Exponent N) := Fin.castLE (Nat.le_pow_clog (by decide) N) i
noncomputable def sourceBit (desc : ℕ) (r : Stable.Input (Exponent N) k w) : Expr (Fin N × Fin k) :=
  if h : r.1.val < N then r.2.elim (fun j => .input (⟨r.1.val,h⟩,j))
    (fun j => (fixed (Fin.ofNat (2^w) desc)) j) else .const false

noncomputable def beforeScan (N k w desc : ℕ) :
    Frame (Fin N × Fin k) (Stable.Input (Exponent N) k w) :=
  (Frame.initial id).step (sourceBit desc)

/-- One shared exclusive same-owner sum per real metadata row. -/
noncomputable def descriptionPrefix (N k w desc : ℕ) : Frame (Fin N × Fin k) (Fin N × Fin w) :=
  ((Stable.frame (Exponent N) k w).subst (beforeScan N k w desc)).select fun ij => (lane ij.1,ij.2)

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteSewnFieldCopyCover
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open scoped BigOperators Classical

/-- The actual copy-major intervals of a grouped word retain their new
source ordinals and shift the old offset by the copy's physical width. -/
noncomputable def copyIntervals (copies width : ℕ) (chunks : Fin copies → List Interval) : List Interval :=
  Finset.univ.toList.flatMap fun i => (chunks i).map (atOffset (i.val*width))

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalTileRuns
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.TileRuns

open scoped Classical
variable {R r w link g : ℕ}

/-- Which source is used throughout one run in the original site word. -/
inductive Kind (R r w link g : ℕ)
  | zero
  | free
  | cable (side : Bool) (piece : Cables R r w link g)

/-- The genuine fine physical slot read at within-run offset `i`. Free slots use the old tile lane unchanged. -/
def Reads (u : Fin (R+1)) (tile : ℕ) (kind : Kind R r w link g) (i : ℕ) (k : Fin g) : Prop :=
  match kind with
  | .zero => lookup (r := r) (w := w) (link := link) u tile k = none
  | .free => ∃ f : FreePort R r w, lookup (link := link) u tile k = some (.inl f)
  | .cable side piece => ∃ j : Fin (cableWidth piece), j.val = i ∧
      lookup u tile k = some (.inr (side,⟨piece,j⟩))

/-- One affine or zero-clamped interval on a particular tile of the old input. -/
structure Run (R r w link g : ℕ) (u : Fin (R+1)) (tile : ℕ) where
  /-- First lane in the original grouped tile. -/
  first : ℕ
  /-- Number of consecutive original input lanes. -/
  width : ℕ
  /-- Physical source of this consecutive range. -/
  kind : Kind R r w link g
  /-- The exclusive end of the interval fits the original tile. -/
  fit : first+width ≤ g
  /-- Exact fine slot at every lane of the interval. -/
  read : ∀ i < width, ∀ k : Fin g, k.val = first+i → Reads u tile kind i k

local notation "stride" => 2*w+R*link
variable (u : Fin (R+1)) (tile : ℕ)

theorem cable_block (hg : 0 < g) (s : Bool) (c : Cables R r w link g) (j : Fin (cableWidth c))
    (hc : fieldBlock w stride link g c s = (u,tile)) :
    fieldTeam c.1.1 s = u ∧ tile*g ≤ cableStart s c+j.val ∧ cableStart s c+j.val < tile*g+g := by
  rw [fieldBlock_bit w stride link g c s j] at hc
  obtain ⟨ht,hb⟩ := Prod.mk.inj hc
  obtain ⟨hl,hr⟩ := (Nat.div_eq_iff hg).mp hb
  have he := pieceOffset_eq_start_add _ _ hg c j
  rw [he] at hl hr
  dsimp only [cableStart]
  exact ⟨ht,by omega,by omega⟩

noncomputable def cableRun (hg : 0 < g) (s : Bool) (c : Cables R r w link g)
    (hc : fieldBlock w stride link g c s = (u,tile)) : Run R r w link g u tile := by
  have pos : 0 < cableWidth c := pieceWidth_pos _ _ c
  let last : Fin (cableWidth c) := ⟨cableWidth c-1,by omega⟩
  have team := (cable_block u tile hg s c ⟨0,pos⟩ hc).1
  have first := (cable_block u tile hg s c ⟨0,pos⟩ hc).2.1
  have endFit := (cable_block u tile hg s c last hc).2.2
  simp only [Nat.add_zero] at first
  change cableStart s c+(cableWidth c-1) < tile*g+g at endFit
  refine ⟨cableStart s c-tile*g,cableWidth c,.cable s c,by omega,?_⟩
  intro i hi k hk
  refine ⟨⟨i,hi⟩,rfl,(lookup_some ..).mpr ⟨(cable_team s c _).trans team,?_⟩⟩
  rw [cable_ordinal hg]
  dsimp only
  omega

noncomputable def freeSet : Finset (Fin g) :=
  Finset.univ.filter (fun j => ∃ f : FreePort R r w, lookup (link := link) u tile j = some (.inl f))

theorem free_mem (j : Fin g) :
    j ∈ freeSet (r := r) (w := w) (link := link) u tile ↔
      ∃ f : FreePort R r w, lookup (link := link) u tile j = some (.inl f) := by simp [freeSet]

noncomputable def freeRun (small : g ≤ link) : Run R r w link g u tile := by
  let S := freeSet (r := r) (w := w) (link := link) (g := g) u tile
  by_cases pos : S.Nonempty
  · let lo := S.min' pos
    let hi := S.max' pos
    have sorted : lo.val ≤ hi.val := S.min'_le_max' pos
    have bound := hi.isLt
    refine ⟨lo.val,hi.val+1-lo.val,.free,by omega,?_⟩
    intro i fit k eqn
    obtain ⟨a,ha⟩ := (free_mem u tile lo).mp (S.min'_mem pos)
    obtain ⟨b,hb⟩ := (free_mem u tile hi).mp (S.max'_mem pos)
    exact free_between small u tile (show lo.val ≤ k.val by omega) (show k.val ≤ hi.val by omega) a b ha hb
  · exact ⟨0,0,.free,by omega,fun i hi => (Nat.not_lt_zero i hi).elim⟩

def zeroRun : Run R r w link g u tile := by
  let a := min g (r*stride-tile*g)
  have fit : a ≤ g := min_le_left ..
  refine ⟨a,g-a,.zero,by omega,?_⟩
  intro i hi k hk
  apply (lookup_none ..).mpr
  dsimp only [a] at *
  omega

def ends := Finset.univ.filter fun x : Bool × Cables R r w link g => fieldBlock w stride link g x.2 x.1 = (u,tile)

/-- At most six intervals cover the whole initial tile, including a partially occupied last block. -/
noncomputable def runs (hg : 0 < g) (small : g ≤ link) : List (Run R r w link g u tile) :=
  let S := ends (r := r) (w := w) (link := link) (g := g) u tile
  zeroRun u tile :: freeRun u tile small :: S.attach.toList.map fun x =>
    cableRun u tile hg x.val.1 x.val.2 (by simpa only [S,ends,Finset.mem_filter,Finset.mem_univ,true_and] using x.property)

/-- Each source kind occurs once, including the individual directed cable ends. -/
theorem runs_nodup_kind (hg : 0 < g) (small : g ≤ link) :
    ((runs (r := r) (w := w) u tile hg small).map Run.kind).Nodup := by
  let S := ends (r := r) (w := w) (link := link) (g := g) u tile
  let mark (x : ↥S) := Kind.cable (R := R) (r := r) (w := w) (link := link) (g := g) x.val.1 x.val.2
  have free : (freeRun (r := r) (w := w) u tile small).kind = .free := by
    by_cases h : (freeSet (r := r) (w := w) (link := link) (g := g) u tile).Nonempty <;> simp [freeRun,h]
  have eq : (runs (r := r) (w := w) u tile hg small).map Run.kind = .zero :: .free :: S.attach.toList.map mark := by
    simp only [runs,List.map_cons,List.map_map,free]
    rfl
  rw [eq,List.nodup_cons,List.nodup_cons]
  have inject : Function.Injective mark := by
    intro a b he
    obtain ⟨hs,hc⟩ := Kind.cable.inj he
    exact Subtype.ext (Prod.ext hs hc)
  refine ⟨?_,?_,S.attach.nodup_toList.map inject⟩ <;> simp [mark]

end Diagonal.ExternalSew.TileRuns

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteSewnTileCovers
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

local notation "tm" => teamBlocks groups copies count

variable {ae ap be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (oldPort : (Fin groups × Fin V) ↪ Fin ap)
    (edge : (N.Edge ⊕ Cables R r (G.program.length+t) link (blockWidth (r*n) V)) ↪ Fin be)
    (port : FreeBlock R V ↪ Fin bp) (v : N.Site) (a : Attached N v) (i : Fin copies)

local notation "u" => Equiv.symm tm (Prod.fst (Subtype.val a),i)

local notation "readAt" => copyRead G hV count N h hg oldEdge oldPort edge port v a i
local notation "tileRun" => TileRuns.Run R r literalWidth link g u (Fin.val (Prod.snd (Subtype.val a)))

/-- Convert a genuine tile fragment into its physical source interval. Empty
fragments at the upper endpoint have no source, and do not access the bank. -/
noncomputable def fragment (q : tileRun) : Interval :=
  ⟨q.first,q.width,if h : q.first<g then (readAt ⟨q.first,h⟩).map Fin.val else none⟩

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalTileRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.TileRuns

variable {R r w link g V : ℕ}

/-- The sparse directory coordinate needed by a site's interval record. -/
inductive Target
  /-- Pin the old range to zero. -/
  | zero
  /-- Copy an interval in an actual free port of the new network. -/
  | port (ordinal : ℕ)
  /-- Copy a range at the specified end of the appended cable. -/
  | wire (side : Bool) (ordinal : ℕ)
  deriving DecidableEq

/-- Numeric metadata for a single tile-copy range. All positions are relative to their respective port or edge. -/
structure CopyRow where
  /-- ID of the old grouped port in copy-group then tile order. -/
  oldPort : ℕ
  /-- Which original team within the grouped port. -/
  copy : ℕ
  /-- First original lane in the complete grouped port. -/
  oldOffset : ℕ
  /-- Number of consecutive original lanes reconstructed by this row. -/
  width : ℕ
  /-- Sparse port or wire coordinate in the sewn layout. -/
  target : Target
  /-- First lane within that new port or wire. -/
  newOffset : ℕ
  deriving DecidableEq

variable (u : Fin (R+1)) (tile : Fin V) (copies old : ℕ) (hg : 0 < g) (small : g ≤ link)
    (room : r*(2*w+R*link) ≤ V*g)

/-- Encode the physically named new cable or port in the frozen range descriptor. -/
def copyRow (q : Run R r w link g u tile.val) : CopyRow :=
  let tgt := match q.kind with
    | .zero => Target.zero
    | .free => Target.port (u.val*V+tile.val)
    | .cable s c => Target.wire s (FourSlot.pieceOrdinal old V hg small (by omega) room c).val
  let dst := match q.kind with
    | .free => q.first
    | _ => 0
  ⟨u.val/copies*V+tile.val,u.val%copies,u.val%copies*g+q.first,q.width,tgt,dst⟩

end Diagonal.ExternalSew.TileRuns

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalTileDisjoint
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.TileRuns

open scoped Classical
variable {R r w link g V : ℕ}

def slotKind : Option (Slot R r w link g) → Kind R r w link g
  | none => .zero
  | some (.inl _) => .free
  | some (.inr (s,⟨c,_⟩)) => .cable s c

theorem kind_read {u : Fin (R+1)} {tile : ℕ} {q : Kind R r w link g} {i : ℕ} {k : Fin g}
    (h : Reads u tile q i k) : slotKind (lookup u tile k) = q := by
  cases q with
  | zero => exact congrArg slotKind h
  | free => obtain ⟨f,e⟩ := h; exact congrArg slotKind e
  | cable s c => obtain ⟨j,_,e⟩ := h; exact congrArg slotKind e

variable (u : Fin (R+1)) (tile : Fin V) (copies old : ℕ) (hg : 0 < g) (small : g ≤ link)
    (room : r*(2*w+R*link) ≤ V*g)
local notation "rs" => runs (r := r) (w := w) u tile.val hg small

theorem disjoint_run {a b : Run R r w link g u tile.val} (ha : a ∈ rs) (hb : b ∈ rs)
    (ne : a ≠ b) (pa : 0 < a.width) (pb : 0 < b.width) :
    a.first+a.width ≤ b.first ∨ b.first+b.width ≤ a.first := by
  by_contra! overlap
  let j := max a.first b.first
  have ja : a.first ≤ j := le_max_left ..
  have jb : b.first ≤ j := le_max_right ..
  have ja' : j < a.first+a.width := max_lt (by omega) overlap.1
  have jb' : j < b.first+b.width := max_lt overlap.2 (by omega)
  let k : Fin g := ⟨j,ja'.trans_le a.fit⟩
  have eA := kind_read (a.read (j-a.first) (by omega) k (by change j = _; omega))
  have eB := kind_read (b.read (j-b.first) (by omega) k (by change j = _; omega))
  exact ne (List.inj_on_of_nodup_map (runs_nodup_kind u tile.val hg small) ha hb (eA.symm.trans eB))

end Diagonal.ExternalSew.TileRuns

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnTileFragments
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment.Tile

open Diagonal.ExternalSew Diagonal.ExternalSew.TileRuns Diagonal.ExternalSew.GridHosts
open CellAddressCircuit Inherited ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {R r field link g V groups copies old : ℕ}

/-- Row-major sparse rectangle, with the six probes varying fastest. -/
def ordinal (R V : ℕ) : (Fin (R+1) × Fin V × Fin 6) ≃ Fin (6*(R+1)*V) :=
  ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv).trans (finCongr (by ring))

/-- Parameter-only fragment operands, with both directory coordinates bounded. -/
structure Item (p m n : ℕ) where
  /-- The previous grouped port whose input contains this interval. -/
  port : Fin p
  /-- First lane of this interval within the previous grouped port. -/
  offset : ℕ
  /-- Number of consecutive lanes in the interval. -/
  span : ℕ
  /-- New port or cable end supplying the interval, when it has a source. -/
  endpoint : Option (End m n)
  /-- First lane within the new supplying port or cable end. -/
  displacement : ℕ

/-- A genuine tile interval in the row-major physical schema. A low cable
endpoint selects the source and a high endpoint selects the destination. -/
def item (count : groups*copies=R+1) (u : Fin (R+1)) (tile : Fin V) (old : ℕ)
    (hg : 0<g) (small : g≤link) (room : r*(2*field+R*link)≤V*g)
    (a : Run R r field link g u tile.val) : Item (groups*V) (old+4*(R+1)*V) ((R+1)*V) :=
  let group := teamBlocks groups copies count u
  let dst := match a.kind with
    | .zero => none
    | .free => some (.inr (finProdFinEquiv (u,tile)))
    | .cable side c => some (Layer.edgeEnd (FourSlot.pieceOrdinal old V hg small (by omega) room c) (!side))
  ⟨finProdFinEquiv (group.1,tile),group.2.val*g+a.first,a.width,dst,(match a.kind with | .free => a.first | _ => 0)⟩

/-- The exact interval installed at one reserved public address. -/
noncomputable def slot (count : groups*copies=R+1) (old : ℕ) (hg : 0<g) (small : g≤link)
    (room : r*(2*field+R*link)≤V*g) (i : Fin (6*(R+1)*V)) :
    Option (Item (groups*V) (old+4*(R+1)*V) ((R+1)*V)) :=
  let a := (ordinal R V).symm i
  ((runs (r:=r) (w:=field) a.1 a.2.1.val hg small)[a.2.2.val]?).map (item count a.1 a.2.1 old hg small room)

/-- Physical input wires for the old port owner and start, and the new
endpoint start. All three banks use most-significant-first words. -/
structure Inputs (σ : Type*) (p m n w : ℕ) where
  /-- Public bits of the original host site number for each old port. -/
  owner : Fin p → Fin w → σ
  /-- Public bits of the within-site base address of each old port. -/
  oldStart : Fin p → Fin w → σ
  /-- Public bits of the new within-site base address of each cable end or port. -/
  newStart : End m n → Fin w → σ

variable {σ : Type*} {p m n w slots : ℕ} [Fintype σ] (f : Inputs σ p m n w)

/-- The actual source site and interval obtained from the addressed bit columns. -/
def Inputs.parsed (x : σ → Bool) (a : Item p m n) : Parsed :=
  ⟨value (x ∘ f.owner a.port),⟨value (x ∘ f.oldStart a.port)+a.offset,a.span,
    a.endpoint.map fun e => value (x ∘ f.newStart e)+a.displacement⟩⟩

/-- The interval widths and both addressed starts are representable in the public word. -/
def Inputs.Fits (x : σ → Bool) (a : Item p m n) : Prop :=
  value (x ∘ f.oldStart a.port)+a.offset < 2^w ∧ a.span < 2^w ∧
    ∀ e, a.endpoint=some e → value (x ∘ f.newStart e)+a.displacement < 2^w

def lit (v : ℕ) (j : Fin w) : Expr σ := .const (v.testBit (w-1-j.val))

def plus (v : Fin w → σ) (a : ℕ) := addWord (fun j => .input (v j)) (lit a)

def scalar (a : Item p m n) (k : Fin 4) : Fin w → Expr σ :=
  ![(fun j => .input (f.owner a.port j)),plus (f.oldStart a.port) a.offset,lit a.span,
    (match a.endpoint with | none => lit 0 | some e => plus (f.newStart e) a.displacement)] k

def expr (rows : Fin slots → Option (Item p m n)) : Pin slots w → Expr σ
  | (i,c) => match rows i with
    | none => .const false
    | some a => match c with
      | .inl false => .const (decide (0<a.span))
      | .inl true => .const a.endpoint.isSome
      | .inr (k,j) => scalar f a k j

/-- Actual shared Boolean circuit. Each scalar is a selection or one
ordinary word addition with a static lane offset. -/
noncomputable def frame (rows : Fin slots → Option (Item p m n)) : Frame σ (Pin slots w) :=
  (Frame.initial id).step (expr f rows)

end Packing.SewnField.Fragment.Tile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFinalCellFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Crossing Shortening CellSparse CellAddresses InheritedBank BankBoxOrdinal DiagonalTallyCellReports
open scoped Classical

set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

variable {D s n p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin n)
  (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site)

/-- All internally guessed cable bits and the allocated persistent site slabs. -/
noncomputable def privateBits (c : ℕ) := guessedSize N cell c + siteSize N cell c (fun v => (state v).size)

/-- The count block immediately follows all the physical external ports. -/
noncomputable def countBase (c : ℕ) := privateBits N cell state c + suppliedSize N cell c

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnTileSemantic
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Fragment.Tile CellAddressCircuit ParseBatchSort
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
local notation "lane" => groupedLane G V hV groups copies count
include hV in
theorem tile_room_C322 : r*(2*w₀+R*link) ≤ V*g := gridRoom G hV
local notation "room" => tile_room_C322 G hV
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) (BlockHosts.groupOwner (N := FineView.layout N lane) (V := V) h)

local notation "params" => (⟨R,r,w₀,link,g,V⟩ : FieldExport.Params)
variable (oldEdge : N.Edge ↪ Fin old) (oldPort : (Fin groups × Fin V) ↪ Fin (groups*V))
local notation "edge" => FieldExport.mergedEdges params (⟨hg,small,room⟩ : (params).Valid) oldEdge
local notation "port" => (finProdFinEquiv : FreeBlock R V ≃ Fin ((R+1)*V)).toEmbedding

variable {σ : Type*} {W : ℕ} (f : Inputs σ (groups*V) (old+4*(R+1)*V) ((R+1)*V) W)
    (x : σ → Bool) (owner : N.Site → ℕ)

/-- Values of the physical endpoint columns consumed by the tile fragment frame. -/
structure TileColumns : Prop where
  /-- The name of the site that originally hosts the grouped input port. -/
  site : ∀ p, value (x ∘ f.owner (finProdFinEquiv p)) = owner (N.attach p)
  /-- The old site-local input offset of the entire grouped port. -/
  original : ∀ v (a : Attached N v), value (x ∘ f.oldStart (finProdFinEquiv a.val)) =
    portStart N oldEdge oldPort v a
  /-- The new site-local offset of each remaining port. -/
  live : ∀ v (a : Attached out v), value (x ∘ f.newStart (.inr (port a.val))) =
    portStart out edge port v a
  /-- The new site-local offset of the low endpoint, including a shared loop. -/
  source : ∀ c : Cables R r w₀ link g, value (x ∘ f.newStart (Layer.edgeEnd (edge (.inr c)) true)) =
    wireStart out edge port ((out).src (.inr c)) ⟨.inr c,Or.inl rfl⟩
  /-- The new site-local offset of the high endpoint, including a shared loop. -/
  dest : ∀ c : Cables R r w₀ link g, value (x ∘ f.newStart (Layer.edgeEnd (edge (.inr c)) false)) =
    wireStart out edge port ((out).dst (.inr c)) ⟨.inr c,Or.inr rfl⟩

variable (v : N.Site) (a : Attached N v) (i : Fin copies)

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnTileViews
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment.Tile

open CellAddressCircuit CellAddressViews Inherited Crossing ParseBatchSort VPVNP.VerifierNetwork

variable {γ σ τ : Type*} [Fintype γ] [Fintype σ] [Fintype τ]
variable {s old p m n C C' d d' k k' w : ℕ}

/-- Shared upstream pins followed by the two virtual singleton-cell view tables. -/
abbrev Banks (γ : Type*) (s old p m n w : ℕ) :=
  γ ⊕ ((View s old p s × Fin w) ⊕ (View s m n s × Fin w))

variable (F : Fields s old p C d k w σ) (B : Fields s m n C' d' k' w τ)
variable (oldPin : σ → γ) (newPin : τ → γ)

/-- Gather both virtual singleton-cell passes on the same shared upstream pins. -/
noncomputable def physicalBase : Frame γ (Banks γ s old p m n w) :=
  (parallelFrame ((Views.frame F).subst (Frame.initial oldPin)) ((Views.frame B).subst (Frame.initial newPin))).withInput

/-- Actual physical sources of the four frozen fragment words. -/
def physicalFields (hd : d≤w) (zero : γ) : Inputs (Banks γ s old p m n w) p m n w where
  owner a j := .inl (widthPins hd zero (oldPin ∘ F.ptr (.inr a)) j)
  oldStart a j := .inr (.inl (.inl (.inr a),j))
  newStart e j := .inr (.inr (.inl e,j))

/-- The complete source of frozen tile fragments after the common geometry
state. Old and new coordinate fields may be wired to different subbanks. -/
noncomputable def physicalFrame {slots : ℕ} (hd : d≤w) (zero : γ) (rows : Fin slots → Option (Item p m n)) :
    Frame γ (Pin slots w) :=
  (frame (physicalFields F oldPin hd zero) rows).subst (physicalBase F B oldPin newPin)

end Packing.SewnField.Fragment.Tile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBottomScalarWiring
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ne np qe qa : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "ord" => sourceOrder G channelID groupID v

/-- Public original-box capacity in the scalar specialization. -/
noncomputable def scalarSlab (capFine : ℕ) (fit : GridBoxes.stride N cell v ≤ capFine) : Slab :=
  ⟨guessedSize N cell v,suppliedSize N cell v,capFine,incoming G v,0,0,fit,le_rfl⟩

/-- The exact public cable padding condition on a compact one-copy grouped input. -/
def publicPad (input : Fin (incoming G v) → Bool) : Prop :=
  ∀ q : {q : Q // src q = v ∨ dst q = v}, pack.ZeroPad q.val (fun k => input (ord (.inl ⟨q,k⟩)))

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBottomScalarValue
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ne np qe qa : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner

local notation "fineIndex" => publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "slab₀" => scalarSlab (src := src) (dst := dst) (H := H) N cell position width owner v

/-- Read one copy's true incidence vector from the cable-major repeated public input. -/
noncomputable def scalarSlice (copies : ℕ) (input : Fin (incoming (BottomRepeat.wide G copies) v) → Bool)
    (i : Fin copies) (j : Fin (incoming G v)) : Bool :=
  input (sourceOrder (BottomRepeat.wide G copies) channelID groupID v
    (BottomRepeat.repeatInput G v copies i ((sourceOrder G channelID groupID v).symm j)))

local notation "slice₀" => scalarSlice (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v

/-- Pull back the true grouped input to the compact fine supplied lanes. -/
noncomputable def scalarFine (copies : ℕ) (input : Fin (incoming (BottomRepeat.wide G copies) v) → Bool)
    (i : Fin copies) (j : Fin (suppliedSize N cell v)) : Bool := slice₀ copies input i (fineIndex j)

local notation "fine₀" => scalarFine N cell position pack width owner lane aligned edgeID portID channelID groupID v

/-- The unique physical work prefix for a tuple of independent original fine-wire guesses. -/
noncomputable def scalarWork (copies capFine : ℕ) (fit : GridBoxes.stride N cell v ≤ capFine)
    (input : Fin (incoming (BottomRepeat.wide G copies) v) → Bool)
    (g : Fin copies → Fin (guessedSize N cell v) → Bool) :
    Fin (copies*(slab₀ capFine fit).stride) → Bool :=
  ((slab₀ capFine fit).checkedGuessEquiv copies (fine₀ copies input) (slice₀ copies input) (fun _ => Fin.elim0) g).val

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteBottomGridModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FiniteBottom

open Crossing CellAddresses Inherited BottomGridBank
open scoped BigOperators Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable {F : Type*} [Field F] [Fintype F]

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "grid" => Network.uniformGrid (Network.cellNetwork N cell position) src dst H

local notation "slab₀" => scalarSlab (src := src) (dst := dst) (H := H) N cell position width owner v

local notation "fs" => scalarFactors N cell v siteID edgeID portID
local notation "W" => wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v

/-- The actual immutable bottom site with one scalar gadget factor per fine
site, followed by its fine ties and both physical padding checks. -/
noncomputable def finiteBorn (T : N.Tables F) (copies capFine : ℕ) (fit : GridBoxes.stride N cell v ≤ capFine) :
    Site :=
  BottomRepeat.bornWith G channelID groupID v copies capFine (slab₀ capFine fit).stride (fs T ++ W capFine)

/-- The true repeated packed grid table, with the copies sharing each
physical incidence word and the original fine bits occupying their named group slots. -/
noncomputable abbrev repeatedTable (T : N.Tables F) (copies : ℕ) : (BottomRepeat.wide G copies).Tables F :=
  ((grid).repeatGrid copies).externalTables _ (Network.repeatLane width lane copies) owner
    (fun p => aligned p.2) ((grid).repeatTables copies (pack.tables (N.cellTables cell position T)))

end Packing.FiniteBottom

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBundleGeometryOperands
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open CellAddressCircuit CellAddressPhysical Crossing ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

/-- Receive-bank base plus the reserved public report gap for every cell, and validity. -/
abbrev Config (C w : ℕ) := (Fin C × Fin w) ⊕ Unit

variable {J s m n C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

abbrev Work (σ : Type*) (J s m n C w : ℕ) :=
  σ ⊕ (((Fin J × Fin w) ⊕ Config C w) ⊕
    ((CellAddressViews.View s m n C × Fin w) ⊕ (SuppliedOffsets.Result m n C × Fin w)))

noncomputable def work (old : Fin J → Fin s) (desc : ℕ) (cfg : Frame σ (Config C w)) :
    Frame σ (Work σ J s m n C w) :=
  let scan := (descriptionPrefix J k w desc).subst (Frame.initial (fun q => F.owner (old q.1) q.2))
  (parallelFrame (parallelFrame scan cfg) (parallelFrame (CellAddressViews.frame F) (SuppliedOffsets.frame F))).withInput

def supplyArg (c : Fin C) : Fin w ⊕ Fin w → Expr (Work σ J s m n C w)
  | .inl j => .input (.inr (.inl (.inr (.inl (c,j)))))
  | .inr j => .input (.inr (.inr (.inr (.inr c,j))))

def emitGeometry (old : Fin J → Fin s) : Operands J C k w → Expr (Work σ J s m n C w)
  | .inl (i,.inl j) => .input (.inl (F.owner (old i) j))
  | .inl (i,.inr (false,j)) => .input (.inr (.inl (.inl (i,j))))
  | .inl (i,.inr (true,j)) => .input (.inr (.inr (.inl (.inr (.inl (old i)),j))))
  | .inr (.inl (c,j)) => plugExpr (supplyArg c) (OAI.Computability.BorderVNP.Packing.Word.formula w Word.Op.add j)
  | .inr (.inr _) => .input (.inr (.inl (.inr (.inr ()))))

/-- Sparse public geometry program for all dynamic operands of the bundle sort. -/
noncomputable def geometryOperands (old : Fin J → Fin s) (desc : ℕ) (cfg : Frame σ (Config C w)) :
    Frame σ (Operands J C k w) := (work F old desc cfg).step (emitGeometry F old)

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBundleGeometryHeaders
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA Diagonal.ExternalSew
open VPVNP.VerifierNetwork ParseBatchSort PackedHistogram CellPacketGeometry

variable {D s m n C d k w J : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- Original-row public header program, prior to marker insertion and stable sorting. -/
noncomputable def geometryHeaders (old : Fin J → Fin s) (desc : ℕ) (cfg : Frame σ (Config C w))
    (shape : Fin J → Shape) : Frame σ (Pins J k w) :=
  headerFrame F.cells shape (geometryOperands F old desc cfg)

variable {N M : Network D P bits} (retain : Retains N M)
variable (cell : M.Site → Fin C) (aux : M.Site → ℕ) (siteID : M.Site ↪ Fin s)
variable (edgeID : M.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {x : σ → Bool} (net : Represents M cell aux siteID edgeID portID F x)
variable (code : ∀ c, (F.cells c).val = c.val)
variable (fit : ∀ c, guessedSize M cell c+siteSize M cell c aux+suppliedSize M cell c < 2^w)

include net code fit

variable {A b : ℕ}

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBundleBankConfig
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA Diagonal.ExternalSew
open VPVNP.VerifierNetwork ParseBatchSort PackedHistogram CellPacketGeometry
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ : Type*} [Fintype σ] {w : ℕ}

noncomputable def configPin (banks : CellBanks.Layout) (gap : ℕ) : Config banks.cells w → Expr Unit
  | .inl (c,j) => fixed (Fin.ofNat (2^w) (banks.bank c.val+gap)) j
  | .inr _ => .input ()

/-- Public fixed-stride receive-base and reserved-gap words plus the actual validity gate. -/
noncomputable def bankConfig (banks : CellBanks.Layout) (gap : ℕ) (valid : Frame σ Unit) :
    Frame σ (Config banks.cells w) := valid.step (configPin banks gap)

variable {D s m n d k J A b : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
variable {N M : Network D P bits} (retain : Retains N M) (banks : CellBanks.Layout)
variable (cell : M.Site → Fin banks.cells) (aux : M.Site → ℕ) (siteID : M.Site ↪ Fin s)
variable (edgeID : M.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable (F : Fields s m n banks.cells d k w σ) {x : σ → Bool}
variable (net : Represents M cell aux siteID edgeID portID F x)
variable (code : ∀ c, (F.cells c).val = c.val)
variable (fit : ∀ c, guessedSize M cell c+siteSize M cell c aux+suppliedSize M cell c < 2^w)

include net code fit

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteSewnFieldDirectory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew FiniteDiagonal
open scoped Classical

variable {D : ℕ} {A P U Free Cable : Type} [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {width : A → ℕ} (N : Network D A width) (lane : P ↪ Σ a, Fin (width a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)
    {be bp : ℕ} (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp)
    {F : Type*} [Field F] {T : N.Tables F} (S : FieldSiteDirectory N T) (loc : ∀ v, (S.site v).Local)

local notation "out" => Network.packExternal (Bundle.layout B) gw owner
local notation "source" => sewnRead N lane B gw freeLane owner aligned S.edgeID S.portID edge port

/-- Original site's private source numbering pulled back through its true
incoming-width equality. -/
noncomputable def programRead (v : N.Site) (k : Fin (S.site v).incoming) : Option (Fin (incoming out v)) :=
  source v (Fin.cast (S.incoming v) k)

local notation "read₀" => programRead N lane B gw freeLane owner aligned edge port S

/-- The current terminal program retains every original box and scalar
visit and appends the real zero/equality interval constraints for sewing. -/
noncomputable def sewnSite (v : N.Site) : Site :=
  stage (S.site v) (incoming out v) (intervals (read₀ v))

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnRecordCompile
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField Crossing PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

/-- Index a bit of a source site’s work or total-size word. -/
abbrev Amounts (s w : ℕ) := Fin s × Bool × Fin w
/-- Input pins for the merged fragment together with its source-site amount table. -/
abbrev Columns (s n w : ℕ) := Fragment.Pin n w ⊕ Amounts s w

variable {s n w : ℕ} (code : Fin s ↪ Fin (2^w))

noncomputable def amount (b : Bool) : Frame (Columns s n w) (Fin n × Fin w) :=
  PackedLookup.lookup (layout (Fin s) (Fin n)) code (fun v j => .input (.inr (v,b,j))) (fun i j => .input (.inl (i,.inr (0,j))))

def readPin : Input n w → Columns s n w ⊕ ((Fin n × Fin w) ⊕ (Fin n × Fin w))
  | .inl z => .inl (.inl z)
  | .inr (i,b,j) => .inr (if b then .inr (i,j) else .inl (i,j))

/-- Look up both true old site prefixes once per active owner in the maximal sparse rectangle. -/
noncomputable def addressFrame : Frame (Columns s n w) (Input n w) :=
  (parallelFrame (amount code false) (amount code true)).withInput.select readPin

variable {σ : Type*} [Fintype σ] (raw : Frame σ (Fragment.Pin n w)) (col : Amounts s w → σ)

noncomputable def together :=
  parallelFrame ((Fragment.maximal n w).subst raw) (Frame.initial col)

/-- The original state, its true geometry, maximal sparse sort, and two authenticated prefix reads. -/
noncomputable def sourceFrame := (addressFrame code).subst (together raw col)

/-- All public sewing words of the new immutable terminal site section. -/
noncomputable def tape := (frame n w).subst (sourceFrame code raw col)

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPublicSubdivision
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Cover Crossing Shortening Epoch.Round InheritedBank
open scoped Classical

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (routes : N.WireRoutes) (oldID : N.Edge ↪ Fin m)
    (newID : (N.subdivide routes).Edge ↪ Fin n) (portID : P ↪ Fin np)

/-- Charge the serialized public part of each installed lineage to its own site. -/
def publicProgramData {Q : Type} [Fintype Q] {widths : Q → ℕ} {layout : Network D Q widths}
    (programs : Site.Programs layout) : RecordData layout :=
  ⟨fun v => (programs v).program.publicNodes,fun v => (programs v).program.expandedLoad⟩

end Packing.Inherited.Subdivision

namespace Epoch.Round.InitialSites

open Cover Crossing Shortening Packing.Inherited Packing.Inherited.Subdivision
open scoped Classical

variable {D d m n np : ℕ} {P I : Type} [Fintype P] [Fintype I] {R : Type*} [CommSemiring R]
    {bits : P → ℕ} {L δ : ℝ} {hδ : 0 < δ} {p : PlacedPack D P bits R I d} (s : InitialSites p L hδ)
    (oldID : s.pack.layout.Edge ↪ Fin m)
    (newID : (s.pack.layout.subdivide (s.routes.routes δ)).Edge ↪ Fin n) (portID : P ↪ Fin np)

/-- Install the actual old and relay programs at the sites of the realized physical leaf. -/
noncomputable def installedPublicPrograms (old : Site.Programs s.pack.layout) : Site.Programs p.pack.layout :=
  cast (congrArg (fun q : PlacedPack D P bits R I d => Site.Programs q.pack.layout) s.realizes.symm)
    (subdividePrivatePrograms s.pack.layout (s.routes.routes δ) oldID newID portID old)

end Epoch.Round.InitialSites

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryOuterPrivateSites
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 2500

universe u

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

/-- Present the same stored site programs using another enumeration of the same finite ports. -/
noncomputable def changePrivateInstance {D : ℕ} {Q : Type} {widths : Q → ℕ} (N : Network D Q widths)
    {fin fin' : Fintype Q} (old : @Site.Programs D Q fin widths N) : @Site.Programs D Q fin' widths N :=
  fun v => (old v).castWidth (incoming_instances N v)

/-- Transport the entire program family along the stored equality of its layout. -/
def samePrivatePrograms {N M : Network D P bits} (h : N = M) (old : Site.Programs N) : Site.Programs M :=
  h ▸ old

variable {m start T : ℕ} [NeZero D] {K : Type} [Field K]
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start}

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    (c : Fin (fan S) → Admissible good t) (old : ∀ i, Site.Programs (c i).val.pack.layout)

/-- Real initial subdivision of one child, including the true old/new cable and port rows. -/
noncomputable def installedPrivatePrograms (i : Fin (fan S)) : Site.Programs (E.view 0 ((E.run c).flat i)).pack.layout := by
  let run := E.run c
  let a := run.initialSites i
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let saved := congrArg (fun p => p.pack.layout) a.realizes.symm
  let raw := RowTrace.sameRows orig (c i).val.rows
  let new := raw.siteRoutes a.routes S.radius
  let prior := samePrivatePrograms orig (old i)
  exact samePrivatePrograms saved (Subdivision.subdividePrivatePrograms a.pack.layout (a.routes.routes S.radius)
    raw.edge new.edge (rows.ports 0) (changePrivateInstance _ prior))

/-- Executable private banks at the actual saved outer state produced by this histogram. -/
noncomputable def privatePrograms (number : e.Entry → ℕ) (q : E.F.Hist (E.run c).flat) :
    Site.Programs ((E.term c q).val.pack.layout) :=
  changePrivateInstance _ (E.F.flatPrivatePrograms E.saveNames rows number (E.run c).flat (E.installedPrivatePrograms rows c old) q)

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)

/-- The complete physical program family emitted by one active outer step. -/
noncomputable def stepPrivatePrograms {n : ℕ} (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (old : ∀ j, Site.Programs (c j).val.pack.layout) :
    ∀ q : (M.epoch n c).Index, Site.Programs ((M.epoch n c).term q).val.pack.layout := by
  unfold Machine.epoch
  rw [dite_eq_left hn]
  exact (M n hn).privatePrograms (rows n hn) c old number

variable (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)

/-- Full recursive private bank of the actual attained outer history. -/
noncomputable def historyPrivatePrograms :
    (n : ℕ) → n ≤ T → (q : (packHistory bottom M.epoch n).Index) →
    Site.Programs ((packHistory bottom M.epoch n).term q).val.pack.layout
  | 0, _, _ => base
  | n+1, hn, q =>
    M.stepPrivatePrograms rows number (Nat.lt_of_succ_le hn)
      (fun j => (packHistory bottom M.epoch n).term (q.1 j))
      (fun j => historyPrivatePrograms n (Nat.le_of_succ_le hn) (q.1 j)) q.2

variable (q : (packHistory bottom M.epoch T).Index)

/-- Executable site programs of the genuine flattened terminal network of the chosen outer history. -/
noncomputable def terminalPrivatePrograms :
    Site.Programs (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout := fun v =>
  (M.historyPrivatePrograms rows number bottom base T le_rfl q v).castWidth
    ((incoming_instances _ _).trans (Flat.incoming_eq T ((packHistory bottom M.epoch T).term q).val.pack v).symm)

end Machine
end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPublicReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening CellSparse
open scoped Classical

/-- Exact public count and expanded work of a family of physical site programs. -/
abbrev Site.Programs.bankFields {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    (pr : Site.Programs N) : Epoch.Round.RecordData N := Subdivision.publicProgramData pr

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited InheritedBank Epoch.Round CellSparse
open scoped Classical
attribute [local instance] portFintype

variable {D m k d d' : ℕ} [NeZero D] {I P K Bin : Type} [Fintype P] [Fintype I] [Fintype Bin] [Field K]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin d' child) (e : PaidIdentity K D m)
    (q : s.Index e) (old : ∀ j, Site.Programs (child j).pack.layout) (data : ∀ j, RecordData (child j).pack.layout)
    {ns ne np : ℕ} (sites : (s.result e q).pack.layout.Site ↪ Fin ns) (edges : (s.result e q).pack.layout.Edge ↪ Fin ne)
    (ports : Fin k × P ↪ Fin np) (seeds : ((I → Deck (d'+1)) × Bin) → ℕ) (number : e.Entry → ℕ)

namespace Stage

end Stage

namespace Program

variable {rounds : ℕ} {A : ℕ → Type*} {B : Fin rounds → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
  (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

omit [Field K] [NeZero D] in
set_option maxHeartbeats 1800000 in
theorem nested_bankRelation (R : Site → ℕ → ℕ → Prop) (n : ℕ) (flat : Fin (k^n) → A 0)
    (data : ∀ i, RecordData (view 0 (flat i)).pack.layout) (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (base : ∀ i v, R (pr i v).program ((data i).prior v) ((data i).payload v)) :
    ∀ v, let fields := parallelLeafData view n flat data
         let programs := nestedPrivatePrograms (fun x => (view 0 x).pack) n flat pr
         R (programs v).program (fields.prior v) (fields.payload v) := by
  induction n with
  | zero =>
    intro v fields programs
    exact base 0 v
  | succ n ih =>
    rintro ⟨j,v⟩
    exact ih (fun x => flat (copyIndex k n (j,x))) (fun x => data (copyIndex k n (j,x)))
      (fun x => pr (copyIndex k n (j,x))) (fun x => base _) v

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end


