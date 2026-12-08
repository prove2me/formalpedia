-- Prove2me | Definitions.hex_0c.hex_29.Def_BorderChosen433D03
-- name    : BorderChosen433D03
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T18:54:55.619393+00:00
-- url     : https://prove2.me/theorems/0c290b36-9519-506c-8dd2-0e8a49b6b736
-- title:
--   Named node execution and the chosen signed calendar
-- statement:
--   These definitions assemble a seed plan, port headers, program inputs and result fields for named nodes. They record the node schedule and its cost bounds, and specify the physical memory regions and clocks used by the signed task and its reader. These definitions assemble the frozen history, seed initialization, node steps and timing information for a signed computation. At each permitted length the calendar supplies a blank physical layout and a signed task with the required address space and common raw header. Adapted from OpenAI’s Lean proofs under Apache 2.0.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/DiagonalChosenSignedCalendar.lean

import Mathlib
import Definitions.hex_01.hex_74.Def_BorderChosen433D03B
import Definitions.hex_1e.hex_55.Def_BorderChosen433D01
import Definitions.hex_c2.hex_b1.Def_BorderChosen433D02
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_c6.hex_46.Def_BorderMachine433D04
import Definitions.hex_29.hex_51.Def_BorderPhysical433D01
import Definitions.hex_e5.hex_f7.Def_BorderPhysical433D02
import Definitions.hex_a9.hex_2e.Def_BorderSite433
import Definitions.hex_ff.hex_b6.Def_BorderStretchReader433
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

/-- The assigned physical boundary pins, including the two per-site widths. -/
noncomputable abbrev OuterWidthPins (S : SiteSchedule e) (start : ℕ) (shape : ℕ → Shape) (w t : ℕ) :=
  WithWidths (Pins S start shape w t) (shape t).sites w

/-- The assigned physical pins of one source stage, including the two per-site widths. -/
noncomputable abbrev InnerWidthPins (S : SiteSchedule e) (start t : ℕ) (V E : ℕ → ℕ) (w j : ℕ) :=
  WithWidths (S.source.StatePins S.last (S.high (offset S start t)) V E w j) (V j) w









namespace Compilation

variable (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)
    (preFrame : Frame (Fin (fan S) × OuterWidthPins S start shape w t) (Fin (fan S) × InnerWidthPins S start t V E w 0))
    (step : Steps S.fanIn S.rounds (InnerWidthPins S start t V E w) (Count S start t (fun _ => w)))

variable (rows : A.epoch.F.SiteRows) (number : e.Entry → ℕ)
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t) (old : ∀ i, Site.Programs (c i).val.pack.layout)
    (q : A.epoch.F.Hist (A.epoch.run c).flat) (x : Fin (fan S) × OuterWidthPins S start shape w t → Bool)

end Compilation
end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeTimedScaleModes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamScales TeamSite Filter
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

/-- At one true physical geometry, all installed packet and literal assignments
have the reference contribution and the charged evaluator contribution. The initial
RAM ticks, burst bound and private cutoff are the manuscript's actual rounded values. -/
def PacketModesAtScale {Q Γ : Type} [Fintype Q] {m g r n R w e : ℕ} {α ξ : ℝ}
    (eval : Code) (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ)
    (geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark)
      ((withStartup eval).slots+1) 64 32 α ξ r n R w e) : Prop :=
  let P := (withStartup eval).program
  let physical := TimedProcessor.machine P lib mark
  ∀ (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (advice : Fin (R+1) → Fin r → Bool)
    (free : Fin (R+1) → Fin r → Fin (freeWidth physical α 32 64 r w n) → Bool)
    {d : ℕ} (pack : Fin (R+1) → ReferencePacket w d) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool),
    let S := TimedProcessor.scaleData P lib mark geo pub reg advice free
    let G := wiringWith physical P (S.withPacket pack) d (link ξ (R+1) n) n e geo.fits
    (∀ u, (args u).Fitted G u (pack u) (pub u) (adviceOffsetWith physical r 32 64 w n)) →
    Diagonal.signedContraction G.slot pin =
      (if pin=(pack 0).reference then 1 else 0) +
      ∑ ext, ∏ u, positiveMaskedNativeValue G eval (TeamSiteEvents.macros lib (n^25+1))
        pub reg args pin (ticks ξ r n) (TeamScales.width n (1/2)) (n^25) ext u

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeTimedArena
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator TeamSite TeamScales
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

/-- The addresses consumed by the unit branch and the common header reader in a
contiguous physical arena. The live and substituted index each have a full pin region. -/
def StartupArena.unitAddresses {w d : ℕ} (A : StartupArena) (off : ℕ) (p : ReferencePacket w d) : UnitAddresses :=
  ⟨A.header,A.broadcastBase,A.ibase,A.hbase,A.dense+p.offset,⟨off,A.copied,A.dense⟩⟩

/-- The physical input precedes all scratch regions. The literal length includes
the executable prefix of the actual timed machine and its whole free suffix. -/
noncomputable def programArena (physical : UniversalMachine.Program)
    (R r w n free link header copied : ℕ) : StartupArena :=
  ⟨R+1,r,entryLiteral physical (w+1) n (prefixCapacity r 32 64 w n+1+free),link,header,copied⟩

variable {Q Γ : Type} [Fintype Q] {m g r n R w e d : ℕ} {α ξ : ℝ}
variable (eval : Code) (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ)
variable (geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark)
  ((withStartup eval).slots+1) 64 32 α ξ r n R w e)

/-- The exact wired native decomposition on allocated scalar operands, for
arbitrary evaluator fields, private data literals, initial registers and live pins. -/
def AllocatedPacketModes (header copied : ℕ) (pack : Fin (R+1) → ReferencePacket w d) : Prop :=
  let P := (withStartup eval).program
  let physical := TimedProcessor.machine P lib mark
  let free := freeWidth physical α 32 64 r w n
  let A := programArena physical R r w n free (link ξ (R+1) n) header copied
  let off := adviceOffsetWith physical r 32 64 w n
  let args := fun u => A.unitAddresses off (pack u)
  ∀ (extra : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (fields : Fin (R+1) → Fin r → Fin free → Bool) (pin : Fin d → Bool),
    let pub := fun u => (A.operands u off (pack u)).bank (extra u)
    let S := TimedProcessor.scaleData P lib mark geo pub reg (fun _ _ => false) fields
    let G := wiringWith physical P (S.withPacket pack) d (link ξ (R+1) n) n e geo.fits
    Diagonal.signedContraction G.slot pin =
      (if pin=(pack 0).reference then 1 else 0) +
      ∑ ext, ∏ u, positiveMaskedNativeValue G eval (TeamSiteEvents.macros lib (n^25+1))
        pub reg args pin (ticks ξ r n) (TeamScales.width n (1/2)) (n^25) ext u

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSchemaLeaves
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing CellSparse Shortening.StaticRows BankJoint

open scoped Classical

variable {V : Type} [Fintype V] (rs : V → List Record) (holes w : ℕ)

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)

/-- The fixed template bounds every tagged seed row, even when scalar data depend on the profile. -/
noncomputable def birthTagBound := ∑ v : TemplateSite e, ∑ i : Fin (rows e first v).length,
  (markedCode (rows e first v)[i]).length

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedNamedResultFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open CellAddressCircuit Shortening.PublicEndpoints PackedHistoryCircuit.TerminalCells

/-- Static fields in the common source frame, using the geometric output
selectors, literal bit selectors, and fixed successor rectangle sizes. -/
def Ports.sharedResultFields {np v e v' e' w : ℕ} {B σ τ : Type*}
    (header : Ports np) (fit : v ≤ 2^w) (pin : Inputs B v e w w → σ)
    (sv : v = v') (se : e = e') (select : σ ⊕ Bool → τ) :
    Fields v' e' np 1 w 0 w τ :=
  ((endpointFields fit pin header.host header.width).castRect sv se).mapPins select

end Packing.Inherited.WorkWords

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicRelative Shortening.PublicParallel
open Shortening.StaticRows Shortening.CombiningStep Shortening.PublicEndpoints Packing Inherited CellAddressCircuit
open DirectoryCircuit Diagonal.ExternalSew.FieldExport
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


variable (header : WorkWords.Ports np) (port : Port k P i.val ↪ Fin np)
    (oldReads : ∀ j, header.Reads (c j).val.placed.pack.layout (c j).val.names.sites port)
    (small : (WorkWords.PortTable.mk _ port header).Widths (Shortening.Adaptive.width bits k i.val) w)








end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistorySeedPlan
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch Packing Shortening PublicCapacity Diagonal Diagonal.ExternalSew
open TeamScales Filter EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

local notation "axes" => Fintype.card (Cube D)


/-- The realized geometry circuit uses the actual grouped seed port type,
real channel width and immutable tape length on the chosen bottom cover. -/
structure SeedPlan (n r d T copies headerFactor Q : ℕ) where
  /-- Every selected epoch is above the preparation cutoff. -/
  deep : S.floor+1+S.drop*T ≤ d+1
  /-- Concrete compiled sparse histories for the repeated physical grouped grid. -/
  compiled : Compiled (fun _ : Fin (GridHosts.tileCount axes d) => copies*GridHosts.inputBlockWidth r n axes d) deep
    (boundaryBudget S (initialMass (D:=D) n r d copies headerFactor))
    (innerCap S (initialMass (D:=D) n r d copies headerFactor)) (60*logWidth r n)
  /-- Exact initial grid identifiers fit in the common processor word. -/
  fits : GridHosts.tileCount axes d ≤ 2^(60*logWidth r n)
  /-- Every repeated channel width fits in that word. -/
  small : copies*DeckGrid.seedChannelWidth n r axes d < 2^(60*logWidth r n)
  /-- The complete concrete gate list and literal profile bits fit the execution budget. -/
  within : WithinHistoryBudget S (r:=r) (n:=n) _ deep (initialMass (D:=D) n r d copies headerFactor) Q compiled

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedNamedPortHeaders
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Shortening.Adaptive Diagonal.ExternalSew.RowTrace
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open scoped Classical

variable {P : Type} {np : ℕ} (p : Ports np) (leaf : P ↪ Fin np) (k : ℕ) (V : ℕ → ℕ)

/-- The stage's grouped headers indexed by the very same copy-and-port
rectangle used to replay the persistent site programs. -/
def Ports.nested {np : ℕ} (p : Ports np) (k : ℕ) (V : ℕ → ℕ) : (j : ℕ) → Ports (Parallel.nestedCapacity k np j)
  | 0 => p
  | j+1 => (p.nested k V j).parallel k (V j)

/-- There is one header per grouped argument slot in each leaf. -/
theorem nested_count (k np j : ℕ) : Parallel.nestedCapacity k np j = k^j*np := by
  induction j with
  | zero => simp [Parallel.nestedCapacity]
  | succ j ih => rw [Parallel.nestedCapacity,ih,pow_succ]; ac_rfl

open Crossing Epoch Epoch.Round Cover Packing
open scoped BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
variable (S : SiteSchedule e) (start : ℕ)

/-- Grouped port header on the public boundary of each outer epoch. The
terminal flattening relabels ports, retaining their compiled numerical slots. -/
noncomputable def Ports.outer {np : ℕ} (p : Ports np) (S : SiteSchedule e) (start : ℕ) : (t : ℕ) → Ports (SelectedSchedule.portCapacity S np t)
  | 0 => p
  | t+1 => (p.outer S start t).nested S.fanIn (fun j => (SelectedSchedule.before S start t j).sites) S.rounds

/-- Count grouped headers in an entire outer tree and an additional partial inner tree. -/
theorem path_count (t j : ℕ) :
    Parallel.nestedCapacity S.fanIn (SelectedSchedule.portCapacity S np t) j = S.fanIn^j * ((fan S)^t*np) := by
  have total (u : ℕ) : SelectedSchedule.portCapacity S np u = (fan S)^u*np := by
    induction u with
    | zero => simp [SelectedSchedule.portCapacity]
    | succ u ih => rw [SelectedSchedule.portCapacity,nested_count,ih,pow_succ]; dsimp only [fan]; ac_rfl
  rw [nested_count,total]

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGroupedPortFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule PackedHistoryCircuit.Normalized.EnrichedOuter
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {np w D : ℕ} {σ : Type*} [Fintype σ] (p : Ports np)

variable {P : Type} {bits : P → ℕ} (N : Network D P bits) {V : ℕ}
    (sites : N.Site ↪ Fin V) (id : P ↪ Fin np) (reads : p.Reads N sites id)
    (vf : V ≤ 2^w) (wf : ∀ i, p.width i < 2^w) (x : σ → Bool)

/-- Tile-indexed exterior bank of the physical grouped grid. -/
def grouped (tiles extent : ℕ) : Ports tiles := ⟨Fin.val,fun _ => extent⟩

variable {m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : PackedHistoryCircuit.Normalized.SiteSchedule e)
    {n r d copies T headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)





open TeamContraction EnrichedOuter.Boundary

variable {R time pins link inner : ℕ} {Edge : Type} (G : Wiring R r time pins link inner n Edge)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSharedNode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Shared

open Crossing Shortening Shortening.PublicDenseReceipt Shortening.SeedIntervals Shortening.StaticRows
open DirectoryCircuit CellAddressCircuit PackedHistoryCircuit VPVNP.VerifierNetwork
open scoped Classical

/-- Source, measured old fields, returned widths and guard before masking. -/
abbrev Front (Input Measured Widths : Type) := Input ⊕ (Measured ⊕ (Widths ⊕ Unit))
/-- The whole shared assignment after computing the old-width mask. -/
abbrev Context (Input Measured Widths : Type) (rows w : ℕ) := OldFields.Pin (Front Input Measured Widths) rows w

/-- The measured old operand in the unmasked source. -/
def operand {X Y Z : Type} (y : Y) : Front X Y Z := .inr (.inl y)
/-- An original child or histogram bit in the masked shared source. -/
def input {X Y Z : Type} {rows w : ℕ} (x : X) : Context X Y Z rows w := .inl (.inl x)
/-- A selected measurement bit in the masked shared source. -/
def selected {X Y Z : Type} {rows w : ℕ} (y : Y) : Context X Y Z rows w := .inl (operand y)
/-- A returned geometry or width bit in the masked shared source. -/
def widths {X Y Z : Type} {rows w : ℕ} (z : Z) : Context X Y Z rows w := .inl (.inr (.inr (.inl z)))
/-- The bank acceptance flag emitted by the checked width and geometry pass. -/
def guard {X Y Z : Type} {rows w : ℕ} : Context X Y Z rows w := .inl (.inr (.inr (.inr ())))
/-- One of the two shared Boolean constant wires. -/
def literal {X Y Z : Type} {rows w : ℕ} (b : Bool) : Context X Y Z rows w := .inr (.inr b)

variable {D rows w : ℕ} {Input MeasuredInput A Widths : Type}
    [Fintype Input] [Fintype MeasuredInput] [Fintype Widths] (O : Operands MeasuredInput A D rows w)
    (fromGeo : MeasuredInput → Input) (next : Frame Input (Widths ⊕ Unit))

/-- Run both selected passes and keep every original histogram and child tape wire. -/
noncomputable def front : Frame Input (Front Input O.Pin Widths) :=
  (parallelFrame (O.frame.subst (Frame.initial fromGeo)) next).withInput

/-- The sole preparatory mask for old holes and the two shared literal wires. -/
noncomputable def source : Frame Input (Context Input O.Pin Widths rows w) :=
  (OldFields.frame (mapPins (operand (X := Input) (Z := Widths)) O.pop) (mapColumns operand O.col)).subst
    (front O fromGeo next)

variable {Tape : Type} [Fintype Tape] (emit : Frame (Context Input O.Pin Widths rows w) Tape)

/-- The width-augmented geometry and guard keep their checked outputs; the complete
tape is installed next to them in the very same returned node. -/
noncomputable def install : Frame Input ((Widths ⊕ Tape) ⊕ Unit) :=
  (emit.withInput.select (Sum.elim (Sum.elim (Sum.inl ∘ widths) Sum.inr) (fun _ => .inl guard))).subst
    (source O fromGeo next)

end Packing.Inherited.FrozenTape.Shared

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
local notation3 (prettyPrint := false) "ports" => (header.nested k V i.val).parallel k (V i.val)

variable (rect : ∀ j : Fin b,V (j.val+1)=siteCapacity e (k*V j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (edgeRect : ∀ j : Fin b,E (j.val+1)=edgeCapacity e (k*E j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (fits : ∀ j : Fin b,V (j.val+1) ≤ 2^w) (hm : 0 < m)

/-- Projection of the true old child geometry, before any histogram. -/
def geoPin (z : Fin k × geo i.val) : input := .inl (z.1,.inl (.inl z.2))

/-- The merged old site rectangle is a literal initial interval of the current physical sites. -/
theorem rawFit {D m old seeds output w : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
    (rect : output = siteCapacity e old seeds) (fit : output ≤ 2^w) : old ≤ 2^w :=
  (Nat.le_add_right old (seeds*Fintype.card (TemplateSite e))).trans (rect.symm.le.trans fit)

/-- The true old work width or complete staged extent at the flattened child row. -/
noncomputable def oldWord (extent : Bool) : Fin (k*V i.val) → Fin w → ctx :=
  fun row j =>
    let a := finProdFinEquiv.symm row
    Shared.input (.inl (a.1,.inl (.inr (a.2,extent,j))))

/-- The exposed selected populations and the checked histogram digits drive the one fixed pass. -/
noncomputable def operands := selectedPass e (O) (Shared.selected (X := input) (Z := ww (i.val+1)) (rows := k*E i.val) (w := w))
  (fun a u j => Shared.input (.inr (a,u,j))) hm

/-- Every old local record is routed from its genuine child tape and old physical owner key. -/
noncomputable def carry : Frame ctx (FrozenTape.Pins (Fin k × S.Rows) (Fin k × S.Payload) w) :=
  let fit := rawFit e (rect i) (fits i)
  carryFrame ((Nat.le_mul_of_pos_left _ hk).trans fit) fit (fun z => Shared.input (.inl (z.1,.inr z.2)))

/-- The old widths are masked by measured occupancy and the fixed ports use their true grouped headers. -/
noncomputable def oldFields : Fields (k*V i.val) (k*E i.val) (Parallel.nestedCapacity k np (i.val+1)) 1 w 0 w ctx := OldFields.fields
  (mapColumns (Shared.operand (X := input) (Z := ww (i.val+1))) (O).col)
  (rawFit e (rect i) (fits i)) (ports).host (ports).width

/-- Select the actually returned geometry or the shared constant bit. -/
def resultPin : ((geo (i.val+1)) ⊕ Bool) → ctx := Sum.elim (Shared.widths ∘ Sum.inl) Shared.literal

/-- Successor incidence fields in the exact fixed site/cable rectangles. -/
noncomputable def newFields : Fields (siteCapacity e (k*V i.val) (Fintype.card (A i)))
    (edgeCapacity e (k*E i.val) (Fintype.card (A i))) (Parallel.nestedCapacity k np (i.val+1)) 1 w 0 w ctx :=
  let pin := fun z : Shortening.PublicEndpoints.Inputs
    (Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D)) (path.asPath.depth last high (i.val+1)+1) ⊕ ↥(path.catalog (i.val+1)))
    (V (i.val+1)) (E (i.val+1)) w w => (Sum.inr (Sum.inr z) : geo (i.val+1))
  @Ports.sharedResultFields (Parallel.nestedCapacity k np (i.val+1)) (V (i.val+1)) (E (i.val+1))
    (siteCapacity e (k*V i.val) (Fintype.card (A i))) (edgeCapacity e (k*E i.val) (Fintype.card (A i))) w
    (Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D)) (path.asPath.depth last high (i.val+1)+1) ⊕ ↥(path.catalog (i.val+1)))
    (geo (i.val+1)) ctx ports (fits i) pin (rect i) (edgeRect i) (resultPin r i S)

/-- Actual output-present wire for each slot of the static sewn cable rectangle. -/
noncomputable def newOccupied (a : Fin (edgeCapacity e (k*E i.val) (Fintype.card (A i)))) : ctx :=
  let row : Fin (E (i.val+1)) := Fin.cast (edgeRect i).symm a
  let pin : geo (i.val+1) := Sum.inl row
  let get : ((geo (i.val+1)) ⊕ Bool) → ctx := resultPin r i S
  get (Sum.inl pin)

/-- Static membership of a grouped exterior port in the occupied physical directory. -/
noncomputable def portUsed (u : Fin (Parallel.nestedCapacity k np (i.val+1))) :=
  decide (u ∈ Set.range (Parallel.nestedPorts k leaf (i.val+1)))

/-- Select the scheduled output coordinates using the native frame's existing finite enumeration. -/
noncomputable def keepPins {I Old New : Type} {fi : Fintype I} {fo : Fintype Old} [fn : Fintype New]
    (f : @Frame I Old fi fo) (wire : New → Old) : @Frame I New fi fn := @Frame.select I Old New fi fo fn f wire

/-- The four actual chronological record writers operating on one prepared assignment. -/
noncomputable def emit : Frame ctx (FrozenTape.Pins
    (ProgramSchemas.innerRound path last high k E np w i S).Rows (ProgramSchemas.innerRound path last high k E np w i S).Payload w) :=
  let raw := FrozenTape.Node.frame (D := D) (m := m) (s := k*V i.val) (old := k*E i.val) (n := Fintype.card (A i))
    (np := Parallel.nestedCapacity k np (i.val+1)) (C := 1) (C' := siteCapacity e (k*V i.val) (Fintype.card (A i)))
    (d := w) (d' := w) (k := 0) (k' := w) (w := w) («A» := A i) (σ := ctx)
    (R := Fin k × S.Rows) (B := Fin k × S.Payload) e (0,false) hm (r.directorySeed i).toEmbedding (carry r i S rect fits)
    (oldFields r i S header rect fits) (Views.literalFields (newFields r i S header rect edgeRect fits) Shared.literal)
    (operands r i S hm).cut (operands r i S hm).counts (oldWord r i S false) (oldWord r i S true)
    (Shared.selected ∘ (O).col.occupied) (portUsed (k := k) i leaf) (newOccupied r i S edgeRect)
  keepPins raw (fun z => z)

/-- Full checked inner step, including every saved public geometry/work bit, all frozen
record bits and the very same bank acceptance flag. -/
noncomputable def nodeWith (next : Frame
      ((Fin k × S.Output (path.StatePins last high V E w i.val) (V i.val) w w) ⊕
        Words (ProgramSchemas.Seeds path last high i) e.count w)
      (WithWidths (path.StatePins last high V E w (i.val+1)) (V (i.val+1)) w ⊕ Unit)) : Frame input
    ((ProgramSchemas.innerRound path last high k E np w i S).Output (geo (i.val+1)) (V (i.val+1)) w w ⊕ Unit) :=
  Shared.install (O) (geoPin (path := path) (last := last) (high := high) (V := V) (E := E) (w := w) (k := k) i S)
    next (emit r i S header leaf rect edgeRect fits hm)

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkNamedKernel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows Shortening.PublicParallel
open Shortening.PublicEndpoints Packing Packing.Inherited Packing.Inherited.WorkWords InheritedBank NamedKernel Physical
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes)

local notation3 (prettyPrint := false) "Seeds" i => Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (Fin.val i+1))
local notation3 (prettyPrint := false) "Words" j => WithWidths (src.StatePins last high V E w j) (V j) w
local notation3 (prettyPrint := false) "Pins" => Pin (Cube D) (fun i => (src.pattern i).bins.Bin) (src.asPath.depth last high) e.count (fun _ => w)
local notation3 (prettyPrint := false) "At" j => NamedState.Admissible (src.NamedGood last high V E w cap keep) j
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
variable (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val) (Fintype.card
    (Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (i.val+1)))))
variable (fits : ∀ i : Fin b, V (i.val+1) ≤ 2^w)

/-- Static seed code chosen before the scheduler's children and guesses. -/
noncomputable abbrev widthSeed (i : Fin b) : (Seeds i) ≃ Fin (Fintype.card (Seeds i)) :=
  r.directorySeed i

/-- Native work kernel before the schedule's histogram coordinate reindexing. -/
noncomputable def widthNode (i : Fin b) : Frame (LocalPins k (Words i.val) ((Seeds i) × Fin e.count × Fin w))
    (Result (Words (i.val+1))) :=
  jointAt (n := Fintype.card (Seeds i)) (A := Seeds i) (Old := src.StatePins last high V E w i.val)
    (B := Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D)) (src.asPath.depth last high (i.val+1)+1) ⊕ ↥(src.catalog (i.val+1)))
    (V := V i.val) (V' := V (i.val+1)) (E := E (i.val+1)) (k := k) (w := w) e (r.widthSeed i).toEmbedding (header.nested k V i.val) (rect i) (fits i) (nodes i)

/-- Gate family used by the inner physical tree. Profile wires are reindexed
in precisely the order of the normalized program's own codec. -/
noncomputable def widthSteps : Steps k b (fun j => Words j) Pins :=
  fun j hj => scheduled (r.widthNode header rect fits ⟨j,hj⟩)
    (pinEquiv (I := Cube D) (B := fun i => (src.pattern i).bins.Bin) (depth := src.asPath.depth last high)
      (e := e) (fun _ => w) ⟨j,hj⟩) id

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenPrepHeader
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover Epoch Epoch.Round Shortening.Adaptive Packing Packing.Inherited Packing.Inherited.WorkWords Packing.Inherited.FrozenTape
open scoped BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {start : ℕ} (t : ℕ)

/-- Reindex a static port table along equality of its actual capacities. -/
def castHeader {n n' : ℕ} (h : n=n') (p : WorkWords.Ports n) : WorkWords.Ports n' :=
  ⟨p.host ∘ Fin.cast h.symm,p.width ∘ Fin.cast h.symm⟩

/-- The named replay's port count agrees with the full port rectangle at the epoch's input. -/
theorem input_port_count :
    portCapacity S (CoverScale.sites (Cube D) start) t = portSlots S start t 0 :=
  path_count S t 0

/-- The machine's actual recursively flattened header presented on the fixed tape's index type. -/
noncomputable def prepHeader (p : WorkWords.Ports (CoverScale.sites (Cube D) start)) : WorkWords.Ports (portSlots S start t 0) :=
  castHeader (input_port_count (S := S) (start := start) t) (p.outer S start t)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSelectedPre
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover Cover.AddressCircuit Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PublicEndpoints Packing Inherited WorkWords FrozenTape EnrichedOuter
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {start T w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
    (C : Compiled bits deep budget cap w) (base : FrozenTape.Format) (t : ℕ) (ht : t<T)
local notation3 (prettyPrint := false) "shape₀" => boundaryShape S start t
local notation3 (prettyPrint := false) "Fmt" => ProgramSchemas.epoch S start w base t

local notation3 (prettyPrint := false) "leafB" => ProductSlots (Fintype.card (Cube D)) (S.level (offset S start t) 0+1) ⊕ ↥(S.source.catalog 0)
local notation3 (prettyPrint := false) "old" => Boundary.Pins S start (boundaryShape S start) w t
local notation3 (prettyPrint := false) "A" => ProductSlots (Fintype.card (Cube D)) (depth S start t+1)
local notation3 (prettyPrint := false) "widths" => (C.atLevel t ht).widthPre
variable (ports : WorkWords.Ports (portSlots S start t 0)) (fit : (before S start t 0).sites ≤ 2^w)

/-- The old route's raw endpoint pins, shared by all child tapes. -/
def priorEndpoints (j : Inputs A (shape₀).sites (shape₀).edges w w) : old := .inr (.inr j)

/-- Compute all subdivided endpoint fields, inherited and fresh records, and work widths on
the same complete tuple of actual outer children. -/
noncomputable def tapePre :
    Frame (Fin (fan S) × ProgramSchemas.outerPins S start w base t)
      (Fin (fan S) × ProgramSchemas.stagePins S start w base t 0) :=
  PrepBatch.batch (s := shape₀) (extra := interiors S) (B := leafB) Fmt (priorEndpoints (S := S) (start := start) (w := w) t)
    ports fit ((widths) rfl ports fit)

variable (x : Fin (fan S) × ProgramSchemas.outerPins S start w base t → Bool)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkSeedFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.WorkWords Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open Shortening.PreparedBins TeamContraction SelectedSchedule
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 500000
set_option maxRecDepth 3000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*TeamScales.logWidth r n
local notation "B" => boundary S (d+1)
local notation "O" => Pins S (d+1) B w 0
local notation "size₀" => seedSiteCapacity n r axes d
local notation "extent" => copies*GridHosts.inputBlockWidth r n axes d
local notation "data₀" => AddressCircuit.ProductSlots axes (depth S (d+1) 0+1)
local notation "header" => WorkWords.grouped tiles extent

include plan in
theorem seedFit : (B 0).sites ≤ 2^w := by
  rw [gridShape_zero]
  exact plan.fits

abbrev endPin : Shortening.PublicEndpoints.Inputs (AddressCircuit.ProductSlots axes (depth S (d+1) 0+1))
    (B 0).sites (B 0).edges w w → O := fun j => .inr (.inr j)

variable {σ : Type} [Fintype σ] (base : Frame σ (Pins S (d+1) (boundary S (d+1)) (60*TeamScales.logWidth r n) 0))

/-- The physical seed initializer augmented by the two incidence passes for the real
one-copy fine and report padding. It is shared by every private verifier and table. -/
noncomputable def seedWidthFrame : Frame σ (OuterWidthPins S (d+1) B w 0) :=
  BottomPrep.frame (Geo := O) (Data := data₀) (V := (B 0).sites) (E := (B 0).edges)
    («w» := w) (n := tiles) base (endPin (n := n) (r := r) (d := d) S) header (seedFit S plan)
    (fun _ => true) copies (3*size₀) size₀

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNodeCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Node

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows CellAddressCircuit VPVNP.VerifierNetwork

variable {D m s old np n C C' d d' k k' w W : ℕ} [NeZero D] {K : Type*} [Field K]
variable (e : PaidIdentity K D m) (first : Fin D × Bool) (hm : 0 < m)
variable {A : Type} [Fintype A] (seed : A ↪ Fin n)
variable {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] (carried : Frame σ (Pins R B d'))
variable (oldF : Fields s old np C d k w σ)
variable (newF : Fields (siteCapacity e s n) (edgeCapacity e old n) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (counts : Frame σ (A × Option (Fin e.count) × Fin w))
variable (work extent : Fin s → Fin w → σ) (occupied : Fin old → σ) (ports : Fin np → Bool)
variable (successor : Fin (edgeCapacity e old n) → σ)




/-- Coefficient for all newly written immutable commands, fixed by the paid identity and terminal. -/
noncomputable def nodeCoefficient := 240000+freshCoefficient e first

end Packing.Inherited.FrozenTape.Node

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNodeSchedule
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Cover Epoch Shortening Shortening.PublicCapacity Shortening.StaticRows
open Shortening.PublicDenseReceipt PackedHistoryCircuit PackedHistoryCircuit.Normalized.SelectedSchedule
open Diagonal TeamScales Filter CellAddressCircuit VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- Local gate bound for the immutable writer at a particular scheduled node.
The carry uses its physical child and joined site addresses. The compiled
operand passes are shared by all counts, saved programs and valuations. -/
def NodeWork (hm : 0 < m) (start t : ℕ) (i : Fin S.rounds) (base L C p : ℕ) : Prop :=
  let shape := before S start t i
  let old := shape.parallel S.fanIn
  let V := CoverScale.sites (Cube D) start
  let nSeeds := seedCount S start t i
  let lev := stageLevel S start t (i.val+1)
  let np := portSlots S start t (i.val+1)
  let w := 60*L
  ∀ (I A σ : Type) [Fintype I] [Fintype A] [Fintype σ] (O : Operands I A D old.edges w),
    O.keyBits = operandBits D (S.source.pattern i).bins.Bin lev →
    ∀ (selectPin : O.Pin → σ) (guess : A → Fin e.count → Fin w → σ),
    let pass := selectedPass e O selectPin guess hm
    ∀ (R B : Type) [Fintype R] [Fintype B], Fintype.card R ≤ priorSlots S start base t i →
      ∀ (oldRoom : shape.sites ≤ 2^w) (joinRoom : old.sites ≤ 2^w)
        (childPin : Fin S.fanIn × Pins R B w → σ) (seed : A ≃ Fin nSeeds)
        {cells cells' cellWidth cellWidth' : ℕ} (oldF : Fields old.sites old.edges np cells w cellWidth w σ)
        (newF : Fields (siteCapacity e old.sites nSeeds) (edgeCapacity e old.edges nSeeds) np cells' w cellWidth' w σ)
        (work extent : Fin old.sites → Fin w → σ) (occupied : Fin old.edges → σ)
        (ports : Fin np → Bool) (successor : Fin (edgeCapacity e old.edges nSeeds) → σ),
        (Node.frame e (0,false) hm seed.toEmbedding (carryFrame oldRoom joinRoom childPin)
          oldF newF pass.cut pass.counts work extent occupied ports successor).size ≤ rowWork C V L p old

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSelectedMeasures
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover Epoch Shortening Shortening.PublicCapacity PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    (S : Normalized.SiteSchedule e) (start w : ℕ)

/-- Row, roster, scalar, or bit cost of the actual subdivision block. -/
noncomputable def subIncrement (M : Measure) (t : ℕ) :=
  M.count (Format.subdivision (boundaryShape S start t).edges (portSlots S start t 0) (interiors S) w)

/-- Row, roster, scalar, or bit cost of the actual three fresh rectangles at an
attained round of the schedule. -/
noncomputable def roundIncrement (M : Measure) (t j : ℕ) :=
  if hj : j < S.rounds then
    let A := Seeds S.source S.last (S.high (EnrichedOuter.offset S start t)) ⟨j,hj⟩
    M.count (freshFormat e A ((before S start t j).parallel S.fanIn).edges (portSlots S start t (j+1)) w)
  else 0

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenTerminalMeasure
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover Epoch Shortening Shortening.PublicCapacity PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open Diagonal TeamScales Filter CellPacketGeometry.History

open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- One constant covers the bottom row factor, the retained/seed/hook template, and the
subdivision's endpoint and relay arity. It depends only on the fixed paid construction. -/
noncomputable def stageCoefficient (H : ℕ) := max H (max 18 (roundSlots e (0,false)))

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSchemaBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Shortening

/-- Physical roster completeness and the two bounds required by the final packet compiler. -/
structure Format.Bounded (S : Format) (cap W : ℕ) : Prop where
  /-- The physical roster contains as many entries as there are reserved row slots. -/
  roster : S.schema.rows.length = Fintype.card S.Rows
  /-- Each row's scalar tag vector fits the fixed relocation and packet-row capacity. -/
  fields : ∀ r, (S.schema.tags r).length ≤ cap
  /-- Its original scalar operands can be widened to the final word width. -/
  width : ∀ r, S.schema.width r ≤ W

variable {cap W : ℕ}

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

end Packing.Inherited.FrozenTape

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover Epoch Shortening Shortening.PublicCapacity PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    (S : Normalized.SiteSchedule e) (start w : ℕ)
variable {cap W : ℕ} (nine : 9 ≤ cap) (main : birthTagBound e (0,false) ≤ cap) (hw : w ≤ W)

include nine main hw

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASignedAssembly
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally

/-- Reconstruct the publicly encoded epoch and determine each private
description's concrete slot in its final receiving cell. -/
def epochPlacement : Code := .seq GeometryAdvice.reconstruct PrivatePlacement.program

/-- Complete public group scheduling, followed by the physical literal and
shared-range output tables consumed by `route`. The selector code width
and dimension are fixed parameters of the cube identity. -/
def scheduleGroups (n selectorBits : ℕ) : Code := .block [
  LabelIndex.directoryProgram, NativeIntervals.prepare, CubePowers.install,
  CubeHeaderInstall.install n selectorBits, HeaderDecode.program, CubeLengths.minimum,
  GroupWeights.checkedSchedule, CellBanks.install, PairDirectory.directory,
  Transmission.DataWriter.program, SharedRows.program]

/-- The native preparation before the last seven-word typed initializer. Every
true exterior, report, bucket and supplemental task operand is established here. -/
noncomputable def signedInputPrefix {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ)
    (ownedGroups : Code) : List Code := [
  CubeConstants.install id, ownedGroups, Padding.verify, HostScatter.program, Packing.BundleDirectory.program,
  CellControlRows.program, DiagonalTallyCellReports.prepareCellReports, FragmentRows.program,
  FragmentBucket.program, TypedTaskBuilder.program, CellPacket.Supplement.Batch.entry,
  SparseExterior.prepare]

/-- Install the physical sparse inputs and publish the compact typed bursts for the
private calls. -/
noncomputable def signedInputs {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ)
    (ownedGroups : Code) : Code := .block (signedInputPrefix id ownedGroups ++ [TypedBatch.entry])

/-- After the private calls, derive the actual cube position IDs, append
those increments, align the counters at a length-only address, allocate
the counter arrays, materialize all occurrences
and initialize the fresh counters. `evaluate` next runs the fixed tally
aggregation and invokes the matrix entry reader on team zero. -/
def signedOccurrences : Code := .block [
  DiagonalTallyPacketEmit.producePacketIDs, DiagonalTallyCubeSuffix.appendCubeOperands,
  DiagonalTallyRAM.alignTallies, DiagonalTallyRAM.allocateTallies, DiagonalTallyRAM.prepareTallies]

/-- Assemble the signed evaluator from its fixed cube format and the code
scanning assigned packet and singleton blocks on each owned group. -/
noncomputable def signedAssembly {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ)
    (ownedGroups : Code) : Code :=
  assemble ExtendedFrame.install epochPlacement (scheduleGroups n (selectorWidth n K h))
    (signedInputs id ownedGroups) signedOccurrences

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAScheduleClockCube
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube Physical TeamRowClock Finset

/-- Constant for a fixed packet format and argument width, uniform in all
alphabet, ownership, packet, and cable counts. -/
def cubeCoefficient (n b h K s width : ℕ) :=
  (44+33*width)*physicalCoefficient n b h K s+100000000

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASignedProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA

end Cube.Scatter

namespace Cube.TeamRows

open RoutingISA BorderVNP.Cube.Scatter

end Cube.TeamRows

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally

/-- One fixed native signed team program for the given finite cube identity.
All tables depending on the input length are initialized from the ordinary
literal and broadcast streams or computed by its linked word instructions. -/
noncomputable def signedProgram {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ) : Code :=
  signedAssembly id (TeamRows.ownedGroups n b h K s)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeSignedTags
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open BorderVNP.Cube BorderVNP.Cube.Tally VPVNP.BurstRAM

/-- The genuine residue-evaluation branch inside the fixed signed processor program. -/
noncomputable def signedBody {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ) : Code :=
  evaluate epochPlacement (scheduleGroups n (selectorWidth n K h))
    (signedInputs id (TeamRows.ownedGroups n b h K s)) signedOccurrences

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASignedTaskArena
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyAllocation

/-- Remaining public geometry, finite report and compiled task dimensions. -/
structure Parameters where
  /-- Length-only upper bounds on report sites, bits, vertices and supplemental words. -/
  report : Bounds
  /-- Absolute sorted primary descriptor word base, reconstructed from the geometry. -/
  sorted : ℕ
  /-- Width of the primary descriptor sort. -/
  padded : ℕ
  /-- First stop marker of the primary descriptor sort. -/
  stops : ℕ
  /-- Absolute result bank of the marked bundle sort. -/
  bundlePayload : ℕ
  /-- Absolute inverse-rank bank of the marked bundle sort. -/
  bundleInverse : ℕ
  /-- Reserved use and count bits between supplied data and opaque originals. -/
  privateGap : ℕ
  /-- Scratch words reserved for each potential cell. -/
  scratchStride : ℕ
  /-- Burst words reserved for each potential cell. -/
  burstStride : ℕ
  /-- Width of each original-site scalar field. -/
  siteWidth : ℕ
  /-- Length-only upper bound on the opaque body of an original box. -/
  bodyCap : ℕ
  /-- Number of curve parameters preceding the gadget-count coordinates. -/
  parameters : ℕ

/-- The physical placement combines the cube, fixed signed table and sparse report bounds. -/
structure Layout where
  /-- Cube, shared routing and host-input allocation. -/
  cube : CubeArena.Layout
  /-- Position IDs in the fixed cube identity. -/
  id : TableEntry cube.n cube.b cube.h cube.K cube.s → ℕ
  /-- Report and geometry scalar dimensions. -/
  p : Parameters

/-- Reserve genuine cable and free-literal fragments, their stable bucket
and the compact external payloads below all typed windows. -/
noncomputable def Layout.fragments (l : Layout) : FragmentArena.Layout :=
  ⟨CubeConstants.arenaEnd l.cube.stop l.id,l.cube.cables,l.cube.maxRows,l.cube.cells,l.p.scratchStride⟩

/-- Before the owned-cell scan, allocate its true counters, supplemental outputs,
six- and four-word rows and original bundle ordinal tables. -/
noncomputable def Layout.before (l : Layout) : BeforeTasks :=
  ⟨l.fragments.limit,l.p.report⟩

/-- Windows matching the native seven-word task producer. -/
noncomputable def Layout.tasks (l : Layout) (team frame offsets control : ℕ) : TypedTaskBuilder.Layout :=
  let empty : TypedTaskBuilder.Layout := {
    frame := frame, team := team, cells := l.cube.cells, cables := l.cube.cables,
    calls := 0, banks := l.cube.hostDirectory, offsets := offsets, tasks := 0, control := control,
    sorted := l.p.sorted, padded := l.p.padded, stops := l.p.stops, scratch := 0, bursts := 0,
    scratchStride := 0, burstStride := 0, tails := l.before.tailWidths }
  empty.windows l.before.limit l.p.scratchStride l.p.burstStride

/-- Runtime operand buffers start after every task scratch and burst interval. -/
noncomputable def Layout.after (l : Layout) : AfterTasks :=
  let t := l.tasks 0 0 0 0
  ⟨t.windowsEnd l.before.limit l.p.scratchStride l.p.burstStride,l.p.report⟩

/-- Coordinate dimension of the signed residue matrix query. -/
def Layout.dim (l : Layout) := l.p.parameters+l.p.report.gadgets

/-- This absolute source is encoded once in the supplied entry-reader circuit
and is valid for every realized operand count and cube selector choice. -/
noncomputable def Layout.tallyBits (l : Layout) :=
  l.after.localBase+l.dim+l.cube.teams*l.dim+l.dim+l.dim+1

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASignedReaderArena
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM DiagonalResidueRAM ResidueEntryInput TeamContraction.ProcessorSlots

/-- Place gate valuations immediately after all serialized tally digits. -/
noncomputable def Layout.valuation (l : Layout) (w : ℕ) := l.tallyBits+l.dim*w+1

/-- Start of the six header words, three words per gate, and the actual gather addresses. -/
noncomputable def Layout.entry (l : Layout) (w u v k : ℕ) := gateBase (l.valuation w) u v+k

/-- One-past high-water word of the entire signed computation. -/
noncomputable def Layout.endAddress (l : Layout) (w u v k : ℕ) :=
  l.entry w u v k+(6+3*k+u)

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASignedPhysicalRoomReader
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueEntryInput ResidueRates ResiduePins DiagonalResidueRAM
open VPVNP VPVNP.BurstRAM TeamScales TeamContraction.ProcessorSlots Filter
open scoped Classical

variable {F : Type*} [Field F] {D m : ℕ} {G : PaidIdentity F D m}
    {ι : Type} [Fintype ι] {aux : ι → F} {q l size : ℕ}
    {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField G aux q l size ord} {chart : AdvisedBranch common}
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]

variable {R r W pin : ℕ}

local notation "par" => pairedTableParameters (l+1) size
local notation "labels" => Fintype.card (G.Entry ⊕ ι)
local notation "query" => Board.Physical par pin W (G.Entry ⊕ ι)
local notation "guesses" reader => Guess (Fin par) (ChosenReader.gridRank reader)
  (Nat.clog 2 common.p+1) (Nat.clog 2 common.p)

/-- Bounds for the source records, actual scalar RAM dimensions and circuit
literal, expressed in one scale used by the signed arena. -/
structure ChosenReader.PhysicalRoom (reader : ChosenReader chart (R+1) r W W W pin) (ceiling : ℕ) : Prop where
  parameters : par ≤ ceiling
  gadgets : labels ≤ ceiling
  word : W ≤ ceiling
  queryBits : Fintype.card query ≤ ceiling
  choiceBits : Fintype.card (guesses reader) ≤ ceiling
  gates : reader.gates ≤ ceiling
  pinBits : (par+2)*pin ≤ ceiling
  packet : reader.packetBitCount ≤ ceiling
  exponentWidth : Nat.clog 2 (r*(2*l+1)+1) ≤ W
  powerSlots : (R+1)*(par*Nat.clog 2 (r*(2*l+1)+1)) ≤ ceiling

variable [NeZero D] {S : PackedHistoryCircuit.Normalized.SiteSchedule G}
    {a extra E d Q A B j : ℕ} {s : EpochScales S a extra}

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryBoxErasure
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited CellSparse EnrichedOuter Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace Shortening.StaticRows
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] (e : PaidIdentity K D m) (S : SiteSchedule e) (start : ℕ)
variable (number : e.Entry → ℕ)

end PackedHistoryCircuit.Normalized.SelectedSchedule

namespace Diagonal.ExternalSew

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited CellSparse PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.EnrichedOuter RowTrace
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
variable {start T w : ℕ} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ start}
variable (dir : Directory.Layout) {pw : Fin dir.sites → ℕ}
variable (compiled : SelectedSchedule.Compiled pw deep budget cap w)
variable (bottom : Admissible (Boundary.Good (S:=S) (start:=start) (shape:=SelectedSchedule.boundaryShape S start)
  (w:=w) (bits:=pw) budget) 0)
variable (count : dir.entries=(fan S)^T*dir.sites) (order : Fin dir.sites ≃ bottom.val.pack.layout.Site)
variable (initial : ∀ i, bottom.val.pack.layout.attach i=order i)
variable (named : ∀ i, (bottom.val.rows.site (order i)).val=i.val)
variable (q : (packHistory bottom compiled.machine.epoch T).Index)




/-- Public box directory selected before any private input, histogram, or final
network placement. Each bottom tile gets an opaque delivery key at its static
compiled site number. Every other row carries only its known paid-template bodies. -/
noncomputable def scheduledBoxes (number : e.Entry → ℕ)
    (pos : 0<(SelectedSchedule.boundaryShape S start T).sites)
    (i : Fin (SelectedSchedule.boundaryShape S start T).sites) : List (CellSparse.Packet.Source.Box (Fin dir.entries)) :=
  let fixedRow := fun j : Fin dir.entries => PackedHistoryCircuit.TerminalCells.originalPins pos
    (flatOffset (compiledOffset S start) T) ((finCongr count) j)
  let known := SelectedSchedule.historyRoster S start number (fun _ => []) T
  (Function.partialInv fixedRow i).elim ((known i).map Sum.inl) fun j => [.inr j]

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSelectedReturn
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open VPVNP.VerifierNetwork

variable {k : ℕ} {X Y Z OldTape RootTape : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype OldTape] [Fintype RootTape] (post : Frame ((Fin k × X) ⊕ Y) Z)

/-- Apply the existing return on its geometric and width pins and forward the root's frozen tape. -/
noncomputable def forwardRoot :
    Frame ((Fin k × (X ⊕ OldTape)) ⊕ (Y ⊕ RootTape)) (Z ⊕ RootTape) :=
  let select := Sum.map (fun a : Fin k × X => (a.1,.inl a.2)) (Sum.inl : Y → Y ⊕ RootTape)
  (post.subst (Frame.initial select)).withInput.select (Sum.elim Sum.inr (fun t => .inl (.inr (.inr t))))

variable (x : Fin k × (X ⊕ OldTape) → Bool) (y : Y ⊕ RootTape → Bool)

end Packing.Inherited.FrozenTape.ProgramSchemas

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity Packing Inherited FrozenTape
open ProgramSchemas EnrichedOuter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {start T w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
    (C : Compiled bits deep budget cap w) (base : FrozenTape.Format) (t : ℕ) (ht : t<T)
local notation3 (prettyPrint := false) "outer" => ProgramSchemas.outerPins S start w base
local notation3 (prettyPrint := false) "stage" => ProgramSchemas.stagePins S start w base t
local notation3 (prettyPrint := false) "counts" => Count S start t (fun _ => w)

/-- The actual selected post-frame, preserving the cumulative root schema through the outer return. -/
noncomputable def tapePost : Frame ((Fin (fan S) × outer t) ⊕ stage S.rounds) (outer (t+1)) :=
  forwardRoot (C.atLevel t ht).widthPost

variable (pre : Frame (Fin (fan S) × ProgramSchemas.outerPins S start w base t)
      (Fin (fan S) × ProgramSchemas.stagePins S start w base t 0))
    (nodes : Steps S.fanIn S.rounds (ProgramSchemas.stagePins S start w base t) (Count S start t (fun _ => w)))

/-- The batched preparation on all real outer children and the complete inner tree run on the
same histogram. The return then keeps the root tape of this actual epoch. -/
noncomputable def tapeStep : Frame ((Fin (fan S) × outer t) ⊕ Slot S.fanIn counts S.rounds) (Result (outer (t+1))) :=
  wrappedEpoch (k := S.fanIn) (b := S.rounds) (X := Fin (fan S) × outer t) (V := outer (t+1))
    (W := ProgramSchemas.stagePins S start w base t) (G := counts) pre nodes (tapePost C base t ht)

variable (x : Fin (fan S) × ProgramSchemas.outerPins S start w base t → Bool)
    (guess : Slot S.fanIn (Count S start t (fun _ => w)) S.rounds → Bool)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenHistoryBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch Packing Shortening PublicCapacity Diagonal TeamScales Filter
open Inherited FrozenTape ProgramSchemas EnrichedOuter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}

local notation3 (prettyPrint := false) "word" => 60*logWidth r n
local notation3 (prettyPrint := false) "tiles" => CoverScale.sites (Cube D) start

/-- Per-rectangle charges of the actual additional frozen-tape and work/extent
gates. The fixed multiple of the original selected pass allows reading its
old-only population table, routing and saved geometry on this same node. -/
structure TapeCosts {σ : Type} [Fintype σ] (multiplier C exponent : ℕ)
    (R : Compiled bits deep budget cap word) (base : Format)
    (f : Frame σ (outerPins S start word base 0))
    (pre : ∀ t, t<T → Frame (Fin (fan S) × outerPins S start word base t)
      (Fin (fan S) × stagePins S start word base t 0))
    (nodes : ∀ t, t<T → Steps S.fanIn S.rounds (stagePins S start word base t) (Count S start t (fun _ => word))) : Prop where
  /-- The original grouped grid, its two width fields and its immutable birth records. -/
  leaf : f.size+1 ≤ rowWork C tiles (logWidth r n) exponent (bottom (D:=D) start)
  /-- Full batched subdivisions, owner translations and added relay rows. -/
  subdivision : ∀ t ht, (pre t ht).size ≤ multiplier*(R.machine t ht).pre.size+
    rowWork C tiles (logWidth r n) exponent (boundaryShape S start t)
  /-- Actual selected branch on the same pins, including all chronology, delivery and width updates. -/
  round : ∀ t ht i (hi : i<S.rounds), (nodes t ht i hi).size+(2*S.fanIn+4) ≤
    multiplier*((R.machine t ht).step i hi).size+
      rowWork C tiles (logWidth r n) exponent ((before S start t i).parallel S.fanIn)

variable (S) (A a B b J j multiplier fresh extra Q : ℕ)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSeedInitial
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar SelectedSchedule TeamScales
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2600000
set_option maxRecDepth 7500

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*logWidth r n



local notation3 (prettyPrint := false) "channels" => (groupedGridRows G axes d order position copies).edge
local notation3 (prettyPrint := false) "groups" => (Equiv.refl (Fin tiles)).toEmbedding
local notation3 (prettyPrint := false) "rs₀" => FrozenTape.Seed.rows n r order position channels groups copies
local notation3 (prettyPrint := false) "key₀" => order.symm.toEmbedding.trans (Fin.castLEEmb plan.fits)

/-- The initial physical immutable-row format before any choice of private
routed query witness, sidecar or coefficient table. -/
noncomputable abbrev seedFormat (copies : ℕ) := Format.bottom
  (FrozenTape.Seed.rows n r order position (groupedGridRows G axes d order position copies).edge groups copies) 0 w

variable {σ : Type} [Fintype σ] (base : Frame σ (Pins S (d+1) (SelectedSchedule.boundary S (d+1)) (60*logWidth r n) 0))

local notation3 (prettyPrint := false) "fmt" => seedFormat G order position copies

/-- The actual initial public frame, sharing the geometric and width pass and
appending the literal original sparse records in the same physical row names. -/
noncomputable def seedTapeFrame : Frame σ (ProgramSchemas.outerPins S (d+1) w fmt 0) :=
  parallelFrame (seedWidthFrame S plan base) (Bottom.frame rs₀ 0 w key₀)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNamedKernel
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
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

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
variable (edgeRect : ∀ j : Fin b,E (j.val+1)=edgeCapacity e (k*E j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (fits : ∀ j : Fin b,V (j.val+1) ≤ 2^w) (hm : 0 < m)

/-- The actual width-augmented geometric step on the old geometry, work and guessed digits. -/
noncomputable def widthStep : Frame input ((ww (i.val+1)) ⊕ Unit) :=
  (r.widthNode header rect fits i).subst (Frame.initial (Sum.map (fun z => (z.1,Sum.inl z.2)) id))

/-- The complete selected geometry, work, record tape and bank flag on the genuine step. -/
noncomputable def node : Frame input
    ((ProgramSchemas.innerRound path last high k E np w i S).Output (geo (i.val+1)) (V (i.val+1)) w w ⊕ Unit) :=
  nodeWith r i S header leaf rect edgeRect fits hm (widthStep r i S header rect fits)

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNamedSteps
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows
open Packing Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords InheritedBank NamedKernel Physical
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes) (base : Format)
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
variable (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val) (Fintype.card
    (ProgramSchemas.Seeds src last high i)))
variable (edgeRect : ∀ i : Fin b, E (i.val+1) = edgeCapacity e (k*E i.val) (Fintype.card
    (ProgramSchemas.Seeds src last high i)))
variable (fits : ∀ i : Fin b, V (i.val+1) ≤ 2^w) (hm : 0 < m)
local notation3 (prettyPrint := false) "fmt" j => ProgramSchemas.inner src last high k E np w base j
local notation3 (prettyPrint := false) "geo" j => src.StatePins last high V E w j
local notation3 (prettyPrint := false) "pins" j => Format.Output (fmt j) (geo j) (V j) w w
local notation3 (prettyPrint := false) "guesses" => Pin (Cube D) (fun i => (src.pattern i).bins.Bin)
  (src.asPath.depth last high) e.count (fun _ => w)
local notation3 (prettyPrint := false) "native" i => node r i (fmt (Fin.val i)) header leaf rect edgeRect fits hm

/-- Reuse the node's gates on the named codec's count pins and the recursively
specified successor format. -/
noncomputable def steps : Steps k b (fun j => pins j) guesses := fun j hj =>
  let i : Fin b := ⟨j,hj⟩
  let same := ProgramSchemas.inner_next src last high k E np w base i
  let back := cast (congrArg (fun F : Format => F.Output (geo (j+1)) (V (j+1)) w w) same)
  scheduled (native i) (pinEquiv (I := Cube D) (B := fun t => (src.pattern t).bins.Bin)
    (depth := src.asPath.depth last high) (e := e) (fun _ => w) i) back

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNativeFrames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Inherited WorkWords FrozenTape ProgramSchemas EnrichedOuter SourcePath.NamedRun
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (R : Compiled bits deep budget cap w)
    (base : Format) (header : WorkWords.Ports (CoverScale.sites (Cube D) start))
    (leaf : P ↪ Fin (CoverScale.sites (Cube D) start)) (wr : WidthRanges S start T w) (hm : 0 < m)
    (t : ℕ) (ht : t<T)
local notation3 (prettyPrint := false) "beginFmt" => installed S start w t (epoch S start w base t)
local notation3 (prettyPrint := false) "high" => S.high (offset S start t)
local notation3 (prettyPrint := false) "formatAt(" p "," j ")" => inner S.source S.last high S.fanIn (fun i => (before S start t i).edges) p w beginFmt j
local notation3 (prettyPrint := false) "stateAt(" p "," j ")" => (formatAt(p,j)).Output
  (S.source.StatePins S.last high (fun i => (before S start t i).sites) (fun i => (before S start t i).edges) w j)
    (before S start t j).sites w w
local notation3 (prettyPrint := false) "src" => (R.atLevel t ht).program
local notation3 (prettyPrint := false) "native" => NativeTape.steps src beginFmt (header.outer S start t) (privatePorts S leaf t)
  (width_rectangle S deep ht) (tapeEdgeRectangle S deep ht) (wr.successor t ht) hm

/-- All chronological record, width, geometry and guard gates of the selected inner
path, with its original flattened port and histogram coordinates. -/
noncomputable def stageSteps : Steps S.fanIn S.rounds (stagePins S start w base t) (Count S start t (fun _ => w)) :=
  resizeSteps (input_port_count (S:=S) (start:=start) t) (fun p j => stateAt(p,j)) (Count S start t (fun _ => w)) native

/-- The complete actual outer step, including subdivision, the named history tree
and the final flattened route. Each pass forwards the corresponding immutable records. -/
noncomputable def tapeSteps : Steps (fan S) T (outerPins S start w base) (Machine.Guess S start (fun _ _ => w)) :=
  fun t ht => R.tapeStep base t ht (R.tapePre base t ht (prepHeader t header) (wr.initial t ht))
    (R.stageSteps base header leaf wr hm t ht)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkSelectedNodeCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity Packing Packing.Inherited
open Packing.Inherited.WorkWords EnrichedOuter TeamScales
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1200000

variable {D m np : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- Coefficient of the scan and birth-word operations for each row of the joined children. -/
noncomputable def widthNodeFactor : ℕ := (4100+100*(2*e.count+1+birthNodes e))*widthScanFactor S*65^3

variable {S} {P : Type} [Fintype P] {bits : P → ℕ} {n r start T : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (C : Compiled bits deep budget cap (60*logWidth r n))

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASignedSelectedRoom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open BorderVNP.Cube BorderVNP.Cube.Tally Filter

/-- Common scalar bounds for the true report dimensions, sparse encodings
and final residue circuit, independent of the observed operand counts. -/
structure Layout.ScalarRoom (l : Layout) (W u v gates S : ℕ) : Prop where
  /-- All report maxima, including full source slots and checked owned vertices. -/
  reports : l.p.report.Le S
  /-- Curve parameter count. -/
  parameters : l.p.parameters ≤ S
  /-- Private argument scratch stride, also bounding the sparse exterior encoding. -/
  scratch : l.p.scratchStride ≤ S
  /-- Maximum private burst window. -/
  burst : l.p.burstStride ≤ S
  /-- Machine word width. -/
  word : W ≤ S
  /-- Number of input pins in the selected residue circuit. -/
  query : u ≤ S
  /-- Number of free residue choices. -/
  choices : v ≤ S
  /-- Number of actual supplied Boolean gates. -/
  gates : gates ≤ S

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASignedPhysicalRoomParameters
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open BorderVNP.Cube.Tally DiagonalTallyAllocation

/-- Addresses and lengths supplied by the public geometry compiler for its
primary descriptor sort and marked bottom-bundle sort. -/
structure GeometryDirectories where
  /-- Absolute start of the physically sorted primary descriptor words. -/
  sorted : ℕ
  /-- Padded length preceding the primary inverse-ordinal directory. -/
  padded : ℕ
  /-- First raw ordinal of the exclusive cell stop markers. -/
  stops : ℕ
  /-- Absolute word bank of the secondary marked-bundle sort. -/
  bundlePayload : ℕ
  /-- Absolute bank of the secondary inverse row ordinals. -/
  bundleInverse : ℕ

/-- Report arrays are sized from the global original bundle roster, its
single-copy site bound, the exact source power-slot count and the actual
candidate vertex directory. -/
noncomputable def reportBounds (cube : CubeArena.Layout) (bundles marked params expBits gadgets w : ℕ) : Bounds :=
  ⟨cube.cells,bundles,marked,cube.teams*(params*expBits),gadgets,w,cube.vertexCap,
    argumentWidth cube.n cube.b cube.h cube.K cube.s,bundles*(9*marked+6)⟩

/-- Control values for the real fixed descriptor layout. The reserved
quadratic gap precedes the opaque descriptions in each supplied bank. -/
noncomputable def physicalParameters (cube : CubeArena.Layout) (g : GeometryDirectories)
    (n bundles marked params expBits gadgets w header body : ℕ) : Parameters where
  report := reportBounds cube bundles marked params expBits gadgets w
  sorted := g.sorted
  padded := g.padded
  stops := g.stops
  bundlePayload := g.bundlePayload
  bundleInverse := g.bundleInverse
  privateGap := n^2
  scratchStride := scratchWindow n
  burstStride := burstWindow n
  siteWidth := header
  bodyCap := body
  parameters := params

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalJointSeedStorage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover BorderVNP.Epoch Packing DeckGrid Filter TeamScales ExternalSew
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The numerical charges of the complete initialized original bank, throughout
the propagated public/expanded history and its final description deliveries. -/
def SeedStorage (q n r d copies T fan factor header : ℕ) (α : ℝ) : Prop :=
  let degree := Fintype.card (Direction q)
  let H := seedChannelWidth n r q d
  let cap := seedBoxCapacity n r q d degree
  let dB := seedDescriptionWidth n r q d (header*logWidth r n) (BottomGridBank.bodyBudget cap)
  let mass := factor^T*baseMass degree cap H copies dB
  5*copies*(factor^T*seedPublicBase degree) ≤ TeamScales.width n (1/100) ∧
    7*mass ≤ TeamScales.width n (1/5) ∧ 7*mass < 2^(60*logWidth r n) ∧
    dB ≤ literal α n/2 ∧ fan^T*GridHosts.tileCount q d*dB ≤ copies*fan^T*r*(literal α n/2)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNativeSeedInterface
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords Packing.Inherited.FrozenTape
open Diagonal Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire
open TeamScales Filter EnrichedOuter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
local notation "axes" => Fintype.card (Cube D)

/-- The numeric native budget on the physical finite grid. The same chosen
plan and its same stages work for every actual public wiring, coordinate
order and bottom circuit. -/
def SeedPlan.TapeWithin {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m) : Prop :=
  let w := 60*logWidth r n
  let V := CoverScale.sites (Cube D) (d+1)
  let hdr := grouped V (copies*GridHosts.inputBlockWidth r n axes d)
  let port := (finCongr (seedPortCount (D:=D) d)).toEmbedding
  ∀ {teams time pins link inner : ℕ} {Edge : Type} (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2)))
    (position : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] (f : Frame σ (Boundary.Pins S (d+1) (boundary S (d+1)) w 0)), f.size ≤ 2 →
    let fmt := Boundary.seedFormat G order position copies
    let source := Boundary.seedTapeFrame S plan G order position f
    ((Q*(compile (plan.compiled.tapeSteps fmt hdr port wr hm) T le_rfl (repeatLeaf (fan S) source T)).size+
      Fintype.card (Slot (fan S) (Machine.Guess S (d+1) (fun _ _ => w)) T) : ℕ) : ℝ) < r*(n:ℝ)^(92/100:ℝ)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalJointExterior
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine RoutingISA RoutingISA.Evaluator CompactMachine CellMacro.Generator BorderVNP.Cube
open scoped Classical BigOperators

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- Every processor selected the positive branch and passed its true
prefix comparison on this shared exterior assignment. -/
def PositiveExterior (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (w : ℕ) (ext : Exterior R r link → Bool) : Prop :=
  ∀ u, modeTag (w:=w) G args pin ext u ≠ 0 ∧
    (G.transferFrame u (args u).header (args u).dst).Agrees (readings (modeMemory (w:=w) G args pin ext u))

variable {dim box lanes selectors symbols : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ} {gen : Fragment IO}

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeTimedArenaReject
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamScales TeamSite Filter
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

set_option maxRecDepth 4000

variable {Q Γ : Type} [Fintype Q] {m g r n R w e d : ℕ} {α ξ : ℝ}
variable (eval : Code) (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ)
local notation "P" => Code.program (withStartup eval)
local notation "physical" => TimedProcessor.machine P lib mark
local notation "a" => freeWidth physical α 32 64 r w n
local notation "l" => link ξ (R+1) n
local notation "off" => adviceOffsetWith physical r 32 64 w n
variable (geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark) ((withStartup eval).slots+1) 64 32 α ξ r n R w e)
variable (header copied : ℕ) (pack : Fin (R+1) → ReferencePacket w d)
local notation "arena" => programArena physical R r w n a l header copied
local notation "args" => fun u : Fin (R+1) => StartupArena.unitAddresses arena off (pack u)
local notation "encoded" => fun (extra : Fin (R+1) → Arg → Word w) u =>
  PacketOperands.bank (StartupArena.operands arena u off (pack u)) (extra u)

/-- The actual encoded operands and runtime allowance for every site on the same
chosen geometry. Both assertions apply before choosing a live pin or exterior. -/
def AllocatedPacketReady : Prop :=
  ∀ (S : SiteData R r 64 32 w a) (extra : Fin (R+1) → Arg → Word w) (u : Fin (R+1)),
    let G := wiringWith physical P (S.withPacket pack) d l n e geo.fits
    let addr := args u
    addr.Fitted G u (pack u) (encoded extra u) off ∧
      packetUnitBudget addr.advice.count w (G.transferFrame u addr.header addr.dst)
        (G.pinLayout u addr.ibase addr.hbase addr.starbase) ≤ ticks ξ r n

/-- A malformed assignment to the actual shared exterior contributes zero for
every external pin and every installed private literal, at the original tick cutoff. -/
def AllocatedPacketRejects : Prop :=
  ∀ (S : SiteData R r 64 32 w a) (extra : Fin (R+1) → Arg → Word w),
    S.publicWords = encoded extra → S.limit.val = ticks ξ r n → ∀ (pin : Fin d → Bool),
    let G := wiringWith physical P (S.withPacket pack) d l n e geo.fits
    ∀ ext, ¬ PositiveExterior G args pin w ext →
      (∏ u, positiveMaskedNativeValue G eval (TeamSiteEvents.macros lib (n^25+1))
        S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext u) = 0

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalSignedSelectedRange
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover Epoch DeckGrid Shortening.PublicCapacity PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open PackedHistoryCircuit.Normalized.EnrichedOuter Diagonal Diagonal.ExternalSew TeamScales Filter
open Cover.AddressCircuit CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.LiveWords CellSparse.Packet
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)


/-- Fixed terminal tag capacity, independent of the length, chart and every
profile of the chronology. It includes the two sewn interval row shapes. -/
noncomputable def signedTagCapacity : ℕ := max 9 (birthTagBound e (0,false))

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalFrozenPacketInputs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Cover.AddressCircuit Epoch Packing DeckGrid PackedHistoryCircuit
open Packing.Inherited FrozenTape CellPacketGeometry CellPacketGeometry.History
open CellPacketGeometry.LiveWords CellSparse.Packet Shortening.PublicCapacity
open ExternalSew ExternalSew.RowTrace TeamContraction PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
local notation "axes" => Fintype.card (Cube D)

/-- The width and volume facts used by the literal signed packet for its own
starting format and original descriptor directory. The parameters permit a
proof transport when the selected level or volume is rewritten. -/
def SignedPacketInputBounds (S : SiteSchedule e) (start T cells live short native H E A hooks : ℕ)
    (seed : Format) (dir : Directory.Layout) (count : dir.entries=(fan S)^T*dir.sites) (number : e.Entry → ℕ) : Prop :=
  let shape := boundaryShape S start T
  let rows := routingRows shape cells dir.entries live
  let cap := ProgramSchemas.signedTagCapacity (e:=e)
  let history := ProgramSchemas.epoch S start short seed T
  let source := history.schema.append (Sewn.schema (2*shape.edges+6*live) short)
  let lastTape := FinalTies.tieSchema (shape.edges+4*live) live native
  ∀ positive : 0<shape.sites,
    let boxes := scheduledBoxes dir count number positive
    let report := FinalReports.Spare.reports (C:=cells) (g:=hooks) (digits:=native) (E:=Fin dir.entries)
    let priv := FinalReports.Spare.priv (C:=cells) (g:=hooks) (digits:=native) (E:=Fin dir.entries)
    let volume := sourceVolume source lastTape boxes report
    volume ≤ A*rows*H^(max 2 (E+2)) ∧
    (256*volume+2*rows+1 < 2^native ∧ keyWidth axes (EnrichedOuter.depth S start T+1) ≤ native ∧
      Nat.clog 2 rows ≤ native ∧ short ≤ native ∧ cells+1 < 2^short ∧ shape.sites ≤ 2^short) ∧
    (∀ j, source.width j ≤ native) ∧ (∀ j, lastTape.width j ≤ native) ∧
    ∃ sh : ∀ j, (source.tags j).length ≤ cap, ∃ th : ∀ j, (lastTape.tags j).length ≤ cap,
    let tpl := template source lastTape boxes sh th priv report
    let len := (roster shape.sites source lastTape).length
    shape.sites < 2^native ∧ cells < 2^native ∧ len < 2^native ∧
    tpl.publicDepth ≤ native ∧ tpl.chunkDepth ≤ native ∧ tpl.recordDepth ≤ native ∧
    Nat.clog 2 (len+(cells+1)) ≤ native ∧ Nat.clog 2 ((shape.sites+1)+len) ≤ native

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalFixedSignedSites
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM Branch Crossing TeamScales TeamContraction TeamContraction.ProcessorSlots
open RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine TeamSite Filter _root_.OAI.Computability.BorderVNP.Cube
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

variable {D m : ℕ} {F K : Type*} [Field F] [Field K] (G : PaidIdentity F D m) (cube : FixedCube K)

local notation "entries" => TableEntry cube.pred cube.b cube.h cube.copies cube.width

/-- Number each scalar position in the shared reader's own coordinate order. -/
noncomputable def FixedCube.scalarNumber : G.Entry ⊕ entries ↪ ℕ :=
  (Fintype.equivFin (G.Entry ⊕ entries)).toEmbedding.trans Fin.valEmbedding

/-- Literal table of cube scalar IDs used by the native packet and tally operations. -/
noncomputable def FixedCube.cubeID (v : entries) : ℕ := cube.scalarNumber G (Sum.inr v)

/-- The universal machine's actual finite program. Its only private routine
restores the occupied external spans, translates the original directory and
executes its checks. Its physical timer covers every malformed input too.
This table is fixed before the length, possible border circuit, or field chart. -/
noncomputable def FixedCube.signedSiteProgram : UniversalMachine.Program :=
  TimedProcessor.machine (signedProgram (cube.cubeID G)).program
    (siteLibrary SparseExterior.driver) (fun _ => some false)

/-- Joint startup, address and exterior-rejection checks on a single length
for the actual sparse signed site program. -/
def SignedSitesAt [NeZero D]
    {S : PackedHistoryCircuit.Normalized.SiteSchedule G} {extra E d Q A B j : ℕ}
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule s (E+1) d Q A B j)
    (φ : K →+* F) (q : ℕ) (f : ℕ → ℕ) (c k n : ℕ) : Prop :=
    let eval := signedBody (cube.cubeID G)
    let lib := siteLibrary SparseExterior.driver
    let mark : Fin 8 → Option Bool := fun _ => some false
    let physical := cube.signedSiteProgram G
    let ξ := (s.τ:ℝ)/5
    let r := stretch b.ρ n
    let H := b.physical
    let W := H.word n
    let R := H.teamsPred n
    let T := f (adviceScale b.σ b.ρ n)
    let e := Wires.sortExponent (block ξ n)
    ∃ geo : Scale physical ((withStartup eval).slots+1) 64 32 s.α ξ r n R W e,
    ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
      {common : CommonField G (φ ∘ cube.table) q l size ord} (chart : AdvisedBranch common)
      [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
      (reader : ChosenReader chart (R+1) r (H.multBits n) (H.tally n) W (T+6)),
      reader.charge ≤ c*(T+1)^k → ∀ (L : Routing.WireLayout (R+1) r (H.link n)), 0 < L.header →
      let free := freeWidth physical s.α 32 64 r W n
      let arena := programArena physical R r W n free (link ξ (R+1) n) L.header reader.packetBitCount
      ∀ (valuation entry totals : Fin (R+1) → ℕ) (extension : Fin (R+1) → Fin 81 → Word W),
        let pack := fun u => reader.packetAt (ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u))
        AllocatedPacketModes eval lib mark geo L.header reader.packetBitCount pack ∧
        AllocatedPacketReady eval lib mark geo L.header reader.packetBitCount pack ∧
        AllocatedPacketRejects eval lib mark geo L.header reader.packetBitCount pack

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedSeedSchedule
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Epoch Packing TeamScales RoutingISA PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule VPVNP

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] (G : PaidIdentity F D m)

/-- The actual grouped verifier before its private literals, coefficients and
raw input pins are filled. The start depth and copy count are chosen by the same
scales as the native processor. -/
def SignedSeedAt {S : SiteSchedule G} {a extra : ℕ} (scales : EpochScales S a extra)
    (hm : 0 < m) (header Q A a₀ B b₀ J j n r : ℕ) : Prop :=
  let d := CoverScale.initialDepth (Cube D) r n-1
  let T := epochs scales.τ n
  let copies := width n scales.α
  let w := 60*logWidth r n
  let mass := initialMass (D := D) n r d copies header
  ∃ plan : SeedPlan S n r d T copies header Q, ∃ wr : WidthRanges S (d+1) T w,
    EnrichedOuter.Machine.LocalSizes (r := r) (n := n) A a₀ B b₀ J j plan.compiled.machine ∧
    plan.TapeWithin S wr hm ∧ 2*(S.publicProgramFactor^T*mass) < 2^w ∧ Compiled.HookRoom S T w mass ∧
    1+mass ≤ TeamScales.width n (1/2:ℝ)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallySignedHeaderRoom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots
open DiagonalTallyRAM DiagonalTallyAllocation DiagonalResidueRAM

variable {reserve axes groups cap width w : ℕ} (l : Layout) (A : StartupArena)
variable (p : PositiveFields reserve axes groups cap l.cube.teams l.dim width)

/-- The subtotal array begins after the positive bit, padded profile and the
actual upper-triangle spelling of the declaration. -/
def rawAddress (A : StartupArena) (reserve axes groups cap : ℕ) : ℕ :=
  A.broadcastBase+1+reserve+Cube.DeclarationBits.length axes groups cap



end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalFrozenSignedTask
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing ExternalSew PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales Filter DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins VPVNP VPVNP.BurstRAM
open RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena TeamContraction TeamContraction.JointHeader
open TeamContraction.ProcessorSlots GeometryAdvice _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

/-- Allocate the exact label sorter and cells above the reserved public gate
table, and lay out the signed task using the fixed paid/cube scalar numbering.
Only the table ceiling and dimensions enter. All pin and history values may
be supplied after this layout has been computed. -/
noncomputable def JointSchedule.frozenSignedTask (n l size headerFactor : ℕ) (initial : StartupArena)
    (dir : Directory.Layout) (profile ceiling outputs field : ℕ) (dirs : GeometryDirectories) : SignedTaskArena.Layout :=
  let r := stretch b.ρ n
  let R := b.physical.teamsPred n+1
  let w := b.physical.word n
  let start := CoverScale.initialDepth (Epoch.Cube D) r n
  let T := epochs s.τ n
  let V := CoverScale.sites (Epoch.Cube D) start
  let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
  let cables := (boundary S start T).edges+4*(R*V)
  let bundles := (epochCopies S)^T*V
  let axes := Fintype.card (Epoch.Cube D)
  let marked := DeckGrid.seedSiteCapacity n r axes (start-1)
  let body := BottomGridBank.bodyBudget (DeckGrid.seedBoxCapacity n r axes (start-1) (Fintype.card (DeckGrid.Direction axes)))
  let base := Allocation.stop (initial.next+7*dir.candidates) profile ceiling outputs field w
  let traffic := R*exterior ((s.τ:ℝ)/5) r n
  let sizes := selectedSizes base (alphabet s.α n) traffic cells cables dir.candidates R r n profile
  let arena := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
  let par := pairedTableParameters (l+1) size
  let expBits := Nat.clog 2 (r*(2*l+1)+1)
  let scalars := Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
  ⟨arena,cube.cubeID G,physicalParameters arena dirs n bundles marked par expBits scalars w
    (headerFactor*logWidth r n) body⟩

variable {ι : Type} [Fintype ι] {aux : ι → F} {q l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField G aux q l size ord} {chart : AdvisedBranch common}
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    {R r w pin : ℕ} (reader : ChosenReader chart (R+1) r w w w pin)





end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalChosenSignedCalendar
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Branch Crossing Cover Epoch Packing DeckGrid PackedHistoryCircuit RoutingISA VPVNP
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule EnrichedOuter TeamScales
open Packing.Inherited FrozenTape ExternalSew TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open RoutingISA.SignedTaskArena _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {G : PaidIdentity F D m}
    {S : SiteSchedule G} (cube : FixedCube K) {extra E deg Q a₀ b₀ j : ℕ}
    {scales : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} scales (E+1) deg Q a₀ b₀ j)
    (φ : K →+* F) (q : ℕ) (adv : ℕ → ℕ)

/-- The selected physical geometry ceiling, signed packet installation and per-directory emissions at one length. -/
def CalendarOutputAt (c k factor A n : ℕ) : Prop :=
  let g := Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
  let r := stretch b.ρ n
  let d := CoverScale.initialDepth (Cube D) r n-1
  let tiles := GridHosts.tileCount (Fintype.card (Epoch.Cube D)) d
  let T := epochs scales.τ n
  let cells := CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T)
  let copies := TeamScales.width n scales.α
  let R := b.physical.teamsPred n
  NativeGeometryWindow (8*(11920000+1500000+16008100*A+37)) (4*(E+2)) n r
    (b.physical.word n) (R+1) tiles ((fan S)^T*tiles)
    (routingRows (boundaryShape S (d+1) T) cells ((fan S)^T*tiles) ((R+1)*tiles)) ∧
  SignedReaderInstallAt (aux:=φ ∘ cube.table) (q:=q) cube b (cube.signedSiteProgram G) adv c k factor
    (4*(E+2)) (8*(11920000+1500000+16008100*A+37)) n ∧
  ∀ {teams time pins link inner : ℕ} {Edge : Type} (wiring : Wiring teams r time pins link inner n Edge)
    (order : Fin tiles ≃ (Fin (Fintype.card (Epoch.Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Epoch.Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (desc : ℕ) (number : G.Entry → ℕ),
    let dir := b.signedStartupDirectory n desc
    let physical : Directory.Layout := {dir with sites := tiles, entries := (fan S)^T*tiles}
    physical = dir ∧ SignedPacketInputBounds S (d+1) T cells ((R+1)*tiles) (60*logWidth r n) (b.physical.word n)
      (logWidth r n) E A g (Boundary.seedFormat wiring order position copies) physical rfl number

/-- A positive common header has a canonical zero-traffic layout on exactly the same physical links. -/
def CalendarBlankAt (c k n : ℕ) : Prop :=
  let r := stretch b.ρ n
  let R := b.physical.teamsPred n
  let T := adv (adviceScale b.σ b.ρ n)
  let symbols := alphabet scales.α n
  let X := (R+1)*exterior ((scales.τ:ℝ)/5) r n
  let blocks := blocksFor X (cube.h*cube.b) (symbols^(cube.pred+1))
  let cap := declarationCap cube.pred symbols blocks cube.b cube.h cube.width
  let reserve := SeedPlan.profileReserve r n
  let tally := b.physical.tally n
  ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {C : CommonField G (φ ∘ cube.table) q l size ord} (chart : AdvisedBranch C)
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    (reader : ChosenReader chart (R+1) r (b.physical.multBits n) tally (b.physical.word n) (T+6)),
    reader.charge ≤ c*(T+1)^k →
    let dim := pairedTableParameters (l+1) size+Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    let len := PositiveFields.width reserve cube.pred symbols cap (R+1) dim tally
    ∃ blank : Routing.WireLayout (R+1) r (b.physical.link n),
      blank.header = len ∧ 0<blank.header ∧ blank.width=(fun _ _ => 0) ∧
      ∀ (later : Routing.WireLayout (R+1) r (b.physical.link n)) (same : later.header=blank.header)
        (bits : List Bool) (old : bits.length=blank.header),
        exterior blank bits old (fun _ _ _ => false) =
          exterior later bits (old.trans same.symm) (fun _ _ _ => false)

/-- The complete addressed signed task for every charged chart on this length. -/
def CalendarTaskAt (c k headerFactor C power n : ℕ) : Prop :=
  ∀ l, n=l+1 →
  let r := stretch b.ρ n
  let R := b.physical.teamsPred n
  let W := b.physical.word n
  let link := b.physical.link n
  let lit := literal scales.α n
  let start := CoverScale.initialDepth (Epoch.Cube D) r n
  let V := CoverScale.sites (Epoch.Cube D) start
  let T := epochs scales.τ n
  let entries := (epochCopies S)^T*V
  let reserve := SeedPlan.profileReserve r n
  let symbols := alphabet scales.α n
  let X := (R+1)*exterior ((scales.τ:ℝ)/5) r n
  let cap := declarationCap cube.pred symbols (blocksFor X (cube.h*cube.b) (symbols^(cube.pred+1)))
    cube.b cube.h cube.width
  let lim := adv (adviceScale b.σ b.ρ n)
  ∀ {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField G (φ ∘ cube.table) q l size ord} (chart : AdvisedBranch common)
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (R+1) r W W W (lim+6)), reader.charge≤c*(lim+1)^k →
    let par := pairedTableParameters (l+1) size
    let scalars := Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    let len := PositiveFields.width reserve cube.pred symbols cap (R+1) (par+scalars) W
    let initial : StartupArena := ⟨R+1,r,lit,link,len,reader.packetBitCount⟩
    let query := Fintype.card (Board.Physical par (lim+6) W (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
    let guesses := Fintype.card (Guess (Fin par) reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
    ∀ (desc ceiling outputs field : ℕ) (dirs : GeometryDirectories), 1≤field →
      GeometryAdviceRate.packetWords ceiling reserve outputs field*W ≤ r*width n (95/100:ℝ) →
      let dir := freeDirectory R r lit link V (blockWidth (r*n) V) entries desc
      let task := b.frozenSignedTask cube n l size headerFactor initial dir reserve ceiling outputs field dirs
      let raw := rawAddress initial reserve cube.pred symbols cap
      task.ScalarRoom W query guesses reader.gates (C*(r*n+1)^power) ∧
        task.endAddress W query guesses reader.gates < 2^W ∧
        initial.next ≤ task.cube.header.header ∧ raw+(R+1)*(par+scalars)*W = initial.ibase ∧
        initial.frame+30 < 2^W ∧ initial.ibase+(par+2)*(lim+6) ≤ task.tallyBits ∧
        initial.hbase+(par+2)*(lim+6) ≤ task.tallyBits ∧
        initial.dense+(6+3*reader.gates+query)*W ≤ task.tallyBits

/-- All five phase budgets with coefficients from the actual fixed signed program. -/
noncomputable def EpochScales.chosenSignedWindows (scales : EpochScales S (cube.pred+1) extra)
    (E n r : ℕ) :=
  let selector := Cube.Tally.selectorWidth cube.pred cube.copies cube.h
  let routeK := 512*(cube.pred+1+selector+1)
  let fixed := (CubeConstants.install (cube.cubeID G)).slots
  let args := Cube.Tally.argumentWidth cube.pred cube.b cube.h cube.copies cube.width
  let finish := Evaluator.ScheduleClock.cubeCoefficient cube.pred cube.b cube.h cube.copies cube.width args
  let read := Cube.TeamRowClock.physicalCoefficient cube.pred cube.b cube.h cube.copies cube.width
  scales.signedWindows (E+2) routeK fixed finish read n r

/-- At an admitted length all the phase, field-reader, packet, sparse-burst,
and frozen-site estimates refer to this same scheduled batch. -/
structure SignedCalendarAt (cube : FixedCube K) {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1))
    (φ : K →+* F) (q : ℕ) (hm : 0 < m) (header C A₀ a B₀ b₁ J j outputCoeff addr pow cut : ℕ)
    (adv : ℕ → ℕ) (c k factor n : ℕ) : Prop where
  /-- Cut, initial capacity, and primitive table bounds at this length. -/
  length : LengthBudget b cut n
  /-- Checked sparse geometry frames and their measured total work. -/
  receipt : selectedReceiptAt.{0,1} S scales C p n (stretch b.ρ n)
  /-- One true augmented seed machine with its measured phase sizes and public tape bound. -/
  seed : SignedSeedAt G scales hm header Q A₀ a B₀ b₁ J j n (stretch b.ρ n)
  /-- Private cell validator on original received inputs. -/
  privateCell : PrivateCellBudgetAt 3076 (tableLimit G) (breadth+10) (sourcePower+1) (16*(G.count+1)) 1 (E+2) n (stretch b.ρ n)
  /-- The greatest genuine paid-or-cube scalar index fits the checked
  digit bound of the private validator. -/
  sourceDigits : let g := Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    (g-1).size+1 ≤ breadth*(logWidth (stretch b.ρ n) n+1)^sourcePower
  /-- Every cell's reported multiplicity consumes one full hardware word. -/
  reportDigits : b.physical.word n ≤ (logWidth (stretch b.ρ n) n+1)^(E+2)
  /-- Measured copy lengths and sparse private interpreter steps. -/
  sparse : SparseExterior.PrivateCallsAt 3076 (tableLimit G) (breadth+10) (sourcePower+1) (16*(G.count+1)) 1 (E+2) n (stretch b.ρ n)
  /-- Curve and integer multiplicities fit the real tape fields. -/
  tally : ReaderTallyInputsAt cube b n
  /-- Real signed program and its timed reference packet on the fixed geometry. -/
  sites : SignedSitesAt G cube b φ q adv c k n
  /-- The five numerical charges together lie inside the timed simulator. -/
  time : let r := stretch b.ρ n
    let win := scales.chosenSignedWindows cube E n r
    win.core+win.before+win.argumentsCalls+win.finish+win.reader ≤ ticks ((scales.τ:ℝ)/5) r n
  /-- Charged frozen output, installed reader, and true word bounds on every original roster. -/
  output : CalendarOutputAt cube b φ q adv c k factor outputCoeff n
  /-- An initial zero-traffic layout for the true positive header and every later routed word. -/
  blank : CalendarBlankAt cube b φ q adv c k n
  /-- Signed address space and common raw header on the physical task. -/
  task : CalendarTaskAt cube b φ q adv c k header addr pow n

end Diagonal

end BorderVNP
end Computability
end OAI

end


