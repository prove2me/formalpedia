-- Prove2me | Definitions.hex_8b.hex_fb.Def_BorderFrozen433D03Cost
-- name    : BorderFrozen433D03Cost
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T21:38:55.5214+00:00
-- url     : https://prove2.me/theorems/8bfb8157-e00c-5691-93ec-6ab09095ac6d
-- title:
--   Charge and clock bounds for the signed packet emitter
-- statement:
--   These structural bounds give the costs of the signed grid emitter, the packet and its attached bundles under the listed room and size assumptions. Adapted from OpenAI under Apache 2.0 to Lean 4.33.1.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/PackedFrozenPacketEmitterCharge.lean

import Definitions.hex_f7.hex_43.Def_BorderFrozen433D02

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
local notation3 (prettyPrint := false) "items₀" => roster shape.sites schema₀ final₀
variable (base : Fin (roster shape.sites (fmt.schema.append (Sewn.schema (2*shape.edges+6*(R+1)*tiles) w))
    (FinalTies.tieSchema (shape.edges+4*(R+1)*tiles) ((R+1)*tiles) native)).length → Fin (C+1))
  (pointer : Fin J → (template (fmt.schema.append (Sewn.schema (2*shape.edges+6*(R+1)*tiles) w))
    (FinalTies.tieSchema (shape.edges+4*(R+1)*tiles) ((R+1)*tiles) native) boxes hs hf
    (FinalReports.Spare.priv (C:=C) (g:=g) (digits:=digits) (E:=Fin J)) FinalReports.Spare.reports).Fields)
  (pad : (roster shape.sites (fmt.schema.append (Sewn.schema (2*shape.edges+6*(R+1)*tiles) w))
    (FinalTies.tieSchema (shape.edges+4*(R+1)*tiles) ((R+1)*tiles) native)).length < 2^qa) (dest header : ℕ)
local notation3 (prettyPrint := false) "packet₀" => (feed₀).ordered schema₀ final₀ boxes hs hf priv₀ report₀ depth depth
  sites cells sw fw base pointer pad dest header

variable (fieldSource : Frame
  (StagedWires (Wires Move q d shape.sites shape.edges w b) shape.sites w ⊕ fmt.Output Geo shape.sites w w)
  (FinalReports.Spare.Field C g digits (Fin J) × Fin native))
local notation3 (prettyPrint := false) "feedAny" => Terminal.feeds (s:=⟨shape.sites,shape.edges+(p).slots⟩)
  fields₀ occupied portUsed boxes past fieldSource valid
local notation3 (prettyPrint := false) "packetAny" => (feedAny).ordered schema₀ final₀ boxes hs hf priv₀ report₀ depth depth
  sites cells sw fw base pointer pad dest header
local notation3 (prettyPrint := false) "reportBudget" => Terminal.ReportFieldBound ⟨shape.sites,shape.edges+(p).slots⟩
  live C J w b native g digits fieldSource.size

omit [Fintype I] in
/-- All returned gates and bits of a widened frozen grid using a measured
scalar field frame on the selected staged wires. -/
theorem reportGridEmitter_bits (fieldBound : reportBudget) (key : keyWidth q (d+1) ≤ L) (short : w≤L) (bits : native≤L)
    (logs : Nat.clog 2 (routingRows shape C J live) ≤ L)
    (wa : qa≤L) (wp : (tpl₀).publicDepth≤L) (wd : (tpl₀).chunkDepth≤L) (wb : (tpl₀).recordDepth≤L)
    (wh : Nat.clog 2 ((items₀).length+(C+1))≤L) (wl : Nat.clog 2 ((shape.sites+1)+(items₀).length)≤L) :
    let o := Total (tpl₀).publicDepth (tpl₀).chunkDepth
    let output := signedGridOutputCount (shape.edges+(p).slots) C J live v o
    let emit := Retained.emitter fields₀ owner old id (Retained.privateControls fields₀ old controls packetAny) source saved
    emit.size+output*native ≤
      (11920000*routingRows shape C J live+16008100*sourceVolume schema₀ final₀ boxes report₀+v)*(L+1)^3 := by
  intro o output emit
  let rows := routingRows shape C J live
  have same : 1+CellAddressCircuit.count shape.sites (shape.edges+(p).slots) live C+J+live=rows := by
    dsimp only [rows,routingRows,FieldExport.Params.slots]; rw [Nat.mul_assoc 4]
  have cost := retainedReport_bits fields₀ owner old source saved controls schema₀ boxes g digits
    occupied portUsed past valid hs hf depth depth sites cells sw fw base pointer pad dest header fieldSource fieldBound
    ⟨short,owner.trans bits,bits,same ▸ logs⟩ wa wp wd wb wh wl
  have sourceCost := signedGridSource_size (X:=X) (reserve:=reserve) G htiles mult hg small shape enum number cf fmt read
    vf host width mark present key (owner.trans bits) short logs
  change emit.size+output*native ≤ (source).size+(saved).size+(past).size+
    (10020000*(1+CellAddressCircuit.count shape.sites (shape.edges+(p).slots) live C+J+live)+16008100*sourceVolume schema₀ final₀ boxes report₀+v)*(L+1)^3 at cost
  rw [same] at cost
  exact cost.trans ((Nat.add_le_add_right sourceCost _).trans_eq (by dsimp only [rows]; ring))

omit [Fintype I] in
/-- A measured report frame, the retained frozen source and all output words
fit a single fixed multiple of the actual routing row count. -/
theorem reportGridEmitter_charge (fieldBound : reportBudget) (H E A controlsCap : ℕ) (hpos : 1 ≤ H) (nv : native = H^(E+2))
    (key : keyWidth q (d+1) ≤ native) (logs : Nat.clog 2 (routingRows shape C J live) ≤ native)
    (wa : qa ≤ native) (wp : (tpl₀).publicDepth ≤ native) (wd : (tpl₀).chunkDepth ≤ native)
    (wb : (tpl₀).recordDepth ≤ native) (wh : Nat.clog 2 ((items₀).length+(C+1)) ≤ native)
    (wl : Nat.clog 2 ((shape.sites+1)+(items₀).length) ≤ native)
    (volume : sourceVolume schema₀ final₀ boxes report₀ ≤ A*routingRows shape C J live*H^(max 2 (E+2)))
    (controlsFit : v ≤ controlsCap) :
    let output := signedGridOutputCount (shape.edges+(p).slots) C J live v (Total (tpl₀).publicDepth (tpl₀).chunkDepth)
    let emit := Retained.emitter fields₀ owner old id (Retained.privateControls fields₀ old controls packetAny) source saved
    emit.size+output*native ≤ (8*(11920000+16008100*A+controlsCap))*routingRows shape C J live*H^(4*(E+2)) := by
  intro output emit
  have built := reportGridEmitter_bits (X:=X) (reserve:=reserve) G htiles mult hg small shape enum number cf fmt read
    vf host width mark present extend owner old controls boxes g digits occupied portUsed valid
    hs hf depth sites cells sw fw base pointer pad dest header fieldSource fieldBound key extend le_rfl logs wa wp wd wb wh wl
  let rows := routingRows shape C J live
  let vol := sourceVolume schema₀ final₀ boxes report₀
  let u := E+2
  change emit.size+output*native ≤ (11920000*rows+16008100*vol+v)*(native+1)^3 at built
  have xp : max 2 (E+2) = u := max_eq_right (by omega)
  rw [xp] at volume
  have nonzero : 1 ≤ rows := by dsimp only [rows,routingRows]; omega
  have huge : rows ≤ rows*H^u := Nat.le_mul_of_pos_right _ (Nat.pow_pos hpos)
  have ctrl : v ≤ controlsCap*(rows*H^u) := controlsFit.trans (Nat.le_mul_of_pos_right _ (nonzero.trans huge))
  have mass : 11920000*rows+16008100*vol+v ≤ (11920000+16008100*A+controlsCap)*rows*H^u := by
    calc
      _ ≤ 11920000*(rows*H^u)+16008100*(A*rows*H^u)+controlsCap*(rows*H^u) :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ huge) (Nat.mul_le_mul_left _ volume)) ctrl
      _ = _ := by ring
  have room : native+1 ≤ 2*H^u := by
    change native+1 ≤ 2*H^(E+2)
    rw [nv]
    have hpow : 0 < H^(E+2) := Nat.pow_pos hpos
    omega
  refine built.trans ((Nat.mul_le_mul mass (Nat.pow_le_pow_left room 3)).trans_eq ?_)
  change (11920000+16008100*A+controlsCap)*rows*H^u*(2*H^u)^3 =
    (8*(11920000+16008100*A+controlsCap))*rows*H^(4*u)
  rw [mul_pow,←pow_mul,show 4*u=u+u*3 by omega,pow_add]
  ring

omit [Fintype I] in
/-- The actual emitter and its written bits satisfy the charge used to
reserve the geometry table. The exponent pays for the full native report words
and all three powers of the real gate word width, uniformly in its values. -/
theorem signedGridEmitter_charge (H E A controlsCap : ℕ) (hpos : 1 ≤ H) (nv : native = H^(E+2))
    (key : keyWidth q (d+1) ≤ native) (logs : Nat.clog 2 (routingRows shape C J live) ≤ native)
    (wa : qa ≤ native) (wp : (tpl₀).publicDepth ≤ native) (wd : (tpl₀).chunkDepth ≤ native)
    (wb : (tpl₀).recordDepth ≤ native) (wh : Nat.clog 2 ((items₀).length+(C+1)) ≤ native)
    (wl : Nat.clog 2 ((shape.sites+1)+(items₀).length) ≤ native)
    (volume : sourceVolume schema₀ final₀ boxes report₀ ≤ A*routingRows shape C J live*H^(max 2 (E+2)))
    (controlsFit : v ≤ controlsCap) :
    let output := signedGridOutputCount (shape.edges+(p).slots) C J live v (Total (tpl₀).publicDepth (tpl₀).chunkDepth)
    let emit := Retained.emitter fields₀ owner old id (Retained.privateControls fields₀ old controls packet₀) source saved
    emit.size+output*native ≤ (8*(11920000+16008100*A+controlsCap))*routingRows shape C J live*H^(4*(E+2)) := by
  exact reportGridEmitter_charge (X:=X) (reserve:=reserve) G htiles mult hg small shape enum number cf fmt read
    vf host width mark present extend owner old controls boxes g digits occupied portUsed valid
    hs hf depth sites cells sw fw base pointer pad dest header
    (SignedFields.liveFrame fields₀ boxes old arena stride gap desc g digits)
    (Terminal.signedReportFieldBound (s:=⟨shape.sites,shape.edges+(p).slots⟩) fields₀ boxes old arena stride gap desc g digits)
    H E A controlsCap hpos nv key logs wa wp wd wb wh wl volume controlsFit

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenPacketEmitterCharge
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

local notation3 (prettyPrint := false) "rep₀" => FinalReports.Spare.reports (C:=cells) (g:=gadgets)
  (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "priv₀" => FinalReports.Spare.priv (C:=cells) (g:=gadgets)
  (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "tpl₀" => template schema₁ final₁ boxes₁ hs hf priv₀ rep₀
local notation3 (prettyPrint := false) "packet₀" => frozenPacketEmitter (reserve:=reserve) S G order position σ
  actual count cellNumber vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits
  controls hs hf keyFits sitesFit keysFit sw pad dest hdr
local notation "liveCount" => (R+1)*tiles
local notation3 (prettyPrint := false) "written" => signedGridOutputCount ((sh).edges+4*(R+1)*tiles)
  cells J liveCount control (Total (tpl₀).publicDepth (tpl₀).chunkDepth)

omit [Fintype Edge] in
/-- The fixed signed emitter and all bits of its native output satisfy the
reservation charge, with the real original descriptor slots, spare cell,
absolute directory marks and widened source. The native clock is independent
of the later chart or any potentially malformed profile word. -/
theorem frozenPacketEmitter_charge (E A controlsCap : ℕ) (hpos : 1 ≤ logWidth r n)
    (nv : packetWidth = (logWidth r n)^(E+2))
    (keyRoom : Cover.AddressCircuit.keyWidth axes (EnrichedOuter.depth S (d+1) T+1) ≤ packetWidth)
    (logs : Nat.clog 2 (routingRows sh cells J liveCount) ≤ packetWidth)
    (qFit : qbits ≤ packetWidth) (wp : (tpl₀).publicDepth ≤ packetWidth)
    (wd : (tpl₀).chunkDepth ≤ packetWidth) (wb : (tpl₀).recordDepth ≤ packetWidth)
    (wh : Nat.clog 2 ((roster (sh).sites schema₁ final₁).length+(cells+1)) ≤ packetWidth)
    (wl : Nat.clog 2 (((sh).sites+1)+(roster (sh).sites schema₁ final₁).length) ≤ packetWidth)
    (volume : sourceVolume schema₁ final₁ boxes₁ rep₀ ≤
      A*routingRows sh cells J liveCount*(logWidth r n)^(max 2 (E+2)))
    (controlsFit : control ≤ controlsCap) :
    (packet₀).size+written*packetWidth ≤
      (8*(11920000+16008100*A+controlsCap))*routingRows sh cells J liveCount*(logWidth r n)^(4*(E+2)) := by
  exact signedGridEmitter_charge (X := σ) (reserve := reserve) (Move := allowedMoves (Cube D) S.budget)
    actual (show 0 < tiles from Fintype.card_pos) count hg short sh (factorEnum D) cellNumber cf epochFmt id
    vf (@groupRow ((fan S)^T) tiles offs) (fun _ => copies*g₁) (attachedName offs copies) FinalTies.routePresent
    extend ownerFits old₁ controls boxes₁ arena stride gap desc gadgets digits
    (fun i => OAI.Computability.BorderVNP.PackedHistoryCircuit.TerminalCells.oldWire (FinalTies.sewnPresent (fieldSewParams actual axes d) FinalTies.routePresent i))
    (fun _ => true) (.inr true) hs hf keyFits sitesFit (Nat.lt_trans (Nat.lt_succ_self cells) keysFit)
    sw (fun _ => le_rfl) (fun _ => Fin.last cells) (fun j => .inl (.inr j)) pad
    (Retained.packetBase dest ((sh).edges+4*(R+1)*tiles) cells J liveCount control) hdr
    (logWidth r n) E A controlsCap hpos nv keyRoom logs qFit wp wd wb wh wl volume controlsFit

local notation3 (prettyPrint := false) "pre" => TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := axes)
  (d := EnrichedOuter.depth S (d+1) T) (E := (sh).edges) vf cf (@groupRow ((fan S)^T) tiles offs) (fun _ => copies*g₁)
local notation3 (prettyPrint := false) "raw" => FieldExport.fields pre (fieldSewParams actual axes d) (attachedName offs copies)
local notation3 (prettyPrint := false) "route₀" => Retained.Terminal.route (X := σ) (reserve := reserve) epochFmt
local notation3 (prettyPrint := false) "extent₀" => Retained.Terminal.width (X := σ) (reserve := reserve) epochFmt true
local notation3 (prettyPrint := false) "primary" => withSewnFields (boundFrame (factorEnum D) cellNumber cf route₀ extent₀)
local notation3 (prettyPrint := false) "signedSource" => stagedSource raw primary
local notation3 (prettyPrint := false) "signedFields" => Fields.widenWidths (stagedFields raw) extend (Sum.inr false)

variable (bankLayout : CellBanks.Layout)
    (shapes : Fin ((fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d) → BottomReports.BundleSort.Shape)
local notation3 (prettyPrint := false) "banks" => ({ bankLayout with cells := cells } : CellBanks.Layout)

local notation3 (prettyPrint := false) "fullPacket" => frozenPacketWithBundles (reserve:=reserve) S G order position σ
  actual count cellNumber vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits
  controls hs hf keyFits sitesFit keysFit sw pad dest hdr bankLayout (BottomReports.BundleSort.markedDepth cells J) shapes

omit [Fintype Edge] in
/-- All gates and physical output bits of the actual signed terminal also
pay for its two marked-sort banks. The gate bound includes a further execution
of the staged source when the banks are appended to the first output frame. -/
theorem frozenPacketWithBundles_charge (E A controlsCap : ℕ) (hpos : 1 ≤ logWidth r n)
    (nv : packetWidth = (logWidth r n)^(E+2))
    (keyRoom : Cover.AddressCircuit.keyWidth axes (EnrichedOuter.depth S (d+1) T+1) ≤ packetWidth)
    (logs : Nat.clog 2 (routingRows sh cells J liveCount) ≤ packetWidth)
    (qFit : qbits ≤ packetWidth) (wp : (tpl₀).publicDepth ≤ packetWidth)
    (wd : (tpl₀).chunkDepth ≤ packetWidth) (wb : (tpl₀).recordDepth ≤ packetWidth)
    (wh : Nat.clog 2 ((roster (sh).sites schema₁ final₁).length+(cells+1)) ≤ packetWidth)
    (wl : Nat.clog 2 (((sh).sites+1)+(roster (sh).sites schema₁ final₁).length) ≤ packetWidth)
    (volume : sourceVolume schema₁ final₁ boxes₁ rep₀ ≤
      A*routingRows sh cells J liveCount*(logWidth r n)^(max 2 (E+2)))
    (controlsFit : control ≤ controlsCap) :
    let b := BottomReports.BundleSort.markedDepth cells J
    let o := written+(2^b+2^b)
    (fullPacket).size+o*packetWidth ≤
      (8*(11920000+1500000+16008100*A+controlsCap))*routingRows sh cells J liveCount*(logWidth r n)^(4*(E+2)) := by
  intro b o
  let rows := routingRows sh cells J liveCount
  have prefixCost := frozenPacketEmitter_charge (reserve:=reserve) S G order position σ actual count cellNumber vf cf
    hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits controls hs hf keyFits sitesFit keysFit sw
    pad dest hdr E A controlsCap hpos nv keyRoom logs qFit wp wd wb wh wl volume controlsFit
  have rowCap : 1+CellAddressCircuit.count (sh).sites ((sh).edges+(fieldSewParams actual axes d).slots) liveCount cells+J+liveCount ≤ rows := by
    dsimp only [rows,routingRows,fieldSewParams,Params.slots]
    rw [Nat.mul_assoc 4]
  have smallRows : 1+CellAddressCircuit.count (sh).sites ((sh).edges+(fieldSewParams actual axes d).slots) liveCount cells ≤ rows :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans rowCap)
  have sourceCost := direct_staged_cost (X:=σ) (reserve:=reserve) (Move:=allowedMoves (Cube D) S.budget)
    (factorEnum D) cellNumber cf epochFmt (fieldSewParams actual axes d) vf (@groupRow ((fan S)^T) tiles offs)
    (fun _ => copies*g₁) (attachedName offs copies) smallRows keyRoom ownerFits extend logs
  exact Retained.appendBundle_charge packet₀ signedSource banks signedFields old₁ desc gap shapes (Sum.inr true)
    hpos nv rowCap ⟨extend,ownerFits,logs⟩ prefixCost sourceCost

open Diagonal GeometryAdviceRate

variable {headerFactor multQ : ℕ} (plan : SeedPlan S n r d T copies headerFactor multQ)
    (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m)
    (widths : ℕ → ℕ)
    (ord : ∀ i, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) i ≃ Fin (widths i))

local notation "head" => grouped (CoverScale.sites (Cube D) (d+1)) (copies*g₁)
local notation3 (prettyPrint := false) "key₀" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "source₀" => plan.frozenStart G order position σ
local notation3 (prettyPrint := false) "top" => compile (plan.compiled.tapeSteps fmt head key₀ wr hm) T le_rfl
  (repeatLeaf (fan S) source₀ T)
local notation3 (prettyPrint := false) "ord₀" => broadcastOrder (fan S) widths ord T
local notation3 (prettyPrint := false) "target" => frozenPacketWithBundles (reserve:=profileReserve r n) S G order position σ
  actual count cellNumber vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits
  controls hs hf keyFits sitesFit keysFit sw pad dest hdr bankLayout (BottomReports.BundleSort.markedDepth cells J) shapes

/-- Lower and run the full named signed geometry program, with its selected
augmented chronological history, on the very same bounded physical table
used to compute its own absolute addresses. Both original-bundle banks,
the cell packet, the public profile and the delivery scan enter the clock. -/
theorem frozenPacketWithBundles_clock (E A controlsCap : ℕ) (hpos : 1 ≤ logWidth r n)
    (nv : packetWidth = (logWidth r n)^(E+2)) (qpos : 1 ≤ multQ) (paid : plan.TapeWithin S wr hm)
    (keyRoom : Cover.AddressCircuit.keyWidth axes (EnrichedOuter.depth S (d+1) T+1) ≤ packetWidth)
    (logs : Nat.clog 2 (routingRows sh cells J liveCount) ≤ packetWidth)
    (qFit : qbits ≤ packetWidth) (wp : (tpl₀).publicDepth ≤ packetWidth)
    (wd : (tpl₀).chunkDepth ≤ packetWidth) (wb : (tpl₀).recordDepth ≤ packetWidth)
    (wh : Nat.clog 2 ((roster (sh).sites schema₁ final₁).length+(cells+1)) ≤ packetWidth)
    (wl : Nat.clog 2 (((sh).sites+1)+(roster (sh).sites schema₁ final₁).length) ≤ packetWidth)
    (volume : sourceVolume schema₁ final₁ boxes₁ rep₀ ≤
      A*routingRows sh cells J liveCount*(logWidth r n)^(max 2 (E+2)))
    (controlsFit : control ≤ controlsCap)
    (window : NativeGeometryWindow (8*(11920000+1500000+16008100*A+controlsCap)) (4*(E+2))
      n r packetWidth (R+1) tiles J (routingRows sh cells J liveCount)) (x : σ → Bool) :
    NativeGeometryReceipt (8*(11920000+1500000+16008100*A+controlsCap)) (4*(E+2)) n r packetWidth
      (R+1) tiles J top ord₀ (plan.profile_order_fits widths ord) target x := by
  let base := (plan.execute G order position σ).choose
  have measured := paid G order position base (plan.execute G order position σ).choose_spec.1
  have cardinal : Fintype.card (SeedSlot S n r d T) = broadcastWidth (fan S) widths T :=
    (Fintype.card_congr ord₀).trans (Fintype.card_fin _)
  change ((multQ*(top).size + Fintype.card (SeedSlot S n r d T) : ℕ) : ℝ) <
    r*(n:ℝ)^(92/100:ℝ) at measured
  rw [cardinal] at measured
  have packet := frozenPacketWithBundles_charge (reserve:=profileReserve r n) S G order position σ actual count cellNumber
    vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits controls hs hf keyFits
    sitesFit keysFit sw pad dest hdr bankLayout shapes E A controlsCap hpos nv keyRoom logs qFit wp wd wb wh wl volume controlsFit
  have size₀ : (top).size ≤ multQ*(top).size := Nat.le_mul_of_pos_left _ qpos
  have word : 1 ≤ packetWidth := nv.symm ▸ Nat.pow_pos hpos
  exact window top ord₀ (plan.profile_order_fits widths ord) target x word measured.le
    ((Nat.add_assoc ..).le.trans (Nat.add_le_add size₀ packet))

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end


