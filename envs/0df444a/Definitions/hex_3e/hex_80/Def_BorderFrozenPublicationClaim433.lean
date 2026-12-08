-- Prove2me | Definitions.hex_3e.hex_80.Def_BorderFrozenPublicationClaim433
-- name    : BorderFrozenPublicationClaim433
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T21:59:43.971591+00:00
-- url     : https://prove2.me/theorems/3e800fec-45e9-5d2d-ac18-6237d83ae09c
-- title:
--   Frozen publication on the deployed processor
-- statement:
--   Given compatible scheduled inputs and the width, allocation and profile conditions of the deployed reader, every team and guess admits a return realizing that guess. The same return has a bounded profile certificate and the required pin publication, routing image and 37 controls. These propositions abbreviate the return condition and the complete statement of the corresponding theorem in OpenAI’s Lean development. Adapted to Lean 4.33.1 under Apache 2.0.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/DiagonalDeployedFrozenPrefixWriter.lean#L267

import Mathlib
import Definitions.hex_75.hex_1c.Def_BorderPrefix433D07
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
-- OAI.Computability.BorderVNP.DiagonalDeployedFrozenPrefixWriter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule EnrichedOuter
open Shortening Shortening.Adaptive Packing.Inherited
open BorderVNP.Epoch BorderVNP.Epoch.Round
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins RoutingISA.Evaluator RoutingISA.CompactMachine
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} [NeZero D] {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {characteristic lenPred s : ℕ} {literalOrder : Fin (lenPred+1) × Bool ≃ Fin (2*(lenPred+1))}
    {C : CommonField paid aux characteristic lenPred s literalOrder} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth pc a link ec d : ℕ}
    (reader : ChosenReader chart (R+1) r rw rw rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (basis : SiteData R r 64 32 rw a)
    (machineFit : fitsWith physical 64 32 r rw a R link (lenPred+1) ec)
local notation "indexWidth" => (pairedTableParameters (lenPred+1) s+2)*pinWidth
local notation "tail" => setupWidth (rw+1) (lenPred+1)+(prefixCapacity r 32 64 rw (lenPred+1)+1+a)

local notation "axes" => Fintype.card (Epoch.Cube D)
variable {order : Fin (GridHosts.tileCount (Fintype.card (Epoch.Cube D)) d) ≃ (Fin (Fintype.card (Epoch.Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=lenPred) (a:=setupWidth (rw+1) (lenPred+1)+(prefixCapacity r 32 64 rw (lenPred+1)+1+a))
        physical machineFit ((pairedTableParameters (lenPred+1) s+2)*pinWidth)) (Fin.last lenPred) D (Fintype.card (Epoch.Cube D)) d order
        (0 : ParseTable.State (Fin (lenPred+1) × Bool) s))
    (position : (Fin (Fintype.card (Epoch.Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=lenPred) (a:=setupWidth (rw+1) (lenPred+1)+(prefixCapacity r 32 64 rw (lenPred+1)+1+a)) physical machineFit
      ((pairedTableParameters (lenPred+1) s+2)*pinWidth))) ↪ Fin np)
    {T copies headerFactor Q : ℕ} {schedule : PackedHistoryCircuit.Normalized.SiteSchedule paid}
    (plan : PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan schedule (lenPred+1) r d T copies headerFactor Q)
    (wireLayout : Routing.WireLayout (R+1) r link)
    {σ : Type} [Fintype σ] (x : σ → Bool)
local notation3 (prettyPrint := false) "G₀" => tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw)
  (e:=ec) (width:=rw+1) (k:=lenPred) (a:=tail) physical machineFit indexWidth
variable (seedTable : (seedBundle (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec)
      (width:=rw+1) (k:=lenPred) (a:=setupWidth (rw+1) (lenPred+1)+(prefixCapacity r 32 64 rw (lenPred+1)+1+a)) physical
      machineFit ((pairedTableParameters (lenPred+1) s+2)*pinWidth)) (Fintype.card (Epoch.Cube D)) d order position copies).Tables K)
open PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan
open TerminalCells FieldExport GridHosts Diagonal.ExternalSew.RowTrace Packing.CellAddressCircuit Packing.SewnField
open scoped Classical BorderVNP.Epoch.Cube
open CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.History.Native CellPacketGeometry.LiveWords
open Packing.CellAddresses Packing.CellAddressPhysical Packing.RoutingOutputs CellSparse.Packet SiteWords
set_option quotPrecheck false
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator ParseBatchSort
open Diagonal DiagonalResidueRAM Branch TeamContraction.ProcessorSlots RoutingISA.Pins GeometryAdvice GeometryFrameEncoding
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

open Packing.PhysicalEpochs Shortening.PublicCapacity Shortening.PreparedBins Packing.Inherited.FrozenTape Packing.Inherited.WorkWords RoutingISA.CompactMachine

local notation3 (prettyPrint := false) "signedTag" => ParseTable.signedLiteralCode (s:=s) literalOrder
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*logWidth r (lenPred+1)
local notation "V" => CoverScale.sites (Cube D) (d+1)
local notation "extent" => copies*GridHosts.inputBlockWidth r (lenPred+1) axes d
local notation "header" => WorkWords.grouped V extent
local notation "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))


local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G₀ order position copies
local notation3 (prettyPrint := false) "source" => plan.frozenStart G₀ order position σ

local notation3 (prettyPrint := false) "seed₀" => plan.frozenLeaf G₀ order position W signedTag sites edges ports seedTable x

variable (wr : WidthRanges schedule (d+1) T (60*logWidth r (lenPred+1))) (hm : 0 < m)
    (seeds : ∀ t, ∀ i : Fin schedule.rounds,
      ((Cube D → Deck (schedule.level (offset schedule (d+1) t) (i.val+1)+1)) × (schedule.source.pattern i).bins.Bin) → ℕ)
    (number : paid.Entry → ℕ)

local notation3 (prettyPrint := false) "compiled" => plan.compiled
local notation3 (prettyPrint := false) "steps" => (compiled).tapeSteps fmt header key wr hm


variable {reserve : ℕ} (widths : ℕ → ℕ)
    (ord : ∀ j, Machine.Guess schedule (d+1) (fun _ _ => 60*logWidth r (lenPred+1)) j ≃ Fin (widths j))
    (fit : broadcastWidth (fan schedule) widths T ≤ reserve)

local notation3 (prettyPrint := false) "epochFormat" => ProgramSchemas.epoch schedule (d+1) w fmt T
local notation3 (prettyPrint := false) "aug" => compile steps T le_rfl (repeatLeaf (fan schedule) source T)
local notation3 (prettyPrint := false) "base" => (plan.execute G₀ order position σ).choose

local notation3 (prettyPrint := false) "actual" => wiringWith physical P basis indexWidth link (lenPred+1) ec machineFit
local notation3 (prettyPrint := false) "rTime" => cutWidth (lenPred+1)+(setupWidth (rw+1) (lenPred+1)+
  (prefixCapacity r 32 64 rw (lenPred+1)+1+a))
variable (count : (fan schedule)^T*copies=R+1)
    {cells ownerBits packetWidth : ℕ} (cellNumber : (Cube D → Deck (EnrichedOuter.depth schedule (d+1) T+1)) ≃ Fin cells)
    (vf : (boundaryShape schedule (d+1) T).sites ≤ 2^(60*logWidth r (lenPred+1))) (cf : cells ≤ 2^ownerBits)
    (hg : 0 < inputBlockWidth r (lenPred+1) (Fintype.card (Cube D)) d) (short : inputBlockWidth r (lenPred+1) (Fintype.card (Cube D)) d ≤ link)
    (pw : copies*inputBlockWidth r (lenPred+1) (Fintype.card (Cube D)) d < 2^(60*logWidth r (lenPred+1)))
    (extend : 60*logWidth r (lenPred+1) ≤ packetWidth) (room : 15*(schedule.publicProgramFactor^T*initialMass (D:=D) (lenPred+1) r d copies headerFactor) < 2^(60*logWidth r (lenPred+1)))
    (hook : Compiled.HookRoom schedule T (60*logWidth r (lenPred+1)) (initialMass (D:=D) (lenPred+1) r d copies headerFactor))
    (histQ : (packHistory (plan.frozenLeaf (tapeTemplate physical machineFit ((pairedTableParameters (lenPred+1) s+2)*pinWidth)) order position W (ParseTable.signedLiteralCode literalOrder) sites edges ports seedTable x) plan.compiled.machine.epoch T).Index)

local notation3 (prettyPrint := false) "s₁" => ((packHistory seed₀ (compiled).machine.epoch T).term histQ).val
local notation3 (prettyPrint := false) "N₀" => (flattenPack T (s₁).pack).layout
local notation3 (prettyPrint := false) "code₁" => ((compiled).machine.nativeCode seed₀ base x rfl widths ord fit histQ).val
local notation3 (prettyPrint := false) "input₁" => Retained.branch aug (broadcastOrder (fan schedule) widths ord T) fit x code₁

local notation "offs" => flatOffset (compiledOffset schedule (d+1)) T
local notation "g₁" => inputBlockWidth r (lenPred+1) axes d
local notation3 (prettyPrint := false) "p₁" => (⟨R,r,(actual).program.length+rTime,link,g₁,tiles⟩ : FieldExport.Params)
local notation3 (prettyPrint := false) "hp₁" => (⟨hg,short,gridRoom actual Fintype.card_pos⟩ : (p₁).Valid)
local notation3 (prettyPrint := false) "h₁" => attachedHosts actual Fintype.card_pos count N₀

local notation3 (prettyPrint := false) "edge₁" => mergedEdges p₁ hp₁ (s₁).rows.edge
local notation3 (prettyPrint := false) "port₁" => (finProdFinEquiv : FreeBlock R tiles ≃ Fin ((R+1)*tiles)).toEmbedding

local notation3 (prettyPrint := false) "finalN" => finalLayout p₁ h₁
local notation3 (prettyPrint := false) "cells₁" => fun v => cellNumber (reduceMove (EnrichedOuter.depth schedule (d+1) T) ((s₁).route.origin v))
local notation3 (prettyPrint := false) "F₀" => TerminalCells.fields (Move := allowedMoves (Cube D) schedule.budget) (q := axes)
  (d := EnrichedOuter.depth schedule (d+1) T) (E := (boundaryShape schedule (d+1) T).edges) vf cf (@groupRow ((fan schedule)^T) tiles offs)
  (fun _ => copies*g₁)
local notation3 (prettyPrint := false) "route₁" => Retained.Terminal.route (X := σ) (reserve := reserve) epochFormat
local notation3 (prettyPrint := false) "ext₁" => Retained.Terminal.width (X := σ) (reserve := reserve) epochFormat true
local notation3 (prettyPrint := false) "source₁" => withSewnFields (boundFrame (factorEnum D) cellNumber cf route₁ ext₁)
local notation3 (prettyPrint := false) "F₁" => FieldExport.fields F₀ p₁ (attachedName offs copies)
local notation3 (prettyPrint := false) "source₂" => stagedSource F₁ source₁
local notation3 (prettyPrint := false) "F₂" => Fields.widenWidths (stagedFields F₁) extend (Sum.inr false)



local notation3 (prettyPrint := false) "scp" => (epochFormat).schema.append
  (Sewn.schema (2*(boundaryShape schedule (d+1) T).edges+6*(R+1)*tiles) w)

local notation3 (prettyPrint := false) "desc" => seedDescriptionWidth (lenPred+1) r axes d (headerFactor*logWidth r (lenPred+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (lenPred+1) r axes d (Fintype.card (Direction axes))))
variable (hardwareTemplate : SignedTaskArena.Layout) (sitePos : 0 < (boundaryShape schedule (d+1) T).sites)
    (cellPos : 0 < cells) (ownerFits : ownerBits ≤ packetWidth)
local notation "H₁" => boundaryShape schedule (d+1) T
local notation "J₁" => (fan schedule)^T*tiles
local notation "live₁" => (R+1)*tiles
local notation3 (prettyPrint := false) "dir₁" => freeDirectory R r ((actual).program.length+rTime) link tiles g₁ J₁ desc
local notation3 (prettyPrint := false) "publicDir" => {(dir₁) with sites := tiles, entries := J₁}
local notation3 (prettyPrint := false) "boxes₁" => scheduledBoxes publicDir rfl number sitePos

local notation3 (prettyPrint := false) "task₁" => hardwareTemplate.withNetwork cells ((H₁).edges+(p₁).slots)
variable {qbits tagCap : ℕ} (gadgets digits : ℕ)
    (ctrlFit : ∀ i : Fin 37, (hardwareTemplate.withNetwork cells ((boundaryShape schedule (d+1) T).edges+
      4*(R+1)*(GridHosts.tileCount (Fintype.card (Cube D)) d))).controls i.val < 2^packetWidth)
local notation3 (prettyPrint := false) "ctrl₁" => fun i : Fin 37 => (⟨(task₁).controls i.val,ctrlFit i⟩ : Fin (2^packetWidth))
local notation3 (prettyPrint := false) "dataArena" => (task₁).cube.cellBank
local notation3 (prettyPrint := false) "dataStride" => (task₁).cube.cellStride
local notation3 (prettyPrint := false) "dataGap" => (task₁).p.privateGap
local notation3 (prettyPrint := false) "hosts₁" => originalDescriptionRows plan.compiled.machine seed₀ histQ dir₁ rfl order
local notation3 (prettyPrint := false) "livePorts" => Function.Embedding.refl (Fin (R+1) × Fin tiles)

local notation3 (prettyPrint := false) "final₁" => FinalTies.tieSchema ((H₁).edges+(p₁).slots) live₁ packetWidth
local notation3 (prettyPrint := false) "priv₁" => FinalReports.Spare.priv (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J₁)
local notation3 (prettyPrint := false) "reports₁" => FinalReports.Spare.reports (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J₁)
variable (hs : ∀ j, (((ProgramSchemas.epoch schedule (d+1) (60*logWidth r (lenPred+1)) (Boundary.seedFormat (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) («w»:=rw) (e:=ec)
      (width:=rw+1) (k:=lenPred) (a:=setupWidth (rw+1) (lenPred+1)+(prefixCapacity r 32 64 rw (lenPred+1)+1+a)) physical
      machineFit ((pairedTableParameters (lenPred+1) s+2)*pinWidth)) order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape schedule (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r (lenPred+1)))).tags j).length≤tagCap) (hf : ∀ j, ((FinalTies.tieSchema ((boundaryShape schedule (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth).tags j).length≤tagCap)
    (keyFits : 60*logWidth r (lenPred+1)≤qbits) (sitesFit : (boundaryShape schedule (d+1) T).sites<2^qbits)
    (keysFit : cells+1<2^ownerBits) (sw : ∀ j, ((ProgramSchemas.epoch schedule (d+1) (60*logWidth r (lenPred+1)) (Boundary.seedFormat (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) («w»:=rw) (e:=ec)
      (width:=rw+1) (k:=lenPred) (a:=setupWidth (rw+1) (lenPred+1)+(prefixCapacity r 32 64 rw (lenPred+1)+1+a)) physical
      machineFit ((pairedTableParameters (lenPred+1) s+2)*pinWidth)) order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape schedule (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r (lenPred+1)))).width j≤packetWidth)
local notation3 (prettyPrint := false) "tpl₁" => template scp final₁ boxes₁ hs hf priv₁ reports₁
variable (pad : (roster (boundaryShape schedule (d+1) T).sites ((ProgramSchemas.epoch schedule (d+1) (60*logWidth r (lenPred+1)) (Boundary.seedFormat (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) («w»:=rw) (e:=ec)
      (width:=rw+1) (k:=lenPred) (a:=setupWidth (rw+1) (lenPred+1)+(prefixCapacity r 32 64 rw (lenPred+1)+1+a)) physical
      machineFit ((pairedTableParameters (lenPred+1) s+2)*pinWidth)) order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape schedule (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r (lenPred+1)))) (FinalTies.tieSchema ((boundaryShape schedule (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth)).length<2^qbits)
    (dest hdr : ℕ)

variable (bankLayout : CellBanks.Layout) (bundleBits : ℕ) (shapes : Fin ((fan schedule)^T*GridHosts.tileCount (Fintype.card (Cube D)) d) → BottomReports.BundleSort.Shape)
local notation3 (prettyPrint := false) "packetSize" => signedGridOutputCount ((H₁).edges+4*(R+1)*tiles) cells J₁ live₁
  37 (Total (tpl₁).publicDepth (tpl₁).chunkDepth)
local notation3 (prettyPrint := false) "fullSize" => packetSize+(2^bundleBits+2^bundleBits)
local notation3 (prettyPrint := false) "fullEmit" => frozenPacketWithBundles (reserve := reserve) schedule G₀ order position σ actual
  count cellNumber vf cf hg short extend (dir₁) number sitePos ownerFits dataArena dataStride dataGap desc gadgets digits ctrl₁ hs hf
  keyFits sitesFit keysFit sw pad dest hdr bankLayout bundleBits shapes

variable (U deg exteriorBudget : ℕ)
local notation3 (prettyPrint := false) "gateCeiling" => geometryGateCeiling U deg r (lenPred+1)
local notation3 (prettyPrint := false) "order₁" => broadcastOrder (fan schedule) widths ord T
local notation3 (prettyPrint := false) "tab" => reservedGeometryTable aug order₁ fit fullEmit x gateCeiling
local notation3 (prettyPrint := false) "early" => reader.startupArenaWith (n:=lenPred+1) (reg:=64) physical a link wireLayout.header
local notation3 (prettyPrint := false) "gap" => 7*(dir₁).candidates
local notation3 (prettyPrint := false) "fresh" => (early).next+gap
local notation3 (prettyPrint := false) "origin" => Allocation.dest fresh reserve (Table.size tab) fullSize packetWidth





local notation3 (prettyPrint := false) "routed" => routingExtension (signedBudgetWords rw exteriorBudget)
  dir₁ origin (task₁).cube.cables (task₁).cube.cells
local notation3 (prettyPrint := false) "places" i => reader.frozenTaskPlacement task₁ early i routed
local notation3 (prettyPrint := false) "pinned" i => CubeHeaderInstall.pinFields (places i).extension
  (Allocation.stop fresh reserve (Table.size tab) fullSize packetWidth rw) (task₁).cube.header.d ((task₁).cube.n+1)
  ((task₁).cube.h*(task₁).cube.b) (task₁).cube.header.blocks reserve
  (BorderVNP.Cube.Physical.declarationCap (task₁).cube.n (task₁).cube.header.d (task₁).cube.header.blocks (task₁).cube.b (task₁).cube.h (task₁).cube.s)
local notation3 (prettyPrint := false) "first" => freeStartWith physical r 32 64 rw (lenPred+1)
local notation3 (prettyPrint := false) "off" => (early).literal/4
local notation3 (prettyPrint := false) "stripeWidth" => GeometryAdviceRate.stripeWidth
  (GeometryOutput.packetCount reserve (Table.size tab) fullSize packetWidth*rw) r
local notation3 (prettyPrint := false) "stripe" => Allocation.stripe fresh reserve (Table.size tab) fullSize packetWidth off stripeWidth
local notation3 (prettyPrint := false) "place₀" => fun i : Fin (R+1) => ReaderPlacement.inArena early
  (places i).valuation (places i).entry (places i).totals (Allocation.fields (pinned i) fresh reserve (Table.size tab) fullSize packetWidth off stripeWidth)
local notation3 (prettyPrint := false) "slot₁" => adviceOffsetWith physical r 32 64 rw (lenPred+1)
local notation3 (prettyPrint := false) "args₁" => fun i : Fin (R+1) => (early).unitAddresses slot₁ (reader.packetAt (place₀ i))


local notation3 (prettyPrint := false) "deployed" => reader.deployedFrozenSites physical P basis machineFit W position sites edges ports
  copies ((fan schedule)^T) headerFactor wireLayout tab task₁ exteriorBudget
local notation3 (prettyPrint := false) "machine" => wiringWith physical P deployed indexWidth link (lenPred+1) ec machineFit
local notation3 (prettyPrint := false) "clockFrame" i => (machine).transferFrame i ((args₁) i).header ((args₁) i).dst
local notation3 (prettyPrint := false) "pl" => privateLayout (early).frame dest (task₁).cube.cables cells J₁ desc dataGap
local notation3 (prettyPrint := false) "portB" => bases dest (task₁).cube.cables cells J₁
local notation3 (prettyPrint := false) "ctlB" => controlsBase dest (task₁).cube.cables cells J₁ live₁


local notation "loaded₁" => schedule.publicProgramFactor^T*initialMass (D:=D) (lenPred+1) r d copies headerFactor
local notation "birth₁" => max 2 (max copies (seedBoxCapacity (lenPred+1) r axes d (Fintype.card (Direction axes))))
local notation "coefficient₁" => (birthWordCoefficient paid+8)*(BankCharges.bound paid+1)*(schedule.populationFactor+2)
local notation "scalar₁" => max (15*loaded₁) (H₁).sites +
  max (max birth₁ (coefficient₁*(loaded₁+1))) (max 1 (15*loaded₁))+1

attribute [local irreducible] Nat.clog Fintype.card Finset.univ

set_option maxHeartbeats 64000000
abbrev FrozenPublicationOutput  : Prop :=
    let _ := pw
    let _ := room
    let _ := hook
    let _ := seeds
    let _ := cellPos
    let «G₀» := tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) («w»:=rw)
      (e:=ec) (width:=rw+1) (k:=lenPred) (a:=tail) physical machineFit indexWidth
    let «tiles» : ℕ := GridHosts.tileCount axes d
    let «w» : ℕ := 60*logWidth r (lenPred+1)
    let «V» : ℕ := CoverScale.sites (Cube D) (d+1)
    let «extent» : ℕ := copies*GridHosts.inputBlockWidth r (lenPred+1) axes d
    let «header» := WorkWords.grouped «V» «extent»
    let «key» := Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
    let «fmt» := Boundary.seedFormat «G₀» order position copies
    let «source» := plan.frozenStart «G₀» order position σ
    let «seed₀» := plan.frozenLeaf «G₀» order position W signedTag sites edges ports seedTable x
    let «compiled» := plan.compiled
    let «steps» := («compiled»).tapeSteps «fmt» «header» «key» wr hm
    let «epochFormat» := ProgramSchemas.epoch schedule (d+1) «w» «fmt» T
    let «aug» := PackedHistoryCircuit.compile «steps» T le_rfl (repeatLeaf (fan schedule) «source» T)
    let «base» := (plan.execute «G₀» order position σ).choose
    let «actual» := wiringWith physical P basis indexWidth link (lenPred+1) ec machineFit
    let «rTime» : ℕ := TeamContraction.cutWidth (lenPred+1)+(setupWidth (rw+1) (lenPred+1)+
      (prefixCapacity r 32 64 rw (lenPred+1)+1+a))
    let «s₁» := ((packHistory «seed₀» («compiled»).machine.epoch T).term histQ).val
    let «N₀» := (flattenPack T («s₁»).pack).layout
    let «code₁» := ((«compiled»).machine.nativeCode «seed₀» «base» x rfl widths ord fit histQ).val
    let «input₁» := Retained.branch «aug» (broadcastOrder (fan schedule) widths ord T) fit x «code₁»
    let «g₁» : ℕ := inputBlockWidth r (lenPred+1) axes d
    let «p₁» := (⟨R,r,(«actual»).program.length+«rTime»,link,«g₁»,«tiles»⟩ : FieldExport.Params)
    let «hp₁» := (⟨hg,short,gridRoom «actual» Fintype.card_pos⟩ : («p₁»).Valid)
    let «h₁» := attachedHosts «actual» Fintype.card_pos count «N₀»
    let «edge₁» := mergedEdges «p₁» «hp₁» («s₁»).rows.edge
    let «port₁» := (finProdFinEquiv : FreeBlock R «tiles» ≃ Fin ((R+1)*«tiles»)).toEmbedding
    let «finalN» := finalLayout «p₁» «h₁»
    let «scp» := («epochFormat»).schema.append
      (Sewn.schema (2*(boundaryShape schedule (d+1) T).edges+6*(R+1)*«tiles») «w»)
    let «desc» : ℕ := seedDescriptionWidth (lenPred+1) r axes d (headerFactor*logWidth r (lenPred+1))
      (BottomGridBank.bodyBudget (seedBoxCapacity (lenPred+1) r axes d (Fintype.card (Packing.DeckGrid.Direction axes))))
    let «H₁» := boundaryShape schedule (d+1) T
    let «J₁» : ℕ := (fan schedule)^T*«tiles»
    let «live₁» : ℕ := (R+1)*«tiles»
    let «dir₁» := freeDirectory R r ((«actual»).program.length+«rTime») link «tiles» «g₁» «J₁» «desc»
    let «publicDir» := {(«dir₁») with sites := «tiles», entries := «J₁»}
    let «boxes₁» := scheduledBoxes «publicDir» rfl number sitePos
    let «task₁» := hardwareTemplate.withNetwork cells ((«H₁»).edges+(«p₁»).slots)
    let «ctrl₁» := fun i : Fin 37 => (⟨(«task₁»).controls i.val,ctrlFit i⟩ : Fin (2^packetWidth))
    let «dataArena» : ℕ := («task₁»).cube.cellBank
    let «dataStride» : ℕ := («task₁»).cube.cellStride
    let «dataGap» : ℕ := («task₁»).p.privateGap
    let «hosts₁» := originalDescriptionRows plan.compiled.machine «seed₀» histQ «dir₁» rfl order
    let «livePorts» := Function.Embedding.refl (Fin (R+1) × Fin «tiles»)
    let «final₁» := FinalTies.tieSchema ((«H₁»).edges+(«p₁»).slots) «live₁» packetWidth
    let «priv₁» := FinalReports.Spare.priv (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin «J₁»)
    let «reports₁» := FinalReports.Spare.reports (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin «J₁»)
    let «tpl₁» := template «scp» «final₁» «boxes₁» hs hf «priv₁» «reports₁»
    let «packetSize» : ℕ := signedGridOutputCount ((«H₁»).edges+4*(R+1)*«tiles») cells «J₁» «live₁»
      37 (Total («tpl₁»).publicDepth («tpl₁»).chunkDepth)
    let «fullSize» : ℕ := «packetSize»+(2^bundleBits+2^bundleBits)
    let «fullEmit» := frozenPacketWithBundles (reserve := reserve) schedule «G₀» order position σ «actual»
      count cellNumber vf cf hg short extend («dir₁») number sitePos ownerFits «dataArena» «dataStride» «dataGap» «desc» gadgets digits «ctrl₁» hs hf
      keyFits sitesFit keysFit sw pad dest hdr bankLayout bundleBits shapes
    let «gateCeiling» : ℕ := geometryGateCeiling U deg r (lenPred+1)
    let «order₁» := broadcastOrder (fan schedule) widths ord T
    let «tab» := reservedGeometryTable «aug» «order₁» fit «fullEmit» x «gateCeiling»
    let «early» := reader.startupArenaWith (n:=lenPred+1) (reg:=64) physical a link wireLayout.header
    let «gap» : ℕ := 7*(«dir₁»).candidates
    let «fresh» : ℕ := («early»).next+«gap»
    let «origin» : ℕ := Allocation.dest «fresh» reserve (Table.size «tab») «fullSize» packetWidth
    let «routed» := routingExtension (signedBudgetWords rw exteriorBudget)
      «dir₁» «origin» («task₁»).cube.cables («task₁»).cube.cells
    let «places» := fun i : Fin (R+1) => reader.frozenTaskPlacement «task₁» «early» i «routed»
    let «pinned» := fun i : Fin (R+1) => CubeHeaderInstall.pinFields («places» i).extension
      (Allocation.stop «fresh» reserve (Table.size «tab») «fullSize» packetWidth rw) («task₁»).cube.header.d ((«task₁»).cube.n+1)
      ((«task₁»).cube.h*(«task₁»).cube.b) («task₁»).cube.header.blocks reserve
      (BorderVNP.Cube.Physical.declarationCap («task₁»).cube.n («task₁»).cube.header.d («task₁»).cube.header.blocks («task₁»).cube.b («task₁»).cube.h («task₁»).cube.s)
    let «first» : ℕ := freeStartWith physical r 32 64 rw (lenPred+1)
    let «off» : ℕ := («early»).literal/4
    let «stripeWidth» : ℕ := GeometryAdviceRate.stripeWidth
      (GeometryOutput.packetCount reserve (Table.size «tab») «fullSize» packetWidth*rw) r
    let «stripe» := Allocation.stripe «fresh» reserve (Table.size «tab») «fullSize» packetWidth «off» «stripeWidth»
    let «place₀» := fun i : Fin (R+1) => ReaderPlacement.inArena «early»
      («places» i).valuation («places» i).entry («places» i).totals (Allocation.fields («pinned» i) «fresh» reserve (Table.size «tab») «fullSize» packetWidth «off» «stripeWidth»)
    let «slot₁» : ℕ := adviceOffsetWith physical r 32 64 rw (lenPred+1)
    let «args₁» := fun i : Fin (R+1) => («early»).unitAddresses «slot₁» (reader.packetAt («place₀» i))
    let «deployed» := reader.deployedFrozenSites physical P basis machineFit W position sites edges ports
      copies ((fan schedule)^T) headerFactor wireLayout «tab» «task₁» exteriorBudget
    let «machine» := wiringWith physical P «deployed» indexWidth link (lenPred+1) ec machineFit
    let «clockFrame» := fun i : Fin (R+1) => («machine»).transferFrame i ((«args₁») i).header ((«args₁») i).dst
    let «pl» := privateLayout («early»).frame dest («task₁»).cube.cables cells «J₁» «desc» «dataGap»
    let «portB» := bases dest («task₁»).cube.cables cells «J₁»
    let «ctlB» : ℕ := controlsBase dest («task₁»).cube.cables cells «J₁» «live₁»
    let «loaded₁» : ℕ := schedule.publicProgramFactor^T*initialMass (D:=D) (lenPred+1) r d copies headerFactor
    let «birth₁» : ℕ := max 2 (max copies (seedBoxCapacity (lenPred+1) r axes d (Fintype.card (Packing.DeckGrid.Direction axes))))
    let «coefficient₁» : ℕ := (birthWordCoefficient paid+8)*(BankCharges.bound paid+1)*(schedule.populationFactor+2)
    let «scalar₁» : ℕ := max (15*«loaded₁») («H₁»).sites +
      max (max «birth₁» («coefficient₁»*(«loaded₁»+1))) (max 1 (15*«loaded₁»))+1
    ∀ {slope power coeff : ℕ}
    (_digitsChoice : digits=packetWidth)
    (_capChoice : tagCap=ProgramSchemas.signedTagCapacity (e:=paid))
    (_inputBounds : SignedPacketInputBounds schedule (d+1) T cells «live₁» «w» packetWidth slope power coeff gadgets «fmt» «publicDir» rfl number)
    (_numerals : FrozenPacketNumerals paid number gadgets hdr packetWidth «scalar₁» «loaded₁»)
    (_packetAddress : Allocation.stop «fresh» reserve «gateCeiling» «fullSize» packetWidth packetWidth<2^packetWidth)
    (_gateFit : (geometryTable «aug» «order₁» fit «fullEmit» x).size≤«gateCeiling»)
    (_geometryDest : Allocation.dest «fresh» reserve «gateCeiling» «fullSize» packetWidth=dest)
    (_headerWidth : wireLayout.header=JointHeader.PositiveFields.width reserve («task₁»).cube.n («task₁»).cube.header.d
      («task₁»).cube.header.cap (R+1) («task₁»).dim rw)
    (fixed : Routing.Block (R+1))
    (regions : JointRoom «dir₁» «first» a (signedBootStripe «first») «stripe»)
    (copiesFit : reader.packetBitCount≤r)
    (_wfit : packetWidth≤rw)
    (_endFits : Allocation.stop «fresh» reserve «gateCeiling» «fullSize» packetWidth rw<2^rw)
    (memFit : («early»).next<2^rw)
    (hw : 0<rw)
    (threeTeams : 2<R+1)
    (hdrPos : 0<wireLayout.header)
    (cap : wireLayout.header≤r*link)
    (clock : ∀ u,packetUnitBudget ((«args₁») u).advice.count rw («clockFrame» u)
      ((«machine»).pinLayout u ((«args₁») u).ibase ((«args₁») u).hbase ((«args₁») u).starbase)≤basis.limit.val)
    (p : JointHeader.PositiveFields reserve («task₁»).cube.n («task₁»).cube.header.d («task₁»).cube.header.cap (R+1) («task₁»).dim rw)
    (pin : Fin indexWidth → Bool)
    (ex : {z // PositiveExterior «machine» «args₁» pin rw z})
    (_common : ∀ b, JointHeader.observed wireLayout ex.val b=p.bits)
    (_encoded : «code₁»=p.profile)
    (bufferExtent : ℕ)
    (_budgetFits : exteriorBudget<2^rw)
    (_room₀ : («task₁»).cube.stop<2^rw)
    (_cellsFit : cells≤2^rw)
    (_span : («early»).next+7*(«dir₁»).candidates≤dest)
    (_rawRoom : («early»).next+7*(«dir₁»).candidates≤(«task₁»).cube.header.header)
    (_rs : r≤«tiles»)
    (_posR : 0<r)
    (_positiveTail : 0<((«actual»).program.length+«rTime»)/2)
    (_privateTail : «J₁»*«desc»≤(R+1)*r*(((«actual»).program.length+«rTime»)/2))
    (_localRoom : ∀ c,suppliedSize «finalN» cells₁ c+«dataGap»+(∑ j,if cells₁ («hosts₁» j)=c then «desc» else 0)≤(«task₁»).cube.cellStride)
    (_globalRoom : ∀ c,suppliedSize «finalN» cells₁ c+«dataGap»+«J₁»*«desc»≤bufferExtent)
    (_ctl : «ctlB»+8<2^rw)
    (_wordRoom : Directory.ISA.wordBound (Directory.ISA.placementBound («dir₁») («pl»).raw («portB»).livePairs bufferExtent)<2^rw),
    let chosen := reader.deployedFrozenSites_boots physical P basis machineFit W position sites edges ports copies
      ((fan schedule)^T) headerFactor wireLayout «tab» «task₁» exteriorBudget fixed regions copiesFit memFit hw threeTeams hdrPos cap clock
    let nodes := chosen.2.choose pin ex
    ∀ (u : Fin (R+1)) (g : Fin (nodes u).start.guessWidth → Bool),
      let pk := reader.packetAt («place₀» u)
      let node := nodes u
      let lib := install SparseExterior.driver (lenPred+1) node.start.routines
      let pub := («deployed»).publicWords u
      let bank := («deployed»).registers u
      let op := («early»).operands u «slot₁» pk
      let ad := («args₁») u
      let fs := («machine»).processorFields u pin ex.val ad.ibase ad.hbase ad.starbase
      let init := processorMemory fs rw
      let bc := («machine»).transferFrame u ad.header ad.dst
      let time := jointBudget pk.bits.length rw+bc.readTicks+2+((pinSetup.slots+17*op.layout.count+1)+
        GeometryAdviceRate.ticks («tab»).size reserve «fullSize» packetWidth rw)
      ∃ ret : Returns (withStartup pinGeometry) pub lib bank init,
        ProfilePaths (withStartup pinGeometry) node.start.guessWidth pub lib bank init True time «origin»
          (emittedWords «aug» «order₁» fit «fullEmit» x «code₁») (BootResidence (F:=fs) «early» u «slot₁» pk bc ad.advice pub lib p.bits init bank) ∧
        ret.val.1.flatMap TeamRAM.Event.choices=List.ofFn g ∧
        PublishedPin «task₁» «dir₁» «finalN» cells₁ «edge₁» «port₁» «hosts₁» «livePorts» «early» u «slot₁» pk «origin» «dataGap» bc p.bits fs
          pub lib g (node.pins g).val.2.1 (node.pins g).val.2.2 ret.val.2.1 ret.val.2.2
          (node.used+traceCost (node.pins g).val.1) (traceCost ret.val.1) ∧
        Image F₂ ((«s₁»).rows.site ∘ «hosts₁») («port₁» ∘ «livePorts» ∘ finProdFinEquiv.symm)
          ((source₂).eval «input₁») «origin» (readings ret.val.2.2) ∧
        ∀ j : Fin 37, readings ret.val.2.2 (controlsBase «origin» («task₁»).cube.cables cells «J₁» «live₁»+j.val)=(«task₁»).controls j.val

abbrev FrozenPublicationClaim : Prop :=
  ∀ {K : Type}
    [instSig2 : Field K]
    {D m : ℕ}
    [instSig5 : NeZero D]
    {ι : Type}
    [instSig7 : Fintype ι]
    {«paid» : _}
    {«aux» : _}
    {characteristic lenPred s : ℕ}
    {«literalOrder» : _}
    {C : CommonField paid aux characteristic lenPred s literalOrder}
    {chart : AdvisedBranch C}
    [instSig16 : Fact C.p.Prime]
    [instSig17 : Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth pc a link ec d : ℕ}
    («reader» : _)
    («physical» : _)
    («P» : _)
    («basis» : _)
    («machineFit» : _)
    {«order» : _}
    («W» : _)
    («position» : _)
    {ns ne np : ℕ}
    («sites» : _)
    («edges» : _)
    («ports» : _)
    {T copies headerFactor Q : ℕ}
    {«schedule» : _}
    («plan» : _)
    («wireLayout» : _)
    {σ : Type}
    [instSig49 : Fintype σ]
    («x» : _)
    («seedTable» : _)
    («wr» : _)
    («hm» : _)
    («seeds» : _)
    («number» : _)
    {reserve : ℕ}
    («widths» : _)
    («ord» : _)
    («fit» : _)
    («count» : _)
    {cells ownerBits packetWidth : ℕ}
    («cellNumber» : _)
    («vf» : _)
    («cf» : _)
    («hg» : _)
    («short» : _)
    («pw» : _)
    («extend» : _)
    («room» : _)
    («hook» : _)
    («histQ» : _)
    («hardwareTemplate» : _)
    («sitePos» : _)
    («cellPos» : _)
    («ownerFits» : _)
    {qbits tagCap : ℕ}
    (gadgets digits : ℕ)
    («ctrlFit» : _)
    («hs» : _)
    («hf» : _)
    («keyFits» : _)
    («sitesFit» : _)
    («keysFit» : _)
    («sw» : _)
    («pad» : _)
    (dest hdr : ℕ)
    («bankLayout» : _)
    (bundleBits : ℕ)
    («shapes» : _)
    (U deg exteriorBudget : ℕ),
    @FrozenPublicationOutput
      «K» instSig2 «D» «m» instSig5 «ι» instSig7 «paid» «aux» «characteristic» «lenPred» «s» «literalOrder» «C» «chart» instSig16 instSig17 «R» «r» «rw» «pinWidth» «pc» «a» «link» «ec» «d» «reader» «physical» «P» «basis» «machineFit» «order» «W» «position» «ns» «ne» «np» «sites» «edges» «ports» «T» «copies» «headerFactor» «Q» «schedule» «plan» «wireLayout» «σ» instSig49 «x» «seedTable» «wr» «hm» «seeds» «number» «reserve» «widths» «ord» «fit» «count» «cells» «ownerBits» «packetWidth» «cellNumber» «vf» «cf» «hg» «short» «pw» «extend» «room» «hook» «histQ» «hardwareTemplate» «sitePos» «cellPos» «ownerFits» «qbits» «tagCap» «gadgets» «digits» «ctrlFit» «hs» «hf» «keyFits» «sitesFit» «keysFit» «sw» «pad» «dest» «hdr» «bankLayout» «bundleBits» «shapes» «U» «deg» «exteriorBudget»


open RoutingISA.Evaluator.ScheduleClock JointHeader Cube.Physical

open PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan Cube.MeanChoice Cube.Tally
open Directory.PrivateBank CellAddressPhysical TeamContraction.JointHeader RoutingISA.LocalRow
open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical

end Diagonal

end BorderVNP
end Computability
end OAI

end


