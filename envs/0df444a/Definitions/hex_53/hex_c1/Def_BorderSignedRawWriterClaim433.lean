-- Prove2me | Definitions.hex_53.hex_c1.Def_BorderSignedRawWriterClaim433
-- name    : BorderSignedRawWriterClaim433
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T22:02:32.621794+00:00
-- url     : https://prove2.me/theorems/53c19ebd-c796-5e4f-88fb-eb6e6e4f4bc7
-- title:
--   A signed publication supplies the guard for raw writer input (quantified statement)
-- statement:
--   With the signed boot, resident geometry, controls and attained directory satisfying the stated bounds, any header declaration has the needed raw writer input. The guard can be established before the group scheduler runs. This proposition abbreviates the quantified specification in the cited Lean source, adapted from OpenAI under Apache 2.0.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/DiagonalSignedRawWriterInput.lean#L52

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
-- OAI.Computability.BorderVNP.DiagonalSignedRawWriterInput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.LabelIndex
open RoutingISA RoutingISA.Evaluator RoutingISA.LocalRow CubeHeaderInstall TeamContraction JointHeader ProcessorSlots VPVNP.BurstRAM
open scoped Classical

set_option maxRecDepth 5500
set_option maxHeartbeats 2400000

















abbrev SignedRawWriterClaim : Prop :=
  ∀ {w dim s p depth k b d : ℕ}
    (task : SignedTaskArena.Layout)
    (dir : Directory.Layout)
    (a : StartupArena)
    (u : Fin a.teams)
    (slot : ℕ)
    (packet : ReferencePacket w d)
    (other : Arg → Word w)
    (old : Fin 81 → Word w)
    (raw team subtotal fresh gates outputs width off ell origin gap : ℕ)
    (profile : List Bool)
    (claims : List (List Bool))
    (pad : ℕ)
    (word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
    (R X : ℕ)
    (start mid : Memory w)
    {P : Type}
    [Fintype P]
    {bits : P → ℕ}
    (N : Network dim P bits)
    (cell : N.Site → Fin task.cube.cells)
    (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s)
    (edgeID : N.Edge ↪ Fin task.cube.cables)
    (portID : P ↪ Fin p)
    {σ : Type*}
    [Fintype σ]
    (F : Fields s task.cube.cables p task.cube.cells depth k b σ)
    {x : σ → Bool}
    (original : Fin dir.entries → N.Site)
    (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    {ad : AdviceLayout}
    {f : BroadcastFrame}
    {z : Bank w}
    {saved : Memory w}
    (guess : ℕ → Bool)
    (net : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x)
    (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k≤b)
    (hb : b≤w)
    (positive : 0<((SignedTaskArena.Layout.cube task)).cells)
    (liveWidth : ∀ q, bits (live q)=dir.block)
    (bounds : dir.DestinationBounds)
    (fields : 0<dir.fields)
    (tail : dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2))
    {I : Type*}
    [Fintype I]
    {host : I → Fin ((SignedTaskArena.Layout.cube task)).cells}
    {id : I ↪ ℕ}
    {size : I → ℕ}
    (writer : SlottedWriter (SignedTaskArena.Layout.cube task) dir (Directory.ISA.placement (readings mid) ((privateLayout a.frame origin ((SignedTaskArena.Layout.cube task)).cables ((SignedTaskArena.Layout.cube task)).cells dir.entries dir.description gap)).raw) (Directory.ISA.placement (readings mid) ((bases origin ((SignedTaskArena.Layout.cube task)).cables ((SignedTaskArena.Layout.cube task)).cells dir.entries)).livePairs) ((a.operands u slot packet)).layout (((a.operands u slot packet)).bank (core (withDemandBase (task.routeBank a.frame other) a.next)   origin ((SignedTaskArena.Layout.cube task)).cables ((SignedTaskArena.Layout.cube task)).cells)) mid a.next host id size)
    {field : Pins.ProcessorFields ((a.operands u slot packet)).layout}
    (boot : BootHeaderState field f ad packet (((a.operands u slot packet)).bank (core (withDemandBase (task.routeBank a.frame other) a.next)   origin ((SignedTaskArena.Layout.cube task)).cables ((SignedTaskArena.Layout.cube task)).cells)) (padded (spelling (profile++DeclarationBits.spelling word) claims) pad) z saved)
    (resident : ∀ j<a.next, start j=Pins.preparedMemory ((a.operands u slot packet)).layout guess saved ((a.operands u slot packet)).layout.count j)
    (installed : packet.extension=(signedProfileExtension task old dir origin ((SignedTaskArena.Layout.cube task)).cables ((SignedTaskArena.Layout.cube task)).cells raw team subtotal   fresh profile.length gates outputs width off ell))
    (dst : f.dst=a.broadcastBase)
    (len : ((padded (spelling (profile++DeclarationBits.spelling word) claims) pad)).length=a.header)
    (after : BootPins (((a.operands u slot packet)).bank (core (withDemandBase (task.routeBank a.frame other) a.next)   origin ((SignedTaskArena.Layout.cube task)).cables ((SignedTaskArena.Layout.cube task)).cells)) f packet.extension (padded (spelling (profile++DeclarationBits.spelling word) claims) pad) (Directory.ISA.publish mid a.frame a.next (dir.directory (Directory.ISA.placement (readings mid) ((privateLayout a.frame origin ((SignedTaskArena.Layout.cube task)).cables ((SignedTaskArena.Layout.cube task)).cells dir.entries dir.description gap)).raw) (Directory.ISA.placement (readings mid) ((bases origin ((SignedTaskArena.Layout.cube task)).cables ((SignedTaskArena.Layout.cube task)).cells dir.entries)).livePairs))))
    (operands : ((a.operands u slot packet)).Fits w)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings start))
    (gapControl : ∀ i : Fin 28, readings start ((controlsBase origin ((SignedTaskArena.Layout.cube task)).cables ((SignedTaskArena.Layout.cube task)).cells dir.entries (dir.teams*dir.sites))+i.val)=task.controls i.val)
    (placed : ((privateLayout a.frame origin ((SignedTaskArena.Layout.cube task)).cables ((SignedTaskArena.Layout.cube task)).cells dir.entries dir.description gap)).Image (readings start) dir.entries (readings mid))
    (fit : ((privateLayout a.frame origin ((SignedTaskArena.Layout.cube task)).cables ((SignedTaskArena.Layout.cube task)).cells dir.entries dir.description gap)).Fits w (readings start))
    (span : a.next+7*dir.candidates≤origin)
    (controlLo : (controlsBase origin ((SignedTaskArena.Layout.cube task)).cables ((SignedTaskArena.Layout.cube task)).cells dir.entries (dir.teams*dir.sites))+28≤((SignedTaskArena.Layout.cube task)).header.header)
    (dimension : dir.teams=((a.operands u slot packet)).layout.teams ∧ dir.processors=((a.operands u slot packet)).layout.processors ∧
      dir.literal=((a.operands u slot packet)).layout.literal ∧ dir.link=((a.operands u slot packet)).layout.link)
    (room : Directory.ISA.wordBound (Directory.ISA.placementBound dir ((bases origin ((SignedTaskArena.Layout.cube task)).cables ((SignedTaskArena.Layout.cube task)).cells dir.entries)).privatePairs ((bases origin ((SignedTaskArena.Layout.cube task)).cables ((SignedTaskArena.Layout.cube task)).cells dir.entries)).livePairs ((SignedTaskArena.Layout.cube task)).cellStride)<2^w)
    (sh : ((SignedTaskArena.Layout.cube task)).header=geometryInputs fresh profile.length gates outputs width w ((SignedTaskArena.Layout.cube task)).header.d ((SignedTaskArena.Layout.cube task)).n ((SignedTaskArena.Layout.cube task)).header.blocks ((SignedTaskArena.Layout.cube task)).b ((SignedTaskArena.Layout.cube task)).h ((SignedTaskArena.Layout.cube task)).s)
    (two : 2≤((SignedTaskArena.Layout.cube task)).header.d)
    (replay : ((SignedTaskArena.Layout.cube task)).ReplayRoom w a.frame)
    (count : f.teams=R+1)
    (teams : ((SignedTaskArena.Layout.cube task)).teams=R+1)
    (budget : ((routingExtension (task.extension raw team subtotal old) dir origin ((SignedTaskArena.Layout.cube task)).cables ((SignedTaskArena.Layout.cube task)).cells) 0).val=X)
    (million : 1000000<2^w)
    (scaled : 1000000*X*(R+1)<2^w)
    (proc : 0<dir.processors)
    (rawSpace : 1000000*(((SignedTaskArena.Layout.cube task)).stop+3*dir.teams*(dir.processors*dir.literal))+2*((SignedTaskArena.Layout.cube task)).stop<2^w)
    {α ξ : ℝ}
    {n link : ℕ}
    (route : Diagonal.RouteTableInputs (SignedTaskArena.Layout.cube task) dir α ξ n w a.frame link)
    (envelope : LabelIndex.wordEnvelope ((SignedTaskArena.Layout.cube task)).alphabet (Diagonal.ExternalSew.intercellWidth N cell+
      dir.teams*((dir.fields+1)*(dir.processors*dir.literal))) < 2^w),
    SignedPrep.PinnedRawInput («ar» := (SignedTaskArena.Layout.cube task)) (D:=dir) («pp» := (Directory.ISA.placement (readings mid) ((privateLayout a.frame origin ((SignedTaskArena.Layout.cube task)).cables ((SignedTaskArena.Layout.cube task)).cells dir.entries dir.description gap)).raw)) («lp» := (Directory.ISA.placement (readings mid) ((bases origin ((SignedTaskArena.Layout.cube task)).cables ((SignedTaskArena.Layout.cube task)).cells dir.entries)).livePairs)) («pub» := (((a.operands u slot packet)).bank (core (withDemandBase (task.routeBank a.frame other) a.next)   origin ((SignedTaskArena.Layout.cube task)).cables ((SignedTaskArena.Layout.cube task)).cells))) (slotted:=mid) (base:=a.next)
      f (routingExtension (task.extension raw team subtotal old) dir origin ((SignedTaskArena.Layout.cube task)).cables ((SignedTaskArena.Layout.cube task)).cells) fresh gates outputs width off ell (controlsBase origin ((SignedTaskArena.Layout.cube task)).cables ((SignedTaskArena.Layout.cube task)).cells dir.entries (dir.teams*dir.sites)) profile claims pad word R X

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end


