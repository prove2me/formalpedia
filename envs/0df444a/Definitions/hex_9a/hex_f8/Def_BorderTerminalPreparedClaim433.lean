-- Prove2me | Definitions.hex_9a.hex_f8.Def_BorderTerminalPreparedClaim433
-- name    : BorderTerminalPreparedClaim433
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T21:01:35.904484+00:00
-- url     : https://prove2.me/theorems/9af81922-265d-5472-85b6-df1fb0a978ba
-- title:
--   A prepared packet on each original geometry return
-- statement:
--   For valid retained geometry and adequate address and width bounds, each profile return supplies the routing and ownership data, controls and the public words and descriptor references of the prepared packet. This proposition includes all 111 parameters of the original theorem. Adapted from OpenAI under Apache 2.0.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/CellPacketGeometryProfileReturn.lean#L87

import Mathlib
import Definitions.hex_4a.hex_f9.Def_BorderPacket433D03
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
-- OAI.Computability.BorderVNP.CellPacketGeometryProfileReturn
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator

end PackedHistoryCircuit

namespace CellPacketGeometry.History.Native.Terminal

open Crossing Shortening Shortening.PublicCapacity Packing Packing.Inherited FrozenTape CellSparse Packet
open CellAddressCircuit CellAddressPhysical CellAddresses VPVNP.VerifierNetwork ParseBatchSort LiveWords SiteWords
open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM PackedHistoryCircuit
open Packing.RoutingOutputs VPVNP RoutingISA.Evaluator









































set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in

abbrev TerminalPreparedClaim : Prop :=
  ∀ {s : Shape}
    {n C d k w t cap q J P active reserve control : ℕ}
    {X Y Z H R B E Orig Saved : Type}
    [Fintype X]
    [Fintype Y]
    [Fintype Z]
    [Fintype H]
    [Fintype R]
    [Fintype B]
    [Fintype E]
    [Fintype Saved]
    (F : Fields s.sites s.edges n C d k w (Z ⊕ Bool))
    (occupied : Fin s.edges → Z ⊕ Bool)
    (portUsed : Fin n → Bool)
    (boxes : Fin s.sites → List (Source.Box Orig))
    (old : VPVNP.VerifierNetwork.Frame ((Z ⊕ Bool) ⊕ H) (FrozenTape.Pins R B t))
    (fields : VPVNP.VerifierNetwork.Frame ((Z ⊕ Bool) ⊕ H) (E × Fin w))
    (valid : Z ⊕ Bool)
    (S : FrozenTape.Schema R B)
    (sh : ∀ r, (S.tags r).length≤cap)
    (lh : ∀ r, ((FinalTies.tieSchema s.edges n w).tags r).length≤cap)
    (priv : Fin (C+1) → E)
    (reports : Fin (C+1) → List (List E))
    (hs : ∀ r, S.width r≤w)
    (oldKey : t≤q)
    (bindKey : d≤q)
    (siteRoom : s.sites<2^q)
    (keyRoom : C+1<2^k)
    (base : Fin (roster s.sites S (FinalTies.tieSchema s.edges n w)).length → Fin (C+1))
    (pointer : Orig → (template S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports).Fields)
    (pad : (roster s.sites S (FinalTies.tieSchema s.edges n w)).length<2^q)
    (hdr : ℕ)
    (hk : k≤w)
    (original : Fin J → Fin s.sites)
    (livePorts : Fin P → Fin n)
    (controls : Fin control → Fin (2^w))
    (src : VPVNP.VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ Saved) (Z ⊕ Bool))
    (keep : VPVNP.VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ Saved) H)
    (aug : VPVNP.VerifierNetwork.Frame (X ⊕ Y) (Saved ⊕ Unit))
    (ord : Y ≃ Fin active)
    (fit : active≤reserve)
    (x : X → Bool)
    (word : Fin reserve → Bool)
    (cp : 0<C)
    {D : ℕ}
    {Port : Type}
    [Fintype Port]
    {bits : Port → ℕ}
    (N : Network D Port bits)
    (rows : Rows s N)
    (ports : Port ↪ Fin n)
    (cell : N.Site → Fin C)
    (state : N.Site → Site)
    {W : ℕ}
    {pub : Arg → Word W}
    {mac : TeamOpcode.Macros W 8}
    {bank : RoutingISA.Bank W}
    {mem : Memory W}
    {dest : ℕ}
    (fs : Orig → List Factor)
    (hist : S.Image (old.eval (Sum.elim (src.eval (Retained.branch aug ord fit x word)) (keep.eval (Retained.branch aug ord fit x word)))) (rows.site.trans Fin.valEmbedding) state)
    (physical : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F (src.eval (Retained.branch aug ord fit x word)))
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots rows.site (fun v => (state v).boxes) i)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
    (incoming : ∀ v, (state v).incoming=Inherited.incoming N v)
    (ordinal : ∀ i, (F.sites i).val=i.val)
    (live : ∀ i, (src.eval (Retained.branch aug ord fit x word)) (occupied i)=true ↔ i∈Set.range rows.edge)
    (used : ∀ i, portUsed i=true ↔ i∈Set.range ports)
    (wide : 2^((template S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports)).recordDepth≤2^(w+k))
    (boxRoom : (∑ i, (boxes i).length)<2^w)
    (rowRoom : S.rows.length+((FinalTies.tieSchema s.edges n w)).rows.length<2^w)
    (capRoom : cap<2^w)
    (three : 3<2^w)
    (known : ∀ i n, n∈boxWords (boxes i) → n<2^w)
    (reportRows : ∀ c, (reports c).length<2^w)
    (vectors : ∀ c r, r∈reports c → r.length<2^w)
    (limit : Fin C → ℕ)
    (limitRoom : ∀ c, limit c<2^w)
    (bounds : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => ((TerminalTable.cell F cp (src.eval (Retained.branch aug ord fit x word))) i).val) N (fun v => (cell v).val)
      rows.site rows.edge ports state c.val (((directory S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports   (((feeds F occupied portUsed boxes old fields valid)).arguments (Sum.elim (src.eval (Retained.branch aug ord fit x word)) (keep.eval (Retained.branch aug ord fit x word)))) (old.eval (Sum.elim (src.eval (Retained.branch aug ord fit x word)) (keep.eval (Retained.branch aug ord fit x word)))) (((feeds F occupied portUsed boxes old fields valid)).binding.eval (Sum.elim (src.eval (Retained.branch aug ord fit x word)) (keep.eval (Retained.branch aug ord fit x word)))) (TerminalTable.cell F cp (src.eval (Retained.branch aug ord fit x word))) (TerminalTable.bitStart F (src.eval (Retained.branch aug ord fit x word))) (TerminalTable.boxStart F boxes cp (src.eval (Retained.branch aug ord fit x word))))).reports c.castSucc)).records, RecordFields r (limit c))
    (sourceRoom : (Retained.packetBase dest s.edges C J P control)+2^((template S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports)).publicDepth<2^w)
    (descRoom : 2^((template S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports)).chunkDepth≤2^w)
    (header : hdr<2^w)
    (width : w≤W)
    (constants : ∀ bit, src.eval (Retained.branch aug ord fit x word) (.inr bit) = bit)
    {body : Code}
    {guess time : ℕ}
    {ok : Prop}
    {resident : (Fin guess → Bool) → Memory W → Prop}
    (paths : ProfilePaths body guess pub mac bank mem ok time dest
      (emittedWords aug ord fit (Retained.emitter F hk original livePorts (Retained.privateControls F original controls (((feeds F occupied portUsed boxes old fields valid)).ordered S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports oldKey bindKey siteRoom   (Nat.lt_trans (Nat.lt_succ_self C) keyRoom) hs (fun _ => le_rfl) base pointer pad (Retained.packetBase dest s.edges C J P control) hdr))
        src keep) x word) resident)
    (run : Returns body pub mac bank mem),
    let out := readings run.val.2.2
    Image F original livePorts (src.eval (Retained.branch aug ord fit x word)) dest out ∧
    (∀ i : Fin (C+(J+C)), out (dest+s.edges*3+RoutingOutputs.count s.edges C J P+i.val) =
      value (fun j => (privateViews F original).eval (src.eval (Retained.branch aug ord fit x word)) (i,j))) ∧
    (∀ i, out (controlsBase dest s.edges C J P+i.val) = (controls i).val) ∧
    Published ((directory S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports   (((feeds F occupied portUsed boxes old fields valid)).arguments (Sum.elim (src.eval (Retained.branch aug ord fit x word)) (keep.eval (Retained.branch aug ord fit x word)))) (old.eval (Sum.elim (src.eval (Retained.branch aug ord fit x word)) (keep.eval (Retained.branch aug ord fit x word)))) (((feeds F occupied portUsed boxes old fields valid)).binding.eval (Sum.elim (src.eval (Retained.branch aug ord fit x word)) (keep.eval (Retained.branch aug ord fit x word)))) (TerminalTable.cell F cp (src.eval (Retained.branch aug ord fit x word))) (TerminalTable.bitStart F (src.eval (Retained.branch aug ord fit x word))) (TerminalTable.boxStart F boxes cp (src.eval (Retained.branch aug ord fit x word))))) ((template S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports)).publicDepth ((template S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports)).chunkDepth (Retained.packetBase dest s.edges C J P control) hdr pointer (((template S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports)).arguments (((feeds F occupied portUsed boxes old fields valid)).arguments (Sum.elim (src.eval (Retained.branch aug ord fit x word)) (keep.eval (Retained.branch aug ord fit x word)))) (fun (i : Fin (roster s.sites S (FinalTies.tieSchema s.edges n w)).length) =>   scalarArgs (cap := cap) S (FinalTies.tieSchema s.edges n w) (old.eval (Sum.elim (src.eval (Retained.branch aug ord fit x word)) (keep.eval (Retained.branch aug ord fit x word)))) (((feeds F occupied portUsed boxes old fields valid)).binding.eval (Sum.elim (src.eval (Retained.branch aug ord fit x word)) (keep.eval (Retained.branch aug ord fit x word)))) (TerminalTable.bitStart F (src.eval (Retained.branch aug ord fit x word))) (TerminalTable.boxStart F boxes cp (src.eval (Retained.branch aug ord fit x word)))     ((roster s.sites S (FinalTies.tieSchema s.edges n w)).get i)))
      out ∧
    ∀ c : Fin C, ∀ slot publicBase descBase extBase scratch burst external,
      (((directory S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports   (((feeds F occupied portUsed boxes old fields valid)).arguments (Sum.elim (src.eval (Retained.branch aug ord fit x word)) (keep.eval (Retained.branch aug ord fit x word)))) (old.eval (Sum.elim (src.eval (Retained.branch aug ord fit x word)) (keep.eval (Retained.branch aug ord fit x word)))) (((feeds F occupied portUsed boxes old fields valid)).binding.eval (Sum.elim (src.eval (Retained.branch aug ord fit x word)) (keep.eval (Retained.branch aug ord fit x word)))) (TerminalTable.cell F cp (src.eval (Retained.branch aug ord fit x word))) (TerminalTable.bitStart F (src.eval (Retained.branch aug ord fit x word))) (TerminalTable.boxStart F boxes cp (src.eval (Retained.branch aug ord fit x word))))).placed c.castSucc hdr slot fs publicBase descBase extBase scratch burst external).directory =
        FinalCell.directory (fun i => ((TerminalTable.cell F cp (src.eval (Retained.branch aug ord fit x word))) i).val) N (fun v => (cell v).val) rows.site rows.edge ports state c.val
          (((directory S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports   (((feeds F occupied portUsed boxes old fields valid)).arguments (Sum.elim (src.eval (Retained.branch aug ord fit x word)) (keep.eval (Retained.branch aug ord fit x word)))) (old.eval (Sum.elim (src.eval (Retained.branch aug ord fit x word)) (keep.eval (Retained.branch aug ord fit x word)))) (((feeds F occupied portUsed boxes old fields valid)).binding.eval (Sum.elim (src.eval (Retained.branch aug ord fit x word)) (keep.eval (Retained.branch aug ord fit x word)))) (TerminalTable.cell F cp (src.eval (Retained.branch aug ord fit x word))) (TerminalTable.bitStart F (src.eval (Retained.branch aug ord fit x word))) (TerminalTable.boxStart F boxes cp (src.eval (Retained.branch aug ord fit x word))))).reports c.castSucc)

end CellPacketGeometry.History.Native.Terminal

end BorderVNP
end Computability
end OAI

end


