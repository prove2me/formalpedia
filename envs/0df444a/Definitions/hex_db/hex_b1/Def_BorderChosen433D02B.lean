-- Prove2me | Definitions.hex_db.hex_b1.Def_BorderChosen433D02B
-- name    : BorderChosen433D02B
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T18:29:53.47948+00:00
-- url     : https://prove2.me/theorems/dbb16d3c-e639-5088-a1af-16d6eb4ba440
-- title:
--   Bank record words and the start of native evaluation
-- statement:
--   The definitions describe bank and box records, the size of their headers and the circuits for looking up a band or pool. They supply the word representation and initialization data used in native evaluation. Adapted from OpenAI’s Lean development under Apache 2.0.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/PackedBankRecordWords.lean

import Definitions.hex_a4.hex_bc.Def_BorderChosen433D02A

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.BorderVNP.Packing.InheritedHook
end OAI.Computability.BorderVNP.Packing.InheritedHook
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
-- OAI.Computability.BorderVNP.PackedStableActiveOffsets
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Crossing PackedHistogram Packing.Names ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

variable {m k w : ℕ} {σ : Type*} [Fintype σ] (p : Pins (Fin m) σ k w)

/-- Gate cost for the active mask, two padded sorts, and the exclusive arithmetic scan. -/
theorem offsets_size : let b := Nat.clog 2 m
    (offsets p).size ≤ 1 + 2^b * ((k+w)*3 + ((w+b)+1+k) +
      b^2*(24*((w+b)+1+k)+1) + w*(60*k+40*w+63) + b^2*(24*(w+b)+1)) := by
  intro b
  have he (q : Stable.Input (Nat.clog 2 m) k w) : (rawExpr p q).size ≤ 3 := by
    rcases q with ⟨u,j|j⟩ <;> simp only [rawExpr] <;> split <;> simp [weight, StatementCircuit.Expr.size]
  have h := Frame.step_size_le (Frame.initial (id : σ → σ)) (rawExpr p) 3 he
  simp only [Stable.Input,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Frame.initial_size,zero_add] at h
  change (rawFrame p).size ≤ 2^b*(k+w)*3 at h
  rw [offsets, Frame.select_size, Frame.subst_size]
  exact (Nat.add_le_add h (Stable.frame_size b k w)).trans (by ring_nf; rfl)

theorem raw_eval (x : σ → Bool) (q : Stable.Input (Nat.clog 2 m) k w) :
    (rawFrame p).eval x q = (rawExpr p q).eval x := by
  have he : (Frame.initial (id : σ → σ)).eval x = x := funext (Frame.initial_eval id x)
  simp only [rawFrame, Frame.step_eval, he]

theorem raw_key (x : σ → Bool) (i : Fin m) :
    Stable.key ((rawFrame p).eval x) (paddedSlot m i) = value (x ∘ p.key i) := by
  simp [Stable.key, raw_eval, rawExpr, paddedSlot, i.isLt, StatementCircuit.Expr.eval, Function.comp_def]

theorem raw_weight (x : σ → Bool) (i : Fin m) :
    Stable.weight ((rawFrame p).eval x) (paddedSlot m i) =
      if x (p.active i) then value (x ∘ p.width i) else 0 := by
  simpa [Stable.weight, raw_eval, rawExpr, paddedSlot, i.isLt, wordValue] using weight_value p x i

theorem padding_zero (x : σ → Bool) (u : Fin (2^Nat.clog 2 m)) (hu : ¬ u.val < m) :
    Stable.weight ((rawFrame p).eval x) u = 0 := by
  have zero : ∀ n, value (fun _ : Fin n => false) = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simpa [value] using ih
  simp [Stable.weight, raw_eval, rawExpr, hu, StatementCircuit.Expr.eval, zero]

variable {A : Type} {D : ℕ} {P : Type*} {bits : P → ℕ}
variable (N : Network D P bits) (bin : N.Edge → Option A) (slot : N.Edge ↪ Fin m) (code : A ↪ Fin (2^k))

/-- The populated sparse input describes the same bin totals before and after power-of-two padding.
The predicate selects either all rows or the rows strictly before one cable. -/
theorem selected_sum (x : σ → Bool) (h : Represents p N bin slot code x) (t : ℕ)
    (pick : Fin (2^Nat.clog 2 m) → Bool) :
    let y := (rawFrame p).eval x
    (∑ u, if Stable.key y u = t ∧ pick u = true then Stable.weight y u else 0) =
      ∑ e, if (bin e).any (fun a => decide ((code a).val = t)) && pick (paddedSlot m (slot e)) then N.width e else 0 := by
  intro y
  symm
  let r := slot.trans (paddedSlot m)
  apply Fintype.sum_of_injective r r.injective
  · intro u hu
    by_cases hr : u.val < m
    · let v : Fin m := ⟨u.val,hr⟩
      have he : paddedSlot m v = u := Fin.ext rfl
      have hv : v ∉ Set.range slot := fun ⟨e,hh⟩ => hu ⟨e, (congrArg (paddedSlot m) hh).trans he⟩
      rw [← he, raw_weight p x v, h.absent v hv]
      simp
    · rw [padding_zero p x u hr]
      simp
  · intro e
    change _ = if Stable.key y (paddedSlot m (slot e)) = t ∧ pick (paddedSlot m (slot e)) = true
      then Stable.weight y (paddedSlot m (slot e)) else 0
    rw [raw_key, raw_weight, h.active]
    cases hb : bin e with
    | none => simp
    | some a => simp [h.address e a hb, h.width e a hb]

/-- The active masked source gives exactly the dense allocator's offset. Unused rows and
frozen uncharged widths may contain arbitrary stale bits. Only legal bin totals must fit. -/
theorem offsets_dense (x : σ → Bool) (h : Represents p N bin slot code x)
    (fits : ∀ a, SeedIntervals.count N bin a < 2^w) (e : N.Edge) (a : A) (he : bin e = some a) :
    value (fun j => (offsets p).eval x (slot e,j)) =
      SeedIntervals.cableOffset (denseLayout N slot) (bin ∘ (denseSlot N slot).symm) a (denseSlot N slot e) := by
  let y := (rawFrame p).eval x
  have hb (t : ℕ) : bucket (Stable.key y) (Stable.weight y) t =
      ∑ e, if (bin e).any (fun a => decide ((code a).val = t)) then N.width e else 0 := by
    simpa only [y,bucket,and_true,Bool.and_true] using selected_sum p N bin slot code x h t (fun _ => true)
  have hf (t : ℕ) : bucket (Stable.key y) (Stable.weight y) t < 2^w := by
    rw [hb]
    by_cases ha : ∃ a, (code a).val = t
    · obtain ⟨v,rfl⟩ := ha
      have hsame (g : N.Edge) : (bin g).any (fun a => decide ((code a).val = (code v).val)) = decide (bin g = some v) := by
        cases hh : bin g <;> simp [Fin.val_inj, code.injective.eq_iff]
      simpa only [SeedIntervals.count_eq_sum, hsame, decide_eq_true_eq] using fits v
    · have hn (g : N.Edge) : (bin g).any (fun a => decide ((code a).val = t)) = false := by
        cases bin g with
        | none => rfl
        | some a => simp [show (code a).val ≠ t from fun hv => ha ⟨a,hv⟩]
      simp [hn]
  simp only [offsets, Frame.select_eval, Frame.subst_eval]
  rw [Stable.frame_value y hf, denseOffset]
  have hkey : Stable.key y (paddedSlot m (slot e)) = (code a).val := (raw_key p x _).trans (h.address e a he)
  rw [hkey]
  have hh := selected_sum p N bin slot code x h (code a).val (fun u => decide (u < paddedSlot m (slot e)))
  simp only [decide_eq_true_eq] at hh
  rw [hh]
  apply Finset.sum_congr rfl
  intro g _
  cases hg : bin g <;> simp [Fin.val_inj, code.injective.eq_iff, paddedSlot]

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryOutputStaged
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open GeometryFrameEncoding DiagonalResidueRAM

variable {w u o b : ℕ}

/-- Count the words encoding the header, program, input list, and output directory. -/
def packetCount (u k o b : ℕ) : ℕ := 6+3*k+u+(o*b+1)

/-- The whole geometry stage on the ordinary native ISA. -/
def staged : Code := .seq GeometryAdvicePrepare.stage code

end GeometryOutput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeValue
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction
open scoped BigOperators

variable {w : ℕ} (c : Code) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w)

/-- Structured returns and native acceptances indexed by their actual per-instruction
choice tapes are in bijection when success occurs at the fall-through halt. -/
noncomputable def returnAcceptEquiv (hc : c.withoutAccept = true) :
    Returns c pub mac s m ≃ NativeAccepts c pub mac s m := by
  let f (x : Returns c pub mac s m) : NativeAccepts c pub mac s m :=
    ⟨(x.val.1.map TeamRAM.Event.choices,x.val.1),x.property.execute⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y eq
    have he : x.val.1 = y.val.1 := congrArg (fun z => z.val.2) eq
    obtain ⟨_,ht,hm⟩ := x.property.eq_of_shared_events y.property
      (tail := []) (tail' := []) (by simp only [List.append_nil,he])
    exact Subtype.ext (Prod.ext he (Prod.ext ht hm))
  · intro y
    obtain ⟨⟨z,mz,run⟩,ht⟩ := (Code.execute_iff_runs hc).mp y.property
    exact ⟨⟨(y.val.2,z,mz),run⟩,Subtype.ext (Prod.ext ht rfl)⟩

variable {L : Pins.Layout} (fields : Pins.ProcessorFields L)

/-- Initial shared memory on the literal, exterior and pin input of the processors. -/
def processorMemory (w : ℕ) : Memory w :=
  RAMMemory.initialMemory fields.header.length (TeamTapeInputEmit.headerWord w fields.header)

/-- The paper's charged machine input with the actual finite opcode table, entry PC
zero, live registers and full physical processor header. -/
def processorMachine : MachineInput w (TeamOpcode.State w (c.slots+1) 64) where
  program := c.program.fetch pub mac
  start := ⟨0,s⟩
  inputSize := fields.header.length
  header := TeamTapeInputEmit.headerWord w fields.header

variable (ticks burst clock : ℕ)

/-- The native paths at any cutoff are exactly the accepting traces that obey all
three physical budgets, even for a code with an early accepting instruction. -/
def boundedAcceptEquiv :
    {z : NativeAccepts c pub mac s (processorMemory fields w) // Within ticks burst clock z.val.2} ≃
      NativePath (processorMachine c pub mac s fields) ticks burst clock where
  toFun z := ⟨z.val.val.2,(TeamRAM.execute_spec z.val.property).2.2.symm ▸ z.val.property,z.property⟩
  invFun p := ⟨⟨(p.val.map TeamRAM.Event.choices,p.val),p.property.1⟩,p.property.2⟩
  left_inv z := Subtype.ext (Subtype.ext (Prod.ext (TeamRAM.execute_spec z.val.property).2.2 rfl))
  right_inv _ := rfl

variable (hc : c.withoutAccept = true)
    (budget : ∀ x : Returns c pub mac s (processorMemory fields w), Within ticks burst clock x.val.1)

/-- When each returning trace fits the charged budgets, dropping the redundant
tape and inserting its budget proof is an equivalence to the genuine RAM paths. -/
noncomputable def acceptNativePathEquiv :
    NativeAccepts c pub mac s (processorMemory fields w) ≃
      NativePath (processorMachine c pub mac s fields) ticks burst clock := by
  let e : NativeAccepts c pub mac s (processorMemory fields w) ≃
      {z : NativeAccepts c pub mac s (processorMemory fields w) // Within ticks burst clock z.val.2} :=
    { toFun z := ⟨z,by
        obtain ⟨⟨t,mt,run⟩,_⟩ := (Code.execute_iff_runs hc).mp z.property
        exact budget ⟨(z.val.2,t,mt),run⟩⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e.trans (boundedAcceptEquiv c pub mac s fields ticks burst clock)

include hc budget

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamRowDispatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.Owned VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Enter only this team's endpoint, with the diagonal case selected by its two symbols. -/
def select (strict diagonal : Code) : Code :=
  .ifEq 46 47 (.ifEq 48 49 diagonal strict) .nop

/-- Advance the reserved row ordinal without depending on any callback scratch value. -/
def advance : Code := .seq (.constant 59 1) (.binary .add 22 22 59)

/-- Physical row preparation, owner selection and the cursor advance. -/
def body (strict diagonal : Code) : Code :=
  TeamRowPrepare.prepare.seq ((select strict diagonal).seq advance)

/-- Complete ordered-symbol scan at one team. -/
def scan (strict diagonal : Code) : Code :=
  TeamRowPrepare.setup.seq (.whileLt 22 23 (body strict diagonal))

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyPacketLookup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyPacket

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM DiagonalTallyGather

/-- Load the bit address vector and initialize its accumulator. -/
def startLookup : Code := .block [.load 50 40, .binary .add 40 40 63, .load 52 40,
  .binary .add 40 40 63, .constant 55 0]

/-- Compute the physical table address and fetch its selected gadget ID. -/
def lookupWord : Code := .block [.binary .add 56 43 55,.load 55 56]

/-- Keep the read ID in the output bank for the subsequent sparse tally record. -/
def keepWord : Code := .block [.store 42 55,.binary .add 42 42 63]

/-- One selected table-position lookup for one vertex. -/
def body : Code := .block [startLookup,DiagonalTallyGather.gather,lookupWord,keepWord]

/-- Scan every public packet-vertex descriptor for this team. -/
def loop : Code := .whileLt 40 41 body

/-- Slots 45 through 47 give the descriptor base, vertex count and shared fixed table.
Slot 71 is a fresh bank for the selected ID words. -/
def setup : Code := .block [readFrame 40 60 61 45,readFrame 41 60 61 46,
  readFrame 43 60 61 47,readFrame 42 60 61 71,.binary .add 41 41 41,
  .binary .add 41 40 41,.constant 63 1]

/-- Entry before materializing the corresponding cube tally increments. -/
def packetLookup : Code := .seq setup loop

variable {w : ℕ}

end DiagonalTallyPacket

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGroupWeightSchedule
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The fixed group schedule first computes frame 75, then assigns the groups from it. -/
def schedule : Code := program.seq TeamNative.assignGroupsNative

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGroupWeightCheckedSchedule
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Actual histogram and group assignment followed by the two independent capacity checks. -/
def checkedSchedule : Code := schedule.seq TeamBudget.check

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionHeaderNative
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA

variable {R r t d link inner n w : ℕ} {Edge : Type}
variable {G : Wiring R r t d link inner n Edge} {L : WireLayout (R+1) r link}

/-- The list of field bits viewed as one full physical block header. -/
def headerBits {H : ℕ} (bits : List Bool) (fit : bits.length = H) (j : Fin H) : Bool :=
  bits[j.val]'(fit ▸ j.isLt)

/-- The exterior bit assignment for a completely specified common header and demand
payloads. Both legs use the same payload, and every unused exterior wire is zero. -/
noncomputable def exterior (L : WireLayout (R+1) r link) (bits : List Bool) (fit : bits.length = L.header)
    (payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) : Exterior R r link → Bool :=
  L.exteriorEquiv.symm ⟨fun _ => headerBits bits fit,
    fun u _ p => payload (min u p.1) (max u p.1) p.2.val,fun _ => false⟩

end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNestedCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Filter Packing Shortening.Adaptive TeamScales VPVNP.VerifierNetwork

variable {k b T : ℕ} {O : ℕ → Type} {W G : ℕ → ℕ → Type}
    [∀ t, Fintype (O t)] [∀ t j, Fintype (W t j)] [∀ t j, Fintype (G t j)]
    (inner : ∀ t, t<T → Steps k b (W t) (G t))
    (pre : ∀ t, t<T → Frame (Fin (k^b) × O t) (Fin (k^b) × W t 0))
    (post : ∀ t, t<T → Frame ((Fin (k^b) × O t) ⊕ W t b) (O (t+1)))

/-- The same outer tree consumes genuine subdivisions, all inner count fields,
and the returned rounded site bank at each successive epoch. -/
noncomputable def nestedSteps : Steps (k^b) T O (fun t => Slot k (G t) b) :=
  fun t ht => wrappedEpoch (pre t ht) (inner t ht) (post t ht)

/-- The fixed inner depth and fixed fan-in multiply the per-node cap by this
constant; the surrounding subdivision and rounding are each charged once. -/
def epochFactor (k b : ℕ) : ℕ := 2 + (k^b)*(1+b) + 2*(k^b)+4

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeHostScatterEnd
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The two directory comparisons and the owner test precede the physical bit loop. -/
def visit (side : Bool) : Code := .seq readRow (.ifEq 15 0 .nop (.ifEq 31 32 .nop
  (.seq (readOwner side) (.ifEq 35 29 (.seq (cache side) scatterBits) .nop))))

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeHostScatterVisit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Both physical endpoint visits, followed by advancing the public cable cursor. -/
def rowStep : Code := .seq (visit false) (.seq (visit true) (.binary .add 13 13 1))

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyPacketRecipe
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Tally

open VPVNP.BurstRAM VPVNP.RAMSerialization VPVNP.MotifBase
open DiagonalResidueRAM DiagonalTallyGather

/-- One source for a lookup digit, given before the packet placement is known. -/
inductive Reference
  | literal (b : Bool)
  | packet (offset : ℕ)
  deriving DecidableEq

/-- Compact native encoding in one public word. -/
def Reference.code : Reference → ℕ
  | .literal b => b.toNat
  | .packet k => k+2

variable {n b h K s D w : ℕ}

/-- The fixed numeric argument length of every lookup for this identity. -/
noncomputable def argumentWidth (n b h K s : ℕ) : ℕ :=
  selectorWidth n K h+Nat.clog 2 (Fintype.card (Vertex (n+1)))+maximumWidth n b h K s

/-- Static relative addresses, padding and vertex digits for one finite lookup template. -/
noncomputable def recipe (u : Selector n K h) (v : Vertex (n+1)) (b s : ℕ) : List Reference :=
  (List.ofFn fun j : Fin (selectorWidth n K h) => Reference.packet j.val).reverse ++
  (prefixDigits (vertexOrder _) v).map Reference.literal ++
  List.replicate (maximumWidth n b h K s-rowWidth u v b s) (.literal false) ++
  (List.ofFn fun k => Reference.packet (rowOffset u v ((bitOrder u v b s).symm k))).reverse

theorem recipe_length (u : Selector n K h) (v : Vertex (n+1)) (b s : ℕ) :
    (recipe u v b s).length = argumentWidth n b h K s := by
  have h := rowWidth_le u v b s
  simp [recipe,argumentWidth,prefixDigits]; omega

end Cube.Tally

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Tally VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM

variable {n b h K s : ℕ}

/-- Addressed positions of the two rectangles following a packet selector. -/
abbrev BodySlot (n b h s : ℕ) := (Ends n × Fin (h*b)) ⊕ (Edge (n+1) × Fin (h*s))

/-- Width of the demand and supply rectangles. -/
def bodyWidth (n b h s : ℕ) := Fintype.card (Ends n)*(h*b)+Fintype.card (Edge (n+1))*(h*s)

/-- Consecutive rectangle addresses following the selector use the native edge and end orders. -/
def bodyOrder (n b h s : ℕ) : BodySlot n b h s ≃ Fin (bodyWidth n b h s) :=
  (Equiv.sumCongr (((endOrder n).prodCongr (Equiv.refl _)).trans finProdFinEquiv)
    (((edgeOrder (n+1)).prodCongr (Equiv.refl _)).trans finProdFinEquiv)).trans finSumFinEquiv

/-- Placement and input bit of a single position of the two rectangles. -/
def ownedPosition (u : Selector n K h) (i : Fin (n+1)) (bit : Bool)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    BodySlot n b h s → Position
  | .inl (e,j) =>
    if finTwoEquiv ((if e.2 then stop e.1 else start e.1) i) = bit
    then .localBit (x e j) else .unused
  | .inr (e,j) =>
    if hj : j.val < payload (onEdge s) u.2 e then
      if e.2 = i then .crossing (z e ⟨j.val,hj⟩)
      else if finTwoEquiv (e.1 i) = bit then .localBit (z e ⟨j.val,hj⟩) else .unused
    else .unused

/-- The expected routed or private source at every bank offset after the selector. -/
def bodyPositions (u : Selector n K h) (i : Fin (n+1)) (bit : Bool)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    List Position := List.ofFn fun j => ownedPosition u i bit x z ((bodyOrder n b h s).symm j)

/-- The fixed source modes depend on the decoded selector and chosen group only. -/
def bodyModes (b s : ℕ) (u : Selector n K h) (i : Fin (n+1)) (bit : Bool) : List Mode :=
  (bodyPositions (b := b) (s := s) u i bit (fun _ _ => false) (fun _ _ => false)).map
    (fun p => p.digit.mode)

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAPacketTally
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PacketTally

open RoutingISA VPVNP.BurstRAM Cube.Physical Cube.Tally
open scoped Classical

/-- Read an offset of the metadata relative to register 8. -/
def loadField (dst : Reg) (offset : Word 8) : RoutingISA.Code := .block [
  .constant 62 offset, .binary .add 62 8 62, .load dst 62]

/-- Install the selector reader and the accumulator's actual input registers. -/
def setup : RoutingISA.Code := .block [loadField 41 0,loadField 42 1,loadField 44 2,loadField 45 3,
  loadField 46 4,loadField 47 5,loadField 48 6,loadField 49 7]

/-- Read and validate a packet's genuine selector and add its edge contributions. -/
def callback : RoutingISA.Code := .seq setup (.seq SelectorRead.reader RowAccum.packetFromSelector)

/-- Slot and loop allowance for one accepted packet callback. -/
def cost (n K h : ℕ) := setup.slots + (SelectorRead.init.slots+
  selectorWidth n K h*(SelectorRead.step.slots+1)+1+(requireLt 43 42).slots + (15*h+7))

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

end Cube.PacketTally

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterPaddingSetup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Load all fixed bases, the exponent at the selected axis, and the number of
ordered label pairs. The caller supplies only the original shared frame address. -/
def setup : Code := .block [
  .constant 0 0, .constant 1 1, .constant 2 2, .constant 3 3,
  readFrame 4 62 63 59, readFrame 7 62 63 56, .binary .mul 5 7 7,
  readFrame 8 62 63 77, readFrame 9 62 63 57, readFrame 11 62 63 91,
  readFrame 12 62 63 88, readFrame 6 62 63 62, readFrame 27 62 63 63,
  SharedRows.indirect 34 5, .binary .add 6 6 34, .load 6 6,
  SharedRows.indirect 24 8, SharedRows.indirect 25 7,
  readFrame 26 62 63 61, readFrame 27 62 63 93, readFrame 28 62 63 94, readFrame 29 62 63 0]

end Cube.Padding

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyRAMEvaluation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyScatter
open DiagonalTallyMaterialize (Operand storeAll storeAll_before)

/-- Materialize the sparse records and initialize this team's local counter array. -/
def prepareTallies : Code := .seq DiagonalTallyMaterialize.materialize clear

variable {w : ℕ}

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyRAMAllocate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

/-- The runtime count in slot 35 comes from the current operand schedule. All five
derived pointer and width fields are calculated and stored after that count is available. -/
def allocateTallies : Code := .block [
  readFrame 48 60 61 34,readFrame 49 60 61 35,readFrame 50 60 61 33,
  readFrame 51 60 61 38,readFrame 52 60 61 101,.constant 53 1,
  .binary .add 54 49 49,.binary .add 54 48 54,.binary .add 55 54 50,
  .binary .mul 56 51 50,.binary .add 56 55 56,.binary .add 56 56 50,
  .binary .add 57 56 50,.binary .add 57 57 53,
  writeFrame 54 60 61 32,writeFrame 55 60 61 37,writeFrame 56 60 61 41,
  writeFrame 57 60 61 42,writeFrame 52 60 61 43]

variable {w : ℕ}

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAExtendedFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ExtendedFrame

open VPVNP VPVNP.BurstRAM
open DiagonalTallyBits

/-- The fixed instruction fragment installing frame slots 31 through 111. -/
def install : Code := .seq setup pack

/-- The three length-only parameters installed by the preceding ordinary boot. -/
def Loaded (pub : Arg → ℕ) (mem : ℕ → ℕ) (dense entryWords width : ℕ) : Prop :=
  frameField pub mem 28 = dense ∧ frameField pub mem 29 = entryWords ∧ frameField pub mem 30 = width

/-- The dense suffix is in RAM after the entire extended frame. -/
structure Fits (w frame dense entryWords : ℕ) : Prop where
  /-- One sentinel beyond the frame also fits. -/
  frameBound : frame+112 < 2^w
  /-- Actual source and destination do not overlap. -/
  separate : frame+112 ≤ dense
  /-- All 81 machine-word encodings and their end sentinel fit. -/
  inputBound : dense+entryWords*w+81*w < 2^w

/-- Exact scratch image after the fixed-width words have been decoded. -/
def installed {w : ℕ} (m : Memory w) (frame : ℕ) (fields : Fin 81 → Word w) : Memory w :=
  outputMemory m (frame+31) ((List.ofFn fields).map BurstRAM.wordBits)

end RoutingISA.ExtendedFrame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteIncidentLoad
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical RoutingISA Finset Filter VPVNP.BurstRAM

variable {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ}
variable {a blocks b K h : ℕ} {decl : LengthDeclaration a l.groups}
variable {A : Type*} [Fintype A] {label : Fin l.cells → Label (a+1) l.groups} {recv : A → Fin l.cells} {width : A → ℕ}

/-- Capacity estimate for one length at the manuscript's rounded literal and link scales. -/
def FitsLinksAt (α ξ : ℝ) (n : ℕ) : Prop :=
    ∀ (tab : TableLayout) (row : ℕ → TableRow),
      (∀ i < tab.count, (row i).first < tab.teams ∧ (row i).second < tab.teams) →
      ∀ (hR : 2 < tab.teams) (f : BroadcastFrame), 1 ≤ f.processors →
      (tab.teams : ℝ) ≤ (n : ℝ)^(2*α) → (f.header : ℝ) ≤ f.processors*(n : ℝ)^(24/25 : ℝ) →
      f.link = TeamScales.link ξ tab.teams n →
      (∀ u : Fin tab.teams, (∑ i ∈ range tab.count, (row i).exteriorWidth u) ≤
        3*(f.processors*TeamScales.literal α n)+TeamScales.exterior ξ f.processors n/256) →
      ∀ u v, f.header + Routing.legLoad hR (tab.widthMatrix row) u v +
        Routing.legLoad hR (tab.widthMatrix row) v u ≤ f.capacity

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteExteriorBootstrap
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open Diagonal.Layout Routing

variable {R r link : ℕ}

/-- Physical exterior containing the supplied bits on the prefix of each block and zeros on the suffix. -/
def bootstrap (bits : List Bool) (x : Exterior R r link) : Bool :=
  bits[(finProdFinEquiv x.2).val]?.getD false

/-- The preliminary layout fits from the header bound alone. Its messages have no routed bits. -/
def headerOnly (bits : List Bool) (three : 2 < R+1) (room : bits.length ≤ r*link) : WireLayout (R+1) r link :=
  ⟨three,fun _ _ => 0,bits.length,fun b => by
    have empty (u v : Fin (R+1)) : legLoad three (fun _ _ => 0) u v = 0 := by
      unfold legLoad
      apply Finset.sum_eq_zero
      intro z _
      by_cases h : u=z <;> simp [demand,pairLoad,pairBits,h]
    simpa only [empty,Nat.add_zero] using room⟩

end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedVertexCallback
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open Cube Cube.Physical Cube.Physical.VertexIndex VPVNP.BurstRAM

/-- Copy the preserved selector dimensions to the selector reader's registers. -/
def selectorShape : Code := .seq (.copy 41 8) (.copy 42 9)

/-- Full owned-row callback with the static width and count restored. -/
def vertexCallback : Code := .seq selectorShape emitPacket

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterPacket
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

variable {n b h K s w : ℕ}

/-- Initialize the packet-bank cursor and the constant needed by both scatter calls. -/
def startPacket : Code := .block [.copy 38 24,.constant 59 1]

/-- The first call copies the complete common selector into its reserved prefix. -/
def copySelectors (n K h : ℕ) : Code :=
  .seq startPacket (program (List.replicate (selectorWidth n K h) .selector))

/-- A fixed table of opcode sequences for every finite selector, axis and owned bit. -/
def scatterPacket (n b h K s : ℕ) : Code :=
  dispatch (fun k i owner => program (bodyModes b s ((selectorOrder n K h).symm k) i owner))

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedScatterShape
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA RoutingISA.OwnedVertex Physical Physical.VertexIndex
open VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

/-- Install the grouping symbol, its coordinate and the half-cube dimension. -/
def loadOwner : Code := .block [.copy 39 3, .copy 40 4, .copy 48 5]

/-- Decode the copied selector and compute the axis and owner keys of the body dispatcher. -/
def decodeOwner : Code := .seq OwnedVertex.selectorShape
  (.seq SelectorRead.reader (.seq loadOwner OwnedVertex.prepareShape))

/-- Cost of reading the selector and preparing the two group keys. -/
def decodeOwnerCost (n width : ℕ) : ℕ :=
  2 + (SelectorRead.init.slots + width * (SelectorRead.step.slots + 1) + 1 + (requireLt 43 42).slots) +
  3 + (shapeSetup.slots + n * (shapeBody.slots + 1) + 1)

variable {w n d blocks K h : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedScatterPacket
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA Physical Physical.VertexIndex VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

variable {w n d blocks b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Common, choice-free part of every path through an owned packet. -/
def ownedPrefix (n K h : ℕ) : Code := .seq (copySelectors n K h) decodeOwner

/-- Full native callback at a valid packet trial. -/
def ownedPacket (n b h K s : ℕ) : Code := .seq (ownedPrefix n K h) (scatterPacket n b h K s)

/-- Tick allowance for a packet callback with its actual radix table and reserved rectangle. -/
def ownedPacketCost (n b h K s : ℕ) : ℕ :=
  4 * selectorWidth n K h + 3 + decodeOwnerCost n (selectorWidth n K h) +
  (2 * (Fintype.card (Selector n K h) + (n+1)) + 4 * bodyWidth n b h s + 4)

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedVertexRow
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open Cube Cube.Physical Cube.Physical.Owned Cube.Physical.VertexIndex VPVNP.BurstRAM
open RoutingISA.Owned

variable {n d blocks w : ℕ}

/-- Native vertex directory writer for a team endpoint of one strict row. -/
def vertexRow (n : ℕ) : Code := rowLoop (packetCandidate n) vertexCallback

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteTrustedClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TrustedClock

open VPVNP RAMTape UniversalMachine StackCompiler Filter

variable {K Q : Type} [DecidableEq K]

/-- Canonical bank after measuring the raw, prefix-bearing physical input. -/
def installed (input : K) (raw : Word) : Stacks (TeamClocked.Port K) :=
  Function.update (Function.update (labeledInput (.user input) raw) (.tally .length)
    (List.replicate raw.length true)) (.tally .fuel) (List.replicate (raw.length^25) true)

/-- Measure the actual raw input and then execute the fixed site table. The latter
may access the separate trusted template at each genuine private call boundary. -/
def code (input : K) (body : StackCode (TeamClocked.Port K) Q) (start : Q) :
    StackCode (TeamClocked.Port K) ((TeamClocked.startup input 25).State ⊕ Q)
  | .inl q => ((TeamClocked.startup input 25).body.code q).rename id (Option.elim · (.inr start) Sum.inl)
  | .inr q => (body q).rename id Sum.inr

/-- The measuring prefix makes no signed or nondeterministic choices. -/
def negative (input : K) (neg : Q → Bool) : (TeamClocked.startup input 25).State ⊕ Q → Bool :=
  Sum.elim (fun _ => false) neg

variable [Fintype K] [Fintype Q]

/-- A single physical universal program with an independent clock for all site work.
Neither the program code nor its private transition allowance is supplied as advice. -/
noncomputable def machine (input : K) (body : StackCode (TeamClocked.Port K) Q) (neg : Q → Bool) (start : Q) : Program :=
  TeamClocked.machine (.user input) 36 (code input body start) (negative input neg)
    (.inl (TeamClocked.startup input 25).body.entry)

end TeamSite.TrustedClock

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamPrivateMeterCall
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateMeterCall

open VPVNP.RAMTape TeamPrivateTape
variable {Q Γ : Type} {m g : ℕ}

/-- Finite private control remembers the first burst digit during the independent clock reset. -/
inductive Control (Q : Type) (m g : ℕ) where
  | load (q : TeamPrivateInput.State g)
  | reset (inputHead : Option Bool) (q : TeamPrivateMeterReset.State g)
  | run (q : TeamPrivateFragment.Label Q ((m+1)*g))
  | result (out : Option Bool)

noncomputable instance [Fintype Q] : Fintype (Control Q m g) := derive_fintype% _

def dataLabel : TeamPrivateInput.State g → Control Q m g
  | .done h => .reset h (TeamPrivateMeterReset.entry g)
  | q => .load q

def resetLabel (M : TeamSite.Macro Q Γ m g) (mark : Γ) (data : Option Bool) :
    TeamPrivateMeterReset.State g → Control Q m g
  | .inr (.done meter) => .run (.inl (.ready M.start (timedHeads M mark data meter)))
  | q => .reset data q

/-- Fixed program loading both tapes and clearing all private tape stacks at the signed return. -/
noncomputable def code (M : TeamSite.Macro Q Γ m g) (mark : Γ) : StackCode (Port m g) (Control Q m g)
  | .load q => (TeamPrivateInput.code (fun b => M.alphabet.bits (M.digit b)) q).rename
      (dataPorts M.inputTape) dataLabel
  | .reset data q => (TeamPrivateMeterReset.code (M.alphabet.bits mark) q).rename
      meterPorts (resetLabel M mark data)
  | .run q => TeamPrivateFragment.rows
      (trackTable M.alphabet (TeamPrivateTimeout.table M.alphabet.blank mark M.table))
      trackPort Control.run Control.result q
  | .result out => .halt out.isSome

/-- Exact elementary steps of both deterministic loaders, the timed native simulation, and cleanup. -/
def steps {m g : ℕ} (bs : List Bool) (N n : ℕ) (u : Fin ((m+1)*g) → Track) :=
  TeamPrivateInput.steps g bs + TeamPrivateMeterReset.steps g N +
    (n * (2*((m+1)*g)+2) + 1 + TeamPrivateCleanup.steps (bank u))

end TeamPrivateMeterCall

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteTimedDispatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP BurstRAM RAMTape UniversalMachine TeamPrivateFragment TeamPrivateTape

variable {p reg k routines m g : ℕ} {Q Γ : Type}

/-- The ordinary site control and stack bank are widened by the timer's one symbol tape.
Its initial bits are installed only by the private call's trusted reset code. -/
noncomputable def extend (M : Macro Q Γ m g) (mark : Γ) : Macro Q Γ (m+1) g :=
  ⟨M.alphabet,M.digit,M.inputTape.succ,TeamPrivateTimeout.table M.alphabet.blank mark M.table,M.start⟩

/-- The outer site states and the private call's real finite control have distinct labels.
The return state remembers exactly the signed continuation and the post-probe program counter. -/
inductive Label (P : TeamOpcode.Program p reg k routines) (Q : Type) (m g : ℕ) where
  | site (q : Processor.Label P Q (m+1) g)
  | call (last : Bool) (sign : Option Bool) (routine : Fin routines) (pc : Fin p)
      (q : TeamPrivateMeterCall.Control Q m g)

noncomputable instance (P : TeamOpcode.Program p reg k routines) [Fintype Q] : Fintype (Label P Q m g) :=
  derive_fintype% _

variable (P : TeamOpcode.Program p reg k routines) (lib : Fin routines → Macro Q Γ m g)
variable (mark : Fin routines → Γ)

/-- Actual call-site program. The burst callback has already populated its physical input
stack when it reaches `.load .start`. All private returns pass through the original signed
resume code, including timeout and zero-weight results. -/
noncomputable def code : StackCode (TeamClocked.Port (Layout.Port reg k ((m+1)*g))) (Label P Q m g)
  | .site (.block (.loop last (.privateCall sg j pc (.load .start)))) =>
    .goto (.call last sg j pc (.load .start))
  | .site q => (Processor.code P (fun j => extend (lib j) (mark j)) q).rename TeamClocked.Port.user Label.site
  | .call last sg j pc (.result out) => .goto (.site (.block (.loop last (.privateCall sg j pc (.result out)))))
  | .call last sg j pc q => (TeamPrivateMeterCall.code (lib j) (mark j) q).rename
      (TeamPrivateMeterCall.wired reg k m g) (.call last sg j pc)

/-- The finite sign of a completed timed processor, inherited from its real sorter. -/
def negative : Label P Q m g → Bool
  | .site q => Processor.negative q
  | .call .. => false

/-- The fixed universal-machine description actually placed before the processor input.
Its clock preparation reads the word containing this very description. -/
noncomputable def machine [Fintype Q] : Program :=
  TrustedClock.machine Layout.input (code P lib mark) (negative P) (.site Processor.start)

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderDecode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderDecode

open VPVNP.BurstRAM Cube.DeclarationBits Cube.SelectorRead Finset

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Compact decoding followed by the genuine column-total materialization pass. -/
def program : Code := .seq decode HeaderTotals.program

end RoutingISA.HeaderDecode

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISASingleTallyRow
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SingleTally

open Cube Cube.Physical Cube.Physical.Owned VPVNP.BurstRAM Finset

/-- Complete native cut tally for one orientation of a singleton symbol pair. -/
def row (n : ℕ) : Code := Owned.rowLoop (Owned.singleCandidate n) family

end RoutingISA.SingleTally

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISASingleTallyPhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SingleTally

open Cube Cube.Physical Cube.Physical.Owned VPVNP.BurstRAM

variable {n d : ℕ}

/-- Restore the ordered label loop's radix and dimensions and reset its cursor. -/
def reset : Code := .block [.copy 11 6,.copy 12 7,.copy 18 0,.binary .mul 19 11 11]

/-- Swap the endpoint groups before running the second orientation of a strict row. -/
def swap : Code := .block [.copy 50 14,.copy 14 15,.copy 15 50]

/-- The complete ordered orientation starting with the common metadata. -/
def oriented (n : ℕ) : Code := .seq reset (row n)

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

end RoutingISA.SingleTally

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyOperandArray
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyOperandArray

open VPVNP.BurstRAM RoutingISA DiagonalTallyPacketEmit

/-- Store the computed value at the next physical array index and advance. -/
def save : Code := .block [.binary .add 54 42 40,.store 54 50,.binary .add 40 40 43]

/-- Each expression reads the physical row index in register 40 and returns register 50. -/
def array (expr : Code) : Code := .whileLt 40 41 (.seq expr save)

end DiagonalTallyOperandArray

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyOperandExpressions
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyOperandArray

open VPVNP.BurstRAM RoutingISA

/-- A fixed gadget-count field or all copies of the marked unary rows in one bottom bundle. -/
inductive Kind | count | unary deriving DecidableEq

/-- Registers kept live while a count block or one decoded bundle is being emitted. -/
structure Frame where
  /-- Number of parameter coordinates. -/
  parameters : ℕ
  /-- Number of fixed gadget coordinates. -/
  gadgets : ℕ
  /-- Number of bits per gadget count. -/
  width : ℕ
  /-- Address of a zero word in ordinary memory. -/
  zeroAddr : ℕ
  /-- Start of the packed sidecar including its count. -/
  side : ℕ
  /-- Number of marked positions in that original site. -/
  marked : ℕ
  /-- Number of copies in the current bundle. -/
  copies : ℕ
  /-- Absolute first report-bit address for this stage. -/
  external : ℕ
  /-- First output descriptor word. -/
  descriptors : ℕ
  /-- First output reference word. -/
  refs : ℕ
  /-- Previously emitted operand count. -/
  prior : ℕ

/-- Word at the given index of the bit-reference vector. Count bits are physically
little-endian and are enumerated most-significant first by the gather operation. -/
def Frame.refValue (f : Frame) (k : Kind) (i : ℕ) : ℕ :=
  match k with
  | .unary => f.external+i
  | .count => f.external+(i-i%f.width+(f.width-1-i%f.width))

/-- Compile one bit-reference expression, using the actual physical index and live cursors. -/
def refExpr : Kind → Code
  | .unary => .binary .add 50 22 40
  | .count => .block [.binary .mod 44 40 11,.binary .sub 45 40 44,.binary .sub 46 11 43,
      .binary .sub 46 46 44,.binary .add 45 45 46,.binary .add 50 22 45]

/-- Decode the flattened field index once, then read the relevant static or dynamic operands. -/
def fieldExpr (k : Kind) : Code :=
  let index := Code.block [.constant 46 5,.binary .div 44 40 46,.binary .mod 45 40 46,
    .constant 47 0,.constant 48 2,.constant 49 3]
  let assign (a b c d e : Code) := Code.ifEq 45 47 a
    (.ifEq 45 43 b (.ifEq 45 48 c (.ifEq 45 49 d e)))
  .seq index (match k with
  | .unary => .block [.binary .div 51 44 21,.binary .mul 51 49 51,.binary .add 51 20 51,
      .binary .add 51 51 43,.binary .add 52 31 44,
      assign (.copy 50 47) (.copy 50 51) (.copy 50 52) (.binary .add 50 52 43) (.binary .add 50 51 43)]
  | .count => .block [.binary .mul 51 44 11,.binary .add 52 31 51,
      assign (.binary .add 50 9 44) (.copy 50 12) (.copy 50 52) (.binary .add 50 52 11) (.copy 50 12)])

end DiagonalTallyOperandArray

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeUnitStartup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction Pins

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The three fixed startup fragments preceding the first exterior broadcast. -/
def unitStartup : Code := .block [bootFrame,readLiteralAdvice,ExtendedFrame.install]

/-- The true startup and broadcast followed by the selected body. Instantiating
the evaluation body with the static evaluator gives its assembled program. -/
def withStartup (eval : Code) : Code :=
  .block [bootFrame,readLiteralAdvice,ExtendedFrame.install,readBroadcast,select eval]

theorem linked_iff {eval : Code} {s m es t mt} :
    Runs pub mac (withStartup eval) s m es t mt ↔
      Runs pub mac (.seq unitStartup (.seq readBroadcast (select eval))) s m es t mt :=
  Runs.block_append_iff (a := [bootFrame,readLiteralAdvice,ExtendedFrame.install])
    (b := [readBroadcast,select eval]) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

theorem withoutAccept {eval : Code} (he : eval.withoutAccept = true) :
    (withStartup eval).withoutAccept = true := by
  have h : (withStartup unit).withoutAccept = true := by decide
  simpa only [withStartup,select,Code.block,Code.withoutAccept,he,
    show unit.withoutAccept = true by decide] using h

theorem noBurst {es : List (TeamRAM.Event w)} (h : traceCost es = es.length) :
    ∀ e ∈ es, e.action.extra = 0 := by
  change RAMBuckets.cost _ es = es.length at h
  rw [RAMBuckets.cost_eq_length_add_probes] at h
  have zero : RAMBuckets.probeCount (fun e : TeamRAM.Event w => e.action.extra) es = 0 := by omega
  clear h
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [RAMBuckets.probeCount,Nat.add_eq_zero_iff] at zero
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact zero.1
    · exact ih zero.2 f hf

theorem positiveWeight {es : List (TeamRAM.Event w)} (h : ∀ e ∈ es, e.sign = .plus) :
    pathWeight es = 1 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change e.sign.value * pathWeight es = 1
    rw [h e (by simp),ih (fun e he => h e (by simp [he]))]
    rfl

end RoutingISA.Evaluator

namespace TeamContraction

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped Classical

variable {w R r t d link inner n : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (u : Fin (R+1)) (pin advised : Fin d → Bool)
    (ext : Exterior R r link → Bool) (header dst ibase hbase starbase : ℕ)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterPadding
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA VPVNP.BurstRAM HostScatter Finset

/-- A single owned endpoint stages the actual metadata and verifies its unused interval. -/
def endpoint (side : Bool) : Code :=
  .seq (ownerStep side) (.ifEq 33 29 (.seq (cacheStep side) bits) .nop)

/-- Complete finite instruction fragment from the published frame. -/
def verify : Code := .seq setup (forPairs endpoint)

end Cube.Padding

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderSpellingCard
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.DeclarationBits

open RoutingISA RoutingISA.CubeLengths Physical Finset VPVNP.BurstRAM

variable {n d cap : ℕ}

/-- Dense indices in the upper triangle index exactly the unordered pairs
and all of their coordinate entries. -/
def upperEntries (d a : ℕ) : {k : Fin (d*d*a) // upper d a k.val} ≃ Sym2 (Fin d) × Fin a :=
  let group : {p : (Fin d × Fin d) × Fin a // p.1.1 ≤ p.1.2} ≃
      {st : Fin d × Fin d // st.1 ≤ st.2} × Fin a :=
    ⟨fun x => (⟨x.val.1,x.property⟩,x.val.2), fun x => ⟨(x.1.val,x.2),x.1.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  ((Equiv.subtypeEquiv (entryOrder d a).symm (fun k => upper_iff k)).trans group).trans
    (Sym2.sortEquiv.symm.prodCongr (Equiv.refl _))

theorem fieldsBefore_sum (d a k : ℕ) :
    fieldsBefore d a k = ∑ j ∈ range k, if upper d a j then 1 else 0 := by
  induction k with
  | zero => simp [fieldsBefore]
  | succ k ih =>
    rw [fieldsBefore, sum_range_succ, ih]
    by_cases h : upper d a k <;> simp [h]

/-- There is one emitted field per cut for every unordered symbol pair, including diagonal pairs. -/
theorem fieldsBefore_last (d a : ℕ) :
    fieldsBefore d a (d*d*a) = Fintype.card (Sym2 (Fin d))*a := by
  rw [fieldsBefore_sum,← Fin.sum_univ_eq_sum_range]
  calc
    _ = (univ.filter fun k : Fin (d*d*a) => upper d a k.val).card := by simp
    _ = Fintype.card {k : Fin (d*d*a) // upper d a k.val} := (Fintype.card_subtype _).symm
    _ = _ := by simpa using Fintype.card_congr (upperEntries d a)

/-- Exact physical length, omitting unused square-table entries. -/
def length (n d cap : ℕ) : ℕ :=
  Nat.clog 2 (n+1) + Fintype.card (Sym2 (Fin d))*(n+1)*Nat.clog 2 (cap+1)

/-- Every raw broadcast uses the same physical length. -/
theorem spelling_length (f : Broadcast n d cap) : (spelling f).length = length n d cap := by
  simp [spelling,length,length_rowBits f _ le_rfl,fieldsBefore_last]

theorem pack_flat (xs : List Bool) :
    TeamContraction.JointHeader.FlatAt (w := 1)
      (fun j => DiagonalResidueRAM.word 1 (xs[j]?.getD false).toNat) 0 xs := by
  intro i
  simp

/-- Equality of the compact input words recovers every raw bit of the original
broadcast, regardless of whether its encoded integers are in range. -/
theorem spelling_injective : Function.Injective (spelling (n := n) (d := d) (cap := cap)) := by
  intro f g eqn
  let m : Memory 1 := fun j => DiagonalResidueRAM.word 1 ((spelling f)[j]?.getD false).toNat
  have hf : TeamContraction.JointHeader.FlatAt m 0 (spelling f) := pack_flat _
  have hg : TeamContraction.JointHeader.FlatAt m 0 (spelling g) := eqn ▸ hf
  have bi : Function.Injective Bool.toNat := by decide
  apply Prod.ext
  · funext j
    exact bi (((coordinate_bits (by decide) hf j).symm).trans (coordinate_bits (by decide) hg j))
  · funext pair j bit
    let st := Sym2.sortEquiv pair
    let k := entryOrder d (n+1) (st.val,j)
    have hu : upper d (n+1) k.val := (upper_iff _).mpr (by simpa only [k,Equiv.symm_apply_apply] using st.property)
    have ef : field f k = f.2 pair j := by
      simp only [field,k,Equiv.symm_apply_apply]
      rw [show Sym2.mk st.val.1 st.val.2 = pair from Sym2.sortEquiv.symm_apply_apply pair]
    have eg : field g k = g.2 pair j := by
      simp only [field,k,Equiv.symm_apply_apply]
      rw [show Sym2.mk st.val.1 st.val.2 = pair from Sym2.sortEquiv.symm_apply_apply pair]
    have h := ((row_bits (by decide) hf k hu bit).symm).trans (row_bits (by decide) hg k hu bit)
    rw [ef,eg] at h
    exact bi h

/-- The compact spelling as a fixed-width physical Boolean bank. -/
def spellingWord (f : Broadcast n d cap) (j : Fin (length n d cap)) : Bool :=
  (spelling f)[j.val]'(by simpa only [spelling_length] using j.isLt)

/-- Raw broadcasts and fixed-length header segments correspond in both directions.
Consequently the compact encoding introduces no additional guessed bits. -/
noncomputable def wordEquiv (n d cap : ℕ) : Broadcast n d cap ≃ (Fin (length n d cap) → Bool) := by
  let e := spellingWord (n := n) (d := d) (cap := cap)
  apply Equiv.ofBijective e
  apply (Fintype.bijective_iff_injective_and_card e).mpr
  constructor
  · intro f g he
    apply spelling_injective
    apply List.ext_getElem (by simp [spelling_length])
    intro i hi _
    exact congrFun he ⟨i, by simpa only [spelling_length] using hi⟩
  · classical
    have dom : Fintype.card (Broadcast n d cap) =
        2^(Nat.clog 2 (n+1)) * (2^(Nat.clog 2 (cap+1)*(n+1)*Fintype.card (Sym2 (Fin d)))) := by
      simp only [Broadcast,Physical.Code,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
        Fintype.card_bool,← pow_mul]
    have cod : Fintype.card (Fin (length n d cap) → Bool) = 2^(length n d cap) := by simp
    rw [dom,cod,length,pow_add]
    congr 2
    ac_rfl

end Cube.DeclarationBits

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteTimedRegular
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape BurstRAM TeamPrivateFragment TeamSite.Work
open RAMSerialization (WordRecord)
variable {Q Γ : Type} {w p r k a m g H : ℕ} {hw : 2 ≤ w+1}

/-- Actual location of a local RAM work port, including the shared physical record buffer. -/
abbrev loopPort (q : TeamSite.Port r k ((m+1)*g)) : TeamClocked.Port (Layout.Port r k ((m+1)*g)) :=
  .user (Layout.site q)

/-- Genuine outer site label for a local RAM instruction. -/
abbrev loopLabel {P : TeamOpcode.Program p r k a} (last : Bool) (q : Loop.Label P Q (m+1) g) : Label P Q m g :=
  .site (.block (.loop last q))

/-- Elementary loop fragments are cut at entry to the separately metered macro. -/
noncomputable def regular (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ) :
    StackCode (TeamSite.Port r k ((m+1)*g)) (Loop.Label P Q (m+1) g)
  | .privateCall _ _ _ (.load .start) => .halt false
  | q => Loop.code P (fun j => extend (lib j) (mark j)) q

variable (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ)

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteTimedFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape TeamPrivateFragment
variable {r k m g : ℕ}
abbrev Full := Stacks (TeamClocked.Port (Layout.Port r k ((m+1)*g)))

/-- Every stack outside the RAM work ports agrees after a complete callback. -/
def Framed (a b : Full (r:=r) (k:=k) (m:=m) (g:=g)) : Prop :=
  ∀ p, (∀ j, loopPort (m:=m) (g:=g) j ≠ p) → b p = a p

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteTimedStop
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape BurstRAM TeamPrivateFragment TeamSiteEvents TeamSiteChoices SupplyRun
open RAMSerialization (WordRecord)

variable {Q Γ : Type} {w p r k a m g H : ℕ} {hw : 2 ≤ w+1}
variable (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ)


/-- The physically reached label distinguishes a good live or halted close from
a rejected instruction, even when an earlier valid private return had weight zero. -/
def outcome (last : Bool) (sg : Option Bool) (pc : Fin p) (q : Label P Q m g) : Verdict → Prop
  | .accepted => q = loopLabel last (.close sg none)
  | .handoff => q = loopLabel last (.close sg (some pc))
  | .reject => (∃ z : Endpoint.Label P Q (m+1) g, q = .site (.block z)) ∧ code P lib mark q = .halt false

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPacketFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins

/-- The ordinary public parameter at the specified zero-based frame field. -/
def operand {w : ℕ} (pub : Arg → Word w) (i : ℕ) : ℕ := readings pub (Fin.ofNat 32 (i+1))

/-- The joint startup needs only broadcast geometry, pin geometry and the three scalar
fields of each gather/decoder. The same field can occur in two of the shared layouts. -/
structure PacketFrame (L : Layout) (f : BroadcastFrame) (A : AdviceLayout)
    (words w : ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Physical input and broadcast directory. -/
  broadcast : f.At pub mem
  /-- Physical pin and scratch arrays. -/
  pins : Frame L pub mem
  /-- One bit per processor, with its designated literal position. -/
  advice : A.At pub mem
  /-- Packet base, packed entry-prefix length and word width. -/
  extension : ExtendedFrame.Loaded pub mem A.dst words w

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteHeaderCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical TeamScales TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots Filter

/-- The exact common header used by evaluation, with an optional fixed zero tail. -/
def emittedHeader {a d cap teams dim reserve : ℕ} (profile : Fin reserve → Bool) (raw : Broadcast a d cap)
    (tally : ℕ) (claims : Fin teams → Fin dim → ℕ) (extra : ℕ) : List Bool :=
  JointHeader.padded (evaluation (List.ofFn profile ++ DeclarationBits.spelling raw) tally claims) extra

/-- At each permitted length, the combined emitted bits fit the actual real
header budget for the links; the profile can use its full stated reservation. -/
def HeaderFitsAt (α : ℝ) (a n : ℕ) : Prop :=
  ∀ {r reserve teams dim tally extra w cap : ℕ}, 1 ≤ r →
    ((reserve+extra:ℕ):ℝ) ≤ r*(n:ℝ)^(19/20:ℝ) → cap < 2^w → w ≤ r → 1+teams*dim*tally ≤ r →
    ∀ (profile : Fin reserve → Bool) (raw : Broadcast a (alphabet α n) cap) (claims : Fin teams → Fin dim → ℕ),
      ((emittedHeader profile raw tally claims extra).length:ℝ) ≤ r*(n:ℝ)^(24/25:ℝ)

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryAdvicePipeline
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvice

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open GeometryFrameEncoding DiagonalResidueRAM

variable {u o b w : ℕ}

/-- The fixed native table, with literal deinterleaving, public gate evaluation, the
validity guard and packing of all selected geometry outputs. -/
def reconstruct : Code := .seq readStripe GeometryOutput.staged

end GeometryAdvice

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryAdviceAllocation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvice.Allocation

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryFrameEncoding
variable {w u o b : ℕ}

/-- Address where gathered output bits start, just after the shared gate valuation. -/
def temp (fresh u k : ℕ) := fresh+2+u+k

/-- Address where the final native words start, just after the gathered output bits. -/
def dest (fresh u k o b : ℕ) := temp fresh u k + o*b

/-- Address where the deinterleaved source bits start. -/
def dense (fresh u k o b : ℕ) := dest fresh u k o b + o

/-- Address where the decoded gate packet and output-reference list start. -/
def packed (fresh u k o b w : ℕ) :=
  dense fresh u k o b + GeometryOutput.packetCount u k o b*w

/-- One-past-the-last word of the complete geometry allocation. -/
def stop (fresh u k o b w : ℕ) :=
  packed fresh u k o b w + GeometryOutput.packetCount u k o b

/-- Number of bits per physical processor and their common literal offset. -/
def stripe (fresh u k o b off ell : ℕ) : Stripe :=
  ⟨off,ell,dense fresh u k o b,GeometryOutput.packetCount u k o b⟩

end GeometryAdvice.Allocation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteConsistencyEndpoints
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency.Setup

open VPVNP RAMTape RAMTape.PublicExprMachine TeamRAM TeamTapeHandoff TeamSite TeamContraction
open BurstRAM (Word)
variable {teams w p r k a e m g : ℕ} {Q Γ : Type}
variable (cfg : Setup teams w p r k a e)

theorem last_output (z : RawHistory teams r w e) :
    (List.ofFn z.frames).getLast? = some (z.frames cfg.finalIndex) := by
  have hne : List.ofFn z.frames ≠ [] := mt List.ofFn_eq_nil_iff.mp cfg.positive.ne'
  rw [List.getLast?_eq_some_getLast hne,List.getLast_ofFn]
  rfl

/-- The endpoint-only local verifier is equivalent to full physical-history validity,
and its true guards imply every one of the declared native resource bounds. -/
theorem endpointChecks_iff_fuel (z : RawHistory teams r w e) (lib : Fin a → Macro Q Γ m g) (fuel : ℕ)
    (hlib : cfg.lib = TeamSiteEvents.macros lib fuel) (clock : max 1 (fuel-1) ≤ cfg.privateClock) :
    cfg.EndpointChecks z ↔ let es := (List.ofFn z.blocks).flatten
      z.Valid cfg.program cfg.pub cfg.lib cfg.start cfg.block cfg.limit cfg.cap cfg.input cfg.width cfg.sorter
        es (es.map Event.choices) ∧ Within cfg.limit.val cfg.cap.val cfg.privateClock es := by
  let es := (List.ofFn z.blocks).flatten
  let j := cfg.finalIndex
  have endj : j.val+1 = teams := by dsimp [j,finalIndex]; have := cfg.positive; omega
  have last := cfg.last_output z
  have point := endpointRows_iff_pointwise cfg.program cfg.pub cfg.lib cfg.block cfg.limit cfg.cap cfg.first z.blocks z.frames
  constructor
  · rintro ⟨rows,halt,wires⟩
    have hs := point.mpr rows
    have hf := hs.final_frame (zero := rfl) last (halt j endj)
    have finalHalted : ∀ f, (List.ofFn z.frames).getLast? = some f → f.halted = true := by
      intro f he; rw [hf, Option.some.injEq] at he; subst f; rfl
    have charged := hs.charged cfg.pcs finalHalted
    have time := hs.last_elapsed last
    change (z.frames j).elapsed.val = 0+cost es at time
    have stop := (rows j).elapsed_cost.2
    have ne : List.ofFn z.blocks ≠ [] := mt List.ofFn_eq_nil_iff.mp cfg.positive.ne'
    have loc := hs.local_initial cfg.pcs ne finalHalted
    rw [hlib] at loc
    have choices := local_choice_bounds_pred cfg.program cfg.pub lib fuel loc
    refine ⟨⟨⟨rfl,charged,hf⟩,rfl,wires⟩,?_,endpoint_bursts hs,fun e he => (choices e he).trans clock⟩
    exact (Nat.zero_add _ ▸ time.symm).trans_le stop
  · rintro ⟨⟨⟨_,charged,hf⟩,_,wires⟩,_⟩
    refine ⟨point.mp charged.endpoints,?_,wires⟩
    intro i hi
    have eq : i = j := Fin.ext (by omega)
    subst i
    have he := Option.some.inj (last.symm.trans hf)
    rw [he]; rfl

end TeamSiteConsistency.Setup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeEvalStartup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction Pins
open scoped BigOperators Classical

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The chronological startup and broadcast events before the selected body starts. -/
def dispatchPrefix (f : BroadcastFrame) (mb : Memory w) (pre broadcast : List (TeamRAM.Event w)) :
    List (TeamRAM.Event w) := pre ++ (broadcast ++ [branchRead f.dst mb,tick w])

variable (f : BroadcastFrame) (eval : Code)
    {s m pre u mu hs b mb}
    (start : Runs pub mac unitStartup s m pre u mu)
    (header : Runs pub mac readBroadcast u mu hs b mb)
    (stable : f.Stable (readings b))

def enterStartup
    (x : Returns (selected f eval mb) pub mac (Function.update b 10 (mb f.dst)) mb) :
    Returns (withStartup eval) pub mac s m := by
  let branch : Runs pub mac (select eval) b mb (dispatchEvents f mb x.val.1) x.val.2.1 x.val.2.2 :=
    (select_iff f eval b mb stable).mpr ⟨_,rfl,x.property⟩
  exact ⟨(pre ++ (hs ++ dispatchEvents f mb x.val.1),x.val.2),OAI.Computability.BorderVNP.RoutingISA.Evaluator.linked_iff.mpr (start.seq (header.seq branch))⟩

/-- Every full evaluator return traverses the uniquely completed prefix, and every
selected-body return extends to the entire actual assembled opcode table. -/
noncomputable def startupReturnEquiv :
    Returns (selected f eval mb) pub mac (Function.update b 10 (mb f.dst)) mb ≃
      Returns (withStartup eval) pub mac s m := by
  refine Equiv.ofBijective (enterStartup f eval start header stable) ⟨?_,?_⟩
  · intro x y h
    have e := congrArg Subtype.val h
    change (pre ++ (hs ++ dispatchEvents f mb x.val.1),x.val.2) =
      (pre ++ (hs ++ dispatchEvents f mb y.val.1),y.val.2) at e
    obtain ⟨events,state⟩ := Prod.mk.inj e
    exact Subtype.ext (Prod.ext (by simpa [dispatchEvents] using events) state)
  · rintro ⟨⟨es,z,mz⟩,r⟩
    obtain ⟨b',m',fs,tail,rfl,first,next⟩ := Runs.seq_iff.mp (OAI.Computability.BorderVNP.RoutingISA.Evaluator.linked_iff.mp r)
    obtain ⟨rfl,rfl,rfl⟩ := start.unique_of_deterministic (by decide) first
    obtain ⟨u',mu',gs,body,rfl,bc,sel⟩ := Runs.seq_iff.mp next
    obtain ⟨rfl,rfl,rfl⟩ := header.unique_of_deterministic (by decide) bc
    obtain ⟨fs,rfl,go⟩ := (select_iff f eval b mb stable).mp sel
    exact ⟨⟨(fs,z,mz),go⟩,rfl⟩

/-- The exact event and post-state projections of the startup equivalence. -/
theorem startupReturnEquiv_val
    (x : Returns (selected f eval mb) pub mac (Function.update b 10 (mb f.dst)) mb) :
    (startupReturnEquiv f eval start header stable x).val =
      (dispatchPrefix f mb pre hs ++ x.val.1,x.val.2) := by
  change (pre ++ (hs ++ dispatchEvents f mb x.val.1),x.val.2) = _
  simp [dispatchPrefix,dispatchEvents]

include start header in
/-- The common startup and dispatch contributes unit sign, no bursts, no private
choices, and exactly the lengths of the two traces plus the two selector instructions. -/
theorem dispatchPrefix_effects :
    Within (pre.length+hs.length+2) 0 0 (dispatchPrefix f mb pre hs) ∧
      pathWeight (dispatchPrefix f mb pre hs) = 1 := by
  have a := start.unsigned_events (by decide)
  have h := header.unsigned_events (by decide)
  have la := start.deterministic_cost (by decide)
  have lh := header.deterministic_cost (by decide)
  have ca := OAI.Computability.BorderVNP.RoutingISA.Evaluator.noBurst la
  have ch := OAI.Computability.BorderVNP.RoutingISA.Evaluator.noBurst lh
  have complete (x : TeamRAM.Event w) (hx : x ∈ dispatchPrefix f mb pre hs) :
      x.action.extra = 0 ∧ x.choices = [] ∧ x.sign = .plus := by
    simp only [dispatchPrefix,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with first | second | rfl | rfl
    · exact ⟨ca x first,a x first⟩
    · exact ⟨ch x second,h x second⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
  have cost : traceCost (dispatchPrefix f mb pre hs) = pre.length+hs.length+2 := by
    simp only [dispatchPrefix,traceCost,RAMBuckets.cost_append]
    change traceCost pre + (traceCost hs + 2) = _
    omega
  exact ⟨⟨cost.le,fun e he => (complete e he).1.le,fun e he => by rw [(complete e he).2.1]; rfl⟩,
    OAI.Computability.BorderVNP.RoutingISA.Evaluator.positiveWeight fun e he => (complete e he).2.2⟩

theorem within_prefix {pre tail : List (TeamRAM.Event w)} {cost ticks burst clock : ℕ}
    (preBounds : Within cost 0 0 pre) (exactCost : traceCost pre = cost) (fits : cost ≤ ticks) :
    Within ticks burst clock (pre++tail) ↔ Within (ticks-cost) burst clock tail := by
  have total : traceCost (pre++tail) = cost + traceCost tail := by
    rw [← exactCost]; exact RAMBuckets.cost_append ..
  constructor
  · intro x
    refine ⟨?_,fun e he => x.length e (List.mem_append_right _ he),fun e he => x.choices e (List.mem_append_right _ he)⟩
    change traceCost tail ≤ _
    have h : traceCost (pre++tail) ≤ ticks := x.cost
    omega
  · intro x
    refine ⟨?_,fun e he => ?_,fun e he => ?_⟩
    · change traceCost (pre++tail) ≤ _
      have h : traceCost tail ≤ ticks-cost := x.cost
      omega
    · exact (List.mem_append.mp he).elim (fun h => (preBounds.length e h).trans (Nat.zero_le _)) (x.length e)
    · exact (List.mem_append.mp he).elim (fun h => (preBounds.choices e h).trans (Nat.zero_le _)) (x.choices e)

/-- At the real processor-memory initialization, removing the startup prefix gives
exactly the budgeted selected-body paths, including at a cutoff strictly below the
longest body trace. -/
noncomputable def chargedStartupEquiv {L : Layout} (fields : ProcessorFields L)
    (initial : m = processorMemory fields w) (he : eval.withoutAccept = true)
    (ticks burst clock : ℕ) (fits : pre.length+hs.length+2 ≤ ticks) :
    {x : Returns (selected f eval mb) pub mac (Function.update b 10 (mb f.dst)) mb //
      Within (ticks-(pre.length+hs.length+2)) burst clock x.val.1} ≃
      NativePath (processorMachine (withStartup eval) pub mac s fields) ticks burst clock := by
  subst m
  let E := (startupReturnEquiv f eval start header stable).trans
    (returnAcceptEquiv (withStartup eval) pub mac s (processorMemory fields w) (OAI.Computability.BorderVNP.RoutingISA.Evaluator.withoutAccept he))
  apply Equiv.trans _ (boundedAcceptEquiv (withStartup eval) pub mac s fields ticks burst clock)
  apply E.subtypeEquiv
  intro x
  change _ ↔ Within ticks burst clock ((startupReturnEquiv f eval start header stable) x).val.1
  rw [startupReturnEquiv_val]
  apply Iff.symm
  apply within_prefix (dispatchPrefix_effects f start header).1 _ fits
  simp only [dispatchPrefix,traceCost,RAMBuckets.cost_append]
  change traceCost pre + (traceCost hs + 2) = _
  rw [start.deterministic_cost (by decide),header.deterministic_cost (by decide)]
  omega

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACubeConstants
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeConstants

open VPVNP.BurstRAM VPVNP.MotifBase Cube Cube.Tally
open DiagonalTallyPacketEmit

variable {n b h K s : ℕ}

/-- Number of words in the flattened selector, vertex and digit recipe table. -/
noncomputable def recipeCount (n b h K s : ℕ) : ℕ :=
  Fintype.card (Selector n K h)*Fintype.card (Vertex (n+1))*argumentWidth n b h K s

/-- Decode the static row number and emit the relative reference used in this digit. -/
noncomputable def recipeWord (n b h K s : ℕ) (i : Fin (recipeCount n b h K s)) : ℕ :=
  let (uv,j) := (finProdFinEquiv : _ × Fin (argumentWidth n b h K s) ≃ _).symm i
  let (a,c) := (finProdFinEquiv : Fin (Fintype.card (Selector n K h)) × Fin (Fintype.card (Vertex (n+1))) ≃ _).symm uv
  let u := (selectorOrder n K h).symm a
  let v := (vertexOrder (n+1)).symm c
  ((recipe u v b s)[j.val]'(by rw [recipe_length]; exact j.isLt)).code

/-- The full fixed address recipes, in the exact packed order of the ISA. -/
noncomputable def recipes (n b h K s : ℕ) : List ℕ := List.ofFn (recipeWord n b h K s)

/-- Integer table-position number at every possible encoded Boolean input. -/
noncomputable def ids (id : TableEntry n b h K s → ℕ) : List ℕ :=
  List.ofFn fun k : Fin (2^argumentWidth n b h K s) ↦
    idTable (selectorOrder n K h) (vertexOrder (n+1)) id k.val

/-- The fixed code installs the literal zero and one and both complete finite
cube tables into the arrays addressed by the true primary frame. -/
noncomputable def install (id : TableEntry n b h K s → ℕ) : Code := .block [
  Constants.atField 81 [0],Constants.atField 82 [1],
  Constants.atField 79 (recipes n b h K s),Constants.atField 47 (ids id)]

end RoutingISA.CubeConstants

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedRowSetupLiterals
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedRowSetup

open VPVNP.BurstRAM Cube Cube.Tally Constants

/-- Install the selector bit width, number of selectors and packet bank stride. -/
def parameters (n b h K s : ℕ) : Code := .block [
  .constant 57 1, literal (digits (selectorWidth n K h)), .copy 8 58,
  literal (digits (Fintype.card (Selector n K h))), .copy 9 58,
  literal (digits (bankWidth n b h K s)), .copy 16 58]

end RoutingISA.OwnedRowSetup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACubeConstantArena
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeConstants

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyPacketEmit

variable {n b h K s w : ℕ}

/-- Four contiguous banks, followed by the first free word, with no padding
proportional to the processor length. -/
noncomputable def idBase (fresh n b h K s : ℕ) := fresh+2+(recipes n b h K s).length

/-- One-past address of all immutable finite cube tables. -/
noncomputable def arenaEnd (fresh : ℕ) (id : TableEntry n b h K s → ℕ) :=
  idBase fresh n b h K s+(ids id).length

end RoutingISA.CubeConstants

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyOperandWriter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyOperandArray

open VPVNP.BurstRAM RoutingISA DiagonalTallyPacketEmit

/-- Read the actual marked count for a unary bundle or the two fixed count dimensions,
and install the first of the two array loops. -/
def start (k : Kind) : Code := .seq (match k with
  | .count => .block [.copy 14 10,.binary .mul 13 10 11]
  | .unary => .block [.load 14 20,.binary .mul 14 14 21,.copy 13 14])
  (.block [.constant 40 0,.copy 41 13,.copy 42 31,.constant 43 1])

/-- Each row occupies five words in the operand array. -/
def next : Code := .block [.constant 40 0,.constant 46 5,.binary .mul 41 46 14,.copy 42 30,.constant 43 1]

/-- Advance the four cursors for the following cell or bundle. -/
def finish : Code := .block [.constant 46 5,.binary .mul 46 46 14,.binary .add 30 30 46,
  .binary .add 31 31 13,.binary .add 32 32 14,.binary .add 22 22 13]

/-- The two arrays are generated through scalar stores at the owner's current cursors. -/
def writer (k : Kind) : Code := .block [start k,array (refExpr k),next,array (fieldExpr k),finish]

end DiagonalTallyOperandArray

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedSingleStage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open VPVNP.BurstRAM DiagonalResidueRAM Cube.Scatter Owned Cube.Physical.Owned

/-- Addressed setup followed by the entire owned singleton pass. -/
def singleStage (n : ℕ) : Code := .seq OwnedRowSetup.single (rowLoop (singleCandidate n) scatterSingle)

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedDoubleStage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open VPVNP.BurstRAM DiagonalResidueRAM Cube.Scatter Owned Cube.Physical.Owned

/-- Reverse the symbol registers for the second pass and restore them before returning to the
outer pair loop. -/
def doubleStage (n : ℕ) : Code := .seq (singleStage n) (.seq OwnedRowSetup.swap (.seq (singleStage n) OwnedRowSetup.swap))

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISADeclaredRowTally
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.DeclaredRow

open Cube Cube.Physical Cube.Physical.Owned VPVNP.BurstRAM

variable {n d blocks K h : ℕ}

/-- Strict-row code executes the packet tally and both ordered singleton passes. -/
def strict (n : ℕ) : Code :=
  .seq (Owned.rowLoop (Owned.packetCandidate n) PacketTally.callback)
    (.seq (SingleTally.oriented n) (.seq SingleTally.swap (SingleTally.oriented n)))

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

end RoutingISA.DeclaredRow

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyPacketResult
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyPacketEmit

open VPVNP.BurstRAM RoutingISA Cube Cube.Tally DiagonalTallyPacket

variable {w n b h K s D : ℕ}

/-- The two linked finite programs first generate local physical references and then
read each vertex's selected gadget ID. -/
def producePacketIDs : Code := .seq emitReferences packetLookup

end DiagonalTallyPacketEmit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamScatterRowClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open Physical Physical.Owned Finset

variable {n d : ℕ}

/-- Coefficient on the fixed-cost trial preparation in an owned row. -/
def scatterProbe (n : ℕ) := 2*(6*n+22+Scatter.startSingle.slots)+3

/-- Work factor for a raw packet wire or an actual singleton bit. -/
def scatterBit (n b h K s : ℕ) := max (4^n*(6*n+23+Scatter.ownedPacketCost n b h K s)) 5

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamNativeRowClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open Physical Physical.Owned Finset RoutingISA

variable {n d : ℕ}

/-- Constant relating a packet or singleton declaration tally to its scatter trial. -/
def tallyFactor (n K h : ℕ) := max (PacketTally.cost n K h+1) (13*(n+1)+8)

/-- Fixed-format factor for the half-cube directory writer. -/
def vertexFactor (n K h : ℕ) := 2+OwnedVertex.emitPacketCost n (Tally.selectorWidth n K h)+1

/-- Combined coefficient for the three fixed-format phases. -/
def phaseFactor (n K h : ℕ) := 1+tallyFactor n K h+vertexFactor n K h

/-- Coefficient on candidate scans and per-coordinate initialization. -/
def nativeProbe (n K h fixed each : ℕ) := fixed+(n+1)*each+11+phaseFactor n K h*scatterProbe n

/-- Coefficient on physical raw wires. -/
def nativeBit (n b h K s : ℕ) := phaseFactor n K h*scatterBit n b h K s

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridBoxFactors
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse CellAddresses
open scoped Classical
variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C)
variable {m n : ℕ} (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- The private guessed slab followed by the cell's supplied arguments. -/
noncomputable def stride := guessedSize N cell c + suppliedSize N cell c

/-- An individual fine input has one actual relative address within this cell copy. -/
noncomputable def lane (v : {v : N.Site // cell v = c}) :
    CellBox.Lane N v.val → Fin (stride N cell c)
  | .inl ⟨e,k⟩ => finSumFinEquiv (wire N cell c edgeID portID v e k)
  | .inr ⟨p,k⟩ => finSumFinEquiv (.inr (port N cell c edgeID portID v p k))

/-- A Boolean check is a local table. A unary factor tests its actual selected wire
against the use bit supplied for this copy in the external report. -/
inductive Rule (N : Network D P bits) (v : N.Site) where
  | truth (table : (CellBox.Lane N v → Bool) → Bool)
  | unary (selected : CellBox.Lane N v) (report : Port)

/-- Truth-table rows in little-endian lane order, with the empty-input row included. -/
noncomputable def boolRows {L : Type} {d : ℕ} (order : L ≃ Fin d) (f : (L → Bool) → Bool) : List Bool :=
  List.ofFn fun k : Fin (2^d) => f (fun l => finTwoEquiv (finFunctionFinEquiv.symm k (order l)))

/-- Actual private factor passed to the sparse cell reader. The source order and
relative addresses are fixed independently of the copy count. -/
noncomputable def ruleFactor (v : {v : N.Site // cell v = c})
    (order : CellBox.Lane N v.val ≃ Fin (Fintype.card (CellBox.Lane N v.val))) :
    Rule N v.val → Factor
  | .truth f => .truth (List.ofFn fun i => (lane N cell c edgeID portID v (order.symm i)).val)
      (boolRows order f)
  | .unary l report => .unary (lane N cell c edgeID portID v l).val report

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDivision
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open StackFrame ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open RationalHitting RationalHitting.StackLanguage

/-- A polynomial-size Boolean DAG computing Euclidean division by a fixed positive constant. -/
theorem fixed_division_frames (d : ℕ) (hd : 0 < d) :
    ∃ C e : ℕ, ∀ w, ∃ f : Frame (Fin w) (Fin w),
      f.size ≤ C*(w+1)^e ∧ ∀ x, value (f.eval x) = value x / d := by
  let m : {a : ℕ // 0 < a} := ⟨d,hd⟩
  have hpair : Poly (fun x : ℕ => (x,m)) := StackLanguage.Poly.id.pair (StackLanguage.Poly.const m)
  have h : Poly (fun x : ℕ => x / d) := Cover.Frame.quotient_poly.comp hpair
  obtain ⟨p⟩ := h
  obtain ⟨c,hc⟩ := programFrame_size p.program p.input p.output
  let budget : TimeBound := 12*TimeBound.variable^2 +
    .const c * (TimeBound.variable + p.bound + 3)^2
  obtain ⟨C,e,_,_,hg⟩ := budget.growth
  refine ⟨C,e,fun w => ?_⟩
  let run := programFrame p.program p.input p.output w (p.bound.eval (w+1))
  let result := (natDecodeFrame w).subst (run.subst (natEncodeFrame w))
  refine ⟨result,?_,fun x => ?_⟩
  · have hcodec : (natEncodeFrame w).size ≤ 12*(w+1)^2 := (natEncodeFrame_size w).trans (by nlinarith)
    have hcost := hc w (p.bound.eval (w+1))
    simp only [result,Frame.subst_size,natDecodeFrame_size,add_zero]
    apply (Nat.add_le_add hcodec hcost).trans
    calc
      _ ≤ 12*(w+1)^2 + c*((w+1) + p.bound.eval (w+1) + 3)^2 := by gcongr; omega
      _ ≤ _ := by simpa [budget] using hg (w+1) (by omega)
  · have hl : (value x).bits.length ≤ w := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr (value_lt x)
    obtain ⟨t,ht,he⟩ := p.correct (value x)
    have hlen : (code (value x)).length + 1 ≤ w+1 := Nat.add_le_add_right hl 1
    have hrun := programFrame_correct p.program p.input p.output he (W := w) hl
      (ht.trans (p.bound.monotone hlen))
    have hr : (run.subst (natEncodeFrame w)).eval x = padded w (value x / d).bits := by
      funext j
      rw [Frame.subst_eval, natEncodeFrame_correct]
      exact congrFun hrun j
    let q : Fin (2^w) := ⟨value x / d, (Nat.div_le_self _ _).trans_lt (value_lt x)⟩
    have heq : result.eval x = (numberWords w).symm q := by
      funext j
      rw [show result.eval x j = (natDecodeFrame w).eval ((run.subst (natEncodeFrame w)).eval x) j
        by simp only [result, Frame.subst_eval], hr]
      exact congrFun (natDecodeFrame_correct q) j
    rw [heq,value_encode]

end Packing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedPoolCircuit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PoolCircuit

open VPVNP.VerifierNetwork ParseBatchSort Word Shortening.SeedIntervals
open scoped Classical

theorem minimum_lower {D : ℕ} [NeZero D] (x : Fin D → ℕ) (a : ℕ)
    (h : ∀ i, a ≤ x i) (is : List (Fin D)) : a ≤ (minimumExpr is).eval x := by
  induction is with
  | nil => exact h 0
  | cons i is ih => exact le_min (h i) ih

theorem minimum_upper {D : ℕ} [NeZero D] (x : Fin D → ℕ) {i : Fin D}
    {is : List (Fin D)} (h : i ∈ is) : (minimumExpr is).eval x ≤ x i := by
  induction is with
  | nil => simp at h
  | cons j is ih =>
    rcases List.mem_cons.mp h with rfl | hi
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hi)

theorem least_le {D : ℕ} [NeZero D] (x : Fin D → ℕ) (i : Fin D) :
    Epoch.leastCount x ≤ x i :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem x (Finset.mem_univ i))

theorem least_attained {D : ℕ} [NeZero D] (x : Fin D → ℕ) :
    ∃ i, x i = Epoch.leastCount x := by
  classical
  obtain ⟨i, _, h⟩ := Finset.mem_image.mp
    (Finset.min'_mem _ (Finset.univ_nonempty.image x))
  exact ⟨i,h⟩

theorem minimum_eq {D : ℕ} [NeZero D] (x : Fin D → ℕ) :
    (minimumExpr (List.finRange D)).eval x = Epoch.leastCount x := by
  obtain ⟨i,hi⟩ := least_attained x
  exact le_antisymm (hi ▸ minimum_upper x (List.mem_finRange i))
    (minimum_lower x _ (least_le x) _)

theorem least_div {D : ℕ} [NeZero D] (x : Fin D → ℕ) (k : ℕ) :
    Epoch.leastCount (fun i => x i / k) = Epoch.leastCount x / k := by
  obtain ⟨i,hi⟩ := least_attained x
  obtain ⟨j,hj⟩ := least_attained (fun i => x i / k)
  exact le_antisymm (by simpa only [hi] using least_le (fun i => x i / k) i)
    (by rw [← hj]; exact Nat.div_le_div_right (least_le x j))

theorem minimum_fits {D : ℕ} [NeZero D] (w : ℕ) (x : Fin D → ℕ)
    (h : ∀ i, x i < 2^w) (is : List (Fin D)) : (minimumExpr is).Fits w x := by
  induction is with
  | nil => exact h 0
  | cons i is ih => exact ⟨h i, ih, (min_le_left _ _).trans_lt (h i)⟩

/-- Scaling reads one field and returns its full natural multiple. -/
theorem scale_eval {I : Type*} (x : I → ℕ) (i : I) (k : ℕ) :
    (scaleExpr i k).eval x = k*x i := by
  induction k with
  | zero => simp [scaleExpr,WidthExpr.eval]
  | succ k ih => simp [scaleExpr,WidthExpr.eval,Op.apply,ih,Nat.succ_mul]

/-- Every intermediate multiple fits whenever the field and final product fit. -/
theorem scale_fits {I : Type*} (w : ℕ) (x : I → ℕ) (i : I) (k : ℕ)
    (h : x i < 2^w) (hk : k*x i < 2^w) : (scaleExpr i k).Fits w x := by
  induction k with
  | zero => exact Nat.two_pow_pos _
  | succ k ih =>
    rw [Nat.succ_mul] at hk
    exact ⟨ih (by omega), h, by simpa only [Op.apply, WidthExpr.eval, scale_eval] using hk⟩

/-- The first word is the actual profile multiplicity and the second is the width selected
in each direction. The polynomial depends only on the fixed crossing dimension and block
width. -/
theorem seed_frames (D m : ℕ) [NeZero D] (hm : 0 < m) :
    ∃ C e : ℕ, ∀ w, ∃ f : Frame (Fin D × Fin w) (Fin w ⊕ Fin w),
      f.size ≤ C*(w+1)^e ∧ ∀ x : Fin D × Fin w → Bool,
        let cnt := fun i => value (fun j => x (i,j))
        let b := Epoch.leastCount (fun i => cnt i / D) / m
        value (f.eval x ∘ Sum.inl) = b ∧ value (f.eval x ∘ Sum.inr) = b*m := by
  obtain ⟨c,e,hd⟩ := fixed_division_frames (D*m) (Nat.mul_pos (NeZero.pos _) hm)
  let q := minimumExpr (List.finRange D)
  let s := scaleExpr () m
  let constant := (q.nodes + s.nodes) * 100 + c
  refine ⟨constant, max 2 e, fun w => ?_⟩
  obtain ⟨div, hc, hv⟩ := hd w
  let mult := (s.frame w).subst (Frame.initial (fun i : Unit × Fin w => i.2))
  let both := Crossing.parallelFrame (Frame.initial (id : Fin w → Fin w)) mult
  let result := both.subst (div.subst (q.frame w))
  refine ⟨result, ?_, fun x => ?_⟩
  · simp only [result, Frame.subst_size, both, Crossing.parallelFrame_size, mult,
      Frame.initial_size, zero_add]

    have h₂ : (w+1)^2 ≤ (w+1)^(max 2 e) := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have he : (w+1)^e ≤ (w+1)^(max 2 e) := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have hq := (q.frame_size w).trans (Nat.mul_le_mul_left q.nodes (Nat.mul_le_mul_left 100 h₂))
    have hs := (s.frame_size w).trans (Nat.mul_le_mul_left s.nodes (Nat.mul_le_mul_left 100 h₂))
    have hdiv := hc.trans (Nat.mul_le_mul_left c he)
    dsimp [constant]
    nlinarith only [hq,hs,hdiv]
  · let cnt := fun i => value (fun j => x (i,j))
    let y := (div.subst (q.frame w)).eval x
    let b := Epoch.leastCount (fun i => cnt i / D) / m
    have hq : value ((q.frame w).eval x) = Epoch.leastCount cnt :=
      (q.frame_value w x (minimum_fits w cnt (fun i => value_lt _) _)).trans (minimum_eq cnt)
    have hy : value y = b := by
      have hfun : y = div.eval ((q.frame w).eval x) := funext fun j => Frame.subst_eval _ _ _ _
      rw [hfun,hv,hq]
      simp only [b,least_div,Nat.div_div_eq_div_mul]
    have hb : b*m < 2^w := (Nat.div_mul_le_self _ _).trans_lt
      ((least_le (fun i => cnt i / D) 0).trans_lt ((Nat.div_le_self _ _).trans_lt (value_lt _)))
    let z := fun i : Unit × Fin w => y i.2
    have hsz : s.Fits w (fun u => value (fun j => z (u,j))) :=
      scale_fits w _ () m (value_lt _) (by change m * value y < 2^w; rw [hy,Nat.mul_comm]; exact hb)
    have hleft : result.eval x ∘ Sum.inl = y := by
      funext j
      simp [result, both, y, Frame.subst_eval, Crossing.parallelFrame_eval_inl]
    have hright : result.eval x ∘ Sum.inr = (s.frame w).eval z := by
      funext j
      simp only [Function.comp_apply,result,Frame.subst_eval,both,Crossing.parallelFrame_eval_inr,
        mult]
      congr 1
      funext i
      simp [z,y]
    refine ⟨hleft ▸ hy, ?_⟩
    rw [hright, s.frame_value w z hsz, scale_eval]
    change m * value y = b*m
    rw [hy,Nat.mul_comm]

end Packing.PoolCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedPoolWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PoolCircuit

open VPVNP.VerifierNetwork ParseBatchSort Shortening.SeedIntervals
open scoped Classical

/-- Repeat a single Boolean fragment at a fixed array of input wire maps, sharing all
earlier gates and retaining each row of outputs. -/
theorem copies {I O σ A : Type*} [Fintype I] [Fintype O] [Fintype σ] [Fintype A]
    (f : Frame I O) (pins : A → I → σ) :
    ∃ joint : Frame σ (A × O), joint.size ≤ 1 + Fintype.card A * f.size ∧
      ∀ x a j, joint.eval x (a,j) = f.eval (x ∘ pins a) j := by
  let row (a : A) := f.subst (Frame.initial (pins a))
  obtain ⟨g,hg,he⟩ := Crossing.exists_parallelFrames row
  refine ⟨g.select (fun p => ⟨p.1,p.2⟩),?_,?_⟩
  · simpa [row] using hg
  · intro x a j
    rw [Frame.select_eval,he,Frame.subst_eval]
    congr 1
    funext i
    simp [Function.comp_apply]

/-- All bin records are computed by one DAG of linear size in the number of bins and
polynomial size in the binary word width. Every output denotes the actual geometric quantity. -/
theorem directory_frames (D m : ℕ) [NeZero D] (hm : 0 < m) :
    ∃ C e : ℕ, ∀ w {A : Type} [Fintype A] (perm : Fin D → Equiv.Perm A),
      ∃ f : Frame (A × Fin w) (A × LocalWord D × Fin w),
        f.size ≤ 2 + Fintype.card A * (C*(w+1)^e) ∧
        ∀ {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits)
          (bin : N.Edge → Option A) (x : A × Fin w → Bool),
          (∀ a, value (fun j => x (a,j)) = count N bin a) →
          ∀ a f', value (fun j => f.eval x (a,f',j)) = localWord N bin perm m a f' := by
  obtain ⟨C,e, hs⟩ := seed_frames D m hm
  obtain ⟨C',e', hq⟩ := fixed_division_frames D (NeZero.pos _)
  refine ⟨C'+C,max e e',fun w A _ perm => ?_⟩
  obtain ⟨s,sc,se⟩ := hs w
  obtain ⟨d,dc,de⟩ := hq w
  obtain ⟨seeds,hsize,hseed⟩ := copies s (fun (a : A) (i : Fin D × Fin w) => (perm i.1 a,i.2))
  obtain ⟨pools,psize,hpool⟩ := copies d (fun (a : A) (j : Fin w) => (a,j))
  let raw := Crossing.parallelFrame (Frame.initial (id : A × Fin w → _))
    (Crossing.parallelFrame pools seeds)
  let pins : A × LocalWord D × Fin w → (A × Fin w) ⊕ ((A × Fin w) ⊕ (A × (Fin w ⊕ Fin w))) :=
    fun ⟨a,word,j⟩ => word.elim
      (fun k => ![Sum.inl (a,j), Sum.inr (.inl (a,j)),
        Sum.inr (.inr (a,.inl j)), Sum.inr (.inr (a,.inr j))] k)
      (fun i => Sum.inr (.inr ((perm i).symm a,.inr j)))
  refine ⟨raw.select pins,?_,?_⟩
  · have p : (w+1)^e ≤ (w+1)^(max e e') := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have p' : (w+1)^e' ≤ (w+1)^(max e e') := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have h1 := sc.trans (Nat.mul_le_mul_left C p)
    have h2 := dc.trans (Nat.mul_le_mul_left C' p')
    simp only [Frame.select_size,raw,Crossing.parallelFrame_size,Frame.initial_size,zero_add]
    calc
      _ ≤ (1 + Fintype.card A * (C' * (w+1)^(max e e'))) +
        (1 + Fintype.card A * (C * (w+1)^(max e e'))) :=
        Nat.add_le_add (psize.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) _))
          (hsize.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h1) _))
      _ = _ := by ring
  · intro P bits N bin x hx a k
    have hbs (a : A) :
        value (fun j => seeds.eval x (a,.inl j)) = blocks N bin perm m a ∧
        value (fun j => seeds.eval x (a,.inr j)) = common N bin perm m a := by
      simp only [hseed, Function.comp_def]
      simpa only [Function.comp_def,hx,blocks,common] using
        se (fun p => x (perm p.1 a,p.2))
    have hp (a : A) : value (fun j => pools.eval x (a,j)) = count N bin a / D := by
      simp only [hpool, Function.comp_def]
      simpa only [Function.comp_apply, hx] using de (fun j => x (a,j))
    cases k with
    | inr i =>
      simpa [pins,raw,localWord,take] using (hbs ((perm i).symm a)).2
    | inl i =>
      fin_cases i
      · simpa [pins,raw,localWord] using hx a
      · simpa [pins,raw,localWord] using hp a
      · simpa [pins,raw,localWord] using (hbs a).1
      · simpa [pins,raw,localWord] using (hbs a).2

end Packing.PoolCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankBoxWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidBox

open Crossing Crossing.CellBox CellSparse Word ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {n : ℕ} (w : Fin n → ℕ)

def affine : Operand (∑ r, w r) → Option (ℕ × ℕ)
  | none => none
  | some none => some (∑ r, w r, 0)
  | some (some (k,false)) =>
    let b := (finSigmaFinEquiv (n := w)).symm k
    some (start w b.1, b.2.val)
  | some (some (k,true)) => some (∑ r, w r, k.val)

/-- Natural values serialized into one site's public record operands. -/
def header (copies : ℕ) (h : Operand (∑ r, w r)) : ℕ :=
  match affine w h with
  | none => copies
  | some (s,k) => s*copies+k

/-- Dynamic base and count words, including the inert operands for a zero-copy
box, are bounded by the one-copy arity and the physical repeated width. -/
theorem header_le (copies : ℕ) (h : Operand (∑ r,w r)) :
    header w copies h ≤ copies + copies*(∑ r,w r) + ∑ r,w r := by
  rcases h with _ | (_ | ⟨k,b⟩)
  · simp only [header,affine]; omega
  · simp [header,affine,Nat.mul_comm copies]; omega
  · let z := (finSigmaFinEquiv (n := w)).symm k
    have hz : start w z.1 + z.2.val = k.val :=
      (finSigmaFinEquiv_apply (n := w) z).symm.trans
        (congrArg Fin.val ((finSigmaFinEquiv (n := w)).apply_symm_apply k))
    have hk := k.isLt
    cases b with
    | false =>
      change start w z.1 * copies + z.2.val ≤ _
      have hp := Nat.mul_le_mul_right copies (show start w z.1 ≤ ∑ r,w r by omega)
      rw [Nat.mul_comm (∑ r,w r)] at hp
      omega
    | true =>
      change (∑ r,w r)*copies + k.val ≤ _
      rw [Nat.mul_comm (∑ r,w r)]
      omega

variable {K : Type*} [Field K] {D m : ℕ} (e : PaidIdentity K D m)

def code (h : Operand (∑ r, w r)) : WidthExpr Unit :=
  match affine w h with
  | none => .field ()
  | some (s,k) => .binary .add (PoolCircuit.scaleExpr () s) (.const k)

theorem code_eval (x : Unit → ℕ) (h : Operand (∑ r, w r)) :
    (code w h).eval x = header w (x ()) h := by
  cases ha : affine w h with
  | none => simp [code,header,ha,WidthExpr.eval]
  | some sk => rcases sk with ⟨s,k⟩; simp [code,header,ha,WidthExpr.eval,PoolCircuit.scale_eval,Op.apply]

theorem code_fits (B : ℕ) (x : Unit → ℕ) (h : Operand (∑ r, w r))
    (hx : x () < 2^B) (hh : header w (x ()) h < 2^B) : (code w h).Fits B x := by
  cases ha : affine w h with
  | none => simpa only [code,ha,WidthExpr.Fits] using hx
  | some sk =>
    rcases sk with ⟨s,k⟩
    simp only [header,ha] at hh
    simp only [code,ha,WidthExpr.Fits]
    refine ⟨PoolCircuit.scale_fits _ _ _ _ hx (by omega), by omega, ?_⟩
    simpa only [Op.apply,PoolCircuit.scale_eval,WidthExpr.eval] using hh

/-- The fixed site/operand pins for a single seed. -/
abbrev Pin := Σ a : Fin e.count, Σ v : (e.net a).Site, Operand (arity e a v)

noncomputable def pinCode (u : Pin e) : WidthExpr Unit := code (widths (e.net u.1) u.2.1) u.2.2

/-- Total expression size per seed, determined by the fixed one-copy identity alone. -/
noncomputable def nodeBound := ∑ u : Pin e, (pinCode e u).nodes

/-- One Boolean frame writes all dynamic operands of the internal paid sites.
The gate bound is linear in the number of seeds and quadratic in the word width. -/
theorem exists_frame {S σ : Type*} [Fintype S] [Fintype σ] (B : ℕ)
    (source : Frame σ (S × Fin e.count × Fin B)) :
    ∃ f : Frame σ (S × Pin e × Fin B),
      f.size ≤ source.size + 1 + Fintype.card S * (nodeBound e * (100*(B+1)^2)) ∧
      ∀ x s (u : Pin e),
        let c := value (fun j => source.eval x (s,u.1,j))
        let h := header (widths (e.net u.1) u.2.1) c u.2.2
        h < 2^B → value (fun j => f.eval x (s,u,j)) = h := by
  classical
  let leaf (t : S × Pin e) := ((pinCode e t.2).frame B).subst
    (Frame.initial fun i : Unit × Fin B => (t.1,t.2.1,i.2))
  obtain ⟨joint,hs,he⟩ := Crossing.exists_parallelFrames leaf
  let pins (i : S × Pin e × Fin B) : Σ _ : S × Pin e, Fin B := ⟨(i.1,i.2.1),i.2.2⟩
  refine ⟨(joint.select pins).subst source, ?_, ?_⟩
  · have hl (p : S × Pin e) : (leaf p).size ≤ (pinCode e p.2).nodes * (100*(B+1)^2) := by
      simp only [leaf,Frame.subst_size,Frame.initial_size,zero_add]
      exact (pinCode e p.2).frame_size B
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hl t)
    have htotal : (∑ p : S × Pin e, (pinCode e p.2).nodes * (100*(B+1)^2)) =
        Fintype.card S * (nodeBound e * (100*(B+1)^2)) := by
      simp [Fintype.sum_prod_type,nodeBound,Finset.sum_mul]
    rw [htotal] at hsum
    simp only [Frame.subst_size,Frame.select_size]
    exact (Nat.add_le_add_left (hs.trans (Nat.add_le_add_left hsum 1)) _).trans_eq (by omega)
  · intro x s u
    dsimp only
    intro hfit
    let z := fun i : Unit × Fin B => source.eval x (s,u.1,i.2)
    have hv : (fun j => ((joint.select pins).subst source).eval x (s,u,j)) =
        ((pinCode e u).frame B).eval z := by
      funext j
      simp [Frame.subst_eval,pins,he,leaf,z]
      congr 1
      funext k
      simp
    rw [hv]
    exact ((pinCode e u).frame_value B z
      (code_fits _ _ _ u.2.2 (value_lt _) hfit)).trans (code_eval _ _ _)

end Packing.PaidBox

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankRecordWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCircuit

open ParseBatchSort VPVNP.VerifierNetwork Crossing.Profile.Cell Word
open scoped Classical

variable {D A : ℕ} (b : ℕ)

noncomputable def rank : Slice D A → ℕ
  | .inl u => (Fintype.equivFin (Fin D × Bool) u).val
  | .inr u => (Fintype.equivFin (Unit ⊕ Unit ⊕ Fin A) u).val

def countField : Slice D A → Option (Fin A)
  | .inr (.inr (.inr a)) => some a
  | _ => none

def strideScale : Slice D A → ℕ
  | .inl _ => Fintype.card (Fin D × Bool) * Nat.clog 2 A
  | .inr _ => Nat.clog 2 A + 2*b

noncomputable def code (r : Slice D A) (c : SliceColumn) : WidthExpr (Option (Fin A)) :=
  let base := PoolCircuit.scaleExpr none (rank r * strideScale b r)
  let stride := PoolCircuit.scaleExpr none (strideScale b r)
  let used := PoolCircuit.scaleExpr (countField r) (lanes b r)
  match c with
  | .base => base
  | .padBase => .binary .add base used
  | .padWidth => .binary .sub stride used

/-- Each accepted header has exactly these linear arithmetic field values. -/
noncomputable def headerWord (x : Option (Fin A) → ℕ) : Header D A → ℕ
  | .inl i => x i
  | .inr (r,c) =>
    let stride := strideScale b r * x none
    let start := rank r * stride
    let used := lanes b r * x (countField r)
    match c with
    | .base => start
    | .padBase => start + used
    | .padWidth => stride - used

noncomputable def expression_C199 : Header D A → WidthExpr (Option (Fin A))
  | .inl i => .field i
  | .inr (r,c) => code b r c

theorem expr_value (x : Option (Fin A) → ℕ) (i : Header D A) :
    (expression_C199 b i).eval x = headerWord b x i := by
  rcases i with _ | ⟨r,c⟩
  · rfl
  · cases c <;> simp only [expression_C199,code,headerWord,WidthExpr.eval,PoolCircuit.scale_eval,Op.apply,Nat.mul_assoc]

/-- A bound on the end of every reserved row and its occupied prefix. -/
def HeaderFits (w : ℕ) (x : Option (Fin A) → ℕ) : Prop :=
  ∀ r : Slice D A, (rank r + 1) * (strideScale b r * x none) < 2^w ∧
    lanes b r * x (countField r) ≤ strideScale b r * x none

theorem expr_fits {w : ℕ} (x : Option (Fin A) → ℕ) (h : ∀ i, x i < 2^w)
    (hf : HeaderFits (D := D) b w x) (i : Header D A) : (expression_C199 b i).Fits w x := by
  rcases i with i | ⟨r,c⟩
  · exact h i
  · obtain ⟨hroom,hused⟩ := hf r
    rw [Nat.add_mul,Nat.one_mul] at hroom
    have hstart : rank r * strideScale b r * x none < 2^w := by rw [Nat.mul_assoc]; omega
    have hs := PoolCircuit.scale_fits w x none _ (h none) hstart
    have ht := PoolCircuit.scale_fits w x none (strideScale b r) (h none) (by omega)
    have hu := PoolCircuit.scale_fits w x (countField r) (lanes b r) (h _) (by omega)
    cases c with
    | base => exact hs
    | padBase =>
      refine ⟨hs,hu,?_⟩
      simp only [Op.apply,PoolCircuit.scale_eval,Nat.mul_assoc]
      omega
    | padWidth =>
      refine ⟨ht,hu,?_⟩
      simp only [Op.apply,PoolCircuit.scale_eval]
      omega

/-- Static size coefficient of the public word compiler for one seed. -/
noncomputable def headerNodes (D A b : ℕ) : ℕ :=
  ∑ i : Header D A, (expression_C199 b i).nodes

/-- All origin and terminal record operands are emitted by one shared gate list. -/
theorem exists_headerFrame {S σ : Type*} [Fintype S] [Fintype σ] (D A b w : ℕ)
    (source : Frame σ (S × Option (Fin A) × Fin w)) :
    ∃ f : Frame σ (S × Header D A × Fin w),
      f.size ≤ source.size + 1 + Fintype.card S * (headerNodes D A b * (100*(w+1)^2)) ∧
      ∀ x s, let counts := fun i => value (fun j => source.eval x (s,i,j))
        HeaderFits (D := D) b w counts →
          ∀ i, value (fun j => f.eval x (s,i,j)) = headerWord b counts i := by
  classical
  let leaf (p : S × Header D A) := ((expression_C199 b p.2).frame w).subst
    (Frame.initial (fun i : Option (Fin A) × Fin w => (p.1,i)))
  obtain ⟨joint,hs,he⟩ := Crossing.exists_parallelFrames leaf
  let pins (i : S × Header D A × Fin w) : Σ _ : S × Header D A, Fin w := ⟨(i.1,i.2.1),i.2.2⟩
  refine ⟨(joint.select pins).subst source, ?_, ?_⟩
  · have hl (p : S × Header D A) : (leaf p).size ≤ (expression_C199 b p.2).nodes * (100*(w+1)^2) := by
      simp only [leaf,Frame.subst_size,Frame.initial_size,zero_add]
      exact (expression_C199 b p.2).frame_size w
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hl t)
    have htotal : (∑ p : S × Header D A, (expression_C199 b p.2).nodes * (100*(w+1)^2)) =
        Fintype.card S * (headerNodes D A b * (100*(w+1)^2)) := by
      simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        Nat.cast_id,headerNodes,← Finset.sum_mul,Nat.mul_assoc]
    rw [htotal] at hsum
    simp only [Frame.subst_size,Frame.select_size]
    exact (Nat.add_le_add_left (hs.trans (Nat.add_le_add_left hsum 1)) _).trans_eq (by omega)
  · intro x s counts hfit i
    let z := fun p : Option (Fin A) × Fin w => source.eval x (s,p)
    have hv : (fun j => ((joint.select pins).subst source).eval x (s,i,j)) = ((expression_C199 b i).frame w).eval z := by
      funext j
      simp [Frame.subst_eval,pins,he,leaf,z]
      congr 1
      funext k
      simp
    rw [hv]
    exact ((expression_C199 b i).frame_value w z (expr_fits b counts (fun _ => value_lt _) hfit i)).trans
      (expr_value b counts i)

/-- Numerical values of the three columns of a physical assignment-bank slice. -/
noncomputable def sliceRead {R : Type*} [Fintype R] (L : BankLayout R) (r : R) : SliceColumn → ℕ
  | .base => address L r 0
  | .padBase => address L r (active L r)
  | .padWidth => L.stride - active L r

/-- At the origin the computed columns use exactly the shared selector-bank stride. -/
theorem origin_word (j : ℕ) (p : Fin A → ℕ) (r : Fin D × Bool) (c : SliceColumn) :
    headerWord b (fun i => i.elim j p) (.inr (.inl r,c)) =
      sliceRead (originLayout (Fin D × Bool) j A) r c := by
  cases c <;> simp only [headerWord,rank,strideScale,lanes,countField,Option.elim,sliceRead,
    address,active,originStride,add_zero] <;> (try simp only [originLayout]) <;> ac_rfl

/-- For an attained histogram the terminal uses the selector and the two copies of the
matched lanes (one gathered and one distributed over the feeders). -/
theorem terminal_word (j : ℕ) (p : Fin A → ℕ) (hp : ∑ a, p a = j)
    (r : Unit ⊕ Unit ⊕ Fin A) (c : SliceColumn) :
    headerWord (D := D) b (fun i => i.elim j p) (.inr (.inr r,c)) =
      sliceRead (terminalLayout j b p) r c := by
  rcases r with _ | _ | _ <;> cases c <;>
    simp only [headerWord,rank,strideScale,lanes,countField,Option.elim,sliceRead,address,
      active,terminalStride j b p hp,add_zero] <;> (try simp only [terminalLayout,Sum.elim_inl,Sum.elim_inr]) <;> ac_rfl

/-- The arithmetic fit conditions follow from the sizes of the two allocated physical
banks and attainability of the count vector. -/
theorem headerFits_of_capacity (w j : ℕ) (p : Fin A → ℕ) (hp : ∑ a, p a = j)
    (ho : Fintype.card (Fin D × Bool) * (originLayout (Fin D × Bool) j A).stride < 2^w)
    (ht : Fintype.card (Unit ⊕ Unit ⊕ Fin A) * (terminalLayout j b p).stride < 2^w) :
    HeaderFits (D := D) b w (fun i => i.elim j p) := by
  intro r
  rcases r with u | v
  · let L := originLayout (Fin D × Bool) j A
    have hstride : strideScale b (.inl u : Slice D A) * j = L.stride := by
      rw [show L.stride = _ from originStride (P := Fin D × Bool) j A]
      dsimp [strideScale]
      ac_rfl
    change (rank (.inl u : Slice D A) + 1) * (strideScale b (.inl u : Slice D A) * j) < 2^w ∧
      Nat.clog 2 A * j ≤ strideScale b (.inl u : Slice D A) * j
    rw [hstride]
    refine ⟨(Nat.mul_le_mul_right _ (Fintype.equivFin (Fin D × Bool) u).isLt).trans_lt ho, ?_⟩
    rw [Nat.mul_comm]
    exact Finset.single_le_sum (f := fun r => L.copies r * L.lanes r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
  · let L := terminalLayout j b p
    have hstride : strideScale b (.inr v : Slice D A) * j = L.stride := by
      rw [show L.stride = _ from terminalStride j b p hp]
      exact Nat.mul_comm _ _
    change (rank (.inr v : Slice D A) + 1) * (strideScale b (.inr v : Slice D A) * j) < 2^w ∧
      lanes b (.inr v : Slice D A) * (countField (.inr v : Slice D A)).elim j p ≤ strideScale b (.inr v : Slice D A) * j
    rw [hstride]
    refine ⟨(Nat.mul_le_mul_right _ (Fintype.equivFin (Unit ⊕ Unit ⊕ Fin A) v).isLt).trans_lt ht, ?_⟩
    have h := Finset.single_le_sum (f := fun r => L.copies r * L.lanes r)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    rcases v with _ | _ | _ <;> rw [Nat.mul_comm] <;> exact h

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionJointPacket
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins

/-- The actual signed-entry verifier, its query-address list, the 81 extended-frame
words, and its selected H* index in one canonical packet. -/
def ReferencePacket.ofCircuit {q v gates w d : ℕ} (base start : ℕ)
    (c : BooleanTranscript.Circuit (Fin q ⊕ Fin v) gates) (src : Fin q → ℕ)
    (extension : Fin 81 → Word w) (star : Fin d → Bool) : ReferencePacket w d :=
  ⟨DiagonalResidueRAM.payload w base start c src, extension, star⟩

/-- A word-space budget for all three fixed startup fragments, in actual charged ticks. -/
def jointBudget (count w : ℕ) : ℕ :=
  126+(literalAdviceSetup.slots+count*(literalAdviceBit.slots+1)+1)+(ExtendedFrame.setup.slots+8*81*(w+1)+8)

variable {pc reg k routines m g R r w a d : ℕ} {Q Γ : Type} [Fintype Q]
variable (physical : VPVNP.UniversalMachine.Program)
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionChosenPacket
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM TeamContraction.ProcessorSlots Filter
open scoped Classical BigOperators

variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
variable {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
variable {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
variable [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E] {teams r multBits tally W pin : ℕ}

local notation "h" => pairedTableParameters (k+1) s
local notation "query" => Board.Physical h pin tally (G.Entry ⊕ ι)
local notation "guess" reader => Guess (Fin h) (ChosenReader.gridRank reader) (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)

/-- The concrete row pin, live pin and subtotal address operands of the chosen board.
The literal contains the actual board program and the padding-safe binary encoding
of the distinguished index on the same curve and finite ground field. -/
noncomputable def ChosenReader.nativePacket (reader : ChosenReader chart teams r multBits tally W pin)
    (base entry row col totals : ℕ) (extension : Fin 81 → Word W) : ReferencePacket W ((h+2)*pin) :=
  ReferencePacket.ofCircuit base entry (typedCircuit query (guess reader) reader.circuit)
    (sourceAddress row col totals ∘ (Fintype.equivFin query).symm) extension
    ((boxPinCodec h reader.rankFits reader.boxFits).encode reader.star)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPacketOperands
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins

/-- Ordinary boot operands reserved by the physical input, packet and broadcast routines.
The caller supplies the public words of every other evaluator stage independently. -/
structure PacketOperands where
  /-- Physical dimensions and pin-array bases. -/
  layout : Layout
  /-- Base of the common scalar frame. -/
  frameBase : ℕ
  /-- Common header width. -/
  header : ℕ
  /-- Address of the team's common-broadcast copy. -/
  broadcastBase : ℕ
  /-- Source offset, count, and destination of the one-bit-per-processor copy. -/
  advice : AdviceLayout
  /-- Number of residue-entry words preceding the 81 extended-frame words. -/
  entryWords : ℕ

/-- Shared physical geometry as used by the common-header reader. -/
def PacketOperands.broadcast (B : PacketOperands) : BroadcastFrame :=
  ⟨B.layout.team,B.layout.teams,B.layout.processors,B.layout.literal,B.layout.link,B.header,B.broadcastBase⟩

/-- Operand zero is the frame base. Operand `i+1` initializes frame word `i`.
Unclaimed operands preserve their supplied caller values. -/
def PacketOperands.value (B : PacketOperands) (w : ℕ) : ℕ → Option ℕ
  | 0 => some B.frameBase
  | 1 => some B.layout.team
  | 2 => some B.layout.teams
  | 3 => some B.layout.processors
  | 4 => some B.layout.literal
  | 5 => some B.layout.link
  | 6 => some B.header
  | 22 => some B.layout.ibase
  | 23 => some B.layout.hbase
  | 24 => some B.layout.width
  | 25 => some B.layout.starbase
  | 26 => some B.broadcastBase
  | 27 => some B.advice.offset
  | 28 => some B.advice.count
  | 29 => some B.advice.dst
  | 30 => some B.entryWords
  | 31 => some w
  | _ => none

/-- The finite list of scalars encoded by the packet allocator. -/
def PacketOperands.values (B : PacketOperands) (w : ℕ) : List ℕ :=
  [B.frameBase,B.layout.team,B.layout.teams,B.layout.processors,B.layout.literal,B.layout.link,B.header,
    B.layout.ibase,B.layout.hbase,B.layout.width,B.layout.starbase,B.broadcastBase,
    B.advice.offset,B.advice.count,B.advice.dst,B.entryWords,w]

/-- A single word-fit condition on the ordinary scalar values is sufficient for the encoder. -/
def PacketOperands.Fits (B : PacketOperands) (w : ℕ) : Prop := ∀ x ∈ B.values w, x < 2^w

/-- Actual finite bank read by the native processor's public operand decoder. -/
def PacketOperands.bank {w : ℕ} (B : PacketOperands) (other : Arg → Word w) (i : Arg) : Word w :=
  (B.value w i.val).elim (other i) (TeamTapeInputEmit.word w)

variable {R r reg w a : ℕ}

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeUnitPacket
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped Classical

variable {pc reg k routines m g R r w a d : ℕ} {Q Γ : Type} [Fintype Q]
variable (physical : VPVNP.UniversalMachine.Program)
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

/-- The total charged tick allowance of the real packet reader, broadcast, selector
and physical unit test. -/
def packetUnitBudget (count w : ℕ) (f : BroadcastFrame) (L : Layout) : ℕ :=
  jointBudget count w + (f.readTicks+(2+unitBudget f L))

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamContractionGeneralLeaves
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP RAMTape TeamSiteConsistency Wires TeamSite TeamSiteEvents TeamTapeHandoff TeamSiteTraversal
open scoped BigOperators Classical

variable {teams w p regs k a e m g : ℕ} {Q Γ : Type}

/-- Finite physical leaf sets indexed by the actual interior bits and the real processor. -/
abbrev SiteLeaves (teams regs w e : ℕ) :=
  (Edge teams regs w e (w+1) → Bool) → Fin teams → Finset (List Bool × Bool)

/-- Row recognition on a supplied decoded predecessor, with all register, sort and sign checks. -/
def LeafDictionary (M : Setup teams w p regs k a e) (leaves : SiteLeaves teams regs w e) : Prop :=
  ∀ links j incoming, Reads (edgeEquiv links).1 M.first j incoming → ∀ bits neg,
    (bits,neg) ∈ leaves links j ↔
      ∃ es out, EndpointRow M.program M.pub M.lib M.block M.limit M.cap incoming es out ∧
        Writes (edgeEquiv links).1 j out ∧ sorted M.width M.sorter M.input links j incoming es ∧
        bits = chunkBits es ∧ chunkSign (some false) es = some neg

abbrev LeafTuple (leaves : SiteLeaves teams regs w e) :=
  Σ links, (j : Fin teams) → ↥(leaves links j)

variable (M : Setup teams w p regs k a e) (leaves : SiteLeaves teams regs w e)
variable (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (hlib : M.lib = macros lib fuel)
variable (bound : max 1 (fuel-1) ≤ M.privateClock) (law : LeafDictionary M leaves)

theorem sign_get (z : M.NonzeroHistories) (j : Fin teams) :
    chunkSign (some false) (z.val.val.blocks j) = some ((chunkSign (some false) (z.val.val.blocks j)).getD false) := by
  have h := (rawWeight_ne_zero_iff z.val.val).mp z.property j
  cases eq : chunkSign (some false) (z.val.val.blocks j) with
  | none => simp [eq] at h
  | some b => rfl

/-- The unique script tuple of a nonzero history, reading its own register wires and signs. -/
def spell (z : M.NonzeroHistories) : LeafTuple leaves :=
  ⟨z.val.val.links, fun j => ⟨(chunkBits (z.val.val.blocks j),(chunkSign (some false) (z.val.val.blocks j)).getD false),by
    obtain ⟨rows,last,frames,owners⟩ := (M.endpointChecks_iff_fuel z.val.val lib fuel hlib bound).mpr z.val.property
    let f := predecessor M.first z.val.val.frames j
    have both := frame_conditions (edgeEquiv z.val.val.links).1 M.first _ _ frames last j
    exact (law _ j f both.1 ..).mpr ⟨_,_,rows j,both.2,
      (sorted_iff_global M.width M.sorter M.input _ _ j f (OAI.Computability.BorderVNP.TeamContraction.elapsed M rows j)).mpr (owners j),rfl,sign_get M z j⟩⟩⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionStartupArena
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins

/-- Sizes of actual physical input rows and the two variable-size startup copies. -/
structure StartupArena where
  /-- Number of teams, including the distinguished team. -/
  teams : ℕ
  /-- Physical processors per team. -/
  processors : ℕ
  /-- Width of both the literal and the extra pin field. -/
  literal : ℕ
  /-- Bits per direct peer field per processor. -/
  link : ℕ
  /-- Complete broadcast width (including mode and all proposed counts). -/
  header : ℕ
  /-- Number of distributed literal bits copied to the dense advice region. -/
  copied : ℕ

namespace StartupArena

variable (A : StartupArena)

/-- Whole RAM input width per physical processor. -/
def stride : ℕ := 2*A.literal+(A.teams-1)*A.link
/-- The first writable address, immediately after all physical input words. -/
def frame : ℕ := A.processors*A.stride
/-- First bit word of the residue, extension and H* packet. -/
def dense : ℕ := A.frame+112
/-- Saved header from the exterior block reference scan. -/
def broadcastBase : ℕ := A.dense+A.copied
/-- First substituted pin bit. -/
def ibase : ℕ := A.broadcastBase+A.header
/-- Total width of one full pin field across the team. -/
def count : ℕ := A.processors*A.literal
/-- First saved live pin bit. -/
def hbase : ℕ := A.ibase+A.count
/-- First available scratch address for the demand directory and later stages. -/
def next : ℕ := A.hbase+A.count

/-- Actual scalar operands installed by the packet encoder. Unclaimed fields are
supplied by the subsequent native stages through the public-operand bank. -/
def operands {w d : ℕ} (u : Fin A.teams) (off : ℕ) (p : ReferencePacket w d) : PacketOperands :=
  ⟨⟨u.val,A.teams,A.processors,A.literal,A.link,d,A.ibase,A.hbase,A.dense+p.offset⟩,
    A.frame,A.header,A.broadcastBase,⟨off,A.copied,A.dense⟩,p.entry.length⟩

end StartupArena
end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionChosenStartup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput
open VPVNP BurstRAM RAMTape TeamContraction TeamContraction.ProcessorSlots
open RoutingISA RoutingISA.Pins

/-- All local addresses of a chosen reader installation. The row and column addresses
are the actual substituted and live pin arrays; totals is the real summed exponent bank. -/
structure ReaderPlacement (w : ℕ) where
  /-- Beginning of the shared gate valuation bank. -/
  valuation : ℕ
  /-- Destination of the decoded entry program. -/
  entry : ℕ
  /-- Substituted row index. -/
  row : ℕ
  /-- Copy of the actual column index. -/
  column : ℕ
  /-- Summed exponent and multiplicity bank. -/
  totals : ℕ
  /-- Ordinary and extended scalar frame base. -/
  frame : ℕ
  /-- Contiguous residue-entry, extended-frame and H* bit packet. -/
  dense : ℕ
  /-- Destination of the common broadcast read from the actual exterior blocks. -/
  broadcast : ℕ
  /-- Exact 81 runtime extended-frame fields. -/
  extension : Fin 81 → Word w

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally W pinWidth pc reg routines m g a link n e : ℕ} {Q Γ : Type} [Fintype Q]

local notation "indexWidth" => (pairedTableParameters (k+1) s + 2)*pinWidth
variable (reader : ChosenReader chart (teams+1) r multBits tally W pinWidth)
variable (P : TeamOpcode.Program pc reg 32 routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData teams r reg 32 W a) (places : Fin (teams+1) → ReaderPlacement W)
variable (fit : Fits P lib r W a teams link n e)

/-- The native packet, with source addresses taken from this particular physical team's
three pin/subtotal arrays and its reference taken from the chosen reader on the curve. -/
noncomputable def ChosenReader.packetAt (loc : ReaderPlacement W) : ReferencePacket W indexWidth :=
  reader.nativePacket loc.valuation loc.entry loc.row loc.column loc.totals loc.extension

variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
variable (bootBits geomBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)









end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionChosenArena
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput DiagonalResidueRAM
open VPVNP BurstRAM RAMTape TeamContraction TeamContraction.ProcessorSlots
open RoutingISA RoutingISA.Pins
open scoped Classical

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally W pinWidth pc reg routines m g a link n e : ℕ} {Q Γ : Type} [Fintype Q]

local notation "h" => pairedTableParameters (k+1) s
local notation "indexWidth" => (h+2)*pinWidth
variable (reader : ChosenReader chart (teams+1) r multBits tally W pinWidth)
variable (P : TeamOpcode.Program pc reg 32 routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData teams r reg 32 W a) (fit : Fits P lib r W a teams link n e)

/-- The number of physical processors carrying a non-padding packet bit is determined
before allocating any base address or choosing the contents of the extended frame. -/
noncomputable def ChosenReader.packetBitCount : ℕ :=
  W*(6+3*reader.gates+Fintype.card (Board.Physical h pinWidth tally (paid.Entry ⊕ ι))+81)+indexWidth

/-- Reader base addresses within the team arena. Valuations, decoded entry and summed
totals can be allocated beyond the startup arena by the subsequent pipeline. -/
def ReaderPlacement.inArena (A : StartupArena) (valuation entry totals : ℕ) (extension : Fin 81 → Word W) :
    ReaderPlacement W :=
  ⟨valuation,entry,A.ibase,A.hbase,totals,A.frame,A.dense,A.broadcastBase,extension⟩

variable (valuation entry totals : Fin (teams+1) → ℕ) (extension : Fin (teams+1) → Fin 81 → Word W)
variable (L : Routing.WireLayout (teams+1) r link)







variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
variable (bootBits geomBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)




end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochSewnLocality
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Epoch Cover Crossing Finset
open scoped Classical

variable {I B : Type} [Fintype I] [Fintype B] {D : ℕ} {d : ℕ}

set_option maxHeartbeats 1000000 in
/-- For a fixed locality radius, both the degree of the tile-address relation
and its reverse degree have uniform bounds at all quotient levels. Any chosen
pair of points in this radius automatically meets the membership requirement
of the sewn-profile concentration theorem. -/
theorem quotient_seed_neighbors (ρ : ℝ) :
    ∃ M : ℕ, ∀ d, ∃ near : (I → Deck (d+1)) → Finset ((I → Deck (d+1)) × B),
      (∀ o, (near o).card ≤ M * Fintype.card B) ∧
      (∀ a, (univ.filter fun o => a ∈ near o).card ≤ M) ∧
      ∀ x y : SurfaceHost I (d+1), dist x y ≤ ρ → ∀ b : B,
        (productTileName d x,b) ∈ near (productTileName d y) := by
  obtain ⟨M,hM⟩ := exists_local_deck_moves (I := I) ρ
  refine ⟨M,?_⟩
  intro d
  obtain ⟨moves,hcard,h⟩ := hM d
  refine ⟨donorNeighbors moves,fun o => (donorNeighbors_card moves o).trans
    (Nat.mul_le_mul_right _ hcard),?_,?_⟩
  · intro a
    convert! (donorNeighbors_fanOut moves a).trans hcard using 2
    ext o
    simp
  · intro x y hxy b
    obtain ⟨m,hm,he⟩ := h x y hxy
    exact mem_donorNeighbors moves hm he

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochQuotientRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CombiningStep

open Crossing Cover Epoch Finset SeedIntervals
open scoped Classical

variable {D m d : ℕ} [NeZero D] {I B : Type} [Fintype I] [Fintype B]
    {K : Type*} [Field K] {P : Type*} {bits : P → ℕ}

variable (p : Pack D P bits K) (bin : p.layout.Edge → Option ((I → Deck (d+1)) × B))
    (perm : Fin D → Equiv.Perm ((I → Deck (d+1)) × B)) (e : PaidIdentity K D m) (positive : p.layout.Edge → Bool)
    (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1))) (q : Counts e p bin perm)

theorem nearby_tiles {ρ : ℝ} :
    ∃ V : ℕ, ∀ d, ∃ near : (I → Deck (d+1)) → Finset ((I → Deck (d+1))),
      (∀ t, (near t).card ≤ V) ∧ ∀ x y : SurfaceHost I (d+1), dist x y ≤ ρ →
      productTileName d x ∈ near (productTileName d y) := by
  obtain ⟨V,hV⟩ := quotient_seed_neighbors (I := I) (B := Unit) ρ
  refine ⟨V,?_⟩
  intro d
  obtain ⟨near,hin,_,hm⟩ := hV d
  refine ⟨fun t => (near t).image Prod.fst,fun t => card_image_le.trans (by simpa using hin t),?_⟩
  exact fun x y hd => mem_image_of_mem _ (hm x y hd ())

end Shortening.CombiningStep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankHeaderCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCharges

open Crossing Crossing.Profile.Cell Shortening Shortening.CombiningStep Shortening.SeedIntervals
  Shortening.StaticRows BankCircuit Finset
open scoped Classical

theorem slice_le {R : Type*} [Fintype R] (L : BankLayout R) (r : R) (c : SliceColumn) :
    sliceRead L r c ≤ Fintype.card R * L.stride := by
  let d := L.stride
  let rank := (Fintype.equivFin R r).val
  have hr : rank + 1 ≤ Fintype.card R := (Fintype.equivFin R r).isLt
  have hroom := Nat.mul_le_mul_right d hr
  rw [Nat.add_mul,Nat.one_mul] at hroom
  have hbits : active L r ≤ d :=
    single_le_sum (f := fun u => L.copies u * L.lanes u) (fun _ _ => Nat.zero_le _) (mem_univ r)
  cases c with
  | base => change rank*d+0 ≤ Fintype.card R*d; omega
  | padBase => change rank*d+active L r ≤ Fintype.card R*d; omega
  | padWidth => change d-active L r ≤ Fintype.card R*d; omega

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
  {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

/-- The same uniform physical capacity bounds all numerical headers, including
both kinds of profile bank and all paid-site bases and multiplicities. -/
theorem header_le_of_tile_cap {T : Type*} (hm : 0 < m)
    (tile : (output e p bin perm positive first q).layout.Site → T) (prior payload : p.layout.Site → ℕ)
    (M : ℕ) (cap : ∀ t, localRecords (output e p bin perm positive first q).layout true
      (Sum.elim prior (fun _ => 0))
      (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2))
      (fun v => tile v = t) ≤ M)
    (a : A) :
    let j := blocks p.layout bin perm m a
    let h := (q a).val
    (∀ i : Header D e.count, headerWord m (fun k => k.elim j h) i ≤ bound e * M) ∧
      ∀ (i : Fin e.count) (v : (e.net i).Site) (k : PaidBox.Operand (PaidBox.arity e i v)),
        PaidBox.header (PaidBox.widths (e.net i) v) (h i) k ≤ bound e * M := by
  let j := blocks p.layout bin perm m a
  let h := (q a).val
  let B := bound e * M
  have hsite (v : TemplateSite e) : sparse e v + volume e j h v ≤ B :=
    site_le e p bin perm positive first q tile prior payload M cap a v
  have hvol (v : TemplateSite e) : volume e j h v ≤ B := (Nat.le_add_left _ _).trans (hsite v)
  have hsum : ∑ i, h i = j := profileCounts_total e _ q a
  have hterm := hvol (.inr (.inl first))
  change Fintype.card (Unit ⊕ Unit ⊕ Fin e.count) * (terminalLayout j m h).stride ≤ B at hterm
  have hj : j ≤ B := by
    apply le_trans _ hterm
    rw [terminalStride _ _ _ hsum]
    have ha : 0 < Fintype.card (Unit ⊕ Unit ⊕ Fin e.count) := Fintype.card_pos
    exact (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_left _ ha)
  refine ⟨?_, ?_⟩
  · intro i
    rcases i with (_ | i) | ⟨(u | r),c⟩
    · exact hj
    · exact ((single_le_sum (f := h) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hsum).trans hj
    · rw [origin_word]
      exact (slice_le _ _ _).trans (hvol (.inl ()))
    · rw [terminal_word _ _ _ hsum]
      exact (slice_le _ _ _).trans hterm
  · intro i v k
    have h₁ := hsite (.inr (.inr ⟨i,v⟩))
    let d := PaidBox.arity e i v
    let b := Fintype.card (PaidBox.Bundle (e.net i) v)
    change d+1+b + h i * (1+2*d) ≤ B at h₁
    apply (PaidBox.header_le _ _ k).trans
    change h i + h i*d + d ≤ B
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (h i) 2] at h₁
    omega

end Packing.BankCharges

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeHostScatterProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Visit the two endpoints of each descriptor in its public order. -/
def traversal : Code := .seq (.copy 13 0) (.whileLt 13 5 rowStep)

/-- Load the shared public frame and scatter all owned host inputs. -/
def program : Code := setup.seq traversal

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBandCircuit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PoolCircuit

open Word Shortening.SeedIntervals VPVNP.VerifierNetwork ParseBatchSort
open scoped Classical

theorem endpoint_eval {D : ℕ} (x : LocalWord D → ℕ) (b : Band D) (r : Bool) :
    (endpointExpr D b r).eval x = bandEnd (x (.inl 0)) (x (.inl 1)) (fun i => x (.inr i)) b r := by
  rcases b with _ | ⟨i,t⟩
  · cases r <;> simp [endpointExpr,bandEnd,bandCuts,WidthExpr.eval,scale_eval]
  · cases t <;> cases r <;> simp [endpointExpr,bandEnd,bandCuts,WidthExpr.eval,Op.apply,scale_eval]

theorem endpoint_fits {D w : ℕ} (x : LocalWord D → ℕ)
    (h : ∀ j, x j < 2^w) (hd : D * x (.inl 1) ≤ x (.inl 0))
    (ht : ∀ i, x (.inr i) ≤ x (.inl 1)) (b : Band D) (r : Bool) :
    (endpointExpr D b r).Fits w x := by
  let pool := x (.inl 1)
  have hscale (k : ℕ) (hk : k ≤ D) : (scaleExpr (.inl 1) k).Fits w x :=
    scale_fits w _ _ _ (h _) ((Nat.mul_le_mul_right pool hk).trans_lt (hd.trans_lt (h _)))
  rcases b with _ | ⟨i,t⟩
  · cases r
    · exact hscale D le_rfl
    · exact h _
  · have hadd : (.binary .add (scaleExpr (.inl 1) i.val) (.field (.inr i)) :
        WidthExpr (LocalWord D)).Fits w x := by
      refine ⟨hscale i.val i.isLt.le,h _,?_⟩
      simp only [Op.apply,WidthExpr.eval,scale_eval]
      calc
        i.val * pool + x (.inr i) ≤ i.val * pool + pool := Nat.add_le_add_left (ht i) _
        _ = (i.val+1) * pool := (Nat.succ_mul _ _).symm
        _ ≤ D * pool := Nat.mul_le_mul_right _ i.isLt
        _ < _ := hd.trans_lt (h _)
    cases t <;> cases r
    · exact hadd
    · exact hscale _ i.isLt
    · exact hscale _ i.isLt.le
    · exact hadd

/-- Emit both endpoints for every band of every bin. The gate cost scales linearly with
the number of bins; the geometric dimension occurs only in the fixed multiplier. -/
theorem endpoints_frame {A σ : Type*} [Fintype A] [Fintype σ] (D w : ℕ)
    (directory : Frame σ (A × LocalWord D × Fin w)) :
    ∃ f : Frame σ (A × Band D × Bool × Fin w),
      f.size ≤ directory.size + 1 + Fintype.card A * (endpointNodes D * (100*(w+1)^2)) ∧
      ∀ (x : σ → Bool) (a : A),
        let fields := fun i => value (fun j => directory.eval x (a,i,j))
        D * fields (.inl 1) ≤ fields (.inl 0) →
        (∀ d, fields (.inr d) ≤ fields (.inl 1)) →
        ∀ b r, value (fun j => f.eval x (a,b,r,j)) =
          bandEnd (fields (.inl 0)) (fields (.inl 1)) (fun i => fields (.inr i)) b r := by
  let row (i : A × (Band D × Bool)) :=
    ((endpointExpr D i.2.1 i.2.2).frame w).subst (Frame.initial (fun p => (i.1,p)))
  obtain ⟨joint,hj,he⟩ := Crossing.exists_parallelFrames row
  let names (z : A × Band D × Bool × Fin w) : Σ _ : A × (Band D × Bool), Fin w :=
    ⟨(z.1,z.2.1,z.2.2.1),z.2.2.2⟩
  refine ⟨(joint.select names).subst directory, ?_, ?_⟩
  · have hsum : (∑ i, (row i).size) ≤ Fintype.card A * (endpointNodes D * (100*(w+1)^2)) := by
      simp only [row, Frame.subst_size, Frame.initial_size,zero_add]
      calc
        _ ≤ ∑ i : A × (Band D × Bool), (endpointExpr D i.2.1 i.2.2).nodes * (100*(w+1)^2) :=
          Finset.sum_le_sum (fun i _ => (endpointExpr D i.2.1 i.2.2).frame_size w)
        _ = _ := by
          rw [Fintype.sum_prod_type]
          simp only [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,endpointNodes,mul_assoc,Nat.cast_id]
    rw [Frame.subst_size,Frame.select_size]
    omega
  · intro x a fields hd ht b r
    let z := fun i : LocalWord D × Fin w => directory.eval x (a,i)
    have hz : (fun j => (joint.select names).eval (directory.eval x) (a,b,r,j)) =
        ((endpointExpr D b r).frame w).eval z := by
      funext j
      simp only [Frame.select_eval, names,he,row,Frame.subst_eval]
      congr 1
      funext i
      simp [z]
    have hv : (fun j => ((joint.select names).subst directory).eval x (a,b,r,j)) =
        ((endpointExpr D b r).frame w).eval z := by
      simpa only [Frame.subst_eval] using hz
    rw [hv, (endpointExpr D b r).frame_value w z (endpoint_fits fields (fun i => value_lt _) hd ht b r),
      endpoint_eval]

end Packing.PoolCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBandLookup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PoolCircuit

open VPVNP.VerifierNetwork ParseBatchSort Shortening Shortening.SeedIntervals
open scoped Classical

/-- Read every field of a sparse table at the dynamic address of each query. Independent
fields share all gates of the source, including the computation of addresses and payloads. -/
theorem table_reads {A U F σ : Type*} [Fintype A] [Fintype U] [Fintype F] [Fintype σ]
    (k w : ℕ) (code : A ↪ Fin (2^k)) (field : A → F → Fin w → σ) (addr : U → Fin k → σ) :
    let n := Fintype.card A + Fintype.card U
    ∃ f : Frame σ (U × F × Fin w),
      f.size ≤ 1 + Fintype.card F * (2*(n+1)*PublicPopulation.laneCost (Nat.clog 2 n) k w) ∧
      ∀ x u a, value (x ∘ addr u) = (code a).val →
        ∀ f' j, f.eval x (u,f',j) = x (field a f' j) := by
  intro n
  let row (v : F) := PackedLookup.lookup (PackedHistogram.layout A U) code
    (fun a j => .input (field a v j)) (fun u j => .input (addr u j))
  obtain ⟨joint,hj,he⟩ := Crossing.exists_parallelFrames row
  refine ⟨joint.select (fun z => ⟨z.2.1,(z.1,z.2.2)⟩),?_,?_⟩
  · have hpad : 2^(Nat.clog 2 n) ≤ 2*(n+1) := by
      by_cases hz : n = 0
      · simp [hz]
      · exact (PackedHistogram.layout_size A U (Nat.pos_of_ne_zero hz)).le.trans (by dsimp [n]; omega)
    have hr (v : F) : (row v).size ≤ 2*(n+1)*PublicPopulation.laneCost (Nat.clog 2 n) k w := by
      refine (PackedHistogram.queries_size _ _ _ _ 3 (by decide)
        (fun _ _ => by change 1 ≤ 3; decide)
        (fun _ _ => by change 1 ≤ 3; decide)
        (fun _ _ => by change 1 ≤ 3; decide)).trans ?_
      exact Nat.mul_le_mul_right _ hpad
    rw [Frame.select_size]
    apply hj.trans (Nat.add_le_add_left _ 1)
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun v _ => hr v)
  · intro x u a hu v j
    rw [Frame.select_eval,he]
    exact PackedLookup.lookup_bits (PackedHistogram.layout A U) code
      (fun a j => .input (field a v j)) (fun u j => .input (addr u j)) x u a hu j

/-- A single deterministic Boolean DAG returns the geometric allocator's cut endpoints
at the reserved slot of each charged cable. Both its bin and its pool widths are dynamic. -/
theorem scatter_frames (D m : ℕ) [NeZero D] (hm : 0 < m) :
    ∃ C e : ℕ, ∀ (k w : ℕ) {A : Type} {U σ : Type*} [Fintype A] [Fintype U] [Fintype σ]
      (p : PublicPopulation.Pins U σ k w) (code : A ↪ Fin (2^k)) (perm : Fin D → Equiv.Perm A),
      ∃ f : Frame σ (U × (Band D × Bool) × Fin w),
        f.size ≤ scatterCost (Fintype.card A) (Fintype.card U) D C e k w ∧
        ∀ {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits) (bin : N.Edge → Option A)
          (slot : N.Edge ↪ U) (x : σ → Bool),
          PublicPopulation.Represents p N bin slot code x → (∀ a, count N bin a < 2^w) →
          ∀ c a, bin c = some a → ∀ b r, value (fun j => f.eval x (slot c,(b,r),j)) =
            bandEnd (count N bin a) (count N bin a / D) (take N bin perm m a) b r := by
  obtain ⟨C,e,ds⟩ := directory_frames D m hm
  refine ⟨C,e,fun k w A U σ _ _ _ p code perm => ?_⟩
  obtain ⟨dir,hd,ed⟩ := ds w perm
  let pop := PublicPopulation.frame p code
  let directory := dir.subst pop
  obtain ⟨ends,hs,es⟩ := endpoints_frame D w directory
  let retained := Crossing.parallelFrame (Frame.initial (id : σ → σ)) ends
  let pos := fun (a : A) (f : Band D × Bool) (j : Fin w) =>
    (Sum.inr (a,f.1,f.2,j) : σ ⊕ (A × Band D × Bool × Fin w))
  let addr := fun u j => (Sum.inl (p.key u j) : σ ⊕ (A × Band D × Bool × Fin w))
  obtain ⟨reads, hr, er⟩ := table_reads k w code pos addr
  refine ⟨reads.subst retained,?_,?_⟩
  · rw [Frame.subst_size]
    simp only [retained,Crossing.parallelFrame_size,Frame.initial_size,zero_add]
    have hp := PublicPopulation.frame_size p code
    simp only [directory,Frame.subst_size,pop] at hs
    dsimp only [scatterCost]
    dsimp only at hr hp
    rw [Nat.add_comm (Fintype.card U) (Fintype.card A)] at hp
    omega
  · intro P bits N bin slot x hx fit c a hc b r
    have ep := PublicPopulation.frame_count p N bin slot code x hx fit
    have hdir (a : A) (j : LocalWord D) :
        value (fun i => directory.eval x (a,j,i)) = localWord N bin perm m a j := by
      simp only [directory,Frame.subst_eval]
      exact ed N bin (pop.eval x) ep a j
    let fld := fun j : LocalWord D => value (fun i => directory.eval x (a,j,i))
    have hpool : D*fld (.inl 1) ≤ fld (.inl 0) := by
      simpa only [fld,hdir,localWord,Sum.elim_inl,Matrix.cons_val_zero,Matrix.cons_val_one,
        Nat.mul_comm D] using Nat.div_mul_le_self (count N bin a) D
    have htake : ∀ d : Fin D, fld (.inr d) ≤ fld (.inl 1) := by
      intro d
      simpa [fld,hdir,localWord] using take_le N bin perm m a d
    have haddr : value (retained.eval x ∘ addr (slot c)) = (code a).val := by
      have heq : retained.eval x ∘ addr (slot c) = x ∘ p.key (slot c) := by
        funext j
        simp [retained,addr,Function.comp_apply]
      rw [heq]
      exact hx.address c a hc
    have hre : (fun j => (reads.subst retained).eval x (slot c,(b,r),j)) =
        fun j => ends.eval x (a,b,r,j) := by
      funext j
      rw [Frame.subst_eval, er _ _ _ haddr]
      simp [retained,pos]
    rw [hre]
    simpa [hdir,localWord] using es x a hpool htake b r

end Packing.PoolCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteDiagonalUnitTraceHeader
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM TeamContraction RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped Classical

/-- The chronological startup, shared-header read and branch selection of one team. -/
def dispatchTable (boot eval : Code) : Code := .seq boot (.seq readBroadcast (select eval))

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {boot eval : Code}

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end


