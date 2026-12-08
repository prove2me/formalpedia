-- Prove2me | Definitions.hex_0a.hex_e8.Def_BorderRealization433D01
-- name    : BorderRealization433D01
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T20:18:12.664965+00:00
-- url     : https://prove2.me/theorems/0ae84a55-cec3-5808-9560-8774e8ec151d
-- title:
--   Local tallies and scalar substitutions for a sewn tape
-- statement:
--   The local tally records parameter uses and gadget counts on each team. The accompanying definitions specify scalar substitutions, shared words, zero padding and how to join edge assignments on a cut of the network. Adapted from OpenAI under Apache 2.0 for Lean 4.33.1.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/DiagonalPowerWords.lean

import Mathlib
import Definitions.hex_e8.hex_41.Def_BorderRealization433D01Part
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
-- OAI.Computability.BorderVNP.CubeISAOwnedPacketFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM DiagonalResidueRAM

/-- The native filter is unsigned and never assigns either routed source cursor. -/
theorem packetFilter_frame (n : ℕ) :
    (packetFilter n).unsigned = true ∧ (packetFilter n).keeps 36 = true ∧ (packetFilter n).keeps 37 = true := by
  induction n with
  | zero => decide
  | succ n ih =>
    change (true && ((packetFilter n).unsigned && true)) = true ∧
      (true && ((packetFilter n).keeps 36 && true)) = true ∧ (true && ((packetFilter n).keeps 37 && true)) = true
    simpa only [Bool.true_and,Bool.and_true] using ih

/-- A complete packet candidate contributes no private bits or signs and
retains the two shared stream cursors. -/
theorem packetCandidate_frame (n : ℕ) :
    (packetCandidate n).unsigned = true ∧ (packetCandidate n).keeps 36 = true ∧
      (packetCandidate n).keeps 37 = true := by
  change (true && (packetFilter n).unsigned) = true ∧
    (true && (packetFilter n).keeps 36) = true ∧ (true && (packetFilter n).keeps 37) = true
  simpa only [Bool.true_and] using packetFilter_frame n

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedSingleFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

/-- Even an unsuccessful label trial consumes no private choices and preserves both routed
stream cursors. The validity scan only examines the other-coordinate digits. -/
theorem singleCandidate_frame (n : ℕ) :
    (singleCandidate n).unsigned = true ∧ (singleCandidate n).keeps 36 = true ∧
      (singleCandidate n).keeps 37 = true := by
  induction n with
  | zero => decide
  | succ n ih => exact ih

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyRAMBroadcast
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM VPVNP.TapeWord

variable {w b R d : ℕ}

theorem encoded_field (a : Fin R → Fin d → ℕ) (b : ℕ) (i : Fin R) (j : Fin d) :
    (broadcast b a)[(finProdFinEquiv (i,j)).val]?.getD [] = wordBits (word b (a i j)) := by
  let k := finProdFinEquiv (i,j)
  have hh : k.val < (broadcast b a).length := by simp [broadcast]
  change (broadcast b a)[k.val]?.getD [] = _
  rw [List.getElem?_eq_getElem hh]
  simp only [Option.getD_some,broadcast,List.getElem_ofFn]
  have he : (k.divNat,k.modNat) = (i,j) := finProdFinEquiv.symm_apply_apply _
  exact congrArg (fun p => wordBits (word b (a p.1 p.2))) he

theorem force_field (a : Fin R → Fin d → ℕ) (hb : b ≤ w)
    (hfit : ∀ i j, a i j < 2^b) (xs : List (List Bool)) (hlen : xs.length = R*d)
    (hw : ∀ z ∈ xs, z.length = b)
    (hclaim : ∀ i j, fieldWord w xs i j = word w (a i j)) :
    xs = broadcast b a := by
  apply List.ext_getElem (by simpa [broadcast] using hlen)
  intro k h1 h2
  let l : Fin (R*d) := ⟨k,hlen ▸ h1⟩
  let i := l.divNat
  let j := l.modNat
  have hp : (finProdFinEquiv (i,j)).val = k :=
    congrArg Fin.val (finProdFinEquiv.apply_symm_apply l)
  have hb' : xs[k].length = b := hw _ (List.getElem_mem h1)
  have hcap : 2^b ≤ 2^w := Nat.pow_le_pow_right (by decide) hb
  have hv := value_lt xs[k]
  rw [hb'] at hv
  have hword := hclaim i j
  rw [fieldWord,hp,List.getElem?_eq_getElem h1,Option.getD_some] at hword
  have hval := congrArg Fin.val hword
  rw [word_val _ _ (hv.trans_le hcap),word_val _ _ ((hfit i j).trans_le hcap)] at hval
  have hdest := encoded_field a b i j
  rw [hp,List.getElem?_eq_getElem h2,Option.getD_some] at hdest
  rw [hdest]
  apply eq_of_length_value
  · simpa using hb'
  · rwa [value_wordBits,word_val _ _ (hfit i j)]

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyPacketDigits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Tally

open Crossing VPVNP.MotifBase VPVNP.RAMSerialization

variable {n b h K s D : ℕ}

/-- The particular row supplied by the external words and shared incident edge assignments
of an individual packet. -/
def packetRow (D b s : ℕ) (u : Selector n K h) (v : Vertex (n+1))
    (y : (i : {e : (packetNetwork D b s u).Edge //
      (packetNetwork D b s u).src e = v ∨ (packetNetwork D b s u).dst e = v}) →
        Fin ((packetNetwork D b s u).width i.val) → Bool)
    (x : {p : Ends n // (packetNetwork D b s u).attach p = v} → Fin (h*b) → Bool) :
    Row (b := b) (s := s) u v :=
  (⟨fun e hv => (wordBits _).symm (x ⟨(e,false),hv.symm⟩),
    fun e hv => (wordBits _).symm (x ⟨(e,true),hv.symm⟩)⟩,
   ⟨fun e hv => (wordBits _).symm (y ⟨e,Or.inl hv.symm⟩),
    fun e hv => (wordBits _).symm (y ⟨e,Or.inr hv.symm⟩)⟩)

end Cube.Tally

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeNumbering
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing
open scoped BigOperators Classical

variable {Team Param Gadget Team' Param' Gadget' : Type*}

/-- Number a passing pair of counter vectors. Failed local assignments keep
their rejection tag, even if the passing pair of counters would be zero. -/
noncomputable def numberEntry (param : Param ≃ Param') (scalar : Gadget ≃ Gadget') :
    Entry Param Gadget → Entry Param' Gadget' :=
  WithZero.recZeroCoe 0 fun z => passed (z.toAdd.1.mapDomain param) (z.toAdd.2.mapDomain scalar)

theorem counters_numberEntry (param : Param ≃ Param') (scalar : Gadget ≃ Gadget') (z : Entry Param Gadget) :
    counters (numberEntry param scalar z) =
      ((counters z).1.mapDomain param,(counters z).2.mapDomain scalar) := by
  induction z using WithZero.recZeroCoe with
  | zero => simp [numberEntry,counters]; rfl
  | coe z => rfl

theorem numberEntry_gadget (param : Param ≃ Param') (scalar : Gadget ≃ Gadget') (g : Gadget) :
    numberEntry param scalar (gadget g) = gadget (scalar g) := by
  change passed (Finsupp.mapDomain param 0) (Finsupp.mapDomain scalar (Finsupp.single g 1)) = _
  rw [Finsupp.mapDomain_zero,Finsupp.mapDomain_single]
  rfl

variable {D b : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}

/-- Original batch, grammar-label and binary-place numbering for the true
power occurrence. Its binary place is the one used by the native reader. -/
def numberSlot (team : Team ≃ Team') (param : Param ≃ Param') :
    PowerSlot Team Param b ≃ PowerSlot Team' Param' b :=
  team.prodCongr (param.prodCongr (Equiv.refl (Fin b)))

/-- Apply the grammar and scalar numberings independently to each stored site entry. -/
noncomputable def numberTables (param : Param ≃ Param') (scalar : Gadget ≃ Gadget')
    (tags : N.Tables (Entry Param Gadget)) : N.Tables (Entry Param' Gadget') :=
  fun v e x => numberEntry param scalar (tags v e x)

namespace PowerWords

variable [Fintype Team] [Fintype Team'] [Fintype Param] [Fintype Param']
    {tags : N.Tables (Entry Param Gadget)}
    (words : PowerWords Team Param Gadget b N tags)
    (team : Team ≃ Team') (param : Param ≃ Param') (scalar : Gadget ≃ Gadget')

/-- Read exactly the same original bits and hosting sites after replacing
their external names by the finite integers used by the team RAM. -/
noncomputable def number : PowerWords Team' Param' Gadget' b N (numberTables param scalar tags) where
  site j := words.site ((numberSlot team param).symm j)
  selected v e x j := words.selected v e x ((numberSlot team param).symm j)
  located v e x j := words.located v e x _
  exact v e x := by
    change (counters (numberEntry param scalar (tags v e x))).1 = _
    rw [counters_numberEntry,words.exact,Finsupp.mapDomain_finsetSum]
    apply Fintype.sum_equiv (numberSlot team param)
    intro j
    rw [Equiv.symm_apply_apply]
    simp [slotPower,numberSlot]

end PowerWords
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyRAMAllocatedRun
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyScatter
open DiagonalTallyMaterialize (Operand digitRefsAt supplied)

/-- Exact read footprint of the delivered sparse operand descriptors. -/
def operandReads (p : ℕ) (os : List Operand) (q : ℕ) : Prop :=
  match os with
  | [] => False
  | o::tail => (p≤q ∧ q<p+5) ∨ q=o.offsetAddr ∨ q=o.placeAddr ∨
    (o.digitsAddr≤q ∧ q<o.digitsAddr+o.digits.length) ∨ (∃ r∈o.digits,r.1=q) ∨ operandReads (p+5) tail q

/-- These are precisely the physical words updated by the allocator. -/
def outsidePointers (d q : ℕ) : Prop := q≠d+32 ∧ q≠d+37 ∧ q≠d+41 ∧ q≠d+42 ∧ q≠d+43

variable {w : ℕ}

theorem refs_unchanged (m m' : Memory w) (p : ℕ) (ds : List (ℕ × Bool))
    (h : digitRefsAt m p ds) (he : ∀ q, (p≤q ∧ q<p+ds.length) ∨ (∃ r∈ds,r.1=q) → m' q=m q) :
    digitRefsAt m' p ds := by
  induction ds generalizing p with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨q,b⟩ := d
    refine ⟨(congrArg Fin.val (he p (.inl ⟨le_rfl,by simp⟩))).trans h.1,
      (congrArg Fin.val (he q (.inr ⟨(q,b),List.mem_cons_self,rfl⟩))).trans h.2.1,
      ih _ h.2.2 ?_⟩
    intro i hi
    rcases hi with hi | ⟨r,hr,rr⟩
    · apply he _ (.inl ⟨by omega,?_⟩); simp; omega
    · exact he _ (.inr ⟨r,.tail _ hr,rr⟩)

theorem supplied_unchanged (m m' : Memory w) (p limit : ℕ) (os : List Operand)
    (hs : supplied m limit p os) (he : ∀ q, operandReads p os q → m' q=m q) :
    supplied m' limit p os := by
  induction os generalizing p with
  | nil => trivial
  | cons o os ih =>
    obtain ⟨hptr,before,⟨a,b,c,d,e,f,g,r⟩,fit,tail⟩ := hs
    have hq (j : ℕ) (hj : j<5) : (m' (p+j)).val=(m (p+j)).val :=
      congrArg Fin.val (he _ (.inl ⟨by omega,by omega⟩))
    have hOff := congrArg Fin.val (he _ (.inr (.inl rfl)))
    have hPlace := congrArg Fin.val (he _ (.inr (.inr (.inl rfl))))
    refine ⟨hptr,before,⟨?_,(hq 1 (by decide)).trans b,hOff.trans c,
      (hq 2 (by decide)).trans d,(hq 3 (by decide)).trans e,(hq 4 (by decide)).trans f,hPlace.trans g,
      refs_unchanged m m' o.digitsAddr o.digits r ?_⟩,fit,ih (p+5) tail ?_⟩
    · simpa using (hq 0 (by decide)).trans a
    · intro q h
      apply he _ (.inr (.inr (.inr ?_)))
      exact h.elim Or.inl (fun z => .inr (.inl z))
    · intro q h
      exact he _ (.inr (.inr (.inr (.inr (.inr h)))))

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewPortReads
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open TeamContraction ParseBatch

variable {R r t d link inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
  (team : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (j : Fin r)

theorem lookup (i : Fin (Prewire.publicWidth G)) :
    some (Prewire.publicBits G team pin ext (j,i)) =
      (((G.program ++ List.ofFn (G.literal team j)) ++
        List.ofFn (fun off : Fin (R*link) =>
          let kb := finProdFinEquiv.symm off
          ext (Layout.blockOf team (team.succAbove kb.1) (team.ne_succAbove kb.1), j, kb.2))) ++
        List.ofFn (fun a : Fin (G.program.length+t) => liveBit team pin (finProdFinEquiv (j,a)).val))[i.val]? := by
  let fields := G.processorFields team pin ext 0 0 0
  have hi : i.val < (fields.row j).length := by
    rw [fields.row_length j]
    simpa [Prewire.publicWidth, Wiring.pinLayout, RoutingISA.Pins.Layout.stride,
      RoutingISA.Pins.Layout.offset, two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using i.isLt
  change some ((fields.row j)[i.val]'hi) = _
  rw [← List.getElem?_eq_getElem hi]
  apply congrArg (fun l : List Bool => l[i.val]?)
  change (((G.program ++ List.ofFn (G.literal team j)) ++
    (Layout.exteriorRows team j (assignments ext (fun _ (_ : Edge) => false))).flatten) ++ _) = _
  rw [Layout.flatten_exteriorRows team j _ pin]
  rfl

/-- The first field reads a bit of the processor's program followed by its literal tail. -/
theorem publicBits_literal (a : Fin (G.program.length+t)) :
    Prewire.publicBits G team pin ext (j, ⟨a.val, by
      unfold Prewire.publicWidth
      have := a.isLt
      omega⟩) =
      (G.program ++ List.ofFn (G.literal team j))[a.val]'(by simp) := by
  apply Option.some.inj
  rw [lookup]
  rw [List.getElem?_append_left (by simp only [List.length_append, List.length_ofFn]; omega),
    List.getElem?_append_left (by simp), List.getElem?_eq_getElem (by simp)]

theorem exterior_lt (k : Fin R) (b : Fin link) : k.val*link+b.val < R*link := by
  simpa [finProdFinEquiv_apply_val, Nat.add_comm, Nat.mul_comm] using (finProdFinEquiv (k,b)).isLt

/-- A partner field reads the common exterior wire of the two teams at the same
processor and the same within-link bit. -/
theorem publicBits_exterior (k : Fin R) (b : Fin link) :
    Prewire.publicBits G team pin ext (j, ⟨G.program.length+t+(k.val*link+b.val), by
      unfold Prewire.publicWidth
      have := exterior_lt k b
      omega⟩) =
      ext (Layout.blockOf team (team.succAbove k) (team.ne_succAbove k), j, b) := by
  have hk := exterior_lt k b
  have pos : (finProdFinEquiv (k,b)).val = k.val*link+b.val := by
    simp only [finProdFinEquiv_apply_val]
    ac_rfl
  apply Option.some.inj
  rw [lookup, List.getElem?_append_left (by simp only [List.length_append, List.length_ofFn]; omega),
    List.getElem?_append_right (by simp only [List.length_append, List.length_ofFn]; omega)]
  simp only [List.length_append, List.length_ofFn, Nat.add_sub_cancel_left]
  rw [← pos, List.getElem?_eq_getElem (by
    simp only [List.length_ofFn]
    exact (finProdFinEquiv (k,b)).isLt), List.getElem_ofFn]
  simp only [Fin.eta, Equiv.symm_apply_apply]

/-- The final field reads the flat live-pin coordinate for this processor. -/
theorem publicBits_pin (a : Fin (G.program.length+t)) :
    Prewire.publicBits G team pin ext (j, ⟨G.program.length+t+R*link+a.val, by
      unfold Prewire.publicWidth
      have := a.isLt
      omega⟩) =
      liveBit team pin (finProdFinEquiv (j,a)).val := by
  apply Option.some.inj
  rw [lookup, List.getElem?_append_right (by simp only [List.length_append, List.length_ofFn]; omega)]
  simp only [List.length_append, List.length_ofFn, Nat.add_sub_cancel_left]
  rw [List.getElem?_eq_getElem (by simp), List.getElem_ofFn]

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalFreeGroups
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Packing.Directory Function

variable {R r w link V g : ℕ}

/-- Fill only the addressed free coordinates. The exterior and trailing padding lanes
retain their chosen initial values. -/
noncomputable def fillFree (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (input : FreePort R r w → Bool) (unused : (Σ _ : FreeBlock R V, Fin g) → Bool) :
    Crossing.Ports (fun _ : FreeBlock R V => g) :=
  fun a j => Function.extend (freeLane hg room) input unused ⟨a,j⟩

/-- Restricting the grouped words recovers every individual literal and pin bit. -/
theorem fillFree_read (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (input : FreePort R r w → Bool) (unused : (Σ _ : FreeBlock R V, Fin g) → Bool) (p : FreePort R r w) :
    let a := freeLane hg room p
    fillFree hg room input unused a.1 a.2 = input p :=
  (freeLane hg room).injective.extend_apply ..

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchQueries
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP VPVNP.ParseGrammar VPVNP.VerifierNetwork
open ParseBatch ParseBatchTrees
open scoped Classical

/-- In the universal table for size `s`, the tensor entry at a bit address is
precisely the coefficient of the monomial selecting one variable from each pair. -/
theorem universal_table_query (k s : ℕ) (x : Fin (k+1) → Bool) :
    ParseTable.table (Fin (k+1) × Bool) k s
      ⟨pairedExponent x, by simp [pairedExponent, Finsupp.degree_single]⟩ =
        labelQuery (Fin.last k) (0 : ParseTable.State (Fin (k+1) × Bool) s) x := rfl

end ParseBatchVerifier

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

/-- Each selected unary copy has one reference; each count has a full bit field. -/
def Frame.nrefs (f : Frame) : Kind → ℕ
  | .count => f.gadgets*f.width
  | .unary => f.marked*f.copies

/-- Number of five-word descriptors actually appended. -/
def Frame.nrows (f : Frame) : Kind → ℕ
  | .count => f.gadgets
  | .unary => f.marked*f.copies

/-- Sufficient physical word headroom for this block's dynamic cursors and indirect addresses. -/
structure Frame.Fits (f : Frame) (k : Kind) (w : ℕ) : Prop where
  /-- The small immediate five fits. -/
  small : 5<2^w
  /-- Last decoded triple and its end sentinel fit. -/
  sideEnd : f.side+1+3*f.marked<2^w
  /-- The entire external report interval fits. -/
  externalEnd : f.external+f.nrefs k<2^w
  /-- The reference array fits. -/
  refsEnd : f.refs+f.nrefs k<2^w
  /-- The descriptor array fits. -/
  descEnd : f.descriptors+5*f.nrows k<2^w
  /-- All gadget coordinates fit. -/
  coordinateEnd : f.parameters+f.gadgets<2^w
  /-- The final operand count fits. -/
  countEnd : f.prior+f.nrows k<2^w

/-- The five ordinary descriptor fields at the given flattened index. -/
def Frame.field (f : Frame) (k : Kind) (i : ℕ) : ℕ :=
  let g := i/5
  let j := i%5
  match k with
  | .unary =>
    let p := f.side+3*(g/f.copies)+1
    if j=0 then 0 else if j=1 then p else if j=2 then f.refs+g
    else if j=3 then f.refs+g+1 else p+1
  | .count =>
    let a := f.refs+g*f.width
    if j=0 then f.parameters+g else if j=1 then f.zeroAddr else if j=2 then a
    else if j=3 then a+f.width else f.zeroAddr

end DiagonalTallyOperandArray

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellFragments
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape

attribute [instance] Fragment.finite Fragment.decEq

namespace Fragment

variable {K L : Type} [DecidableEq K] [DecidableEq L]

/-- Exposing all ports incurs no instructions. -/
theorem runs_plain {f : FiniteRoutine K} {t : ℕ} {s u : Stacks K} (h : f.Runs t s u) :
    (plain f).Runs t s u := by
  apply f.runs_onPorts_framed Sum.inl_injective h (fun _ => rfl) (fun _ => rfl)
  intro p hp
  cases p with
  | inl k => exact (hp k rfl).elim
  | inr e => exact e.elim

/-- Running a mounted fragment leaves every caller port outside its image unchanged. -/
theorem runs_mount (r : Fragment K) {ports : K → L} (hp : Function.Injective ports)
    {t : ℕ} {s u : Stacks K} {a b : Stacks L} (h : r.Runs t s u)
    (hin : ∀ k, a (ports k) = s k) (hout : ∀ k, b (ports k) = u k)
    (hother : ∀ l, (∀ k, ports k ≠ l) → b l = a l) : (r.mount ports).Runs t a b := by
  apply r.body.runs_onPorts_framed (Sum.map_injective.mpr ⟨hp, Function.injective_id⟩) h
  · intro p; cases p with | inl k => exact hin k | inr j => rfl
  · intro p; cases p with | inl k => exact hout k | inr j => rfl
  · intro p hn
    cases p with
    | inl l => exact hother l (fun k hk => hn (.inl k) (congrArg Sum.inl hk))
    | inr j => rfl

/-- Calls can be linked without moving or copying their common registers. -/
theorem runs_seq (a b : Fragment K) {s u v : Stacks K} {t₁ t₂ : ℕ}
    (ha : a.Runs t₁ s u) (hb : b.Runs t₂ u v) : (seq a b).Runs (t₁+t₂) s v := by
  apply FiniteRoutine.Runs.followedBy (t := (seq a b).bank u)
  · apply a.body.runs_onPorts_framed (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩) ha
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · intro i hn; cases i with | inl k => exact (hn (.inl k) rfl).elim | inr j => rfl
  · apply b.body.runs_onPorts_framed (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inr_injective⟩) hb
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · intro i hn; cases i with | inl k => exact (hn (.inl k) rfl).elim | inr j => rfl

end Fragment

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellFragmentControl
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Fragment

open VPVNP.RAMTape

variable {K T : Type} [DecidableEq K] [DecidableEq T] [Fintype T]

/-- Clean auxiliary registers on both ends of a call permit hiding them from its caller. -/
theorem runs_hide {r : Fragment (K ⊕ T)} {t : ℕ} {s u : Stacks K}
    (h : r.Runs t (Sum.elim s (fun _ => [])) (Sum.elim u (fun _ => []))) :
    r.hide.Runs t s u := by
  apply r.body.runs_onPorts_framed (Equiv.sumAssoc ..).injective h
  · rintro ((k|j)|z) <;> rfl
  · rintro ((k|j)|z) <;> rfl
  · intro p hp; exact (hp ((Equiv.sumAssoc ..).symm p) ((Equiv.sumAssoc ..).apply_symm_apply p)).elim

theorem bank_pop (r : Fragment K) (s : Stacks K) (k : K) (v : List Bool) :
    Function.update (r.bank s) (.inl k) v = r.bank (Function.update s k v) := by
  funext i
  rcases i with l | z
  · by_cases h : l = k <;> simp [bank, h]
  · simp [bank]

/-- A zero tag selects only the low branch, preserving the caller's other registers. -/
theorem runs_select_false {k : K} {lo hi : Fragment K} {s u : Stacks K} {v : List Bool} {t : ℕ}
    (hs : s k = false :: v) (h : lo.Runs t (Function.update s k v) u) :
    (select k lo hi).Runs (t+1) s u := by
  apply Routine.runs_popCase_false (s := (select k lo hi).bank s) (tail := v) (Sum.inl k : K ⊕ (lo.Scratch ⊕ hi.Scratch)) _ _ _
    (show (select k lo hi).bank s (Sum.inl k) = _ from hs)
  erw [bank_pop (select k lo hi) s k v]
  apply lo.body.runs_onPorts_framed (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩) h
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i hn; cases i with | inl j => exact (hn (.inl j) rfl).elim | inr _ => rfl

/-- A one tag selects only the high branch. -/
theorem runs_select_true {k : K} {lo hi : Fragment K} {s u : Stacks K} {v : List Bool} {t : ℕ}
    (hs : s k = true :: v) (h : hi.Runs t (Function.update s k v) u) :
    (select k lo hi).Runs (t+1) s u := by
  apply Routine.runs_popCase_true (s := (select k lo hi).bank s) (tail := v) (Sum.inl k : K ⊕ (lo.Scratch ⊕ hi.Scratch)) _ _ _
    (show (select k lo hi).bank s (Sum.inl k) = _ from hs)
  erw [bank_pop (select k lo hi) s k v]
  apply hi.body.runs_onPorts_framed (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inr_injective⟩) h
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i hn; cases i with | inl j => exact (hn (.inl j) rfl).elim | inr _ => rfl

/-- An exhausted input has one terminating pop. -/
theorem each_empty (k : K) (r : Fragment K) (s : Stacks K) (hs : s k = []) :
    (each k r).Runs 1 s s :=
  Routine.Runs.popLoop_empty (s := r.bank s) (Sum.inl k : K ⊕ r.Scratch) (fun _ => true) (Routine.halt false) r.body.body
    (show r.bank s (Sum.inl k) = _ from hs)

/-- The next marked iteration costs exactly one additional pop. -/
theorem each_cons {k : K} {r : Fragment K} {s u v : Stacks K} {rest : List Bool} {t d : ℕ}
    (hs : s k = true :: rest) (hr : r.Runs t (Function.update s k rest) u)
    (hnext : (each k r).Runs d u v) : (each k r).Runs (1+t+d) s v := by
  apply Routine.Runs.popLoop_true_continue (s := r.bank s) (mid := r.bank u) (Sum.inl k : K ⊕ r.Scratch) (fun _ => true) (Routine.halt false) r.body.body
    (show r.bank s (Sum.inl k) = true :: rest from hs) rfl _ hnext
  erw [bank_pop r s k rest]
  exact hr

end CellMacro.Generator.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellFragmentWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Fragment

open VPVNP.RAMTape RationalHitting.StackLanguage

variable {K : Type} [DecidableEq K]

theorem bank_set (r : Fragment K) (s : Stacks K) (k : K) (xs : List Bool) :
    Function.update (r.bank s) (.inl k) xs = r.bank (Function.update s k xs) := by
  funext i
  cases i with
  | inl j => by_cases h : j = k <;> simp [bank, h]
  | inr j => simp [bank]

theorem bank_temp (r : Fragment K) (s : Stacks K) (k : r.Scratch) :
    Function.update (r.bank s) (.inr k) [] = r.bank s := Function.update_eq_self (.inr k) (r.bank s)

/-- A copy reads the source once and clears any preceding destination value. -/
theorem copyWord_run {src dst : K} (hd : src ≠ dst) (s : Stacks K) :
    ∃ t ≤ 2*(7*(s src).length+2*(s dst).length+7),
      (copyWord src dst).Runs t s (Function.update s dst (s src)) := by
  let r := copyWord src dst
  have h := eval_copy (a := Sum.inl src) (b := Sum.inl dst) (tmp := Sum.inr ())
    (by simpa) (by simp) (by simp) (r.bank s)
  obtain ⟨t,ht,hr⟩ := Structured.run h
  erw [bank_set r s dst (s src), bank_temp r _ ()] at hr
  exact ⟨t, ht, hr⟩

/-- Framing one input field uses six source scans plus fixed control overhead. -/
theorem prepend_run {src dst : K} (hd : src ≠ dst) (s : Stacks K) :
    ∃ t ≤ 2*(6*(s src).length+5), (prepend src dst).Runs t s
      (Function.update (Function.update s src []) dst (codeWord (s src) ++ s dst)) := by
  let r := prepend src dst
  have h := eval_prependRecord (a := Sum.inl src) (b := Sum.inl dst) (tmp := Sum.inr ())
    (by simpa) (by simp) (by simp) (r.bank s) rfl
  obtain ⟨t,ht,hr⟩ := Structured.run h
  erw [bank_set r s src [], bank_set r _ dst (codeWord (s src) ++ s dst)] at hr
  exact ⟨t,ht,hr⟩

/-- Extraction costs depend on the extracted word; subsequent records are never scanned. -/
theorem split_run {src dst : K} (hd : src ≠ dst) (s : Stacks K) (x rest : List Bool)
    (hs : s src = codeWord x ++ rest) (he : s dst = []) :
    ∃ t ≤ 2*(7*x.length+10), (split src dst).Runs t s
      (Function.update (Function.update s src rest) dst x) := by
  obtain ⟨t, ht, hr⟩ := Structured.run (eval_splitPair (K := Fin 3) (a := 1) (b := 0) (tmp := 2)
    (by decide) (by decide) (by decide) x rest)
  refine ⟨t, ht, ?_⟩
  apply (Structured.lower (splitPair (K := Fin 3) 1 0 2)).runs_onPorts_framed (ports := splitPorts src dst) (threeRegs_inj (a := (Sum.inl src : K ⊕ Unit)) (b := .inl dst) (c := .inr ()) (by simpa : Sum.inl src ≠ (Sum.inl dst : K ⊕ Unit))
    (by simp) (by simp)) hr
  · intro i
    fin_cases i
    · change s src = single (0 : Fin 3) (codeWord x ++ rest) 0
      simpa using hs
    · change s dst = single (0 : Fin 3) (codeWord x ++ rest) 1
      simpa [single] using he
    · change [] = single (0 : Fin 3) (codeWord x ++ rest) 2
      simp [single]
  · intro i
    fin_cases i
    · change Function.update (Function.update s src rest) dst x src = both (1 : Fin 3) 0 x rest 0
      simp [both, hd]
    · change Function.update (Function.update s src rest) dst x dst = both (1 : Fin 3) 0 x rest 1
      simp [both, single]
    · change [] = both (1 : Fin 3) 0 x rest 2
      simp [both, single]
  · intro j hn
    cases j with
    | inr j => rfl
    | inl j =>
      have h₁ : src ≠ j := by intro h; exact hn 0 (by simp [splitPorts, threeRegs, h])
      have h₂ : dst ≠ j := by intro h; exact hn 1 (by simp [splitPorts, threeRegs, h])
      change Function.update (Function.update s src rest) dst x j = s j
      rw [Function.update_of_ne h₂.symm, Function.update_of_ne h₁.symm]

end CellMacro.Generator.Fragment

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

/-- If all real continuations meet their remaining resource allowances, the bounded
value is the signed sum over every native return. -/
theorem boundedValue_eq_sum (c : Code) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (ticks burst clock : ℕ) (budget : ∀ z : Returns c pub mac s m, Within ticks burst clock z.val.1)
    [Fintype (Returns c pub mac s m)] :
    boundedValue c pub mac s m ticks burst clock = ∑ z : Returns c pub mac s m, pathWeight z.val.1 := by
  let := Fintype.ofFinite (BoundedReturns c pub mac s m ticks burst clock)
  let E : Returns c pub mac s m ≃ BoundedReturns c pub mac s m ticks burst clock :=
    ⟨fun z => ⟨z,budget z⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  exact (E.sum_comp (fun z => pathWeight z.val.val.1)).symm

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyCountChecked
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyOperandArray

open VPVNP.TapeWord CellSparse DiagonalTallyCellReports

theorem word_eq_value (bank : ℕ → Bool) (xs : List ℕ) :
    CellSparse.word bank xs=value (xs.map bank) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases e : bank a <;> simp [CellSparse.word,value,e,ih]

end DiagonalTallyOperandArray

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellGeneratorDepth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro.Address (depth)

/-- Arbitrarily long sequences of individually fitting records require the same
lexical-control bound. -/
theorem sequence_fitsDepth (l : List Stmt) {d h : ℕ} (hl : ∀ x ∈ l, x.FitsDepth d h) :
    (sequence l).FitsDepth d h := by
  induction l with
  | nil => trivial
  | cons x l ih => exact ⟨hl _ List.mem_cons_self, ih (fun i hi => hl _ (.tail _ hi))⟩

/-- Compiling a local Boolean expression adds no loop or conditional nesting. -/
theorem Term.emit_fitsDepth (a : Term) {d : ℕ} (ha : a.FitsAddr d) (h temp : ℕ) :
    (a.emit temp).FitsDepth d h := by
  induction a generalizing temp with
  | lit _ => trivial
  | wire v => simpa only [emit,Stmt.FitsDepth,FitsAddr,depth,zero_max] using ha
  | paramBit _ _ => exact ha
  | not a ih => exact ⟨ih ha temp,trivial,trivial⟩
  | and a b iha ihb | or a b iha ihb =>
    obtain ⟨h₁,h₂⟩ := ha
    simp only [emit,sequence,List.foldr_cons,List.foldr_nil,Stmt.FitsDepth,flip]
    simp [iha h₁, ihb h₂]

/-- Emitting a Boolean guard preserves its address bound and uses no lexical branching. -/
theorem Term.guard_fitsDepth (a : Term) {d : ℕ} (ha : a.FitsAddr d) (h : ℕ) :
    a.guard.FitsDepth d h := ⟨a.emit_fitsDepth ha h 0,trivial⟩

/-- A static list of matches is compiled at the same bounded address depth. -/
theorem Term.any_fitsAddr (l : List Term) (d : ℕ) (h : ∀ a ∈ l, a.FitsAddr d) : (Term.any l).FitsAddr d := by
  induction l with
  | nil => trivial
  | cons a l ih => exact ⟨h _ List.mem_cons_self,ih (fun x hx => h _ (.tail _ hx))⟩

namespace Prefix

/-- Prefix initialization uses one loop and one index comparison. -/
theorem initGen_fitsDepth (base cap d h : ℕ) (hd : 5 ≤ d) (hh : 2 ≤ h) : (initGen base cap).FitsDepth d h := by
  dsimp only [initGen, Stmt.FitsDepth]
  refine ⟨by omega,by simp [depth],by omega,by simp [depth]; omega,?_,?_⟩ <;>
    apply Term.guard_fitsDepth <;> simp [flagTerm,Term.FitsAddr,depth] <;> omega

/-- The per-row generator adds only a constant to the caller's symbolic address
depth, even when the row index comes from an enclosing box-copy loop. -/
theorem stepGen_fitsDepth (base cap : ℕ) (i : NatExpr) (m : Term) {d h : ℕ}
    (hi : depth i + 5 ≤ d) (hm : m.FitsAddr d) (hh : 2 ≤ h) : (stepGen base cap i m).FitsDepth d h := by
  dsimp only [stepGen, Stmt.FitsDepth]
  refine ⟨by omega,by simp [depth],by omega,by simp [depth]; omega,?_,?_⟩ <;>
    apply Term.guard_fitsDepth <;> simp [rowTest,Term.FitsAddr,flagTerm,depth,hm] <;> omega

/-- Three levels of lexical control suffice for a complete prefix table. -/
theorem generator_fitsDepth (base copies cap : ℕ) (m : NatExpr → Term) {d h : ℕ}
    (hd : 5 ≤ d) (hm : (m (.index 0)).FitsAddr d) (hh : 3 ≤ h) :
    (generator base copies cap m).FitsDepth d h :=
  ⟨initGen_fitsDepth _ _ _ _ hd (by omega),by omega,by simp [depth],
    stepGen_fitsDepth _ _ _ _ (by simpa [depth] using hd) hm (by omega)⟩

end Prefix
end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellMoveWord
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Fragment

open VPVNP.RAMTape RationalHitting.StackLanguage

variable {K : Type} [DecidableEq K]

/-- Updating one public register does not affect the private bank. -/
theorem update_left {J : Type} [DecidableEq J] (s : Stacks K) (z : Stacks J) (k : K) (w : List Bool) :
    Function.update (Sum.elim s z) (.inl k) w = Sum.elim (Function.update s k w) z := by
  funext i
  cases i with
  | inl i => by_cases hi : i = k <;> simp [hi]
  | inr i => simp

/-- Updating one private register does not affect the public bank. -/
theorem update_right {J : Type} [DecidableEq J] (s : Stacks K) (z : Stacks J) (j : J) (w : List Bool) :
    Function.update (Sum.elim s z) (.inr j) w = Sum.elim s (Function.update z j w) := by
  funext i
  cases i with
  | inl i => simp
  | inr i => by_cases hi : i = j <;> simp [hi]

/-- Both the source and the temporary register are empty on return. -/
theorem moveWord_run {src dst : K} (hd : src ≠ dst) (s : Stacks K) (hdst : s dst = []) :
    ∃ t ≤ 2*(4*(s src).length+3), (moveWord src dst).Runs t s
      (Function.update (Function.update s src []) dst (s src)) := by
  let r := moveWord src dst
  obtain ⟨t, ht, hr⟩ := Structured.run (eval_move (a := Sum.inl src) (b := Sum.inl dst)
    (tmp := Sum.inr ()) (by simpa) (by simp) (by simp) (r.bank s) hdst rfl)
  refine ⟨t, ht, ?_⟩
  erw [update_left, update_left] at hr
  exact hr

end CellMacro.Generator.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellGeneratorWire
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open CellSparse RationalHitting.StackLanguage

/-- Runtime counters change the expansion and costs, while the sparse description depends
only on the input generator. -/
theorem job_inputs (cl : Clocks) (d : ℕ) (s : Stmt) (env : List ℕ) :
    (jobs cl d s env).map Job.input = wire d s := by
  induction s generalizing env with
  | fixed o => cases o <;> rfl
  | seq a b iha ihb => simp [jobs,wire,iha,ihb]
  | _ => rfl

/-- The chronological concatenation of dynamic command outputs is the full emitted bytecode. -/
theorem job_outputs (cl : Clocks) (d : ℕ) (s : Stmt) (env : List ℕ) :
    (jobs cl d s env).flatMap Job.output = stream (s.expand env) := by
  induction s generalizing env with
  | fixed o => cases o <;> simp [jobs,readJob,fixedJob,stream,Stmt.expand,NatExpr.eval]
  | seq a b iha ihb => simp [jobs,Stmt.expand,iha,ihb,stream]
  | loop | ifEq => simp [jobs]
  | nil | read | bit => simp [jobs,readJob,Stmt.expand,stream]

end CellMacro.Generator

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

/-- Reading the leading portion of a contiguous array of actual words. -/
theorem WordsAt.left {mem : ℕ → ℕ} {a : ℕ} {xs ys : List ℕ} (h : WordsAt mem a (xs++ys)) :
    WordsAt mem a xs := by
  intro i
  simpa only [List.getElem_append_left i.isLt] using h ⟨i.val,by simp; omega⟩

/-- The remaining words begin immediately after the leading portion. -/
theorem WordsAt.right {mem : ℕ → ℕ} {a : ℕ} {xs ys : List ℕ} (h : WordsAt mem a (xs++ys)) :
    WordsAt mem (a+xs.length) ys := by
  intro i
  simpa only [Nat.add_assoc, List.getElem_append_right (by omega : xs.length ≤ xs.length+i.val),
    Nat.add_sub_cancel_left] using h ⟨xs.length+i.val, by simp⟩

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

/-- A private site string begins with its true payload length in a fixed-width word.
Its tail is zero-filled to the public description width when read by `siteString`. -/
def siteData (width : ℕ) (fs : List Factor) : List Bool :=
  List.ofFn (fun i : Fin width => (boxBody fs).length.testBit i.val) ++ boxBody fs

/-- Original private string at the width reserved by the delivery directory. -/
def siteString {description : ℕ} (width : ℕ) (fs : List Factor) (b : Fin description) : Bool :=
  ((siteData width fs)[b.val]?).getD false

end CellSparse.Packet.Source

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedStrictSide
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open Cube Cube.Scatter Physical Physical.Owned Cube.Tally VPVNP.BurstRAM DiagonalResidueRAM Owned

variable {w n d blocks b h K s : ℕ}

/-- Physical addresses and singleton bits for an incident strict row. -/
structure SideData (n d blocks b h : ℕ) where
  /-- Address of the consecutive public powers of the alphabet size. -/
  power : ℕ
  /-- Address of the installed secondary header. -/
  header : ℕ
  /-- Start of the separate ordered singleton banks. -/
  bank : ℕ
  /-- Current append position in the vertex directory. -/
  out : ℕ
  /-- Actual routed singleton values for both orientations. -/
  value : Label (n+1) d × Label (n+1) d → Fin (blocks*(h*b)) → Bool

variable (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h)

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTaggedStep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Packing PlacedStep
open scoped BigOperators Classical

variable {D b m : ℕ} {P : Type} {bits : P → ℕ} {Team Param Gadget E : Type*}
    [Fintype Team] [Fintype Param]

namespace Tracked

variable {N : Network D P bits}

/-- A conditioned public pack interpreted over its true parameter ring. -/
noncomputable def valued [CommSemiring E] (values : Gadget → E)
    (t : Tracked Team Param Gadget b N) : Pack D P bits (MvPolynomial Param E) :=
  ⟨N, fun v z x => interpret values (t.tags v z x)⟩

variable {k : ℕ} {I : Type} [Fintype I] {B : Type} [Fintype B] {l l' : ℕ}
    [Field E] [NeZero D] (e : PaidIdentity E D m) (position : e.Entry → Gadget)
    {child : Fin k → PlacedPack D P bits E I l} (step : PlacedStep m B l' child)
    (input : ∀ i, Tracked Team Param Gadget b (child i).pack.layout)

end Tracked
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalFineView
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FineView

open Crossing CellEntries
open scoped Classical BigOperators

variable {D : ℕ} {A P : Type} {width : A → ℕ} (N : Network D A width)
    (lane : P ↪ Σ a, Fin (width a))

/-- Extend a fine input to all grouped words using the specified zero padding. -/
noncomputable def extend (x : Ports (fun _ : P => 1)) : Ports width :=
  fun a i => fill lane ⟨a,i⟩ (fun p _ => x p 0)

/-- Every real lane reads precisely the width-one bit assigned to its named port. -/
theorem extend_lane (x : Ports (fun _ : P => 1)) (p : P) :
    extend lane x (lane p).1 (lane p).2 = x p 0 := by
  have h : ∃ q, lane q = lane p := ⟨p,rfl⟩
  unfold extend fill
  rw [dite_eq_left h]
  exact congrArg (fun q => x q 0) (lane.injective h.choose_spec)

/-- Each old grouped table reads only the real slots owned by its host and the
fixed false values of the unnamed lanes of its words. -/
noncomputable def tables {K : Type*} (T : N.Tables K) : (layout N lane).Tables K :=
  fun v z x => T v z fun a i => fill lane ⟨a.val,i⟩ fun p hp =>
    x ⟨p,(congrArg (fun s : Σ a, Fin (width a) => N.attach s.1) hp).trans a.property⟩ 0

variable {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {b : ℕ}

/-- Every original unary power occurrence reads its local use bit through the
same port restriction as the interpreted entry at its owner. -/
noncomputable def words {tags : N.Tables (Entry Param Gadget)}
    (w : PowerWords Team Param Gadget b N tags) :
    PowerWords Team Param Gadget b (layout N lane) (tables N lane tags) where
  site := w.site
  selected := tables N lane w.selected
  located v _ _ i h := w.located v _ _ i h
  exact v _ _ := w.exact v _ _

/-- The fine-slot presentation of a stored tagged network and all its power words. -/
noncomputable def tracked (t : Tracked Team Param Gadget b N) :
    Tracked Team Param Gadget b (layout N lane) :=
  ⟨tables N lane t.tags, words N lane t.words⟩

end Diagonal.ExternalSew.FineView

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridExternal
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped Classical
variable {D : ℕ} {P A : Type} (N : Network D P (fun _ => 1)) (width : A → ℕ)
variable (lane : P ↪ (a : A) × Fin (width a)) (owner : A → N.Site)

/-- Recover the original fine bit assignments from their specified group and lane. -/
def readExternal (x : Ports width) : Ports (fun _ : P => 1) := fun p _ => x (lane p).1 (lane p).2

/-- Exact value on all grouped external inputs. In particular, irrelevant positions
never contribute a multiplicity to the contraction. -/
theorem value_packExternal (aligned : ∀ p, owner (lane p).1 = N.attach p)
    {R : Type*} [CommSemiring R] (table : N.Tables R) (x : Ports width) :
    (N.packExternal width owner).value (N.externalTables width lane owner aligned table) x =
      N.value table (readExternal width lane x) := rfl

end Crossing.Network

namespace Diagonal.CellEntries

open Crossing
variable {D b : ℕ} {P A : Type} {N : Network D P (fun _ => 1)}
variable {Team Param Gadget : Type*} [Fintype Team] [Fintype Param]
variable (width : A → ℕ) (lane : P ↪ (a : A) × Fin (width a)) (owner : A → N.Site)
variable (aligned : ∀ p, owner (lane p).1 = N.attach p)

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSew
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening CellEntries
open scoped Classical BigOperators

variable {D : ℕ} {P Free Cable : Type} [Fintype Cable]

namespace Bundle

variable {width : Cable → ℕ} {N : Network D P (fun _ => 1)} (B : Bundle N Free Cable width)

/-- Read a free input or the indexed bit of a shared exterior cable. -/
def slotValue (x : Ports (fun _ : Free => 1)) (y : Ports width) :
    Free ⊕ (Bool × (Σ c, Fin (width c))) → Fin 1 → Bool
  | .inl f => x f
  | .inr (_,⟨c,j⟩) => fun _ => y c j

/-- Assignment to the ports of the original compressed pack. -/
def joined (x : Ports (fun _ : Free => 1)) (y : Ports width) : Ports (fun _ : P => 1) :=
  fun p => slotValue x y (B.ports.symm p)

/-- Each unchanged local table reads its original incident cables and the
appropriate stored positions in its external interval cables. -/
def tables {R : Type*} (T : N.Tables R) : B.layout.Tables R := fun v z x =>
  T v (fun e => z ⟨.inl e.val,e.property⟩) (fun p =>
    B.localSlot v z x (B.ports.symm p.val) ((congrArg N.attach (B.ports.apply_symm_apply _)).trans p.property))

theorem localSlot_shared (a : B.layout.Assignment) (x : Ports (fun _ : Free => 1))
    (v : N.Site) (s : Free ⊕ (Bool × (Σ c, Fin (width c)))) (h : N.attach (B.ports s) = v) :
    B.localSlot v (fun e => a e.val) (fun p => x p.val) s h =
      slotValue x (fun c => a (.inr c)) s := by
  rcases s with f | ⟨side,c,j⟩
  · rfl
  · cases side <;> rfl

/-- For a complete cable assignment the local table reads both exterior
occurrences from exactly the bit shared by their two stored sites. -/
theorem read {R : Type*} (T : N.Tables R) (a : B.layout.Assignment) (x : Ports (fun _ : Free => 1))
    (v : N.Site) : B.layout.read (B.tables T) a x v =
      N.read T (fun e => a (.inl e)) (B.joined x (fun c => a (.inr c))) v := by
  apply congrArg (T v (fun e => a (.inl e.val)))
  funext p
  exact B.localSlot_shared a x v (B.ports.symm p.val) _

/-- Sewing the compressed pack sums once over each external bit, for
every fixed setting of the literal and index slots. -/
theorem value {R : Type*} [CommSemiring R] (T : N.Tables R) (x : Ports (fun _ : Free => 1)) :
    B.layout.value (B.tables T) x = ∑ y : Ports width, N.value T (B.joined x y) := by
  let eqv : B.layout.Assignment ≃ Ports width × N.Assignment :=
    (Equiv.sumPiEquivProdPi (fun e : N.Edge ⊕ Cable => Fin (Sum.elim N.width width e) → Bool)).trans
      (Equiv.prodComm _ _)
  let term := fun y : Ports width × N.Assignment => ∏ v, N.read T y.2 (B.joined x y.1) v
  have hs : B.layout.value (B.tables T) x = ∑ y, term y := by
    unfold Network.value
    apply Fintype.sum_equiv eqv _ _
    intro a
    apply Finset.prod_congr rfl
    intro v _
    exact B.read T a x v
  exact hs.trans (Fintype.sum_prod_type term)

/-- The unary use bits continue to be owned by their original boxes. Each
owner's read uses the same free and paired cable positions as its tag. -/
def words {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {b : ℕ}
    {tags : N.Tables (Entry Param Gadget)} (w : PowerWords Team Param Gadget b N tags) :
    PowerWords Team Param Gadget b B.layout (B.tables tags) where
  site := w.site
  selected := B.tables w.selected
  located v _ _ i h := w.located v _ _ i h
  exact v _ _ := w.exact v _ _

/-- The actual sewn layout with all conditioned factors and unary readers. -/
def tracked {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {b : ℕ}
    (t : Tracked Team Param Gadget b N) : Tracked Team Param Gadget b B.layout :=
  ⟨B.tables t.tags,B.words t.words⟩

end Bundle
end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallySidecar
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TallySidecar

open VPVNP.BurstRAM VPVNP.TapeWord DiagonalResidueRAM

/-- The three fixed-width metadata words for one original position. -/
def Position.fields (x : Position) : List ℕ := [x.parameter,x.place,x.stagedReportRel]

/-- The initial count is followed by the fixed three-word rows in source order. -/
def fields (ps : List Position) : List ℕ := ps.length :: ps.flatMap Position.fields

/-- Fixed-width least-significant-first words in the delivered string. -/
def words (H : ℕ) (ps : List Position) : List (List Bool) :=
  (fields ps).map fun k => wordBits (word H k)

/-- The literal sidecar that is placed after the common body reservation. -/
def bits (H : ℕ) (ps : List Position) : List Bool := (words H ps).flatten

/-- All fields fit in the declared site-word width. -/
def Fits (H : ℕ) (ps : List Position) : Prop := ∀ k∈fields ps, k<2^H

/-- Each stored metadata word decodes to exactly the original number. -/
theorem words_values (H : ℕ) (ps : List Position) (hf : Fits H ps) :
    (words H ps).map value = fields ps := by
  rw [words,List.map_map]
  apply List.map_congr_left (g := id) (l := fields ps) (by
    intro k hk
    simp [value_wordBits,word_val _ _ (hf k hk)]) |>.trans
  exact List.map_id _

end TallySidecar

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalFreeReceived
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing TeamContraction RoutingISA RoutingISA.Transmission RoutingISA.Pins
open VPVNP.BurstRAM
open scoped Classical

variable {R r t pins link inner n w V g : ℕ} {Edge : Type} {G : Wiring R r t pins link inner n Edge}
    {inputPin : Fin pins → Bool} {ext : Exterior R r link → Bool} {wire : Routing.WireLayout (R+1) r link}
    {entries desc : ℕ} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {ib hb sb : Fin (R+1) → ℕ}

/-- The grouped input read from the actual receiver of this original team's
tile. Its base slot is the location populated by the live directory. -/
def receivedWord (lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (origin stride : ℕ)
    (H : Fin (R+1) → TeamHistory w) (a : FreeBlock R V) (j : Fin g) : Word w :=
  let dst := lp (a.1.val*V+a.2.val)
  (H (owner dst.1)).history.val.2.2 (origin+dst.1*stride+dst.2+j.val)

/-- Grouped Boolean ports as observed in the returned consumer memories.
Only the genuine literal and pin coordinates have prescribed contents. -/
def receivedBank (lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (origin stride : ℕ)
    (H : Fin (R+1) → TeamHistory w) : Ports (fun _ : FreeBlock R V => g) :=
  fun a j => decide ((receivedWord lp owner origin stride H a j).val = 1)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeCellProduct
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM CompactMachine CellMacro CellSparse
open scoped BigOperators Classical

variable {w : ℕ} {Cell : Type*} [Fintype Cell]

theorem prod_filter {A R : Type*} [CommMonoid R] (p : A → Bool) (f : A → R) (xs : List A) :
    ((xs.filter p).map f).prod = (xs.map fun i => if p i then f i else 1).prod := by
  induction xs with
  | nil => rfl
  | cons i xs ih => cases h : p i <;> simp [h,ih]

/-- The true native owned-row product can be read in any finite naming of the same cells.
The unowned rows are inspected but contribute the multiplicative unit. -/
theorem Frame.ownedRows_product (f : Frame) (m : Memory w) (order : Fin f.count ≃ Cell)
    (value : ℕ → ℤ) (owner : Cell → ℕ) (amount : Cell → ℤ)
    (ownerAt : ∀ i : Fin f.count, (m (f.address i.val)).val = owner (order i))
    (valueAt : ∀ i : Fin f.count, owner (order i) = f.team → value i.val = amount (order i)) :
    ((f.ownedRows m 0 f.count).map value).prod = ∏ c, if owner c = f.team then amount c else 1 := by
  rw [ownedRows,prod_filter]
  have rangeEq : List.range' 0 f.count = List.ofFn (fun i : Fin f.count => i.val) := by
    apply List.ext_getElem <;> simp
  rw [rangeEq,List.map_ofFn,List.prod_ofFn,←order.prod_comp (fun c => if owner c = f.team then amount c else 1)]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Function.comp_def,decide_eq_true_eq,ownerAt]
  split <;> first | rfl | exact valueAt _ ‹_›

/-- Multiplying the true row products on all teams gives precisely one factor for
each global cell. An unowned row can have arbitrary contents on that team. -/
theorem all_ownedRows_product {T : ℕ} (frames : Fin T → Frame) (mem : Fin T → Memory w)
    (order : ∀ t, Fin (frames t).count ≃ Cell) (owner : Cell → Fin T)
    (rows : Fin T → ℕ → CellInput) (cells : Cell → CellInput)
    (teamAt : ∀ t, (frames t).team = t.val)
    (ownerAt : ∀ t (i : Fin (frames t).count), ((mem t) ((frames t).address i.val)).val = (owner (order t i)).val)
    (cellAt : ∀ t (i : Fin (frames t).count), owner (order t i) = t → rows t i.val = cells (order t i)) :
    (∏ t : Fin T, (((frames t).ownedRows (mem t) 0 (frames t).count).map fun i => (rows t i).weight).prod) =
      ∏ c, (cells c).weight := by
  have row (t : Fin T) := (frames t).ownedRows_product (mem t) (order t) (fun i => (rows t i).weight)
    (fun c => (owner c).val) (fun c => (cells c).weight) (ownerAt t)
    (fun i eq => congrArg CellInput.weight (cellAt t i (Fin.ext (eq.trans (teamAt t)))))
  simp_rw [row,teamAt,←Fin.ext_iff]
  rw [Finset.prod_comm]
  simp

/-- The product of native cell call weights expands into one sum over all independent
private bit assignments. Each directory reads exactly those bits followed by its fixed
external data. -/
theorem all_ownedRows_private_sum {T : ℕ} (frames : Fin T → Frame) (mem : Fin T → Memory w)
    (order : ∀ t, Fin (frames t).count ≃ Cell) (owner : Cell → Fin T)
    (rows : Fin T → ℕ → CellInput) (cells : Cell → CellInput)
    (teamAt : ∀ t, (frames t).team = t.val)
    (ownerAt : ∀ t (i : Fin (frames t).count), ((mem t) ((frames t).address i.val)).val = (owner (order t i)).val)
    (cellAt : ∀ t (i : Fin (frames t).count), owner (order t i) = t → rows t i.val = cells (order t i)) :
    (∏ t : Fin T, (((frames t).ownedRows (mem t) 0 (frames t).count).map fun i => (rows t i).weight).prod) =
      ∑ z : (c : Cell) → Fin (cells c).privateWires → Bool,
        ∏ c, (cells c).directory.weight (lookup (List.ofFn (z c) ++ (cells c).external)) := by
  rw [all_ownedRows_product frames mem order owner rows cells teamAt ownerAt cellAt]
  simp only [CellInput.weight,Finset.prod_univ_sum,Fintype.piFinset_univ]

end RoutingISA.CellDispatch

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

/-- The little-endian two-wire row passes exactly when the two bits agree. -/
theorem compareUse_observe (wire staged off copy : ℕ) (bank : ℕ → Bool) :
    (compareUse wire staged).observe bank off copy =
      if bank (off+wire) = bank (off+staged) then some (false,none) else none := by
  cases hw : bank (off+wire) <;> cases hs : bank (off+staged) <;>
    simp [compareUse,Factor.observe,word,hw,hs]

/-- Bind one actual sparse equality record per listed position; advance by copies. -/
def links (base stride copies : ℕ) : ℕ → List (Port × ℕ) → List Record
  | _, [] => []
  | cursor, (_,rel) :: ps =>
      .equal copies 1 (stagedPort base stride rel) (usePort cursor) ::
        links base stride copies (cursor+copies) ps

/-- Pin the entire unused suffix to zero, including in cells with no sources. -/
def padding (base originalStride publicCap copies used : ℕ) : Record :=
  .zero copies (publicCap-used)
    (stagedPort base (bottomStride originalStride publicCap) (originalStride+used))

/-- Binding and zero records for one bottom bundle. -/
def reportRows (base originalStride publicCap copies cursor : ℕ) (fs : List Factor) : List Record :=
  links base (bottomStride originalStride publicCap) copies cursor (sidecar originalStride fs) ++
    [padding base originalStride publicCap copies (count fs)]

/-- Zero padding and equality links force the assignment of every added bit. -/
def stageValue (use : ℕ → ℕ → Bool) (used copy rank : ℕ) : Bool :=
  if rank < used then use rank copy else false

theorem links_valid (bank : ℕ → Bool) (boxes : List (List Factor)) (base stride copies : ℕ)
    (next cursor : ℕ) (fs : List Factor) :
    (∀ r ∈ links base stride copies cursor (sidecar next fs), r.Valid boxes bank) ↔
      ∀ t < count fs, ∀ i < copies, bank (base+i*stride+next+t) = bank (cursor+t*copies+i) := by
  induction fs generalizing next cursor with
  | nil => simp [sidecar,links,count]
  | cons f fs ih =>
    cases f with
    | truth | sign | gadget => simpa only [sidecar,count] using ih next cursor
    | unary wire tag =>
      simp only [sidecar,links,List.mem_cons,forall_eq_or_imp,count]
      rw [ih]
      simp only [Record.Valid,equalValid]
      constructor
      · rintro ⟨hhead,htail⟩ t ht i hi
        cases t with
        | zero => simpa using hhead i hi 0 (by decide)
        | succ t =>
          have hh := htail t (by omega) i hi
          simpa only [Nat.succ_mul,Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh
      · intro h
        constructor
        · intro i hi k hk
          have : k = 0 := by omega
          subst k
          simpa using h 0 (by omega) i hi
        · intro t ht i hi
          simpa only [Nat.succ_mul,Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
            using h (t+1) (by omega) i hi

/-- All the staged lanes of every copy have their unique required values exactly
when the emitted sparse records pass, for arbitrary surrounding bank data. -/
theorem reportRows_valid (bank : ℕ → Bool) (boxes : List (List Factor)) (base orig cap copies cursor : ℕ)
    (fs : List Factor) (hcap : count fs ≤ cap) :
    (∀ r ∈ reportRows base orig cap copies cursor fs, r.Valid boxes bank) ↔
      ∀ i < copies, ∀ t < cap, bank (base+i*bottomStride orig cap+orig+t) =
        stageValue (fun u j => bank (cursor+u*copies+j)) (count fs) i t := by
  have splitRows : (∀ r ∈ reportRows base orig cap copies cursor fs, r.Valid boxes bank) ↔
      (∀ r ∈ links base (bottomStride orig cap) copies cursor (sidecar orig fs), r.Valid boxes bank) ∧
      (padding base orig cap copies (count fs)).Valid boxes bank := by
    constructor
    · intro h
      exact ⟨fun r hr => h r (List.mem_append_left _ hr), h _ (List.mem_append_right _ (by simp))⟩
    · intro h r hr
      rcases List.mem_append.mp hr with hl | hr
      · exact h.1 r hl
      · simpa only [List.mem_singleton.mp hr] using h.2
  rw [splitRows,links_valid]
  simp only [padding,Record.Valid,zeroValid,stagedPort_atBit]
  constructor
  · rintro ⟨hused,hzero⟩ i hi t ht
    by_cases h : t < count fs
    · simpa [stageValue,h] using hused t h i hi
    · have hz := hzero i hi (t-count fs) (by omega)
      rw [stageValue,ite_eq_right h]
      convert hz using 2
      omega
  · intro h
    constructor
    · intro t ht i hi
      simpa [stageValue,ht] using h i hi t (lt_of_lt_of_le ht hcap)
    · intro i hi k hk
      have hn : ¬ count fs+k < count fs := by omega
      simpa [stageValue,hn,Nat.add_assoc] using h i hi (count fs+k) (by omega)

end Packing.BottomReports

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

/-- Input register values, before reading the sidecar's count. -/
structure Frame where
  /-- First staging lane in a one-copy box. -/
  orig : ℕ
  /-- Base of the decoded sidecar words. -/
  side : ℕ
  /-- Number of copies in the bottom bundle. -/
  copies : ℕ
  /-- First externally guessed use lane. -/
  useStart : ℕ
  /-- Base of the box inside the assignment bank. -/
  base : ℕ
  /-- Physical copy stride, including the reserved suffix. -/
  stride : ℕ
  /-- Reserved staging lanes per copy. -/
  cap : ℕ
  /-- First free output word. -/
  dst : ℕ
  /-- Number of records previously emitted. -/
  previousRows : ℕ

/-- Sidecar input and supplemental output are disjoint, and all reached indices fit. -/
structure Frame.Fits (f : Frame) (w n : ℕ) (rel : ℕ → ℕ) : Prop where
  /-- Enough staging lanes for this site's weighted sources. -/
  count_le : n ≤ f.cap
  /-- The last sidecar word can be addressed. -/
  side_end : f.side+3*n < 2^w
  /-- The one-past-end output cursor can be represented. -/
  dst_end : f.dst+9*n+6 < 2^w
  /-- The record count after emitting all bindings and the padding record fits. -/
  count_end : f.previousRows+n+1 < 2^w
  /-- The compact use cursor after the last copy fits. -/
  use_end : f.useStart+n*f.copies < 2^w
  /-- The unused suffix starts at an address representable even when it is empty. -/
  padding_base : f.base+(f.orig+n) < 2^w
  /-- Every listed relative lane translates to a bank address. -/
  row_base : ∀ i < n, f.base+rel i < 2^w
  /-- Writing output cannot overwrite an unread sidecar word. -/
  disjoint : f.side+3*n < f.dst ∨ f.dst+9*n+6 ≤ f.side

/-- Equality tying a staged lane to the external guesses for all copies. -/
def Frame.equalRow (f : Frame) (i rel : ℕ) : Record :=
  .equal f.copies 1 (stagedPort f.base f.stride rel) (usePort (f.useStart+i*f.copies))

/-- Exactly one row pins the whole unused suffix. -/
def Frame.zeroRow (f : Frame) (n : ℕ) : Record :=
  .zero f.copies (f.cap-n) (stagedPort f.base f.stride (f.orig+n))

/-- Prefix of rows already emitted by the source scan. -/
def Frame.rows (f : Frame) (rel : ℕ → ℕ) : ℕ → List Record
  | 0 => []
  | i+1 => f.rows rel i ++ [f.equalRow i (rel i)]

end Packing.BottomReports.Writer

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSiteEpochs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PhysicalEpochs

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Finset
open scoped Classical
attribute [local instance] portFintype

variable {D : ℕ} {K : Type*} [Field K]

/-- The tile count is independent of which finite enumeration of the product
deck was used by the physical epoch. -/
theorem card_eq_sites (I : Type*) [Fintype I] (d : ℕ) (f : Fintype (I → Deck (d+1))) :
    @Fintype.card _ f = CoverScale.sites I d := by
  unfold CoverScale.sites
  simp only [← Nat.card_eq_fintype_card]

namespace Factory

variable (F : Factory D K)

variable {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ}
variable (deep : F.floor + 1 + F.drop*T ≤ start)

end Factory

end Packing.PhysicalEpochs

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

/-- The bound on the full stored program also bounds its public fields. -/
theorem Site.publicNodes_le_staticNodes (s : Site) : s.publicNodes ≤ s.staticNodes := by
  unfold publicNodes staticNodes Directory.tableNodes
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

-- OAI.Computability.BorderVNP.PackedBottomBoxInterpreter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomRepeat

open Crossing CellSparse Inherited BottomReports
open scoped Classical

variable {D qe qa : ℕ} {A : Type} [Fintype A] {width : A → ℕ}
variable (N : Network D A width) (edges : N.Edge ↪ Fin qe) (ports : A ↪ Fin qa) (v : N.Site)

/-- A factor's whole data dependence is on relative lanes below the copy stride. -/
def FactorWithin (n : ℕ) : Factor → Prop
  | .truth ws _ | .sign ws _ | .gadget ws _ => ∀ k ∈ ws, k < n
  | .unary _ _ => False

end Packing.BottomRepeat

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridWitnessIDs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Packing ParseBatch VPVNP.BooleanTranscript
open scoped BigOperators Classical
variable {Param Gadget : Type}

/-- A finite product of entries with empty gadget vectors still has an empty
gadget vector, also when the product rejects. -/
theorem product_no_gadgets {I : Type} [Fintype I] (f : I → Entry Param Gadget)
    (h : ∀ i, (counters (f i)).2 = 0) : (counters (∏ i, f i)).2 = 0 := by
  by_cases hp : ∏ i, f i = 0
  · rw [hp]; rfl
  · rw [counters_prod f (fun i => Finset.prod_ne_zero_iff.mp hp i (Finset.mem_univ _)),counters_passed]
    simp [h]

/-- Every old site of the Boolean verifier is an ordinary check or a parameter
unary. Both have zero replacement gadget count. -/
theorem powerTags_no_gadgets {X W : Type} [Fintype X] [Fintype W] [Fintype Param] {s b : ℕ}
    (c : Circuit (X ⊕ W) s) (weighted : Param × Fin b → W) (v a x) :
    (counters (BooleanLayout.powerTags (Gadget := Gadget) c weighted v a x)).2 = 0 := by
  unfold BooleanLayout.powerTags
  split
  · unfold unary
    dsimp only
    split <;> rfl
  · split <;> rfl

variable {D : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    {tags : N.Tables (Entry Param Gadget)}

/-- Subdivision preserves empty gadget counts at every original site and creates
only ordinary equality checks at the inserted vertices. -/
theorem subdivide_no_gadgets (routes : N.WireRoutes) (h : ∀ v a x, (counters (tags v a x)).2 = 0)
    (v a x) : (counters (N.subdivideTables routes tags v a x)).2 = 0 := by
  rcases v with old | eq
  · exact h old _ _
  · dsimp only [Network.subdivideTables]
    split <;> rfl

variable {Cell Q : Type} [Fintype Cell] [DecidableEq Cell] [Fintype Q]
    (cell : N.Site → Cell) (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (hidden : ∀ i, N.InsideAssignment cell i) {src dst : Q → Cell} {H : ℕ}
    (packing : (N.cellNetwork cell position).ChannelPacking src dst H)

/-- Hidden-word conditioning, site multiplication, unpacking and zero padding
preserve the empty gadget vector for every seed cell entry. -/
theorem conditioned_no_gadgets (h : ∀ v a x, (counters (tags v a x)).2 = 0) (v a x) :
    (counters (conditionedGridTags cell position packing tags hidden v a x)).2 = 0 := by
  unfold conditionedGridTags paddedFactor
  split
  · apply product_no_gadgets
    intro fine
    exact h fine.val _ _
  · rfl

/-- Each copy of the initial checker has the same empty gadget-ID list.
Concatenating the physical lanes of the bottom bundle preserves that fact. -/
theorem repeat_no_gadgets {copies : ℕ} (terms : Fin copies → N.Tables (Entry Param Gadget))
    (h : ∀ i v a x, (counters (terms i v a x)).2 = 0) (v a x) :
    (counters (repeatedTags terms v a x)).2 = 0 :=
  product_no_gadgets _ (fun i => h i v _ _)

end Diagonal.CellEntries

namespace Packing.DeckGrid.WiredWitness

open Crossing Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Gadget : Type}

/-- Use the same equality instance as the actual conditioned deck-grid table. -/
noncomputable local instance witnessIDsDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

/-- Concrete base case of gadget accounting for the actual fixed seed grid. -/
theorem seed_no_gadgets (z : W.Hidden position) (v a x) :
    (counters (W.seedTags (Gadget := Gadget) position z v a x)).2 = 0 :=
  conditioned_no_gadgets (cell position W.route) position z (routedPacking position W.route (fun _ => le_rfl))
    (subdivide_no_gadgets (wireRoutes position W.route)
      (powerTags_no_gadgets (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d))) v a x

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridSidecar
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Diagonal.CellEntries TallySidecar

end Packing.BottomReports

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse BottomReports GridBoxes Diagonal.CellEntries GridPlacement Cover TeamContraction TallySidecar
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

variable (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (c : Fin q → Deck (depth+2)) (next : ℕ)

/-- Positions in the actual sidecar emitted from the ordered sparse bottom factors. -/
noncomputable abbrev sidecarPositions :=
  positions next (factors (W.routedFine position) (cell position W.route) c siteID edgeID portID
    (fun v => W.routedRules position (sidecarReport code) v.val))

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedEnrichedHistoryRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Adaptive PublicCapacity PhysicalEpochs
open scoped Classical BorderVNP.Epoch.Cube

attribute [local instance] portFintype

universe u

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
variable {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W : ℕ → Type}
variable [∀ t, Fintype (W t)] {deep : S.floor+1+S.drop*T ≤ start}
variable {good : ∀ t, State S start P bits shape W t → Prop}

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (c : Fin (fan S) → Admissible good t)

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
variable (M : Machine.{_,u} deep good V w)

variable (bottom : Admissible good 0) (base : RecordData bottom.val.pack.layout)

/-- Both record modes at all selected terminal sites obey the iterated
factor times the initial tile cap. -/
theorem historyFields_bound (ex : Bool) (B : ℕ) (hbase : SiteCap bottom.val.route base ex B)
    (t : ℕ) (q : (packHistory bottom M.epoch t).Index) :
    SiteCap ((packHistory bottom M.epoch t).term q).val.route (M.historyFields bottom base t q) ex (S.recordFactor^t*B) := by
  induction t with
  | zero =>
    change SiteCap bottom.val.route base ex (S.recordFactor^0*B)
    simpa only [pow_zero,one_mul] using hbase
  | succ t ih =>
    rw [pow_succ',Nat.mul_assoc]
    unfold historyFields
    exact (M.nodeRecords t _ _).bound ex (S.recordFactor^t*B) (fun i => ih (q.1 i)) q.2

end Machine
end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankProgramCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening
open scoped Classical

/-- Public words and separately charged expanded work fit the corresponding record fields
on every tested region, in either mode. -/
theorem bankRecords_le {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (pr : Site.Programs N) (data : Epoch.Round.RecordData N) (ex : Bool)
    (hold : ∀ v, (pr v).program.publicNodes ≤ data.prior v ∧ (pr v).program.expandedLoad ≤ data.payload v)
    (test : N.Site → Prop) :
    localRecords N ex pr.bankFields.prior pr.bankFields.payload test ≤ localRecords N ex data.prior data.payload test := by
  unfold localRecords
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Finset.sum_le_sum
  intro v _
  by_cases h : test v
  · have hv := hold v
    cases ex <;> simp only [h,ite_true,boxCost,recordCost,Bool.false_eq_true,ite_false,Nat.add_zero,
      Site.Programs.bankFields,Subdivision.publicProgramData] <;> omega
  · simp [h]

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited InheritedBank Epoch.Round
open scoped Classical
attribute [local instance] portFintype

variable {D m k rounds : ℕ} [NeZero D] {I P K : Type} [Fintype P] [Fintype I] [Field K] {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin rounds → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

end PackedHistoryCircuit.Normalized.Program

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

/-- The outer budget counts the preceding local cap with the epoch factor. -/
theorem boundary_add (base t : ℕ) : 1+boundaryBudget S base t = S.recordFactor^t*(1+base) := by
  have pos : 0 < S.recordFactor^t*(1+base) := Nat.mul_pos (Nat.one_le_pow _ _ (record_pos S)) (by omega)
  unfold boundaryBudget
  omega

/-- The same outer budget supplies the terminal motion's record factor. -/
theorem boundary_next (base t : ℕ) :
    S.recordFactor*(1+boundaryBudget S base t) = 1+boundaryBudget S base (t+1) := by
  rw [boundary_add,boundary_add,pow_succ']; ring

/-- Even the final inner table remains within the next outer capacity with its unit included. -/
theorem inner_le_boundary (base t j : ℕ) (hj : j ≤ S.rounds) :
    innerCap S base t j ≤ 1+boundaryBudget S base (t+1) := by
  rw [←boundary_next]
  have pos : 1 ≤ combiningRecords S := by unfold combiningRecords; omega
  have cap : combiningRecords S^j * subdivisionRecords S ≤ S.recordFactor := by
    calc
      _ ≤ combiningRecords S^S.rounds * subdivisionRecords S := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos hj)
      _ ≤ (1+S.finalCap)*(combiningRecords S^S.rounds*subdivisionRecords S) := Nat.le_mul_of_pos_left _ (by omega)
      _ = _ := by
        unfold SiteSchedule.recordFactor Epoch.Round.epochRecordFactor combiningRecords subdivisionRecords
        ring
  exact Nat.mul_le_mul_right _ cap

/-- Every inner expanded record capacity fits one processor word scale once
the one-copy bundle plus all its initial private payload fits the square-root scale. -/
theorem caps_le_length {a x : ℕ} (s : EpochScales S a x) {base n : ℕ} (hn : 1 ≤ n)
    (hb : 1+base ≤ TeamScales.width n (1/2:ℝ)) :
    (∀ t ≤ epochs s.τ n, 1+boundaryBudget S base t ≤ n) ∧
    ∀ t < epochs s.τ n, ∀ j ≤ S.rounds, innerCap S base t j ≤ n := by
  have rate := s.rate (record_pos S) (epochGrowth_bounds S x).2.2.2.1
  have τ : 0 ≤ (s.τ:ℝ) := by exact_mod_cast s.tau_pos.le
  have hg := epoch_growth_le (by exact_mod_cast record_pos S : 1 ≤ (S.recordFactor:ℝ)) hn τ rate
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hb' : ((1+base:ℕ):ℝ) ≤ (n:ℝ)^(1/2:ℝ) :=
    (by exact_mod_cast hb : ((1+base:ℕ):ℝ) ≤ (TeamScales.width n (1/2:ℝ):ℝ)).trans
      (Nat.floor_le (Real.rpow_nonneg (by positivity) _))
  have bound (t : ℕ) (ht : t ≤ epochs s.τ n) : 1+boundaryBudget S base t ≤ n := by
    rw [boundary_add]
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul,Nat.cast_pow]
    have power := Nat.pow_le_pow_right (record_pos S) ht
    have hpow : (S.recordFactor:ℝ)^t ≤ (n:ℝ)^((s.α:ℝ)/10) :=
      (by exact_mod_cast power : (S.recordFactor:ℝ)^t ≤ (S.recordFactor:ℝ)^epochs s.τ n).trans hg
    calc
      _ ≤ (n:ℝ)^((s.α:ℝ)/10)*(n:ℝ)^(1/2:ℝ) := mul_le_mul hpow hb' (Nat.cast_nonneg _) (by positivity)
      _ = (n:ℝ)^((s.α:ℝ)/10+1/2) := (Real.rpow_add (zero_lt_one.trans_le hn') _ _).symm
      _ ≤ (n:ℝ)^1 := Real.rpow_le_rpow_of_exponent_le hn' (by linarith [s.alpha_small])
      _ = n := Real.rpow_one _
  exact ⟨bound,fun t ht j hj => (inner_le_boundary S base t j hj).trans (bound (t+1) ht)⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedDemandPacket
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing PhysicalEpochs DeckGrid
open Diagonal Diagonal.CellEntries Diagonal.ExternalSew TeamContraction TeamScales Filter EnrichedOuter
open ParseBatch ParseBatchVerifier Prewire VPVNP RoutingOutputs
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {n r d T copies header work R ell : ℕ}
    (plan : SeedPlan S n r d T copies header work)
local notation "axes" => Fintype.card (Cube D)

local notation "mass" => initialMass (D := D) n r d copies header
local notation "admittedPath" => Boundary.Good (S:=S) (start:=d+1)
  (bits:= fun _ : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) => copies*GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d)
  (shape:=boundaryShape S (d+1)) (w:=60*logWidth r n) (boundaryBudget S mass)

variable (count : (fan S)^T*copies = R+1)
    {time pins inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r time pins ell inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (pos : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {g : ℕ} {len : Fin n} {st : Fin g} (W : WiredWitness G len D (Fintype.card (Cube D)) d order st)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order pos copies).Tables K)
    (words : Boundary.Pins S (d+1) (boundaryShape S (d+1)) (60*logWidth r n) 0 → Bool)
local notation "initialState" => Boundary.seedState S G d order pos copies table words
variable (ready : Boundary.Good (S:=S) (start:=d+1)
    (bits:=fun _ : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) =>
      copies*GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d)
    (shape:=boundaryShape S (d+1)) (w:=60*logWidth r n)
    (boundaryBudget S (initialMass (D:=D) n r d copies header)) 0
    (Boundary.seedState S G d order pos copies table words))
local notation "bottom" => (Subtype.mk initialState ready : Admissible admittedPath 0)
local notation "M" => plan.compiled.machine

variable {F : Type} [Field F] (cube : FixedCube F) (α ξ : ℝ)
    (calibrated : plan.SignedLabelRows count ell (cube.pred+1) α ξ) (lit : G.program.length+time = literal α n)
    (hd : 0 < BorderVNP.Cube.alphabet α n)
    (hp : (fieldSewParams G (Fintype.card (Cube D)) d).Valid)
    {cells : ℕ} (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells) (gap : ℕ)

local notation3 (prettyPrint := false) "net" q => enrichedSewnLayout G axes d order pos count M bottom rfl q

/-- The common packet count on every signed history uses exactly the fixed
team exterior volume, including when an individual selector has zero weight. -/
theorem signedPackets_blocks (q : (packHistory bottom (M).epoch T).Index) :
    (plan.signedPackets count G order pos W tag sites edges ports table words ready cube α ξ calibrated lit
      hd hp number gap q).blocks =
      BorderVNP.Cube.Physical.blocksFor ((R+1)*exterior ξ r n : ℕ) (cube.h*cube.b)
        ((BorderVNP.Cube.alphabet α n)^(cube.pred+1)) := rfl

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end


