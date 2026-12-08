-- Prove2me | Definitions.hex_5b.hex_0e.Def_BorderReports433D01
-- name    : BorderReports433D01
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T21:57:45.447507+00:00
-- url     : https://prove2.me/theorems/5b0e8bd0-c29a-5067-950f-cc992e4d697e
-- title:
--   Retention of a published directory on the host
-- statement:
--   These data record how the placed directory and report batches are written, which words the host retains and the space available to open them. Adapted from OpenAI's Lean development under Apache 2.0 for the field-general stretch theorem.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/FiniteEvaluatorCubeHostRetention.lean

import Mathlib
import Definitions.hex_3c.hex_06.Def_BorderPrefix433D06
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.BorderVNP.FiniteScalarLibrary
end OAI.Computability.BorderVNP.FiniteScalarLibrary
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
-- OAI.Computability.BorderVNP.PackedCellAddresses
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddresses

open Crossing Function
open scoped Classical BigOperators

variable {D m n s : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C)

variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- Bijection used to guess one copy of every private site staging slab. -/
noncomputable def siteWords (siteID : N.Site ↪ Fin s) (aux : N.Site → ℕ) :
    (Fin (siteSize N cell c aux) → Bool) ≃ (∀ v : {v : N.Site // cell v = c}, Fin (aux v.val) → Bool) :=
  CellSlabs.words (((Embedding.subtype _).trans siteID).trans Fin.valEmbedding) (fun v => aux v.val)

variable [Fintype P]

variable {R : Type*} [CommSemiring R]

end Packing.CellAddresses

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedVertexModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.VertexIndex

variable {n d blocks : ℕ}

/-- Little-endian index of the binary cube vertex. -/
def number {a : ℕ} : Vertex a ≃ Fin (2^a) := finFunctionFinEquiv

/-- Bit read from a product-alphabet label's little-endian word. -/
theorem digit_number {a b : ℕ} (u : Label a b) (i : Fin a) :
    (finFunctionFinEquiv u).val / b^i.val % b = (u i).val :=
  congrArg Fin.val (congrFun (finFunctionFinEquiv.symm_apply_apply u) i)

/-- Insert one digit at the binary place `scale`, preserving the other digits. -/
def insertBit (scale bit k : ℕ) := scale*(2*(k/scale)+bit) + k%scale

/-- Delete the binary digit at the given place. -/
def removeBit (scale k : ℕ) := scale*(k/scale/2) + k%scale

theorem bool_injective : Function.Injective Bool.toNat := by decide

theorem bit_toNat (v : Fin 2) : (finTwoEquiv v).toNat = v.val := by fin_cases v <;> rfl

theorem mixed_lt {scale high low top : ℕ} (hl : low < scale) (hh : high < top) :
    scale*high + low < scale*top := by
  calc
    _ < scale*high+scale := Nat.add_lt_add_left hl _
    _ = scale*(high+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hh

theorem high_count (i : Fin (n+1)) : 2^i.val * 2^(n-i.val) = 2^n := by
  rw [← pow_add, Nat.add_sub_of_le (by omega : i.val ≤ n)]

/-- Inserting one bit preserves the full-vertex index bound. -/
theorem insert_lt (i : Fin (n+1)) (bit : Bool) (k : Fin (2^n)) :
    insertBit (2^i.val) bit.toNat k.val < 2^(n+1) := by
  have hs : 0 < 2^i.val := pow_pos (by decide) _
  have hk : k.val / 2^i.val < 2^(n-i.val) := (Nat.div_lt_iff_lt_mul hs).mpr (by
    simpa only [mul_comm (2^(n-i.val)), high_count i] using k.isLt)
  have hh : 2*(k.val/2^i.val)+bit.toNat < 2*(2^(n-i.val)) := by have := bit.toNat_le; omega
  calc
    _ < 2^i.val * (2 * (2^(n-i.val))) := mixed_lt (Nat.mod_lt _ hs) hh
    _ = _ := by rw [mul_left_comm, high_count, pow_succ']

theorem remove_lt (i : Fin (n+1)) (v : Fin (2^(n+1))) : removeBit (2^i.val) v.val < 2^n := by
  have hs : 0 < 2^i.val := pow_pos (by decide) _
  have hh : v.val / 2^i.val < 2*(2^(n-i.val)) := (Nat.div_lt_iff_lt_mul hs).mpr (by
    rw [mul_assoc, mul_comm (2^(n-i.val)), high_count, ← pow_succ']; exact v.isLt)
  exact (mixed_lt (Nat.mod_lt v.val hs) (show v.val / 2^i.val / 2 < 2^(n-i.val) by omega)).trans_eq
    (high_count i)

theorem insert_digit {s : ℕ} (hs : 0 < s) (b : Bool) (k : ℕ) :
    insertBit s b.toNat k / s % 2 = b.toNat := by
  simp only [insertBit, Nat.mul_add_div hs, Nat.div_eq_of_lt (Nat.mod_lt _ hs), add_zero, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by have := b.toNat_le; omega)

theorem remove_insert {s : ℕ} (hs : 0 < s) (b : Bool) (k : ℕ) :
    removeBit s (insertBit s b.toNat k) = k := by
  simp only [removeBit, insertBit, Nat.mul_add_div hs, Nat.div_eq_of_lt (Nat.mod_lt _ hs), add_zero,
    Nat.mul_add_div (by decide : 0 < 2), Nat.div_eq_of_lt (show b.toNat < 2 by have := b.toNat_le; omega),
    Nat.mul_add_mod, Nat.mod_mod, Nat.div_add_mod]

theorem insert_remove {s v : ℕ} (hs : 0 < s) {b : ℕ} (h : v/s % 2 = b) :
    insertBit s b (removeBit s v) = v := by
  simp only [← h, removeBit, insertBit, Nat.mul_add_div hs, Nat.div_eq_of_lt (Nat.mod_lt _ hs),
    add_zero, Nat.div_add_mod, Nat.mul_add_mod, Nat.mod_mod]

/-- The native integer loop index enumerates precisely the vertices of the
packet incident at one specified symbol of the grouping coordinate. -/
def owned (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool) :
    Fin (2^n) ≃ {v : Vertex (n+1) // vertexLabel p v i = groupSymbol p i high} where
  toFun k :=
    let b := ownerBit i p.1.2 high
    let x : Fin (2^(n+1)) := ⟨insertBit (2^i.val) b.toNat k.val, insert_lt i b k⟩
    ⟨number.symm x, (vertex_iff p _ i high).mpr (by
      apply bool_injective
      rw [bit_toNat (number.symm x i), ← digit_number (b := 2) (number.symm x) i, show finFunctionFinEquiv (number.symm x) = x from number.apply_symm_apply x]
      exact insert_digit (pow_pos (by decide) _) _ _)⟩
  invFun v := ⟨removeBit (2^i.val) (number v.val).val, remove_lt i _⟩
  left_inv k := Fin.ext (by
    dsimp only
    rw [number.apply_symm_apply]
    exact remove_insert (pow_pos (by decide) _) _ _)
  right_inv v := by
    apply Subtype.ext
    apply number.injective
    simp only [number.apply_symm_apply]
    apply Fin.ext
    apply insert_remove (pow_pos (by decide) _)
    rw [show number v.val = finFunctionFinEquiv v.val from rfl, digit_number (b := 2) v.val i, ← bit_toNat (v.val i),
      (vertex_iff ..).mp v.property]

end Cube.Physical.VertexIndex

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteDiagonalCubeHost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open Crossing Cube Cube.Physical Diagonal.CellEntries MvPolynomial
open scoped BigOperators Classical
set_option synthInstance.maxSize 1024
set_option maxRecDepth 6000

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits} {F : Type*} [CommRing F]

attribute [instance] FieldPacketPlan.finiteCell FieldPacketPlan.decEqCell

namespace FieldPacketPlan

variable (L : FieldPacketPlan N F)

/-- The exact fully assigned post-packet term. -/
abbrev Path := Physical.Path N L.cell L.dimension L.alphabet L.blocks L.bitWidth L.copies L.alternatives L.supply

end FieldPacketPlan
end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeCableHostScatter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The two physical banks use the ordinal within the entire directed bin. -/
def BitFields.source (f : BitFields) (j : ℕ) : ℕ :=
  let ord := f.start+j
  if f.kind = 0 then f.singletonBase + f.key*(f.blocks*f.bc) + ord
  else f.packetBase + (f.first + ord/f.bc)*f.bankWidth + f.selectorWidth +
    (2*f.vertex+f.side)*f.bc + ord%f.bc

/-- Physical word bounds needed by one cable's bit traversal. -/
structure BitFields.Fits (f : BitFields) (w : ℕ) : Prop where
  /-- The last actual within-bin ordinal fits. -/
  ordinals : f.start+f.width ≤ 2^w
  /-- The contiguous destination range fits. -/
  destination : f.dest+f.width ≤ 2^w
  /-- The singleton bin stride fits when the singleton branch runs. -/
  stride : f.kind = 0 → f.blocks*f.bc < 2^w
  /-- Every divisor on an executed packet branch is nonzero. -/
  divisor : f.kind ≠ 0 → 0 < f.width → 0 < f.bc
  /-- Every packet-number computation fits. -/
  packet : ∀ j < f.width, f.kind ≠ 0 → f.first+(f.start+j)/f.bc < 2^w
  /-- The doubled vertex and port index fit. -/
  port : f.kind ≠ 0 → 0 < f.width → 2*f.vertex+f.side < 2^w
  /-- Each actual bit source address fits. -/
  source : ∀ j < f.width, f.source j < 2^w

/-- Contents after exactly the first `k` bits have been copied. -/
def BitFields.image (f : BitFields) (before : ℕ → ℕ) (k a : ℕ) :=
  if f.dest ≤ a ∧ a < f.dest+k then before (f.source (a-f.dest)) else before a

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyRAMTrace
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA

/-- Only ordinary deterministic operations occur on either side of every control branch. -/
def ordinary : Code → Bool
  | .sign _ | .call .. | .choose .. => false
  | .seq a b | .ifLt _ _ a b | .ifEq _ _ a b => ordinary a && ordinary b
  | .whileLt _ _ body => ordinary body
  | _ => true

def ordinaryInstruction {w : ℕ} {S : Type*} : TeamRAM.Instr w S → Prop
  | .accept | .reject | .localStep _ .plus | .load .. | .store .. => True
  | _ => False

theorem ordinary_atom {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s t : Bank w} {act bs words sign} (h : ordinary c = true)
    (ha : (c.atom pub mac s).action = some act)
    (hb : (c.atom pub mac s).advance bs words = some (t,sign)) :
    bs = [] ∧ sign = .plus ∧ act.extra = 0 := by
  have ok : ordinaryInstruction (c.atom pub mac s) := by
    cases c <;> try contradiction
    all_goals dsimp only [Code.atom]
    all_goals first | trivial | (split <;> trivial)
  generalize hh : c.atom pub mac s = i at ok ha hb
  cases i with
  | accept | reject => cases ha
  | call | choose => contradiction
  | localStep next z =>
    cases z <;> try contradiction
    cases ha
    cases bs <;> cases words <;> simp [TeamRAM.Instr.advance] at hb
    rcases hb with ⟨rfl,rfl⟩
    exact ⟨rfl,rfl,rfl⟩
  | load | store =>
    cases ha
    cases bs <;> cases words <;> simp [TeamRAM.Instr.advance] at hb
    all_goals rename_i tail; cases tail <;> simp at hb
    all_goals rcases hb with ⟨rfl,rfl⟩; exact ⟨rfl,rfl,rfl⟩

/-- On any ordinary assembly run, every event costs one native tick and has sign +1. -/
theorem ordinary_run {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s t : Bank w} {m mt : Memory w} {es} (hc : ordinary c = true)
    (r : Runs pub mac c s m es t mt) :
    ∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0 := by
  induction r with
  | atom _ ha hb =>
    obtain ⟨rfl,rfl,hex⟩ := ordinary_atom hc ha hb
    simp [hex]
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hc
    exact fun e he => (List.mem_append.mp he).elim (ih₁ h₁ e) (ih₂ h₂ e)
  | ifEq _ ih | ifLt _ ih =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hc
    have hh := ih (by split <;> assumption)
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · exact ⟨rfl,rfl,rfl⟩
    · exact hh e h
  | choose => contradiction
  | whileDone => simp [tick,TeamTranscript.Action.extra]
  | whileStep _ _ _ ih₁ ih₂ =>
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · exact ⟨rfl,rfl,rfl⟩
    · exact (List.mem_append.mp h).elim (ih₁ hc e) (ih₂ hc e)

/-- The chronological trace length equals the full burst-accounting cost on such a run. -/
theorem ordinary_cost {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s t : Bank w} {m mt : Memory w} {es} (hc : ordinary c = true)
    (r : Runs pub mac c s m es t mt) : traceCost es = es.length := by
  have h := ordinary_run hc r
  clear hc r
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he := (h e List.mem_cons_self).2.2
    simp only [traceCost, VPVNP.RAMBuckets.cost, he, Nat.add_zero, List.length_cons]
    change 1+traceCost es = _
    rw [ih (fun x hx => h _ (.tail _ hx))]
    omega

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterPaddingBits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM HostScatter

/-- Cost charged for one physical bit and its loop guard. -/
def bitCost := readBit.slots+(requireEq 32 0).slots+2

end Cube.Padding

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterPaddingLoop
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA VPVNP.BurstRAM Finset

/-- One copy, a final loop test, and per row one guard, one increment, and both endpoints. -/
def pairBudget (count : ℕ) (cost : ℕ → Bool → ℕ) : ℕ :=
  2 + ∑ i ∈ range count, (cost i false + cost i true + 2)

end Cube.Padding

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyReportGuess
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

/-- Any prescribed sequence of raw report bits has one positive native run; only
its compact external interval is written. Registers below 33 remain caller-owned. -/
theorem guessReports_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (start : ℕ) (bs : List Bool) (hs : (s 22).val=start)
    (hn : (s 18).val=bs.length) (hspace : start+bs.length<2^w) :
    ∃ es z, Runs pub mac guessReports s m es z (putBits m start bs) ∧
      TraceOK es bs (6*bs.length+6) ∧ (∀ j : Reg, j.val<33 → z j=s j) := by
  let a := effect false s m guessSetup
  let d : Frame := ⟨(s 32).val,bs.length,(s 34).val,(s 35).val,(s 36).val,(s 37).val⟩
  have valword (x : Word w) : x=word w x.val := Fin.ext (word_val w x.val x.isLt).symm
  have header : d.stable a.bank ∧ a.bank 41=word w 0 ∧ a.bank 40=word w start ∧ a.mem=m ∧
      TraceOK a.trace [] 5 := by
    simp [a,d,guessSetup,Code.block,effect,Frame.stable,Frame.loaded,Function.update,TraceOK,tick,
      ← hn,← hs]
    exact ⟨⟨⟨valword _,valword _,valword _,valword _,valword _,valword _⟩,rfl⟩,valword _⟩
  obtain ⟨stable,i,cur,mem,tr⟩ := header
  obtain ⟨z,⟨es,rr,hr⟩,_,_⟩ := guess_loop pub mac d bs a.bank m 0 start
    stable i cur (by simp [d]) (by change bs.length<2^w; omega) hspace
  have first := effect_runs pub mac false s m guessSetup (by decide)
  change Runs pub mac guessSetup s m a.trace a.bank a.mem at first
  rw [mem] at first
  refine ⟨_,z,first.seq rr,?_,?_⟩
  · rw [show 6*bs.length+6=5+(6*bs.length+1) by omega]
    simpa only [List.nil_append] using tr.append hr
  intro j hj
  have keeps : ∀ r : Reg, r.val<33 → guessReports.keeps r=true := by decide
  exact (first.seq rr).keepsReg (keeps j hj)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeHostScatterLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Physical bases and sizes of the inputs to the final host-cable scatter. -/
structure Layout where
  /-- Common public frame. -/
  frame : ℕ
  /-- Three-word cable directory. -/
  cables : ℕ
  /-- Number of cable rows. -/
  count : ℕ
  /-- Per-cell chosen label. -/
  labels : ℕ
  /-- Number of product-alphabet labels. -/
  alphabet : ℕ
  /-- Within-bin starting ordinal per cable. -/
  ordinals : ℕ
  /-- Two words per cell, its owner and external bit-bank base. -/
  cells : ℕ
  /-- Two relative external offsets per cable, in source/destination order. -/
  relative : ℕ
  /-- Kind, first packet and antipodal vertex number per ordered label pair. -/
  pairs : ℕ
  /-- Base of the padded singleton bit array. -/
  singles : ℕ
  /-- Base of the packet bit banks. -/
  packets : ℕ
  /-- Number of blocks per directed pair. -/
  blocks : ℕ
  /-- Fixed block width. -/
  bc : ℕ
  /-- Uniform packet bank width. -/
  bankWidth : ℕ
  /-- Number of selector bits before the demand-end slots. -/
  selectorWidth : ℕ
  /-- Executing physical team. -/
  team : ℕ

/-- Persistent native registers occupied by the public configuration. -/
def Layout.regValue (l : Layout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => l.cables | 5 => l.count | 6 => l.labels
  | 7 => l.alphabet | 8 => l.ordinals | 9 => l.cells | 10 => l.relative | 11 => l.pairs | 12 => l.singles
  | 24 => l.packets | 25 => l.blocks | 26 => l.bc | 27 => l.bankWidth | 28 => l.selectorWidth | 29 => l.team
  | _ => 0

/-- Configuration words already loaded from the public frame. -/
def Layout.Ready (l : Layout) (z : NatState) : Prop :=
  ∀ j : Reg, (j.val ≤ 12 ∨ 24 ≤ j.val ∧ j.val ≤ 29) → z.reg j = l.regValue j.val

/-- Endpoint cell in the real cable directory. -/
def Layout.cell (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) := m (l.cables+3*i+side.toNat)

/-- Width of the real cable. -/
def Layout.width (l : Layout) (m : ℕ → ℕ) (i : ℕ) := m (l.cables+3*i+2)

/-- The directed ordered-label key read from the two chosen labels. -/
def Layout.key (l : Layout) (m : ℕ → ℕ) (i : ℕ) :=
  m (l.labels+l.cell m i false)*l.alphabet+m (l.labels+l.cell m i true)

/-- The corresponding endpoint's physical owner. -/
def Layout.owner (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) := m (l.cells+2*l.cell m i side)

/-- Test before entering the bit loop, retaining arbitrary padding rows and internal cell cables. -/
def Layout.Owned (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) : Prop :=
  l.width m i ≠ 0 ∧ l.cell m i false ≠ l.cell m i true ∧ l.owner m i side = l.team

instance (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) : Decidable (l.Owned m i side) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The absolute start of this cable's exterior interval in its endpoint's cell. -/
def Layout.dest (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) :=
  m (l.cells+2*l.cell m i side+1) + m (l.relative+2*i+side.toNat)

/-- Read the appropriate singleton slot or packet's antipodal demand end, using the
within-pair ordinal, packet block division and the two public endpoint orientations. -/
def Layout.source (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) (j : ℕ) :=
  let k := l.key m i
  let a := l.pairs+3*k
  let ord := m (l.ordinals+i)+j
  if m a = 0 then l.singles + k*(l.blocks*l.bc) + ord else
    l.packets+(m (a+1)+ord/l.bc)*l.bankWidth+l.selectorWidth+
      (2*m (a+2)+side.toNat)*l.bc+ord%l.bc

/-- Header and metadata reads needed before the bit loop. -/
def Layout.rowReads (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) : List ℕ :=
  let c := l.cell m i side
  let a := l.pairs+3*l.key m i
  [l.cables+3*i,l.cables+3*i+1,l.cables+3*i+2,l.cells+2*c,l.cells+2*c+1,
   l.relative+2*i+side.toNat,l.labels+l.cell m i false,l.labels+l.cell m i true,
   l.ordinals+i,a,a+1,a+2]

/-- Input metadata and source-bit addresses whose initial values are retained throughout the pass. -/
def Layout.Input (l : Layout) (m : ℕ → ℕ) (a : ℕ) : Prop :=
  ∃ i < l.count, ∃ side : Bool, a ∈ l.rowReads m i side ∨
    (l.Owned m i side ∧ ∃ j < l.width m i, a = l.source m i side j)

/-- Memory agrees with the input on all future directory and bit-source reads. -/
def Layout.Frozen (l : Layout) (before mem : ℕ → ℕ) : Prop :=
  ∀ a, l.Input before a → mem a = before a

/-- One endpoint pass copies only its actual contiguous interval. -/
def Layout.copyEnd (l : Layout) (before mem : ℕ → ℕ) (i : ℕ) (side : Bool) (a : ℕ) :=
  if l.Owned before i side ∧ l.dest before i side ≤ a ∧ a < l.dest before i side+l.width before i
  then before (l.source before i side (a-l.dest before i side)) else mem a

/-- Entire memory after scanning the first `i` cables and visiting both endpoints. -/
def Layout.prefix (l : Layout) (before : ℕ → ℕ) : ℕ → (ℕ → ℕ)
  | 0 => before
  | i+1 => l.copyEnd before (l.copyEnd before (l.prefix before i) i false) i true

/-- Count of physical bit copies at an endpoint, including zero copies for nonowned or internal cables. -/
def Layout.bits (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) :=
  if l.Owned m i side then l.width m i else 0

/-- Total bit work is the incident width of crossing endpoints assigned to this team. -/
def Layout.incident (l : Layout) (m : ℕ → ℕ) :=
  ∑ i ∈ Finset.range l.count, (l.bits m i false + l.bits m i true)

/-- Finite word and separation conditions for the native cable pass. The source bits
and dynamic metadata avoid the written external interval of every owned endpoint. -/
structure Layout.Fits (l : Layout) (w : ℕ) (m : ℕ → ℕ) : Prop where
  /-- Positive block and packet width allow the native division and products. -/
  positive : 0 < l.bc ∧ 0 < l.bankWidth
  /-- The loop's terminal counter fits. -/
  countFit : l.count < 2^w
  /-- The three-word directory fits. -/
  directory : l.cables+3*l.count ≤ 2^w
  /-- The selected owner's table is readable even for nonowned live endpoints. -/
  ownerFit : ∀ i < l.count, ∀ side, l.width m i ≠ 0 → l.cell m i false ≠ l.cell m i true →
    l.cells+2*l.cell m i side < 2^w
  /-- Metadata reads of owned endpoints fit. -/
  rowFit : ∀ i < l.count, ∀ side, l.Owned m i side → ∀ a ∈ l.rowReads m i side, a < 2^w
  /-- Absolute source address of every copied bit fits. -/
  sourceFit : ∀ i < l.count, ∀ side, l.Owned m i side → ∀ j < l.width m i, l.source m i side j < 2^w
  /-- Padded bin stride and the starting-ordinal counter fit even at zero key. -/
  stride : l.blocks*l.bc < 2^w
  /-- Starting ordinal plus the occupied width stays in the padded interval. -/
  ordFit : ∀ i < l.count, ∀ side, l.Owned m i side → m (l.ordinals+i)+l.width m i ≤ l.blocks*l.bc
  /-- Each written interval is addressable. -/
  destFit : ∀ i < l.count, ∀ side, l.Owned m i side → l.dest m i side+l.width m i ≤ 2^w
  /-- All metadata and source bits lie outside every actual write interval. -/
  disjoint : ∀ i < l.count, ∀ side, l.Owned m i side → ∀ a, l.Input m a →
    a < l.dest m i side ∨ l.dest m i side+l.width m i ≤ a

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeHostScatterRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Actual input columns resident before a team decides whether it owns this endpoint. -/
structure Header (l : Layout) (before : ℕ → ℕ) (i : ℕ) (z : NatState) : Prop where
  /-- Stable configuration and row index. -/
  ready : l.Ready z
  /-- Current physical cable row. -/
  index : z.reg 13 = i
  /-- Actual width and both old cell numbers. -/
  fields : z.reg 15 = l.width before i ∧ z.reg 31 = l.cell before i false ∧ z.reg 32 = l.cell before i true

/-- Resident header and owner address, before the conditional branch. -/
structure Owner (l : Layout) (before : ℕ → ℕ) (i : ℕ) (side : Bool) (z : NatState) extends Header l before i z where
  /-- Pointer to this cell's two-word owner and bit-bank entry. -/
  pointer : z.reg 34 = l.cells+2*l.cell before i side
  /-- Actual team read from the pointed cell. -/
  owner : z.reg 35 = l.owner before i side

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeHostScatterCoupling
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The concrete field values for a cable end in the real directory. -/
def Layout.cached (l : Layout) (before : ℕ → ℕ) (i : ℕ) (side : Bool) : BitFields :=
  let k := l.key before i
  let a := l.pairs+3*k
  ⟨l.width before i,k,before (l.ordinals+i),before a,before (a+1),before (a+2),side.toNat,
    l.dest before i side,l.singles,l.packets,l.blocks,l.bc,l.bankWidth,l.selectorWidth⟩

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeHostScatterSetup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Input words read by the scatter. The last two fields are reached through the
pointer in frame word 63. Word zero identifies the team in the routing ABI. -/
structure Layout.Frame (l : Layout) (mem : ℕ → ℕ) : Prop where
  /-- Team that executes the scatter. -/
  team : mem l.frame = l.team
  /-- Public cable directory and row count. -/
  cables : mem (l.frame+6) = l.cables ∧ mem (l.frame+7) = l.count
  /-- Cell labels, alphabet size and within-bin ordinals. -/
  labels : mem (l.frame+48) = l.labels ∧ mem (l.frame+56) = l.alphabet ∧ mem (l.frame+58) = l.ordinals
  /-- Owner and bank directory, and relative bit offsets. -/
  cells : mem (l.frame+72) = l.cells ∧ mem (l.frame+87) = l.relative
  /-- Pair metadata and singleton bank. -/
  pairs : mem (l.frame+91) = l.pairs ∧ mem (l.frame+88) = l.singles
  /-- Per-block width, packet-bank stride and selector prefix width. -/
  widths : mem (l.frame+61) = l.bc ∧ mem (l.frame+93) = l.bankWidth ∧ mem (l.frame+94) = l.selectorWidth
  /-- Packet bit-bank base and block count in the declaration header. -/
  declaration : mem (mem (l.frame+63)+8) = l.packets ∧ mem (mem (l.frame+63)+7) = l.blocks

/-- Decode the actual shared-memory frame used by the executing team. -/
def Layout.fromFrame (frame : ℕ) (mem : ℕ → ℕ) : Layout where
  frame := frame
  cables := mem (frame+6)
  count := mem (frame+7)
  labels := mem (frame+48)
  alphabet := mem (frame+56)
  ordinals := mem (frame+58)
  cells := mem (frame+72)
  relative := mem (frame+87)
  pairs := mem (frame+91)
  singles := mem (frame+88)
  packets := mem (mem (frame+63)+8)
  blocks := mem (mem (frame+63)+7)
  bc := mem (frame+61)
  bankWidth := mem (frame+93)
  selectorWidth := mem (frame+94)
  team := mem frame

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyCellOperands
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyMaterialize

open CellSparse DiagonalTallyGather

/-- A unary occurrence names its parameter and binary place in the delivered local
record, and its one-bit use flag in the returned assignment bank. -/
def unaryOperand (paramAddr placeAddr refAddr bitAddr i j : ℕ) (b : Bool) : Operand :=
  ⟨0,paramAddr,i,refAddr,[(bitAddr,b)],placeAddr,j⟩

end DiagonalTallyMaterialize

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

/-- Constant upper bound for reading one endpoint, with no contribution from its bit span. -/
def visitOverhead (side : Bool) := readRow.slots+(readOwner side).slots+(cache side).slots+6

def Restored (l : Layout) (before mem : ℕ → ℕ) (i : ℕ) (side : Bool) (z : NatState) : Prop :=
  l.Ready z ∧ z.reg 13 = i ∧ z.mem = l.copyEnd before mem i side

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

/-- Fixed metadata budget of a two-sided row visit. -/
def rowOverhead := visitOverhead false + visitOverhead true + 1

/-- Upper clock for a single cable, charging a bit copy only at its owned live endpoints. -/
def rowTicks (l : Layout) (m : ℕ → ℕ) (i : ℕ) :=
  rowOverhead + (l.bits m i false + l.bits m i true)*(scatterStep.slots+1)

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterPaddingLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA VPVNP.BurstRAM HostScatter

/-- Cache contents decoded from the published frame and declaration. -/
def Layout.fromFrame (frame : ℕ) (m : ℕ → ℕ) : Layout :=
  let H := m (frame+63)
  ⟨frame,m (frame+59),m (frame+56),m (m (frame+62)+m (H+5)),m (frame+77),m (frame+57),m (frame+91),
    m (frame+88),m (H+8),m (H+7),m (frame+61),m (frame+93),m (frame+94),m frame⟩

/-- Size of the reserved directed bin. -/
def Layout.stride (l : Layout) := l.blocks*l.bc

/-- Input and output owner read the source and target digits respectively. -/
def Layout.label (l : Layout) (key : ℕ) (side : Bool) := if side then key%l.labels else key/l.labels

/-- Physical address of the group-owner lookup. -/
def Layout.ownerAt (l : Layout) (key : ℕ) (side : Bool) := l.owners+(l.label key side/l.place)%l.groups

/-- Physical group assignment of the selected endpoint. -/
def Layout.owner (l : Layout) (m : ℕ → ℕ) (key : ℕ) (side : Bool) := m (l.ownerAt key side)

/-- The cached physical host address routine is applied from the occupied width to
the end of this bin. Its destination is unused by this read-only verification. -/
def Layout.fields (l : Layout) (m : ℕ → ℕ) (key : ℕ) (side : Bool) : BitFields :=
  let used := m (l.widths+key)
  let metadata := l.triples+3*key
  ⟨l.stride-used,key,used,m metadata,m (metadata+1),m (metadata+2),side.toNat,0,
    l.singles,l.packets,l.blocks,l.bc,l.bankWidth,l.selectorWidth⟩

/-- Word bounds on the genuinely executed directory arithmetic and physical bit reads. -/
structure Layout.Fits (l : Layout) (w : ℕ) (m : ℕ → ℕ) : Prop where
  groups : 0 < l.groups
  place : 0 < l.place
  labels : 0 < l.labels
  count : l.count < 2^w
  stride : l.stride < 2^w
  owner : ∀ key < l.count, ∀ side, l.ownerAt key side < 2^w
  widthAddress : ∀ key < l.count, l.widths+key < 2^w
  tripleAddress : ∀ key < l.count, l.triples+3*key+2 < 2^w
  used : ∀ key < l.count, m (l.widths+key) ≤ l.stride
  bits : ∀ key < l.count, ∀ side, l.owner m key side = l.team → (l.fields m key side).Fits w

/-- All owned endpoints pass the actual zero tests on every unused physical slot. -/
def Layout.Valid (l : Layout) (m : ℕ → ℕ) : Prop :=
  ∀ key < l.count, ∀ side, l.owner m key side = l.team →
    ∀ j < (l.fields m key side).width, m ((l.fields m key side).source j) = 0

/-- Number of physical padding slots actually assigned to this team and endpoint. -/
def Layout.assigned (l : Layout) (m : ℕ → ℕ) (key : ℕ) (side : Bool) :=
  if l.owner m key side = l.team then (l.fields m key side).width else 0

end Cube.Padding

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

/-- Actual frame, declaration and selected powers-table addresses are representable. -/
structure HeaderFits (w frame : ℕ) (mem : ℕ → ℕ) : Prop where
  frameEnd : frame+94 < 2^w
  declarationEnd : mem (frame+63)+8 < 2^w
  selectedPower : mem (frame+62)+mem (mem (frame+63)+5) < 2^w
  pairs : mem (frame+56)*mem (frame+56) < 2^w

end Cube.Padding

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedVertexFold
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open Cube Cube.Physical Cube.Physical.Owned Cube.Physical.VertexIndex

variable {n d blocks : ℕ}

/-- Optional local trial, also defined past the end of the finite counter for
the natural prefix recursion. -/
def packetAtNat (i : Fin (n+1)) (pair : Symbols d) (k : ℕ) : Option (Packet n d blocks) :=
  if hk : k < packetTrials n d blocks then packetTrial i pair ⟨k,hk⟩ else none

/-- Once a packet is selected its row order, orientation and global bank address
agree with the arithmetic callback inputs at that counter. -/
theorem selected_fields (i : Fin (n+1)) (pair : Symbols d)
    (t : Fin (packetTrials n d blocks)) (h : packetTrialValid t) :
    let p := (packetRowEquiv i pair ⟨t,h⟩).val
    packetAtNat i pair t.val = some p ∧ p.1.1 i = pair ∧
    p.1.2.toNat = t.val/blocks%2 ∧
    trialPacketIndex d ((d*d)^i.val) blocks pair.val.1.val pair.val.2.val t.val = packetIndex p := by
  refine ⟨by simp [packetAtNat,packetTrial,t.isLt,h],(packetRowEquiv i pair ⟨t,h⟩).property,?_,
    trialPacketIndex_eq i pair ⟨t,h⟩⟩
  change (packetDigits n d blocks t).1.2.toNat = _
  rw [(packetDigits_values t).2.1]
  have hr := Nat.mod_lt (t.val / blocks) (by decide : 0 < 2)
  by_cases he : t.val/blocks%2 = 1
  · simp [he]
  · simp [he]; omega

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedVertexCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open Cube Cube.Physical Cube.Physical.Owned Finset

variable {n d blocks : ℕ}

/-- Number of physically selected packets before a local counter. -/
def selectedPrefix (i : Fin (n+1)) (pair : Symbols d) (k : ℕ) : ℕ :=
  ∑ j ∈ range k, (packetAtNat (blocks := blocks) i pair j).isSome.toNat

/-- The final number of selected packets equals the explicit physical row cardinality. -/
theorem selectedPrefix_end (i : Fin (n+1)) (pair : Symbols d) :
    selectedPrefix (blocks := blocks) i pair (packetTrials n d blocks) = 2*blocks*(d.choose 2)^n := by
  unfold selectedPrefix
  rw [← Fin.sum_univ_eq_sum_range]
  have part (t : Fin (packetTrials n d blocks)) :
      (packetAtNat (blocks := blocks) i pair t.val).isSome.toNat = if packetTrialValid t then 1 else 0 := by
    by_cases h : packetTrialValid t <;> simp [packetAtNat,packetTrial,t.isLt,h]
  simp_rw [part]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← Fintype.card_subtype]
  exact (Fintype.card_congr (packetRowEquiv i pair)).trans (card_packets_row i pair)

/-- Any one selected packet and all earlier output records fit inside the
exact row-sized buffer. -/
theorem selectedPrefix_capacity (i : Fin (n+1)) (pair : Symbols d)
    (t : Fin (packetTrials n d blocks)) (h : packetTrialValid t) :
    selectedPrefix (blocks := blocks) i pair t.val + 1 ≤ 2*blocks*(d.choose 2)^n := by
  rw [← selectedPrefix_end i pair]
  have e : selectedPrefix (blocks := blocks) i pair (t.val+1) =
      selectedPrefix (blocks := blocks) i pair t.val + 1 := by
    unfold selectedPrefix
    rw [sum_range_succ, (selected_fields i pair t h).1]
    rfl
  rw [← e]
  apply sum_le_sum_of_subset_of_nonneg (range_mono t.isLt)
  exact fun _ _ _ => Nat.zero_le _

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterAssignment
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.Assignment

open Crossing Physical VPVNP.MotifBase
open scoped Classical

variable {n d blocks b h K s D : ℕ} {Team : Type*}

/-- Distribute and recombine the finite bits without duplicating an assignment, also
when distinct group symbols or different packets have the same owner. -/
def bitEquiv (u : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (owner : Fin d → Team) :
    (BitIndex b s u → Bool) ≃ Choices b s u i owner where
  toFun f _ k := f k.val
  invFun := lookup
  left_inv _ := rfl
  right_inv f := by
    funext r ⟨k,hk⟩
    subst r
    rfl

/-- At a fixed selector tuple, flatten the singleton, demand and supply assignments
of a physical path into the disjoint sum of their true indices. -/
def payloadEquiv (u : Packet n d blocks → Selector n K h) :
    ((SingleSlot n d blocks (h*b) → Bool) × (Packet n d blocks → Ports (fun _ : Ends n => h*b)) ×
      (∀ p, (packetNetwork D b s (u p)).Assignment)) ≃ (BitIndex b s u → Bool) where
  toFun bits k := match k with
    | .inl z => bits.1 z
    | .inr (.inl (p,e,j)) => bits.2.1 p e j
    | .inr (.inr ⟨p,e,j⟩) => bits.2.2 p e j
  invFun f := (fun z => f (.inl z),fun p e j => f (.inr (.inl (p,e,j))),fun p e j => f (.inr (.inr ⟨p,e,j⟩)))
  left_inv _ := rfl
  right_inv f := by
    funext k
    rcases k with z | (⟨p,e,j⟩|⟨p,e,j⟩) <;> rfl

variable {P : Type*} {bits : P → ℕ} {Cell : Type} [DecidableEq Cell]
variable (N : Network D P bits) (cell : N.Site → Cell)

/-- The same physical choices when the declaration and greedy group owners are
recomputed separately for each selector tuple. -/
abbrev AdaptiveDistributedPath (n d blocks b h K s : ℕ)
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team) :=
  (∀ c, N.InsideAssignment cell c) ×
    ((u : Packet n d blocks → Selector n K h) × Choices b s u (chosen b s u) (owners u))

/-- Bijection used in the global sum over passing computations. There is one choice of
all routed and local payloads for each selector tuple and physical path, and conversely. -/
def adaptivePathEquiv (n d blocks b h K s : ℕ)
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team) :
    Path N cell n d blocks b h K s ≃ AdaptiveDistributedPath N cell n d blocks b h K s owners where
  toFun a :=
    let u := a.2.2.2.1
    let f := (payloadEquiv (D := D) (b := b) (s := s) u) (a.2.1,a.2.2.1,a.2.2.2.2)
    (a.1,⟨u,bitEquiv u (chosen b s u) (owners u) f⟩)
  invFun a :=
    let u := a.2.1
    let z := (payloadEquiv (D := D) u).symm (lookup a.2.2)
    (a.1,z.1,z.2.1,⟨u,z.2.2⟩)
  left_inv a := rfl
  right_inv a := by
    rcases a with ⟨inside,u,bits⟩
    let W := payloadEquiv (D := D) (b := b) (s := s) u
    let R := bitEquiv (b := b) (s := s) u (chosen b s u) (owners u)
    change ((inside,⟨u,R (W (W.symm (R.symm bits)))⟩) : AdaptiveDistributedPath N cell n d blocks b h K s owners) = _
    rw [W.apply_symm_apply,R.apply_symm_apply]

end Cube.Scatter.Assignment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyPacketEvidence
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyPacketEmit

open VPVNP.BurstRAM RoutingISA Cube Cube.Tally VPVNP.MotifBase DiagonalTallyGather
open DiagonalTallyMaterialize (digitRefsAt)

variable {n b h K s D w : ℕ}

/-- The selected packet term and the physical assignment at one owned vertex.
Only attached ends and incident edges are required by the native execution. -/
structure Visit (n b h K s : ℕ) where
  /-- Runtime address of this packet’s bit bank. -/
  base : ℕ
  /-- Selected cube summand supplied to all incident groups. -/
  selector : Selector n K h
  /-- Cube vertex owned by the current processor group. -/
  vertex : Vertex (n+1)
  /-- Demand-end words of the assigned packet. -/
  ends : Ends n → Fin (h*b) → Bool
  /-- One shared assignment for each directed supply edge. -/
  supply : (e : Edge (n+1)) → Fin (payload (onEdge s) selector.2 e) → Bool

theorem refsAt_of_index (m : Memory w) (p : ℕ) (xs : List (ℕ × Bool))
    (h : ∀ j, (hj : j<xs.length) → (m (p+j)).val=xs[j].1 ∧ (m xs[j].1).val=xs[j].2.toNat) :
    digitRefsAt m p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    have head := h 0 (by simp)
    refine ⟨by simpa using head.1,by simpa using head.2,ih (p+1) ?_⟩
    intro j hj
    have hx := h j.succ (by simpa using hj)
    rw [List.getElem_cons_succ] at hx
    simpa only [Nat.add_assoc,Nat.add_comm 1 j] using hx

end DiagonalTallyPacketEmit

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

structure State (orig : Reg → ℕ) (mem : ℕ → ℕ) (output : ℕ → ℕ)
    (dst len i : ℕ) (z : NatState) : Prop where
  low : ∀ j : Reg, j.val<40 → z.reg j=orig j
  cursor : z.reg 40=i
  bound : z.reg 41=len
  dest : z.reg 42=dst
  unit : z.reg 43=1
  image : z.mem=written dst output mem i

/-- Every initialized array entry is written by an actual native store. The original
state is otherwise unrestricted, including old contents of the destination interval. -/
theorem array_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (expr : Code) (output : ℕ → ℕ) (dst len : ℕ)
    (hp : expr.protects 44=true) (h0 : (s 40).val=0) (hn : (s 41).val=len)
    (hd : (s 42).val=dst) (hu : (s 43).val=1) (hroom : dst+len<2^w)
    (value : ∀ (i : ℕ), i<len → ∀ z : NatState,
      (∀ j : Reg, j.val<40 → z.reg j=(s j).val) → z.reg 40=i → z.reg 43=1 →
      expr.safeReadOnly w (readings pub) z.mem z.reg ∧
        expr.evalNat (readings pub) z.mem z.reg 50=output i) :
    ∃ es t mt, Runs pub mac (array expr) s m es t mt ∧
      traceCost es ≤ len*(expr.slots+save.slots+1)+1 ∧
      readings mt=written dst output (readings m) len ∧
      (∀ j : Reg, j.val<40 → t j=s j) := by
  let P := State (readings s) (readings m) output dst len
  have step (i : ℕ) (hi : i<len) (u : Bank w) (mu : Memory w) (hs : P i (.ofWords u mu)) :
      BoundedRun pub mac (.seq expr save) u mu (expr.slots+save.slots) (P (i+1)) := by
    let z := NatState.ofWords u mu
    change P i z at hs
    obtain ⟨lo,ci,bn,de,un,mi⟩ := hs
    obtain ⟨safe,val⟩ := value i hi z lo ci un
    obtain ⟨a,u₁,r₁,c₁,e₁⟩ := expr.runReadOnly pub mac mu u safe
    let z₁ := NatState.ofWords u₁ mu
    have stable (j : Reg) (hj : j.val<44) : z₁.reg j=z.reg j :=
      (congrFun e₁ j).trans (expr.evalNat_protected _ _ _ hp _ hj)
    have ci₁ := (stable 40 (by decide)).trans ci
    have bn₁ := (stable 41 (by decide)).trans bn
    have de₁ := (stable 42 (by decide)).trans de
    have un₁ := (stable 43 (by decide)).trans un
    have val₁ : z₁.reg 50=output i := (congrFun e₁ 50).trans val
    have safe₁ : save.fixedSafe w (readings pub) z₁ := by
      simp [save,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
        Function.update,addressOpFits,ci₁,de₁,un₁]; omega
    obtain ⟨b,y,my,r₂,c₂,e₂⟩ := save.runFixed pub mac u₁ mu safe₁
    refine ⟨_,y,my,r₁.seq r₂,?_,?_⟩
    · rw [show traceCost (a++b)=traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..]; omega
    · rw [e₂]
      change P (i+1) (save.fixedEval (readings pub) z₁)
      constructor
      case low =>
        intro j hj
        have h40 : j≠40 := by rintro rfl; exact (by decide : ¬ (40 : Reg).val<40) hj
        have h54 : j≠54 := by rintro rfl; exact (by decide : ¬ (54 : Reg).val<40) hj
        simpa [save,Code.block,Code.fixedEval,Code.evalNat,Function.update,h40,h54] using
          (stable j (by omega)).trans (lo j hj)
      case image =>
        have mem₁ : z₁.mem=written dst output (readings m) i := mi
        simp [save,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,ci₁,de₁,val₁,
          mem₁,written_step]
      all_goals simp [save,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,ci₁,bn₁,de₁,un₁]
  have init : P 0 (.ofWords s m) := ⟨fun _ _ => rfl,h0,hn,hd,hu,by funext j; simp [written,NatState.ofWords]⟩
  obtain ⟨es,t,mt,r,hcost,endState⟩ := run_counted_loop pub mac 40 41 (.seq expr save)
    len (expr.slots+save.slots) P (fun _ _ h => ⟨h.cursor,h.bound⟩) step 0 (by omega) s m init
  exact ⟨es,t,mt,r,by simpa using hcost,endState.image,fun j hj => Fin.ext (endState.low j hj)⟩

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

/-- Values of the stable caller registers. -/
structure Frame.Loaded (f : Frame) (r : Reg → ℕ) : Prop where
  /-- Parameter-coordinate offset. -/
  parameters : r 9=f.parameters
  /-- Fixed gadget count. -/
  gadgets : r 10=f.gadgets
  /-- Bit width of each gadget count. -/
  width : r 11=f.width
  /-- Physical zero-word address. -/
  zeroAddr : r 12=f.zeroAddr
  /-- Decoded metadata base. -/
  side : r 20=f.side
  /-- Current bundle multiplicity. -/
  copies : r 21=f.copies
  /-- Current absolute report cursor. -/
  external : r 22=f.external
  /-- Current five-word descriptor cursor. -/
  descriptors : r 30=f.descriptors
  /-- Current reference cursor. -/
  refs : r 31=f.refs
  /-- Number of previously appended operands. -/
  prior : r 32=f.prior

end DiagonalTallyOperandArray

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyOperandExprProof
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyOperandArray

open RoutingISA

variable (f : Frame) (k : Kind) {w : ℕ} (fit : f.Fits k w)
include fit

/-- Every expression for a reference uses a positive divisor exactly when it is executed. -/
theorem refExpr_correct (pub : Arg → ℕ) (z : NatState) (i : ℕ) (h : i<f.nrefs k)
    (load : f.Loaded z.reg) (idx : z.reg 40=i) (unit : z.reg 43=1) :
    (refExpr k).safeReadOnly w pub z.mem z.reg ∧
      (refExpr k).evalNat pub z.mem z.reg 50=f.refValue k i := by
  have hend := fit.externalEnd
  obtain ⟨_,_,width,_,_,_,ext,_,_,_⟩ := load
  cases k with
  | unary =>
    simp [refExpr,Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,Frame.refValue,ext,idx]
    omega
  | count =>
    change i<f.gadgets*f.width at h
    change f.external+f.gadgets*f.width<2^w at hend
    have hp : 0<f.width := by
      by_contra! hz
      have e : f.width=0 := by omega
      simp [e] at h
    have modlt := Nat.mod_lt i hp
    have modle := Nat.mod_le i f.width
    have divlt := (Nat.div_lt_iff_lt_mul hp).mpr h
    have prod := Nat.mul_le_mul_right f.width (Nat.succ_le_of_lt divlt)
    rw [Nat.succ_mul] at prod
    have split := Nat.div_add_mod' i f.width
    simp [refExpr,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,addressOp,
      idx,unit,width,ext,Frame.refValue]
    omega

/-- The physical row contains exactly the five fields expected by the operand
materializer, including the last cursor, on all marked copies and all gadgets. -/
theorem fieldExpr_correct (pub : Arg → ℕ) (z : NatState) (i : ℕ) (h : i<5*f.nrows k)
    (load : f.Loaded z.reg) (idx : z.reg 40=i) (unit : z.reg 43=1) :
    (fieldExpr k).safeReadOnly w pub z.mem z.reg ∧
      (fieldExpr k).evalNat pub z.mem z.reg 50=f.field k i := by
  obtain ⟨par,_,width,zeroAddr,side,copies,_,_,refs,_⟩ := load
  have hsmall := fit.small
  have sBound := fit.sideEnd
  have rBound := fit.refsEnd
  have cBound := fit.coordinateEnd
  have row : i/5<f.nrows k := by omega
  cases k with
  | unary =>
    change i/5<f.marked*f.copies at row
    change f.refs+f.marked*f.copies<2^w at rBound
    have hp : 0<f.copies := by
      by_contra! hz
      have e : f.copies=0 := by omega
      simp [e] at row
    have source : i/5/f.copies<f.marked := (Nat.div_lt_iff_lt_mul hp).mpr row
    by_cases c0 : i%5=0 <;> by_cases c1 : i%5=1 <;> by_cases c2 : i%5=2 <;> by_cases c3 : i%5=3 <;>
      simp [fieldExpr,Frame.field,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,addressOp,
        idx,unit,copies,side,refs,c0,c1,c2,c3] <;> omega
  | count =>
    change i/5<f.gadgets at row
    change f.refs+f.gadgets*f.width<2^w at rBound
    have prod := Nat.mul_le_mul_right f.width (Nat.succ_le_of_lt row)
    rw [Nat.succ_mul] at prod
    by_cases c0 : i%5=0 <;> by_cases c1 : i%5=1 <;> by_cases c2 : i%5=2 <;> by_cases c3 : i%5=3 <;>
      simp [fieldExpr,Frame.field,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,addressOp,
        idx,unit,width,zeroAddr,par,refs,c0,c1,c2,c3] <;> omega

end DiagonalTallyOperandArray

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

/-- This fixed constant covers the two metadata stages, owner branch and bit-loop initialization. -/
def overhead := 64

/-- The physical time is linear in the number of candidate pairs plus actual assigned slots. -/
def Layout.budget (l : Layout) (m : ℕ → ℕ) :=
  setup.slots+2+l.count*(2*overhead+2)+bitCost*∑ i ∈ range l.count, (l.assigned m i false+l.assigned m i true)

def good (l : Layout) (before : ℕ → ℕ) (i : ℕ) (side : Bool) :=
  l.owner before i side = l.team → ∀ j < (l.fields before i side).width, before ((l.fields before i side).source j)=0

end Cube.Padding

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteDiagonalUnitTraceProduct
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamRAM FieldProcessor
open scoped Classical

variable {w : ℕ}

/-- The architectural action of every event in a deterministic fragment is ordinary. -/
theorem ordinary_of_deterministic {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (r : Runs pub mac c s m es t mt) (hd : c.deterministic = true) :
    ∀ e ∈ es, ∃ probe, e.action = .ordinary probe := by
  induction r with
  | @atom c s m a t sg bits hc ha step =>
    intro e he
    obtain rfl := List.mem_singleton.mp he
    change ∃ probe, a = .ordinary probe
    cases c <;> try cases hc <;> try cases hd <;> try exact ⟨_,(Option.some.inj ha).symm⟩
    case atom.binary.refl.refl op dst x y =>
      by_cases hz : (op = .div ∨ op = .mod) ∧ s y = 0 <;> simp [Code.atom,hz,Instr.action] at ha
      exact ⟨_,ha.symm⟩
  | seq first second ih ih' =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hd
    intro e he
    exact (List.mem_append.mp he).elim (ih ha e) (ih' hb e)
  | ifEq h ih | ifLt h ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hd
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨none, rfl⟩
    · exact ih (by split <;> assumption) e he
  | choose => contradiction
  | whileDone h =>
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨none,rfl⟩
  | whileStep guard body tail ih ih' =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨none,rfl⟩
    · exact (List.mem_append.mp he).elim (ih hd e) (ih' hd e)

variable {Q Γ : Type} {F : Type*} [Field F] {p r k a m g : ℕ}

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedVertexReadout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open Cube Cube.Physical Cube.Physical.Owned Cube.Physical.VertexIndex Finset

variable {n d blocks : ℕ}

theorem prefix_mono (i : Fin (n+1)) (pair : Symbols d) {k l : ℕ} (h : k ≤ l) :
    selectedPrefix (blocks := blocks) i pair k ≤ selectedPrefix (blocks := blocks) i pair l :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => Nat.zero_le _

/-- The counter's emitted prefix ranks enumerate every compact packet slot
exactly once. The inverse exists because the strict row cardinality is exact. -/
noncomputable def densePacketEquiv (i : Fin (n+1)) (pair : Symbols d) :
    {t : Fin (packetTrials n d blocks) // packetTrialValid t} ≃ Fin (2*blocks*(d.choose 2)^n) := by
  let rank (t : {t : Fin (packetTrials n d blocks) // packetTrialValid t}) : Fin (2*blocks*(d.choose 2)^n) :=
    ⟨selectedPrefix (blocks := blocks) i pair t.val.val,selectedPrefix_capacity i pair t.val t.property⟩
  refine Equiv.ofBijective rank ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩)
  · intro x y e
    have strict (u v : {t : Fin (packetTrials n d blocks) // packetTrialValid t}) (h : u.val < v.val) :
        (rank u).val < (rank v).val := by
      have step : selectedPrefix (blocks := blocks) i pair (u.val.val+1) =
          selectedPrefix (blocks := blocks) i pair u.val.val+1 := by
        unfold selectedPrefix
        rw [sum_range_succ, (selected_fields i pair u.val u.property).1]
        rfl
      have le := prefix_mono (blocks := blocks) i pair (k := u.val.val+1) (l := v.val.val) h
      change selectedPrefix (blocks := blocks) i pair u.val.val < _
      rwa [step] at le
    obtain h | h | h := lt_trichotomy x.val y.val
    · exact ((strict x y h).ne (congrArg Fin.val e)).elim
    · exact Subtype.ext h
    · exact ((strict y x h).ne (congrArg Fin.val e.symm)).elim
  · exact (Fintype.card_congr (packetRowEquiv i pair)).trans ((card_packets_row i pair).trans (Fintype.card_fin _).symm)

end RoutingISA.OwnedVertex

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

/-- Only a unary block consumes the dynamically decoded mark count. -/
def Frame.countAt (f : Frame) (k : Kind) (m : ℕ → ℕ) : Prop :=
  match k with | .count => True | .unary => m f.side=f.marked

/-- Native upper bound, including every expression and all loop guard ticks. -/
def Frame.cost (f : Frame) (k : Kind) : ℕ := (start k).slots+
  (f.nrefs k*((refExpr k).slots+save.slots+1)+1)+next.slots+
  (5*f.nrows k*((fieldExpr k).slots+save.slots+1)+1)+finish.slots

theorem loaded_congr (f : Frame) (r t : Reg → ℕ) (h : f.Loaded r)
    (eq : ∀ j : Reg, j.val<40 → j≠13 → j≠14 → t j=r j) : f.Loaded t := by
  obtain ⟨a,b,c,d,e,g,i,l,n,p⟩ := h
  constructor <;> first | exact (eq _ (by decide) (by decide) (by decide)).trans a
                        | exact (eq _ (by decide) (by decide) (by decide)).trans b
                        | exact (eq _ (by decide) (by decide) (by decide)).trans c
                        | exact (eq _ (by decide) (by decide) (by decide)).trans d
                        | exact (eq _ (by decide) (by decide) (by decide)).trans e
                        | exact (eq _ (by decide) (by decide) (by decide)).trans g
                        | exact (eq _ (by decide) (by decide) (by decide)).trans i
                        | exact (eq _ (by decide) (by decide) (by decide)).trans l
                        | exact (eq _ (by decide) (by decide) (by decide)).trans n
                        | exact (eq _ (by decide) (by decide) (by decide)).trans p

def ready (r : Reg → ℕ) (dst len : ℕ) : Prop := r 40=0 ∧ r 41=len ∧ r 42=dst ∧ r 43=1

theorem start_ok (f : Frame) (k : Kind) (w : ℕ) (fit : f.Fits k w)
    (pub : Arg → ℕ) (m : ℕ → ℕ) (r : Reg → ℕ) (h : f.Loaded r) (header : f.countAt k m) :
    (start k).safeReadOnly w pub m r ∧
      let t := (start k).evalNat pub m r
      ready t f.refs (f.nrefs k) ∧ t 13=f.nrefs k ∧ t 14=f.nrows k := by
  obtain ⟨_,g,width,_,side,b,_,_,refs,_⟩ := h
  have small := fit.small
  have hw : w≠0 := by rintro rfl; simp at small
  have re := fit.refsEnd
  cases k <;> simp_all [start,ready,Frame.nrefs,Frame.nrows,Frame.countAt,Code.block,Code.safeReadOnly,
    Code.evalNat,Function.update,addressOpFits,addressOp] <;> omega

/-- Both count and unary loops operate on the actual dynamic marked count and write
the exact numerical pointer tables subsequently consumed by materialization. -/
theorem writer_runs {w : ℕ} (f : Frame) (k : Kind) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (h : f.Loaded (readings s)) (fit : f.Fits k w)
    (header : f.countAt k (readings m)) :
    ∃ es t mt, Runs pub mac (writer k) s m es t mt ∧ traceCost es ≤ f.cost k ∧
      readings mt=f.image k (readings m) ∧
      (t 22).val=f.external+f.nrefs k ∧ (t 30).val=f.descriptors+5*f.nrows k ∧
      (t 31).val=f.refs+f.nrefs k ∧ (t 32).val=f.prior+f.nrows k := by
  obtain ⟨safe,st⟩ := start_ok f k w fit (readings pub) (readings m) (readings s) h header
  obtain ⟨a,t₁,r₁,c₁,e₁⟩ := (start k).runReadOnly pub mac m s safe
  rw [← e₁] at st
  obtain ⟨⟨i₁,n₁,d₁,u₁⟩,x₁,y₁⟩ := st
  have l₁ := loaded_congr f _ _ h (fun j hj hn ho => congrArg Fin.val (r₁.keepsReg (by
    have keep : ∀ mode : Kind, ∀ q : Reg, q.val<40 → q≠13 → q≠14 → (start mode).keeps q=true := by intro mode; cases mode <;> decide
    exact keep k j hj hn ho)))
  obtain ⟨b,t₂,m₂,r₂,c₂,e₂,low₂⟩ := array_runs pub mac t₁ m (refExpr k) (f.refValue k)
    f.refs (f.nrefs k) (by cases k <;> decide) i₁ n₁ d₁ u₁ fit.refsEnd (fun i hi z lo idx unit =>
      refExpr_correct f k fit _ z i hi (loaded_congr f _ _ l₁ fun j hj _ _ => lo j hj) idx unit)
  have l₂ := loaded_congr f _ _ l₁ (fun j hj _ _ => congrArg Fin.val (low₂ j hj))
  have x₂ := (congrArg Fin.val (low₂ 13 (by decide))).trans x₁
  have y₂ := (congrArg Fin.val (low₂ 14 (by decide))).trans y₁
  have hsmall := fit.small
  have hw : w≠0 := by rintro rfl; simp at hsmall
  have dr := fit.descEnd
  have safe₃ : next.safeReadOnly w (readings pub) (readings m₂) (readings t₂) := by
    simp [next,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,readings,hw,y₂]
    omega
  obtain ⟨c,t₃,r₃,c₃,e₃⟩ := next.runReadOnly pub mac m₂ t₂ safe₃
  have d₂ := l₂.descriptors
  have st₃ : ready (readings t₃) f.descriptors (5*f.nrows k) := by
    rw [e₃]
    simp [next,ready,Code.block,Code.evalNat,Function.update,addressOp,d₂,y₂,readings] at *
  have l₃ := loaded_congr f _ _ l₂ (fun j hj _ _ => congrArg Fin.val (r₃.keepsReg (by
    have keep : ∀ q : Reg, q.val<40 → next.keeps q=true := by decide
    exact keep j hj)))
  obtain ⟨i₃,n₃,d₃,u₃⟩ := st₃
  obtain ⟨e,t₄,m₄,r₄,c₄,e₄,low₄⟩ := array_runs pub mac t₃ m₂ (fieldExpr k) (f.field k)
    f.descriptors (5*f.nrows k) (by cases k <;> decide) i₃ n₃ d₃ u₃ fit.descEnd (fun i hi z lo idx unit =>
      fieldExpr_correct f k fit _ z i hi (loaded_congr f _ _ l₃ fun j hj _ _ => lo j hj) idx unit)
  have l₄ := loaded_congr f _ _ l₃ (fun j hj _ _ => congrArg Fin.val (low₄ j hj))
  have x₄ : (t₄ 13).val=f.nrefs k := (congrArg Fin.val ((low₄ 13 (by decide)).trans
    (r₃.keepsReg (by decide)))).trans x₂
  have y₄ : (t₄ 14).val=f.nrows k := (congrArg Fin.val ((low₄ 14 (by decide)).trans
    (r₃.keepsReg (by decide)))).trans y₂
  obtain ⟨_,_,_,_,_,_,ext₄,desc₄,refs₄,prior₄⟩ := l₄
  change (t₄ 22).val=f.external at ext₄
  change (t₄ 30).val=f.descriptors at desc₄
  change (t₄ 31).val=f.refs at refs₄
  change (t₄ 32).val=f.prior at prior₄
  have safe₅ : finish.safeReadOnly w (readings pub) (readings m₄) (readings t₄) := by
    have ext := fit.externalEnd
    have ref := fit.refsEnd
    have count := fit.countEnd
    simp [finish,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,addressOp,
      readings,x₄,y₄,ext₄,desc₄,refs₄,prior₄]
    omega
  obtain ⟨g,t,r₅,c₅,e₅⟩ := finish.runReadOnly pub mac m₄ t₄ safe₅
  refine ⟨_,t,m₄,r₁.seq (r₂.seq (r₃.seq (r₄.seq r₅))),?_,?_,?_⟩
  · unfold traceCost
    simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost a+(traceCost b+(traceCost c+(traceCost e+traceCost g))) ≤ _
    unfold Frame.cost
    omega
  · rw [e₄,e₂,Frame.image]
  · change readings t 22=_ ∧ readings t 30=_ ∧ readings t 31=_ ∧ readings t 32=_
    rw [e₅]
    simp [finish,Code.block,Code.evalNat,Function.update,addressOp,readings,x₄,y₄,ext₄,desc₄,refs₄,prior₄]

end DiagonalTallyOperandArray

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyOperandRead
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyOperandArray

open VPVNP.BurstRAM VPVNP.TapeWord RoutingISA DiagonalTallyPacketEmit
open DiagonalTallyMaterialize DiagonalTallyGather

/-- Count bits are gathered most-significant first from their real external addresses. -/
def Frame.countDigits (f : Frame) (g : Fin f.gadgets) (bits : Fin f.width → Bool) : List (ℕ × Bool) :=
  (List.ofFn fun j => (f.external+g.val*f.width+j.val,bits j)).reverse

/-- Unlike private bit-bank indices, these count operands name absolute shared memory. -/
def Frame.countRow (f : Frame) (g : Fin f.gadgets) (bits : Fin f.width → Bool) : Operand :=
  ⟨f.parameters+g.val,f.zeroAddr,0,f.refs+g.val*f.width,f.countDigits g bits,f.zeroAddr,0⟩

end DiagonalTallyOperandArray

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

/-- Meaningful box bytes in the delivered reservation. A separate tally list may use
the rest of that reservation. -/
def Delivered {description : ℕ} (mem : ℕ → ℕ) (slot width : ℕ) (fs : List Factor) : Prop :=
  ∀ b : Fin description, b.val < (siteData width fs).length → mem (slot + b.val) = (siteString width fs b).toNat

end CellSparse.Packet.Source

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteScalarRounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteScalarRounds

open TeamPrivateTape TeamPrivateValue RoutingISA
open scoped Classical BigOperators

variable (F : Type*) [Field F] [Fintype F]
/-- An ordinal in the fixed enumeration of the coefficient field. -/
abbrev Index (F : Type*) [Fintype F] := Fin (Fintype.card F)

/-- Claims on the real external bank in bit-major order. -/
def stream {d : ℕ} (c : Index F → Fin d → Bool) : List Bool :=
  (List.ofFn fun j : Fin d => List.ofFn fun i : Index F => c i j).flatten

end FiniteScalarRounds

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketSiteTail
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Source

/-- Receiving a site string with a tally section supplies the opaque chunk's exact
input precondition, as well as the real bit words for the separate tally reader. -/
theorem siteWithTally_read {description : ℕ} (mem : ℕ → ℕ) (slot width capacity : ℕ)
    (fs : List Factor) (tally : List Bool) (room : (boxBody fs).length ≤ capacity)
    (fits : width+capacity+tally.length ≤ description)
    (received : ∀ b : Fin description, mem (slot+b.val) = (siteWithTally width capacity fs tally b).toNat) :
    Delivered (description := description) mem slot width fs ∧
      ∀ i : Fin tally.length, mem (slot+(width+capacity)+i.val) = tally[i.val].toNat := by
  constructor
  · intro b hb
    have before : b.val < width+capacity := by simp only [siteData,List.length_append,List.length_ofFn] at hb; omega
    simpa [siteWithTally,before] using received b
  · intro i
    have h := received ⟨width+capacity+i.val,by have := i.isLt; omega⟩
    simp only [siteWithTally, Nat.not_lt.mpr (Nat.le_add_right _ _), ite_false,
      Nat.add_sub_cancel_left,List.getElem?_eq_getElem i.isLt,Option.getD_some] at h
    simpa only [Nat.add_assoc] using h

end CellSparse.Packet.Source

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

theorem fields_length (ps : List Position) : (fields ps).length=1+3*ps.length := by
  have h : (ps.flatMap Position.fields).length=3*ps.length := by
    induction ps with
    | nil => rfl
    | cons x xs ih => simp [Position.fields,ih,Nat.mul_succ,Nat.add_comm]; omega
  simp [fields,h,Nat.add_comm]

/-- Exact delivery overhead for one site, including its empty-list encoding. -/
theorem bits_length (H : ℕ) (ps : List Position) : (bits H ps).length = H*(1+3*ps.length) := by
  simp [bits,words,List.length_flatten,List.map_map,Function.comp_def,List.map_const',
    fields_length,Nat.mul_comm]

theorem bitsAt_of_values {w : ℕ} (m : Memory w) (p : ℕ) (xs : List Bool)
    (h : ∀ j, (hj : j<xs.length) → (m (p+j)).val=xs[j].toNat) : DiagonalTallyBits.BitsAt m p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨?_,ih (p+1) ?_⟩
    · have hh := h 0 (by simp)
      rw [Nat.add_zero] at hh
      exact hh
    intro j hj
    have a := h j.succ (by simpa using hj)
    rw [List.getElem_cons_succ] at a
    simpa only [Nat.add_assoc,Nat.add_comm 1 j] using a

/-- Reading a flat bit string as an ordered list of fields loses neither addresses nor bits. -/
theorem wordsAt_of_flat {w : ℕ} (m : Memory w) (p : ℕ) (xs : List (List Bool))
    (h : ∀ j, (hj : j<xs.flatten.length) → (m (p+j)).val=xs.flatten[j].toNat) :
    DiagonalTallyBits.WordsAt m p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    simp only [List.flatten_cons,List.length_append] at h
    refine ⟨bitsAt_of_values m p b ?_,ih (p+b.length) ?_⟩
    · intro j hj
      have hh := h j (by omega)
      simpa [List.getElem_append_left hj] using hh
    · intro j hj
      have hh := h (b.length+j) (by omega)
      simpa [List.getElem_append_right (by omega : b.length ≤ b.length+j),Nat.add_assoc] using hh

/-- The genuine delivered site string supplies exactly these field words at its
profile-independent offset, while retaining the opaque box's original bytes. -/
theorem delivered_words {description w : ℕ} (m : Memory w) (slot H capacity : ℕ)
    (fs : List CellSparse.Factor) (ps : List Position)
    (hbox : (CellSparse.Packet.Source.boxBody fs).length≤capacity)
    (hsize : H+capacity+(bits H ps).length≤description)
    (received : ∀ j : Fin description, (m (slot+j.val)).val=
      (CellSparse.Packet.Source.siteWithTally H capacity fs (bits H ps) j).toNat) :
    DiagonalTallyBits.WordsAt m (slot+H+capacity) (words H ps) := by
  have tail := (CellSparse.Packet.Source.siteWithTally_read (fun a => (m a).val) slot H capacity fs
    (bits H ps) hbox hsize received).2
  apply wordsAt_of_flat
  intro j hj
  simpa only [bits,Nat.add_assoc] using tail ⟨j,hj⟩

end TallySidecar

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FragmentRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Cube.HostScatter Diagonal.ExternalSew.Fragments VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The physical lengths and pointers used by the sparse fragment scan. -/
structure Layout where
  /-- Host-scatter layout used to read both ends of each cable. -/
  host : Cube.HostScatter.Layout
  /-- Base address of the seven-word data-delivery rows. -/
  deliveries : ℕ
  /-- Number of data-delivery rows to examine. -/
  count : ℕ
  /-- Number of cells with supplied-width and cell-bank entries. -/
  cells : ℕ
  /-- Base address of the indirect frame holding the output pointer and emitted row count. -/
  control : ℕ
  /-- Base address for the four-word records emitted by the cable and data passes. -/
  quads : ℕ

/-- Decode the addresses used by the native program. -/
def Layout.fromFrame (head : ℕ) (m : ℕ → ℕ) : Layout :=
  ⟨Cube.HostScatter.Layout.fromFrame head m,m (head+8),m (head+9),m (head+11),m (head+92),m (m (head+92)+28)⟩

end RoutingISA.FragmentRows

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

namespace FieldSiteDirectory

variable {T : N.Tables F} (S : FieldSiteDirectory N T) (L : FieldPacketPlan N F)

/-- All private work bits of all inherited sparse sites, in their actual local lengths. -/
abbrev Work := ∀ v : N.Site, Fin (S.site v).work → Bool

end FieldSiteDirectory
end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePhysicalNativeAssignments
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Cube.Scatter.Assignment
open scoped BigOperators Classical

variable {D m vMax : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} (N : Network D P bits)
    (cell : N.Site → Cell) (edgeID : N.Edge ↪ Fin m) (siteID : N.Site ↪ Fin vMax) (aux : N.Site → ℕ)

/-- Site staging words required for this fixed outside data and choice of internal wires. -/
abbrev Expected := (c : Cell) → (Fin (guessedSize N cell c) → Bool) →
  ∀ v : {v : N.Site // cell v = c}, Fin (aux v.val) → Bool

/-- The flat native private wires accepted by the site staging checks, before filtering
by the actual arithmetic and Boolean local table entries. -/
abbrev Staged (expected : Expected N cell aux) :=
  {raw : (c : Cell) → Fin (externalBase N cell c aux) → Bool // ∀ c,
    siteWords N cell c siteID aux (privateStaging N cell aux c (raw c)) =
      expected c (privateWires N cell aux c (raw c))}

/-- The staged physical private vectors and the internal edge assignments are in
bijection for this outside data. Both directions use the actual slab index maps. -/
noncomputable def insideEquiv (expected : Expected N cell aux) :
    Staged N cell siteID aux expected ≃ ((c : Cell) → N.InsideAssignment cell c) where
  toFun z c := guessedWords N cell c edgeID (privateWires N cell aux c (z.val c))
  invFun inside := ⟨fun c => let wire := (guessedWords N cell c edgeID).symm (inside c)
    Fin.append wire ((siteWords N cell c siteID aux).symm (expected c wire)),by
      intro c
      simp⟩
  left_inv z := by
    apply Subtype.ext
    funext c i
    simp only [Equiv.symm_apply_apply]
    have he := (siteWords N cell c siteID aux).symm_apply_eq.mpr (z.property c).symm
    cases i using Fin.addCases with
    | left i => simp [privateWires,Fin.append_left]
    | right i => rw [Fin.append_right,he]; rfl
  right_inv inside := by
    funext c
    simp

variable {n d blocks b h K s : ℕ} {Team : Type*} [DecidableEq Cell]
variable (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)

/-- Physical chronological assignment space after fixing the outer epoch and bottom-grid
choices: routed packet data first, then one flat, correctly staged private vector per cell. -/
abbrev ChoicesWithCells (expected : Routed (b := b) (s := s) owners → Expected N cell aux) :=
  (q : Routed (b := b) (s := s) owners) × Staged N cell siteID aux (expected q)

/-- Every reconstructed physical path has exactly one set of routed choices and correctly
staged private cell bits, and conversely. The exterior term and team owners are read from
its own selectors. -/
noncomputable def pathEquiv (expected : Routed (b := b) (s := s) owners → Expected N cell aux) :
    ChoicesWithCells N cell siteID aux owners expected ≃ Path N cell n d blocks b h K s := by
  let e : ChoicesWithCells N cell siteID aux owners expected ≃
      AdaptiveDistributedPath N cell n d blocks b h K s owners :=
    { toFun z := (insideEquiv N cell edgeID siteID aux (expected z.1) z.2,z.1)
      invFun z := ⟨z.2,(insideEquiv N cell edgeID siteID aux (expected z.2)).symm z.1⟩
      left_inv := fun ⟨q,z⟩ => by simp
      right_inv := fun ⟨inside,q⟩ => by simp }
  exact e.trans (adaptivePathEquiv N cell n d blocks b h K s owners).symm

variable {Hidden : Type*}

/-- The original bottom-grid choices are read from actual flat private vectors before
the remaining staging words are checked against the appropriate completion. -/
abbrev CheckedCells (expected : Hidden → Routed (b := b) (s := s) owners → Expected N cell aux)
    (extract : Routed (b := b) (s := s) owners → ((c : Cell) → Fin (externalBase N cell c aux) → Bool) → Hidden) :=
  (q : Routed (b := b) (s := s) owners) × {raw : (c : Cell) → Fin (externalBase N cell c aux) → Bool //
    ∀ c, siteWords N cell c siteID aux (privateStaging N cell aux c (raw c)) =
      expected (extract q raw) q c (privateWires N cell aux c (raw c))}

/-- Factoring out the independent bottom-grid witnesses is a bijection whenever their
bits can be recovered from the actual completed private slabs. Thus the native ordering
of selector, routed bits and private cell guesses yields one bottom witness and one
physical path, with no duplicate completions. -/
noncomputable def checkedPathEquiv
    (expected : Hidden → Routed (b := b) (s := s) owners → Expected N cell aux)
    (extract : Routed (b := b) (s := s) owners → ((c : Cell) → Fin (externalBase N cell c aux) → Bool) → Hidden)
    (recovered : ∀ q z (raw : Staged N cell siteID aux (expected z q)), extract q raw.val = z) :
    CheckedCells N cell siteID aux owners expected extract ≃ (Hidden × Path N cell n d blocks b h K s) := by
  let recover : CheckedCells N cell siteID aux owners expected extract ≃
      (Σ z, ChoicesWithCells N cell siteID aux owners (expected z)) :=
    { toFun := fun ⟨q,raw⟩ => ⟨extract q raw.val,q,raw.val,raw.property⟩
      invFun := fun ⟨z,q,raw⟩ => ⟨q,raw.val,by
        rw [recovered q z raw]
        exact raw.property⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨z,q,⟨raw,stage⟩⟩
        have eq : extract q raw = z := recovered q z ⟨raw,stage⟩
        subst z
        rfl }
  exact (recover.trans (Equiv.sigmaCongrRight fun z => pathEquiv N cell edgeID siteID aux owners (expected z))).trans
    (Equiv.sigmaEquivProd Hidden (Path N cell n d blocks b h K s))

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAFiniteScalarBatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FiniteScalarBatch

open VPVNP.BurstRAM CellDispatch Finset

/-- Recognize a native private call, including a call on a zero-length interval. -/
def isBurst {w : ℕ} (e : TeamRAM.Event w) : Bool := match e.action with
  | .burst .. => true
  | .ordinary .. => false

/-- Every private call in the scalar suffix, in instruction order. -/
def bursts {w : ℕ} (es : List (TeamRAM.Event w)) := es.filter isBurst

theorem noBursts {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c s m es t mt} (run : Runs pub mac c s m es t mt) (h : c.deterministic=true) : bursts es=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro e he
  obtain ⟨p,action⟩ := FiniteDiagonal.ordinary_of_deterministic run h e he
  simp [isBurst,action]

end RoutingISA.FiniteScalarBatch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATypedTaskBuilder
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM Packing.Directory.ISA

/-- Current owner selected by the physical two-word placement table. -/
def Layout.owner (l : Layout) (mem : ℕ → ℕ) (c : ℕ) := mem (l.banks+2*c)

/-- Start of the output owner, argument-address and word-length triple. -/
def Layout.call (l : Layout) (c : ℕ) := l.calls+3*c

/-- The seven task words consumed by the private packet initializer. -/
def Layout.row (l : Layout) (mem : ℕ → ℕ) (c : ℕ) : List ℕ :=
  let inv := l.sorted+l.padded
  [l.sorted+mem (inv+c)+1, l.sorted+mem (inv+(l.stops+c)), mem (l.banks+2*c+1),
    mem (l.offsets+2*l.cables+c)+mem (l.tails+c), l.scratch+l.scratchStride*c,
    l.bursts+l.burstStride*c, l.call c]

/-- Number of owned tasks strictly before the named global cell. -/
def Layout.before (l : Layout) (mem : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | c+1 => l.before mem c + if l.owner mem c = l.team then 1 else 0

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteDiagonalCubeRawTapes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldSiteDirectory

open Crossing Packing.CellAddresses BorderVNP.Cube BorderVNP.Cube.Physical Physical.NativeAssignments
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable {D m teams : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] {T : N.Tables F} (S : FieldSiteDirectory N T) (L : FieldPacketPlan N F)
  (siteID : N.Site ↪ Fin m)
  (owners : (Packet L.dimension L.alphabet L.blocks → Selector L.dimension L.alternatives L.copies) →
    Fin L.alphabet → Fin teams)

/-- The true size of each inherited work slab. -/
abbrev workWidth (v : N.Site) := (S.site v).work

/-- Every bit of the actual flat private region of each cell. -/
abbrev FlatWork := ∀ c : L.Cell, Fin (externalBase N L.cell c S.workWidth) → Bool

/-- Read the unique inherited work word at its real local site interval. -/
noncomputable def workOfFlat (raw : S.FlatWork L) : S.Work := fun v =>
  siteWords N L.cell (L.cell v) siteID S.workWidth
    (privateStaging N L.cell S.workWidth (L.cell v) (raw (L.cell v))) ⟨v,rfl⟩

/-- In each cell the private suffix of the real tape recovers all its
sites' private work vectors at their physical slab offsets. -/
theorem workOfFlat_cell (raw : S.FlatWork L) (c : L.Cell) (v : {v : N.Site // L.cell v = c}) :
    S.workOfFlat L siteID raw v.val =
    siteWords N L.cell c siteID S.workWidth (privateStaging N L.cell S.workWidth c (raw c)) v := by
  rcases v with ⟨v,hv⟩
  subst c
  rfl

/-- One assignment of the actual shared and co-located payload lanes and
one independent physical work vector per cell. -/
abbrev RoutedRaw :=
  Routed (b := L.bitWidth) (s := L.supply) owners × S.FlatWork L

/-- The entire raw field evaluator choice space is the product of the
original site work vectors and all independently assigned post-cube bits. -/
noncomputable def routedRawEquiv : S.RoutedRaw L owners ≃ (S.Work × L.Path) := by
  let expected (work : S.Work) (_ : Routed (b := L.bitWidth) (s := L.supply) owners) :
      Expected N L.cell S.workWidth := fun _ _ v => work v.val
  let extract (_ : Routed (b := L.bitWidth) (s := L.supply) owners) (raw : S.FlatWork L) :=
    S.workOfFlat L siteID raw
  let checked : S.RoutedRaw L owners ≃ CheckedCells N L.cell siteID S.workWidth owners expected extract :=
    { toFun := fun ⟨q,raw⟩ => ⟨q,raw,fun c => funext (fun v => (S.workOfFlat_cell L siteID raw c v).symm)⟩
      invFun := fun ⟨q,raw⟩ => ⟨q,raw.val⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply checked.trans
  apply NativeAssignments.checkedPathEquiv N L.cell S.edgeID siteID S.workWidth owners expected extract
  intro q work raw
  funext v
  exact congrFun (raw.property (L.cell v)) ⟨v,rfl⟩

end FiniteDiagonal.FieldSiteDirectory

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

/-- Concatenation of packet fragments is chronological composition of their stores. -/
theorem write_append (m : ℕ → ℕ) (a : ℕ) (xs ys : List ℕ) :
    write m a (xs++ys) = write (write m a xs) (a+xs.length) ys := by
  induction xs generalizing m a with
  | nil => simp [write]
  | cons x xs ih => simp only [List.cons_append,List.length_cons,write,ih]; congr 1; omega

/-- Each output word equals the corresponding scalar in the packet. -/
theorem write_read (m : ℕ → ℕ) (a : ℕ) (xs : List ℕ) (i : Fin xs.length) :
    write m a xs (a+i) = xs[i] := by
  induction xs generalizing m a with
  | nil => exact i.elim0
  | cons x xs ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Fin.val_zero,Nat.add_zero,write]
      rw [write_outside _ _ _ _ (Or.inl (by omega)),Function.update_self]
      rfl
    · simpa [write,Nat.add_assoc,Nat.add_comm 1] using ih (Function.update m a x) (a+1) k

theorem push_eval (pub : Arg → ℕ) (z : NatState) (rs : List Reg)
    (unit : z.reg 42 = 1) (fresh : 28 ∉ rs) :
    (push rs).fixedEval pub z =
      ⟨Function.update z.reg 28 (z.reg 28 + rs.length), write z.mem (z.reg 28) (rs.map z.reg)⟩ := by
  induction rs generalizing z with
  | nil => simp [push,Code.fixedEval,Code.evalNat,write,Function.update_eq_self]
  | cons r rs ih =>
    let u : NatState := ⟨Function.update z.reg 28 (z.reg 28+1),
      Function.update z.mem (z.reg 28) (z.reg r)⟩
    have htail : 28 ∉ rs := fun h => fresh (.tail _ h)
    have hu : u.reg 42 = 1 := by simpa [u] using unit
    have hmap : rs.map u.reg = rs.map z.reg := by
      apply List.map_congr_left
      intro v hv
      have hne : v ≠ (28 : Reg) := by rintro rfl; exact htail hv
      exact Function.update_of_ne hne ..
    have head : (push (r::rs)).fixedEval pub z = (push rs).fixedEval pub u := by
      simp [push,Code.fixedEval,Code.evalNat,addressOp,unit,u]
    rw [head,ih u hu htail,hmap]
    simp [u,write,Function.update_idem,Nat.add_assoc,Nat.add_comm 1]

theorem push_safe (pub : Arg → ℕ) (w : ℕ) (z : NatState) (rs : List Reg)
    (unit : z.reg 42 = 1) (fit : z.reg 28 + rs.length < 2^w) :
    (push rs).fixedSafe w pub z := by
  induction rs generalizing z with
  | nil => trivial
  | cons r rs ih =>
    let u : NatState := ⟨Function.update z.reg 28 (z.reg 28+1),
      Function.update z.mem (z.reg 28) (z.reg r)⟩
    have hu : u.reg 42 = 1 := by simpa [u] using unit
    have hf : u.reg 28 + rs.length < 2^w := by simpa [u,Nat.add_assoc,Nat.add_comm 1] using fit
    have tail := ih u hu hf
    simp only [push,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,
      unit,true_and]
    exact ⟨by simp only [List.length_cons] at fit; omega,tail⟩

/-- The static ABI inputs held through all loop iterations. -/
def Frame.static (f : Frame) (z : NatState) : Prop :=
  z.reg 19 = f.orig ∧ z.reg 20 = f.side ∧ z.reg 21 = f.copies ∧
  z.reg 25 = f.base ∧ z.reg 26 = f.stride ∧ z.reg 27 = f.cap

/-- The frozen register interface at the start of the fragment. -/
def Frame.loaded (f : Frame) (z : NatState) : Prop :=
  f.static z ∧ z.reg 24 = f.useStart ∧ z.reg 28 = f.dst ∧ z.reg 29 = f.previousRows

/-- The prefix occupies exactly nine words per source regardless of the bundle multiplicity. -/
theorem Frame.rows_words_length (f : Frame) (rel : ℕ → ℕ) (n : ℕ) :
    ((f.rows rel n).flatMap Packet.record).length = 9*n := by
  induction n with
  | zero => simp [rows]
  | succ n ih => simp [rows,ih,equalRow,Packet.record,Packet.port,Nat.mul_succ]

end Packing.BottomReports.Writer

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedReportWriterRun
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.Writer

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM CellSparse

/-- The input count and relative lane words actually read from the decoded sidecar. -/
def Frame.input (f : Frame) (n : ℕ) (rel : ℕ → ℕ) (m : ℕ → ℕ) : Prop :=
  m f.side = n ∧ ∀ i < n, m (f.side+3*(i+1)) = rel i

structure Scan (f : Frame) (m₀ : ℕ → ℕ) (rel : ℕ → ℕ) (n i : ℕ) (z : NatState) : Prop where
  fixed : f.static z
  useLane : z.reg 24 = f.useStart+i*f.copies
  output : z.reg 28 = f.dst+9*i
  recordCount : z.reg 29 = f.previousRows+i
  index : z.reg 40 = i
  bound : z.reg 41 = n
  one : z.reg 42 = 1
  zero : z.reg 43 = 0
  three : z.reg 44 = 3
  image : z.mem = write m₀ f.dst ((f.rows rel i).flatMap Packet.record)

theorem initial (pub : Arg → ℕ) (f : Frame) (w n : ℕ) (rel : ℕ → ℕ)
    (fit : f.Fits w n rel) (z : NatState) (loaded : f.loaded z) (supplied : f.input n rel z.mem) :
    setup.fixedSafe w pub z ∧ Scan f z.mem rel n 0 (setup.fixedEval pub z) := by
  obtain ⟨⟨h19,h20,h21,h25,h26,h27⟩,h24,h28,h29⟩ := loaded
  have hd := fit.dst_end
  have hn := supplied.1
  have hw : w ≠ 0 := by rintro rfl; simp at hd
  constructor
  · simp [setup,Code.block,Code.fixedSafe,Code.safeReadOnly,hw]; omega
  · constructor <;>
      simp [Frame.static,setup,Code.block,Code.fixedEval,Code.evalNat,Function.update,
        h19,h20,h21,h25,h26,h27,h24,h28,h29,hn,Frame.rows,write]

theorem iteration (pub : Arg → ℕ) (f : Frame) (w n : ℕ) (m₀ rel : ℕ → ℕ)
    (fit : f.Fits w n rel) (supplied : f.input n rel m₀) (i : ℕ) (hi : i < n)
    (z : NatState) (h : Scan f m₀ rel n i z) :
    body.fixedSafe w pub z ∧ Scan f m₀ rel n (i+1) (body.fixedEval pub z) := by
  obtain ⟨h19,h20,h21,h25,h26,h27⟩ := h.fixed
  have hsep : f.side+3*(i+1) < f.dst ∨
      f.dst+((f.rows rel i).flatMap Packet.record).length ≤ f.side+3*(i+1) := by
    rw [f.rows_words_length]
    rcases fit.disjoint with hdis | hdis <;> omega
  have hread : z.mem (f.side+3*(i+1)) = rel i := by
    rw [h.image,write_outside _ _ _ _ hsep]
    exact supplied.2 i hi
  have haddr := fit.side_end
  have hrow := fit.row_base i hi
  have hout := fit.dst_end
  have hcnt := fit.count_end
  have huse := fit.use_end
  have hmul : (i+1)*f.copies ≤ n*f.copies := Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at hmul
  let a := readLane.fixedEval pub z
  have ar : a.reg = Function.update (Function.update z.reg 45 (f.side+3*(i+1))) 46 (f.base+rel i) := by
    simp [a,readLane,Code.block,Code.fixedEval,Code.evalNat,addressOp,Function.update_idem,
      h.index,h.one,h.three,h20,h25,Nat.mul_comm (i+1) 3,hread]
  have am : a.mem = z.mem := rfl
  have au : a.reg 42 = 1 := by simp [ar,h.one]
  have ao : a.reg 28 = f.dst+9*i := by simp [ar,h.output]
  have aw : equalRegs.map a.reg = Packet.record (f.equalRow i (rel i)) := by
    simp [equalRegs,ar,h21,h26,h.one,h.useLane,Frame.equalRow,Packet.record,Packet.port,stagedPort,usePort]
  let b := (push equalRegs).fixedEval pub a
  have be : b = ⟨Function.update a.reg 28 (f.dst+9*i+9),
      write z.mem (f.dst+9*i) (Packet.record (f.equalRow i (rel i)))⟩ := by
    rw [show b = _ from push_eval pub a equalRegs au (by decide),aw,am,ao]
    rfl
  constructor
  · change readLane.fixedSafe w pub z ∧ (push equalRegs).fixedSafe w pub a ∧ advance.fixedSafe w pub b
    refine ⟨?_,push_safe pub w a equalRegs au (by rw [ao]; change _+9 < _; omega),?_⟩
    · simp [readLane,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,
        addressOp,Function.update,h.index,h.one,h.three,h20,h25,Nat.mul_comm (i+1) 3,hread]
      omega
    · simp [advance,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,
        addressOp,Function.update,be,ar,h.useLane,h21,h.recordCount,h.one,h.index]
      omega
  · change Scan f m₀ rel n (i+1) (advance.fixedEval pub b)
    constructor <;>
      simp [advance,Code.block,Code.fixedEval,Code.evalNat,addressOp,be,ar,Function.update,
        Frame.static,h19,h20,h21,h25,h26,h27,h.useLane,h.recordCount,h.index,h.bound,h.one,h.zero,
        h.three,Frame.rows,List.flatMap_append,write_append,f.rows_words_length,h.image,
        Nat.succ_mul,Nat.add_assoc]
    omega

/-- Observable registers and memory after writing the whole packet. -/
structure Frame.Result (f : Frame) (n : ℕ) (rel m₀ : ℕ → ℕ) (z : NatState) : Prop where
  /-- The use cursor advances by the number of sources times the bundle multiplicity. -/
  useLane : z.reg 24 = f.useStart+n*f.copies
  /-- Nine words per equality and six for the final zero record. -/
  output : z.reg 28 = f.dst+9*n+6
  /-- One binding for each listed position and one for the unused suffix. -/
  count : z.reg 29 = f.previousRows+n+1
  /-- The entire resulting word memory, including all addresses outside the packet. -/
  image : z.mem = write m₀ f.dst (((f.rows rel n)++[f.zeroRow n]).flatMap Packet.record)

theorem finalStep (pub : Arg → ℕ) (f : Frame) (w n : ℕ) (m₀ rel : ℕ → ℕ)
    (fit : f.Fits w n rel) (z : NatState) (h : Scan f m₀ rel n n z) :
    finish.fixedSafe w pub z ∧ f.Result n rel m₀ (finish.fixedEval pub z) := by
  obtain ⟨h19,_,h21,h25,h26,h27⟩ := h.fixed
  let a := tailLane.fixedEval pub z
  have ar : a.reg = Function.update (Function.update z.reg 47 (f.cap-n)) 46 (f.base+(f.orig+n)) := by
    simp [a,tailLane,Code.block,Code.fixedEval,Code.evalNat,addressOp,Function.update_idem,
      h19,h25,h27,h.bound]
  have am : a.mem = z.mem := rfl
  have au : a.reg 42 = 1 := by simp [ar,h.one]
  have ao : a.reg 28 = f.dst+9*n := by simp [ar,h.output]
  have aw : zeroRegs.map a.reg = Packet.record (f.zeroRow n) := by
    simp [zeroRegs,ar,h21,h26,h.zero,h.one,Frame.zeroRow,Packet.record,Packet.port,stagedPort]
  let b := (push zeroRegs).fixedEval pub a
  have be : b = ⟨Function.update a.reg 28 (f.dst+9*n+6),write z.mem (f.dst+9*n) (Packet.record (f.zeroRow n))⟩ := by
    rw [show b = _ from push_eval pub a zeroRegs au (by decide),aw,am,ao]
    rfl
  constructor
  · change tailLane.fixedSafe w pub z ∧ (push zeroRegs).fixedSafe w pub a ∧
      (Code.binary .add 29 29 42).fixedSafe w pub b
    refine ⟨?_,push_safe pub w a zeroRegs au (by rw [ao]; exact fit.dst_end),?_⟩
    · have hpad := fit.padding_base
      simp [tailLane,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,
        addressOp,Function.update,h19,h25,h27,h.bound,fit.count_le]; omega
    · simpa [Code.fixedSafe,Code.safeReadOnly,addressOpFits,be,ar,h.recordCount,h.one] using fit.count_end
  · change f.Result n rel m₀ ((Code.binary .add 29 29 42).fixedEval pub b)
    constructor <;> simp [Code.fixedEval,Code.evalNat,addressOp,Function.update,be,ar,h.useLane,
      h.recordCount,h.one,h.image,write_append,f.rows_words_length]

/-- Real word-machine run of the fixed writer, including the exact memory image
and cursor changes. The cost includes all probes, loop guards and the empty-source case. -/
theorem program_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (f : Frame) (n : ℕ) (rel : ℕ → ℕ)
    (loaded : f.loaded (.ofWords s m)) (fit : f.Fits w n rel) (supplied : f.input n rel (readings m)) :
    BoundedRun pub mac program s m (28*n+23) (f.Result n rel (readings m)) := by
  obtain ⟨hs,init⟩ := initial (readings pub) f w n rel fit (.ofWords s m) loaded supplied
  have run := (setup.runFixed pub mac s m hs).seq (fun u mu hu => by
    have h₀ : Scan f (readings m) rel n 0 (.ofWords u mu) := hu ▸ init
    have loop := run_counted_loop pub mac 40 41 body n body.slots (Scan f (readings m) rel n)
      (fun _ _ h => ⟨h.index,h.bound⟩) (fun i hi s' m' h => by
        obtain ⟨ha,hb⟩ := iteration (readings pub) f w n (readings m) rel fit supplied i hi (.ofWords s' m') h
        exact (body.runFixed pub mac s' m' ha).mono le_rfl (fun _ he => he ▸ hb))
      0 (Nat.zero_le _) u mu h₀
    exact loop.seq (fun v mv hv => by
      obtain ⟨ha,hb⟩ := finalStep (readings pub) f w n (readings m) rel fit (.ofWords v mv) hv
      exact (finish.runFixed pub mac v mv ha).mono le_rfl (fun _ he => he ▸ hb)))
  exact run.mono (by change 5+((n-0)*(27+1)+1+17) ≤ _; omega) (fun _ h => h)

end Packing.BottomReports.Writer

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATypedTaskMemory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

/-- Natural-word image of a run of consecutive scalar stores. -/
def putNat (mem : ℕ → ℕ) (base : ℕ) : List ℕ → ℕ → ℕ
  | [] => mem
  | v::vs => putNat (Function.update mem base v) (base+1) vs

/-- Chronological shared-memory image through all cells before the given cursor. -/
def Layout.image (l : Layout) (original : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => original
  | c+1 =>
    let m := Function.update (l.image original c) (l.call c) (l.owner original c)
    if l.owner original c = l.team then putNat m (l.tasks+7*l.before original c) (l.row original c) else m

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBundleDirectoryISA
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BundleDirectory

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA

/-- Global frame and the four distinct directory allocations. -/
structure Layout where
  /-- Global ABI frame base. -/
  frame : ℕ
  /-- Address in global frame slot 92 of the 22-word tally-control table. -/
  control : ℕ
  /-- Number of final cells, in frame slot 15. -/
  cells : ℕ
  /-- Number of original retained bundles, in frame slot 66. -/
  bundles : ℕ
  /-- First/past ordinal output array in control word 18. -/
  ranges : ℕ
  /-- Compacted six-word rows in control word 19. -/
  output : ℕ
  /-- Sorted payload bank in control word 20. -/
  payload : ℕ
  /-- Inverse-rank bank in control word 21. -/
  rank : ℕ

/-- The stop markers occur after the start markers and all six-word input rows. -/
def Layout.stopRank (l : Layout) := l.rank+l.cells+6*l.bundles

/-- Absolute addresses of the first and one-past-last actual source words of a cell. -/
def Layout.start (l : Layout) (m : ℕ → ℕ) (c : ℕ) := l.payload+m (l.rank+c)+1

/-- Absolute address of the right marker. -/
def Layout.stop (l : Layout) (m : ℕ → ℕ) (c : ℕ) := l.payload+m (l.stopRank+c)

/-- Header values read from the actual shared frame. -/
def Layout.loaded (l : Layout) (frameBase : ℕ) (m : ℕ → ℕ) : Prop :=
  frameBase = l.frame ∧ m (l.frame+15) = l.cells ∧ m (l.frame+66) = l.bundles ∧
  m (l.frame+92) = l.control ∧ m (l.control+18) = l.ranges ∧ m (l.control+19) = l.output ∧
  m (l.control+20) = l.payload ∧ m (l.control+21) = l.rank

/-- Half-open disjoint allocations; either physical address order is allowed. -/
def apart (a len b size : ℕ) : Prop := a+len ≤ b ∨ b+size ≤ a

/-- End pointers and all addresses used by the native fragment fit the hardware word width. -/
structure Layout.Fits (l : Layout) (w width : ℕ) : Prop where
  /-- The last scalar in the global frame header can be addressed. -/
  frameEnd : l.frame+92 < 2^w
  /-- The last control word can be addressed. -/
  controlEnd : l.control+21 < 2^w
  /-- Capacity of each of the two stable sort banks. -/
  markers : l.cells+6*l.bundles+l.cells ≤ width
  /-- The one-past pointer of the sorted payload bank fits. -/
  payloadEnd : l.payload+width < 2^w
  /-- The one-past pointer of the inverse-rank bank fits. -/
  rankEnd : l.rank+width < 2^w
  /-- The two-word cell range pointer fits, including at termination. -/
  rangesEnd : l.ranges+2*l.cells < 2^w
  /-- The six-word bundle pointer fits, including at termination. -/
  outputEnd : l.output+6*l.bundles < 2^w
  /-- Range words and bundle fields occupy separate banks. -/
  rangesOutput : apart l.ranges (2*l.cells) l.output (6*l.bundles)
  /-- Range writes preserve all live rank words. -/
  rangesRank : apart l.ranges (2*l.cells) l.rank width
  /-- Range writes preserve the sorted source words. -/
  rangesPayload : apart l.ranges (2*l.cells) l.payload width
  /-- Bundle writes preserve the inverse-rank bank. -/
  outputRank : apart l.output (6*l.bundles) l.rank width
  /-- Bundle writes preserve the sorted payload bank. -/
  outputPayload : apart l.output (6*l.bundles) l.payload width

end Packing.BundleDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBundleGroups
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BundleDirectory

open BottomReports

variable {N C : ℕ}

/-- Source ordinals in their original order, filtered by final cell. -/
def sourceRows (owner : Fin N → Fin C) (c : ℕ) : List (Fin N) :=
  (List.finRange N).filter fun i => decide ((owner i).val = c)

/-- Typed bundle rows in the same order as the physical stable section. -/
def groups (owner : Fin N → Fin C) (header : Fin N → BundleHeader) (c : ℕ) : List BundleHeader :=
  (sourceRows owner c).map header

/-- The start ordinal for cell `c`, measured in bundles. -/
def «prefix» (g : ℕ → List BundleHeader) : ℕ → ℕ
  | 0 => 0
  | c+1 => «prefix» g c + (g c).length

@[simp] theorem prefix_zero (g : ℕ → List BundleHeader) : «prefix» g 0 = 0 := rfl

@[simp] theorem mem_sourceRows {owner : Fin N → Fin C} {c : ℕ} {j : Fin N} :
    j ∈ sourceRows owner c ↔ (owner j).val = c := by simp [sourceRows]

end Packing.BundleDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBundleDirectoryImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BundleDirectory

open BottomReports
open BottomReports.Writer (write write_read write_outside)
open RoutingISA.CellPacket

/-- Six consecutive words per site header in the source order of this cell. -/
def cellWords (g : ℕ → List BundleHeader) (c : ℕ) := (g c).flatMap BundleHeader.words

/-- The true sequence of physical writes up to but excluding cell i. -/
def Layout.image (l : Layout) (g : ℕ → List BundleHeader) (m : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => m
  | i+1 =>
    let j := «prefix» g i
    let d := write (l.image g m i) (l.output+6*j) (cellWords g i)
    write d (l.ranges+2*i) [j,«prefix» g (i+1)]

/-- True sorted interval endpoints, rank bounds, and stable words for each cell. -/
structure Layout.Sections (l : Layout) (g : ℕ → List BundleHeader) (width : ℕ) (m : ℕ → ℕ) : Prop where
  /-- Both marker ranks refer to positions inside the sorted array. -/
  rankBound : ∀ c < l.cells, m (l.rank+c) < width ∧ m (l.stopRank+c) < width
  /-- The open interval contains exactly six scalar words per site in this cell. -/
  extent : ∀ c < l.cells, l.start m c+(cellWords g c).length = l.stop m c
  /-- All scalar words in that interval come from the original assigned sites. -/
  words : ∀ c < l.cells, WordsAt m (l.start m c) (cellWords g c)

end Packing.BundleDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteEvaluatorCubeWord
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeWord

open VPVNP BurstRAM RoutingISA FiniteScalarRounds FiniteScalarLibrary FieldProcessor
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F]

/-- The single count digit of the selected field element. -/
noncomputable def indicator (v : F) : Index F → Fin 1 → Bool := fun i _ => decide (i = Fintype.equivFin F v)

/-- Integer stored in the common fixed cube table. It is independent of the
runtime RAM word width, number of packets, and batch size. -/
noncomputable def encode (v : F) : ℕ := TapeWord.value (CompactFrame.frameBits (stream F (indicator v)))

variable {w m : ℕ} {Q : Type}

end FiniteEvaluator.CubeWord

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteEvaluatorCubePacket
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubePacket

open VPVNP.BurstRAM RoutingISA TeamRAM TeamContraction FieldProcessor
open DiagonalTallyPacketEmit BorderVNP.Cube BorderVNP.Cube.Tally FiniteScalarLibrary
open scoped BigOperators Classical

variable {n b h K s w m : ℕ} {Q : Type} {F : Type*} [Field F] [Fintype F]

/-- Physical source of the selected cube entries owned by one team. -/
structure Inputs (n b h K s : ℕ) (F : Type*) where
  /-- Header addresses and owned vertex count. -/
  frame : DiagonalTallyPacketEmit.Frame
  /-- Native visit triples with their actual selectors, vertices and attached bit inputs. -/
  visits : Fin frame.count → Visit n b h K s
  /-- The fixed finite scalar of each cube table row. -/
  entry : TableEntry n b h K s → F
  /-- Start of the scalar table words in shared memory. -/
  table : ℕ
  /-- Start of the owned selected-word column. -/
  dst : ℕ
  /-- Antipodal demand offset. -/
  demand : ℕ

variable (X : Inputs n b h K s F)

end FiniteEvaluator.CubePacket

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyReportModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM TallySidecar DiagonalTallyMaterialize
open Packing.BottomReports

/-- The immutable source of the given flattened position/copy occurrence. -/
def ReportBundle.source (b : ReportBundle) (i : Fin b.useCount) : Position :=
  b.positions[i.val/b.header.copies]'(by
    have hi := i.isLt
    change i.val<b.positions.length*b.header.copies at hi
    have hp : 0<b.header.copies := by
      by_contra! hz
      have e : b.header.copies=0 := by omega
      simp [e] at hi
    exact (Nat.div_lt_iff_lt_mul hp).mpr hi)

/-- A real emitted use row, with the address of the source parameter and exponent, its
own report bit and the corresponding binary increment. -/
def ReportBundle.operand (b : ReportBundle) (q : ReportCursor) (external : ℕ) (i : Fin b.useCount) :
    Operand :=
  let a := q.packed+3*(i.val/b.header.copies)+1
  unaryOperand a (a+1) (q.refs+i.val) (external+i.val) (b.source i).parameter (b.source i).place (b.uses i)

/-- All chronological uses for the grouped bottom bundles, retaining exact physical addresses. -/
def bundleOperands : List ReportBundle → ReportCursor → ℕ → List Operand
  | [],_,_ => []
  | b::bs,q,a => List.ofFn (b.operand q a) ++ bundleOperands bs (q.afterBundle b) (a+b.useCount)

/-- The actual descriptor order of one owned cell, before the final cube suffix. -/
def ReportCell.operands {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) : List Operand :=
  (List.ofFn fun g => (c.countFrame q).countRow g (c.counts g)) ++
    bundleOperands c.bundles (q.afterCounts l) (c.external+c.supplied+l.gadgets*l.countWidth)

/-- The physical operand list of all owned cells in native order. -/
def cellOperands {l : ReportLayout} : List (ReportCell l) → ReportCursor → List Operand
  | [],_ => []
  | c::cs,q => c.operands q ++ cellOperands cs (c.after q)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyReportHeaderRun
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA Packing.BottomReports

/-- The invariant frame-wide operands of the two nested scans. -/
def ReportLayout.stable (l : ReportLayout) (r : Reg → ℕ) : Prop :=
  r 2=l.control ∧ r 3=l.bundleTable ∧ r 9=l.parameters ∧ r 10=l.gadgets ∧
  r 11=l.countWidth ∧ r 12=l.zeroAddr ∧ r 17=l.fieldWidth ∧ r 23=l.fieldWidth+l.bodyCap

/-- The four output cursors at the beginning of a cell or bundle. -/
def ReportCursor.loaded (q : ReportCursor) (r : Reg → ℕ) : Prop :=
  r 20=q.packed ∧ r 30=q.descriptors ∧ r 31=q.refs ∧ r 32=q.prior

/-- The compact header traversal starts with zero prior cell operands. -/
theorem prepareSetup_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (l : ReportLayout) (q : ReportCursor) (owned : ℕ) (fp : (pub 0).val=l.frame)
    (zero : q.prior=0) (seed : l.seed q owned (readings m))
    (frame : l.frame+95<2^w) (ctl : l.control+27<2^w) (data : l.headers+6*owned<2^w)
    (raw : l.fieldWidth+l.bodyCap<2^w) :
    ∃ es t, Runs pub mac prepareSetup s m es t m ∧ traceCost es ≤ prepareSetup.slots ∧
      l.stable (readings t) ∧ q.loaded (readings t) ∧
      (t 0).val=l.headers ∧ (t 1).val=l.headers+6*owned := by
  obtain ⟨ctrl,num,pars,zaddr,desc,heads,bundles,hc,field,body,packed,refs,u⟩ := seed
  simp only [readings] at ctrl num pars zaddr desc heads bundles hc field body packed refs u
  have safe : prepareSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [prepareSetup,readControl,readFrame,Code.block,Code.safeReadOnly,
      Code.evalNat,Function.update,addressOpFits,addressOp,readings,fp,ctrl,num,heads,field,body]
    omega
  obtain ⟨es,t,r,cost,eq⟩ := prepareSetup.runReadOnly pub mac m s safe
  refine ⟨es,t,r,cost,?_⟩
  change l.stable (readings t) ∧ q.loaded (readings t) ∧ readings t 0=_ ∧ readings t 1=_
  rw [eq]
  simp (config := {decide := true}) [prepareSetup,readControl,readFrame,Code.block,Code.evalNat,
    Function.update,addressOp,readings,fp,ctrl,num,pars,zaddr,desc,heads,bundles,hc,field,body,packed,
    refs,u,ReportLayout.stable,ReportCursor.loaded,zero,Nat.mul_comm 6]

/-- Local cursors immediately after reading the genuine owned header. -/
def ReportCell.entered {l : ReportLayout} (c : ReportCell l) (p : ℕ) (r : Reg → ℕ) : Prop :=
  r 0=p+6 ∧ r 7=c.number ∧ r 4=c.external+c.supplied ∧ r 15=c.privateWires ∧
  r 5=l.bundleTable+6*c.first ∧ r 6=l.bundleTable+6*(c.first+c.bundles.length) ∧
  r 22=c.external+c.supplied ∧ r 24=c.privateWires+c.supplied+l.gadgets*l.countWidth ∧
  r 8=l.supplement+c.number*l.supplementStride ∧ r 28=l.supplement+c.number*l.supplementStride ∧
  r 29=0 ∧ r 21=0

/-- Reading the actual compact row, without consulting the later typed task's extent,
provides the canonical private and external addresses for its own supplement. -/
theorem enterCell_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (l : ReportLayout) (c : ReportCell l) (p : ℕ)
    (hp : (s 0).val=p) (hs : l.stable (readings s)) (fit : c.headerFits p w)
    (supp : (m (l.control+12)).val=l.supplement) (stride : (m (l.control+13)).val=l.supplementStride)
    (row : CellPacket.WordsAt (readings m) p c.headerWords) :
    ∃ es t, Runs pub mac enterCell s m es t m ∧ traceCost es ≤ enterCell.slots ∧ c.entered p (readings t) := by
  obtain ⟨ctl,btable,_,u,Hc,_,_,_⟩ := hs
  simp only [readings] at ctl btable u Hc
  obtain ⟨hctl,hend,hext,hprivate,hpast,hsupp⟩ := fit
  have r0 := row ⟨0,by simp [ReportCell.headerWords]⟩
  have r1 := row ⟨1,by simp [ReportCell.headerWords]⟩
  have r2 := row ⟨2,by simp [ReportCell.headerWords]⟩
  have r3 := row ⟨3,by simp [ReportCell.headerWords]⟩
  have r4 := row ⟨4,by simp [ReportCell.headerWords]⟩
  have r5 := row ⟨5,by simp [ReportCell.headerWords]⟩
  simp [ReportCell.headerWords,readings] at r0 r1 r2 r3 r4 r5
  have hw : w≠0 := by rintro rfl; simp at hend
  have safe : enterCell.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [enterCell,consume,readControl,Code.block,Code.safeReadOnly,Code.evalNat,
      Function.update,addressOpFits,addressOp,readings,hp,ctl,btable,u,Hc,r0,r1,r2,r3,r4,r5,supp,stride,hw,
      Nat.add_assoc,Nat.mul_comm _ 6]
    omega
  obtain ⟨es,t,r,cost,eq⟩ := enterCell.runReadOnly pub mac m s safe
  refine ⟨es,t,r,cost,?_⟩
  rw [eq]
  simp (config := {decide := true}) [ReportCell.entered,enterCell,consume,readControl,Code.block,Code.evalNat,
    Function.update,addressOp,readings,hp,ctl,btable,u,Hc,r0,r1,r2,r3,r4,r5,supp,stride,Nat.add_assoc,
    Nat.mul_comm _ 6]

/-- The public six-word bundle row supplies exactly the addresses and dimensions used by the
private row writer. Its sidecar is at the fixed offset from the *delivered* site address. -/
theorem enterBundle_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (b : BundleHeader) (p skip : ℕ) (hp : (s 5).val=p) (hs : (s 23).val=skip)
    (hend : p+6<2^w) (hraw : b.siteSlot+skip<2^w) (row : CellPacket.WordsAt (readings m) p b.words) :
    ∃ es t, Runs pub mac enterBundle s m es t m ∧ traceCost es ≤ enterBundle.slots ∧
      (t 5).val=p+6 ∧ (t 16).val=b.siteSlot+skip ∧ (t 21).val=b.copies ∧
      (t 25).val=b.boxBase ∧ (t 26).val=b.stride ∧ (t 27).val=b.cap ∧ (t 19).val=b.orig := by
  have r0 := row ⟨0,by simp [BundleHeader.words]⟩
  have r1 := row ⟨1,by simp [BundleHeader.words]⟩
  have r2 := row ⟨2,by simp [BundleHeader.words]⟩
  have r3 := row ⟨3,by simp [BundleHeader.words]⟩
  have r4 := row ⟨4,by simp [BundleHeader.words]⟩
  have r5 := row ⟨5,by simp [BundleHeader.words]⟩
  simp [BundleHeader.words,readings] at r0 r1 r2 r3 r4 r5
  have hw : w≠0 := by rintro rfl; simp at hend
  have safe : enterBundle.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [enterBundle,consume,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,addressOp,
      readings,hw,hp,hs,r0,Nat.add_assoc]; omega
  obtain ⟨es,t,r,cost,eq⟩ := enterBundle.runReadOnly pub mac m s safe
  refine ⟨es,t,r,cost,?_⟩
  change readings t 5=_ ∧ readings t 16=_ ∧ readings t 21=_ ∧ readings t 25=_ ∧
    readings t 26=_ ∧ readings t 27=_ ∧ readings t 19=_
  rw [eq]
  simp (config := {decide := true}) [enterBundle,consume,Code.block,Code.evalNat,Function.update,
    addressOp,readings,hp,hs,r0,r1,r2,r3,r4,r5,Nat.add_assoc]

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyReportMemory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyBits TallySidecar Packing.BottomReports

/-- The decoded sidecar's chronological word writes have exactly the literal natural values. -/
theorem packed_readings {w : ℕ} (m : Memory w) (a H : ℕ) (ps : List Position) (hw : H ≤ w)
    (valid : Fits H ps) :
    readings (outputMemory m a (words H ps))=Writer.write (readings m) a (fields ps) := by
  funext k
  have len : (words H ps).length=(fields ps).length := by simp [words]
  by_cases here : a ≤ k ∧ k<a+(fields ps).length
  · let i : Fin (fields ps).length := ⟨k-a,by omega⟩
    have eq : k=a+i.val := by dsimp [i]; omega
    rw [eq,Writer.write_read]
    exact OAI.Computability.BorderVNP.Packing.BottomReports.Writer.decoded_field m a H ps hw valid _ i.isLt
  · have ho : k<a ∨ a+(fields ps).length ≤ k := by omega
    rw [Writer.write_outside _ _ _ _ ho]
    exact congrArg Fin.val (outputMemory_outside _ _ _ _ (len ▸ ho))

/-- Physical guesses write the specified bit values, once at each consecutive address. -/
theorem guessed_readings {w : ℕ} (m : Memory w) (a : ℕ) (bs : List Bool) (hw : 1<2^w) :
    readings (putBits m a bs)=Writer.write (readings m) a (bs.map Bool.toNat) := by
  funext k
  by_cases here : a ≤ k ∧ k<a+bs.length
  · let i : Fin bs.length := ⟨k-a,by omega⟩
    let j : Fin (bs.map Bool.toNat).length := ⟨i.val,by simp⟩
    have eq : k=a+i.val := by dsimp [i]; omega
    rw [eq,show a+i.val=a+j.val by rfl,Writer.write_read]
    change (putBits m a bs (a+i.val)).val=(bs.map Bool.toNat)[i.val]
    rw [putBits_get,wordBit_val hw,List.getElem_map]
  · have ho : k<a ∨ a+bs.length ≤ k := by omega
    rw [Writer.write_outside _ _ _ _ (by simpa using ho)]
    exact congrArg Fin.val (putBits_outside _ _ _ _ ho)

/-- The local register contents at the start of a genuine bundle iteration. -/
def LocalReportCursor.ready (q : LocalReportCursor) (l : ReportLayout) (p stop : ℕ) (r : Reg → ℕ) : Prop :=
  l.stable r ∧ q.toReportCursor.loaded r ∧ r 5=p ∧ r 6=stop ∧ r 22=q.external ∧
    r 24=q.privateUse ∧ r 28=q.supplement ∧ r 29=q.previousRows

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBundleDirectoryStep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BundleDirectory

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA RoutingISA.CellPacket
open BottomReports
open BottomReports.Writer (write)

/-- All loop controls, current compact ordinals, and the exact accumulated writes. -/
structure Scan (l : Layout) (g : ℕ → List BundleHeader) (m₀ : ℕ → ℕ) (i : ℕ) (z : NatState) : Prop where
  cells : z.reg 31 = l.cells
  payload : z.reg 32 = l.payload
  left : z.reg 33 = l.rank
  right : z.reg 34 = l.stopRank
  ranges : z.reg 35 = l.ranges+2*i
  dest : z.reg 36 = l.output
  six : z.reg 37 = 6
  cell : z.reg 38 = i
  first : z.reg 39 = «prefix» g i
  cursor : z.reg 52 = l.output+6*«prefix» g i
  one : z.reg 63 = 1
  mem : z.mem = l.image g m₀ i

end Packing.BundleDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyReportPublish
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM Packing.BottomReports

/-- Actual terminal register values after the cell's count and bundle writers. -/
structure ReportCell.PublishRegs {l : ReportLayout} (c : ReportCell l) (q : LocalReportCursor)
    (r : Reg → ℕ) : Prop where
  control : r 2 = l.control
  number : r 7 = c.number
  start : r 4 = c.external+c.supplied
  packet : r 8 = l.supplement+c.number*l.supplementStride
  external : r 22 = q.external
  supplement : r 28 = q.supplement
  rows : r 29 = q.previousRows

theorem publish_trace {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) {es t mt} (r : Runs pub mac publishCell s m es t mt) :
    TraceOK es [] publishCell.slots := by
  have h := effect_runs pub mac false s m publishCell (by decide)
  obtain ⟨rfl,_,_⟩ := r.unique_of_deterministic (by decide) h
  simp [publishCell,readControl,Code.block,effect,TraceOK,tick,Code.slots]

/-- Native execution writes both counters and the tail width, resets the bit cursor,
and leaves the exact positive deterministic trace. -/
theorem publishCell_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : ReportLayout) (c : ReportCell l) (q : LocalReportCursor)
    (regs : c.PublishRegs q (readings s)) (fit : c.PublishFit q w (readings m)) :
    ∃ es t mt, Runs pub mac publishCell s m es t mt ∧ TraceOK es [] publishCell.slots ∧
      traceCost es=publishCell.slots ∧ readings mt=c.publishImage q (readings m) ∧
      readings t 22=c.external+c.supplied ∧ readings t 18=q.external-(c.external+c.supplied) := by
  let z := NatState.ofWords s m
  obtain ⟨r₂,r₇,r₄,r₈,r₂₂,r₂₈,r₂₉⟩ := regs
  obtain ⟨hc,ht,bc,br,bt,hs,he,clear₁,clear₂⟩ := fit
  change z.reg 2=_ at r₂
  change z.reg 7=_ at r₇
  change z.reg 4=_ at r₄
  change z.reg 8=_ at r₈
  change z.reg 22=_ at r₂₂
  change z.reg 28=_ at r₂₈
  change z.reg 29=_ at r₂₉
  change z.mem (l.control+14)=_ at hc
  change z.mem (l.control+7)=_ at ht
  have hw : w ≠ 0 := by rintro rfl; simp at bc
  have safe : publishCell.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [publishCell,readControl,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,Function.update,hw,r₂,r₇,r₄,r₈,r₂₂,r₂₈,
      r₂₉,hc,ht,clear₁,clear₂,bc,br,bt,hs,he]
    omega
  obtain ⟨es,t,mt,r,_,state⟩ := publishCell.runFixed pub mac s m safe
  change NatState.ofWords t mt = publishCell.fixedEval (readings pub) z at state
  have tr := publish_trace pub mac s m r
  refine ⟨es,t,mt,r,tr,(plain_return publishCell (by decide) r).1.trans tr.1,?_,?_,?_⟩
  · change (NatState.ofWords t mt).mem = _
    rw [state]
    simp (config := {decide := true}) [publishCell,readControl,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      ReportCell.publishImage,Writer.write,Function.update,r₂,r₇,r₄,r₈,r₂₂,r₂₈,r₂₉,hc,ht,clear₁,clear₂]
    rfl
  · change (NatState.ofWords t mt).reg 22 = _
    rw [state]
    simp [publishCell,readControl,Code.block,Code.fixedEval,Code.evalNat,addressOp,Function.update,r₄]
  · change (NatState.ofWords t mt).reg 18 = _
    rw [state]
    simp [publishCell,readControl,Code.block,Code.fixedEval,Code.evalNat,addressOp,Function.update,r₄,r₂₂]

/-- All and only the actual report choices are consumed on this execution. Its counter
stores, compact report image and native tick charge refer to the same path. -/
theorem publishGuess_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : ReportLayout) (c : ReportCell l) (q : LocalReportCursor)
    (regs : c.PublishRegs q (readings s)) (fit : c.PublishFit q w (readings m))
    (eqEnd : q.external=c.external+c.supplied+c.tailWidth) :
    ∃ es t mt, Runs pub mac (.seq publishCell guessReports) s m es t mt ∧
      TraceOK es c.bits (publishCell.slots+(6*c.bits.length+6)) ∧
      traceCost es=publishCell.slots+(6*c.bits.length+6) ∧ readings mt=c.finalImage q (readings m) ∧
      ∀ j : Reg, j.val<33 → j≠18 → j≠22 → t j=s j := by
  obtain ⟨xs,u,mu,ru,tu,_,mi,hs,hn⟩ := publishCell_runs pub mac s m l c q regs fit
  have he := (s 22).isLt
  change readings s 22 < 2^w at he
  rw [regs.external,eqEnd] at he
  have hl : (u 18).val=c.bits.length := by rw [show (u 18).val=_ from hn,eqEnd,c.bits_length]; omega
  obtain ⟨ys,t,rt,tt,keep⟩ := guessReports_runs pub mac u mu (c.external+c.supplied) c.bits hs hl
    (by rwa [c.bits_length])
  have run := ru.seq rt
  have tr : TraceOK (xs++ys) c.bits (publishCell.slots+(6*c.bits.length+6)) := by
    simpa only [List.nil_append] using tu.append tt
  refine ⟨_,_,_,run,tr,(plain_return _ (by decide) run).1.trans tr.1,?_,?_⟩
  · rw [guessed_readings _ _ _ (by have := fit.controlEnd; omega),mi]
    rfl
  · intro j hj h18 h22
    have kept : ∀ i : Reg, i.val<33 → i≠18 → i≠22 → publishCell.keeps i=true := by decide
    exact (keep j hj).trans (ru.keepsReg (kept j hj h18 h22))

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyReportCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA DiagonalTallyOperandArray

/-- Number of actual weighted copies, the only report work proportional to clone multiplicity. -/
def weightedCopies (bs : List ReportBundle) := (bs.map ReportBundle.useCount).sum

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyReportBatchCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA DiagonalResidueRAM

/-- Actual number of expanded marked occurrences among this owner's cells. -/
def teamWeighted {l : ReportLayout} (cs : List (ReportCell l)) :=
  (cs.map fun c => weightedCopies c.bundles).sum

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteEvaluatorCubeOpenRoom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open Packing DiagonalTallyAllocation

variable {t : Layout} {frame offsets control live ports bundles width w : ℕ}

/-- Address placements and size ceilings for one reached public geometry. -/
structure Layout.OpenRoom (t : Layout) (frame offsets control live ports bundles width w : ℕ) : Prop where
  primary : frame+112 ≤ t.cube.hostDirectory
  offsetsLow : frame+112 ≤ offsets
  offsetsEnd : offsets+2*t.cube.cables+t.cube.cells ≤ t.cube.cellBank
  liveLow : frame+112 ≤ live
  liveEnd : live+2*ports+t.cube.cells ≤ t.cube.cellBank
  controlEnd : control+37 ≤ t.cube.header.header
  payloadEnd : t.p.bundlePayload+width ≤ t.cube.header.header
  rankEnd : t.p.bundleInverse+width ≤ t.cube.header.header
  markers : t.cube.cells+6*bundles+t.cube.cells ≤ width
  cells : t.cube.cells ≤ t.p.report.cells
  bundles : bundles ≤ t.p.report.bundles
  top : t.before.limit < 2^w

section

variable (room : t.OpenRoom frame offsets control live ports bundles width w)
include room

end

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostRetention
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open RoutingISA Packing VPVNP.BurstRAM

/-- Returned physical words on the two public regions of the host pass. -/
structure HostRetention (a : CubeArena.Layout) (frame : ℕ) (initial written returned : ℕ → ℕ) : Prop where
  primary : frame+112 ≤ a.header.header
  lower : ∀ x < a.header.header, x≠frame+13 → x≠frame+46 → returned x=initial x
  tables : ∀ x, a.publicBase ≤ x → x<a.records → returned x=written x

variable {a : CubeArena.Layout} {frame : ℕ} {initial written returned : ℕ → ℕ}
variable (h : HostRetention a frame initial written returned)
include h

end FiniteEvaluator.CubeAllocation

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator Evaluator

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

end TeamContraction

end BorderVNP
end Computability
end OAI

end


