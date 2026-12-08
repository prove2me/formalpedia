-- Prove2me | Definitions.hex_d9.hex_4f.Def_BorderChosen433D01CA
-- name    : BorderChosen433D01CA
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T18:18:09.070902+00:00
-- url     : https://prove2.me/theorems/d94ff886-9251-5a20-8ecf-ba7b757631e1
-- title:
--   Tally digits, headers and the encoding of a stack frame
-- statement:
--   The definitions specify the digits and table entries emitted by a tally, the encoding of the header and the reset data of a private meter. The stack frame stores the associated words and numbers with bounds on their encoded lengths. Adapted from OpenAI’s Lean development under Apache 2.0.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/StackFrameCodec.lean

import Definitions.hex_1d.hex_4d.Def_BorderChosen433D01B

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
-- OAI.Computability.BorderVNP.DiagonalTallyMaterialize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyMaterialize

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM DiagonalTallyGather

/-- One physical operand with the mathematical values witnessed by the delivered
words and the assignments at its named bit addresses. -/
structure Operand where
  /-- Fixed part of the coordinate, such as the number of parameter coordinates. -/
  base : ℕ
  /-- Address of the coordinate offset supplied by a record or packet. -/
  offsetAddr : ℕ
  /-- Actual value of the offset at that address. -/
  offset : ℕ
  /-- First word of the public vector of digit addresses. -/
  digitsAddr : ℕ
  /-- Raw bit addresses and actual values, highest significance first. -/
  digits : List (ℕ × Bool)
  /-- Address of the binary place in the delivered unary descriptor, or a zero word. -/
  placeAddr : ℕ
  /-- Actual value of that delivered place. -/
  place : ℕ

/-- Coordinate and increment of an instantiated native record. -/
def Operand.pair (o : Operand) : ℕ × ℕ :=
  (o.base+o.offset, readDigits 0 (o.digits.map Prod.snd) * 2^o.place)

variable {w : ℕ}

/-- Both words read by each indirect bit probe have the designated values. -/
def digitRefsAt (m : Memory w) : ℕ → List (ℕ × Bool) → Prop
  | _, [] => True
  | p, (a,b)::xs => (m p).val = a ∧ (m a).val = b.toNat ∧ digitRefsAt m (p+1) xs

/-- Physical five-word descriptor and the data reached by its pointers. -/
def Operand.resident (o : Operand) (m : Memory w) (p : ℕ) : Prop :=
  (m p).val = o.base ∧ (m (p+1)).val = o.offsetAddr ∧ (m o.offsetAddr).val = o.offset ∧
  (m (p+2)).val = o.digitsAddr ∧ (m (p+3)).val = o.digitsAddr+o.digits.length ∧
  (m (p+4)).val = o.placeAddr ∧ (m o.placeAddr).val = o.place ∧
  digitRefsAt m o.digitsAddr o.digits

/-- Exact natural output in the machine word, including its place computation. -/
def Operand.fits (o : Operand) (w : ℕ) : Prop :=
  o.pair.1 < 2^w ∧ o.place < w ∧ o.pair.2 < 2^w

/-- Load all five fields, gather the dynamic coordinate offset and shift, and advance
the public descriptor cursor by one row. -/
def loadOperand : Code := .block [
  .load 48 40, .binary .add 40 40 63, .load 56 40, .load 56 56, .binary .add 48 48 56,
  .binary .add 40 40 63, .load 50 40, .binary .add 40 40 63, .load 52 40,
  .binary .add 40 40 63, .load 49 40, .load 49 49, .binary .add 40 40 63, .constant 55 0]

/-- Write the coordinate and its shifted increment to adjacent output words. -/
def emitPair : Code := .block [.binary .shiftLeft 55 55 49, .store 42 48,
  .binary .add 42 42 63, .store 42 55, .binary .add 42 42 63]

/-- Process one physical descriptor into the scatter routine's exact wire format. -/
def body : Code := .seq loadOperand (.seq DiagonalTallyGather.gather emitPair)

/-- The descriptor region is in registers 40 and 41. Register 42 addresses the first
output word. The cursor advances by five input words and two output words per record. -/
def loop : Code := .whileLt 40 41 body

/-- Load the input descriptor pointer from slot 44, the number of records from 35, and
the destination array from 34. This table does not depend on the parsed batch. -/
def setup : Code := .block [readFrame 40 60 61 44,
  readFrame 41 60 61 35, readFrame 42 60 61 34,
  .constant 63 1, .constant 57 5, .binary .mul 41 41 57, .binary .add 41 40 41]

/-- The entry after private calls and before the native tally's scatter loop. -/
def materialize : Code := .seq setup loop

/-- Physical memory after a single generated scatter record. -/
def storePair (m : Memory w) (p : ℕ) (r : ℕ × ℕ) : Memory w :=
  Function.update (Function.update m p (word w r.1)) (p+1) (word w r.2)

theorem digitsAt_of_refsAt (m : Memory w) (p : ℕ) (xs : List (ℕ × Bool))
    (h : digitRefsAt m p xs) : DigitsAt m p (xs.map Prod.snd) := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    exact ⟨by rw [h.1]; exact h.2.1, ih _ h.2.2⟩

end DiagonalTallyMaterialize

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

/-- A single bit at an outgoing or incoming half-edge. -/
abbrev HalfBit {I V : Type} (src dst : I → V) (width : I → ℕ) (v : V) :=
  (Σ e : {e : I // src e = v}, Fin (width e.val)) ⊕
    (Σ e : {e : I // dst e = v}, Fin (width e.val))

/-- All local integer words at a vertex are encoded by their actual incidence digits. -/
def halfBits {I V : Type} (src dst : I → V) (width : I → ℕ) (v : V) :
    PortWords src dst width v ≃ (HalfBit src dst width v → Bool) where
  toFun z := Sum.elim
    (fun i => wordBits _ (z.1 i.1.val i.1.property.symm) i.2)
    (fun i => wordBits _ (z.2 i.1.val i.1.property.symm) i.2)
  invFun bits := (fun e he => (wordBits _).symm fun j => bits (.inl ⟨⟨e,he.symm⟩,j⟩),
    fun e he => (wordBits _).symm fun j => bits (.inr ⟨⟨e,he.symm⟩,j⟩))
  left_inv z := by
    apply Prod.ext <;> funext e he
    · exact (wordBits (width e)).symm_apply_apply (z.1 e he)
    · exact (wordBits (width e)).symm_apply_apply (z.2 e he)
  right_inv x := by
    funext i
    cases i with
    | inl i | inr i => simp

variable {n b h K s D : ℕ}

/-- The demand and supply data in one cube table row. -/
abbrev Row (u : Selector n K h) (v : Vertex (n+1)) :=
  DemandBasis n b h v × SupplyBasis s u v

/-- Individual bit positions in one row of the fixed table, including both ends
of any incident edge and every available digit of that end's word. -/
abbrev RowBit (u : Selector n K h) (v : Vertex (n+1)) (b s : ℕ) :=
  HalfBit (@start n) (@stop n) (fun _ => h*b) v ⊕
    HalfBit Prod.fst head (payload (onEdge s) u.2) v

/-- The old demands and selected supplies determine and are determined by the native bits. -/
def rowBits (u : Selector n K h) (v : Vertex (n+1)) (b s : ℕ) :
    Row (b := b) (s := s) u v ≃ (RowBit u v b s → Bool) :=
  ((halfBits (@start n) (@stop n) (fun _ => h*b) v).prodCongr
    (halfBits Prod.fst head (payload (onEdge s) u.2) v)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _).symm

/-- Fixed number of physical digits for the given selector and vertex. -/
noncomputable def rowWidth (u : Selector n K h) (v : Vertex (n+1)) (b s : ℕ) : ℕ :=
  Fintype.card (RowBit u v b s)

/-- The finite directory orders local digit positions once for all input lengths. -/
noncomputable def bitOrder (u : Selector n K h) (v : Vertex (n+1)) (b s : ℕ) :
    RowBit u v b s ≃ Fin (rowWidth u v b s) := Fintype.equivFin _

/-- Row-number correspondence used in the native table. -/
noncomputable def rowIndex (u : Selector n K h) (v : Vertex (n+1)) (b s : ℕ) :
    Row (b := b) (s := s) u v ≃ Fin (2^(rowWidth u v b s)) :=
  ((rowBits u v b s).trans ((bitOrder u v b s).arrowCongr (Equiv.refl _))).trans
    (wordBits _).symm

/-- List of actual incident bits for the most-significant-first indirect gather. -/
noncomputable def physicalDigits (u : Selector n K h) (v : Vertex (n+1))
    (r : Row (b := b) (s := s) u v) : List Bool :=
  (List.ofFn fun k => rowBits u v b s r ((bitOrder u v b s).symm k)).reverse

end Cube.Tally

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionHeaderFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

variable {R d b w : ℕ}

/-- Evaluation-mode spelling for a candidate list of subtotal fields. -/
def spelling (aux : List Bool) (fields : List (List Bool)) : List Bool :=
  true :: (aux ++ fields.flatten)

/-- Canonical evaluation header carrying each team's actual subtotal words. -/
def evaluation (aux : List Bool) (b : ℕ) (claims : Fin R → Fin d → ℕ) : List Bool :=
  spelling aux (DiagonalTallyRAM.broadcast b claims)

/-- Append exactly the unused zero bits of a fixed-width transmission header. -/
def padded (header : List Bool) (extra : ℕ) := header ++ List.replicate extra false

/-- Every bit occupies one shared-memory word, with its literal Boolean value. -/
def FlatAt (m : Memory w) (base : ℕ) (xs : List Bool) : Prop :=
  ∀ i : Fin xs.length, m (base+i.val) = word w xs[i].toNat

/-- Read the initial segment of a copied physical bit bank. -/
theorem FlatAt.left {m : Memory w} {base : ℕ} {xs ys : List Bool} (h : FlatAt m base (xs++ys)) :
    FlatAt m base xs := by
  intro i
  have hi : i.val < (xs++ys).length := by simp; omega
  have k := h ⟨i.val,hi⟩
  change m (base+i.val) = word w (xs++ys)[i.val].toNat at k
  rwa [List.getElem_append_left i.isLt] at k

/-- Read the suffix at the physical address following the initial segment. -/
theorem FlatAt.right {m : Memory w} {base : ℕ} {xs ys : List Bool} (h : FlatAt m base (xs++ys)) :
    FlatAt m (base+xs.length) ys := by
  intro i
  have hi : xs.length+i.val < (xs++ys).length := by simp
  have k := h ⟨xs.length+i.val,hi⟩
  change m (base+(xs.length+i.val)) = word w (xs++ys)[xs.length+i.val].toNat at k
  change m ((base+xs.length)+i.val) = word w ys[i.val].toNat
  simpa only [List.getElem_append_right (by omega : xs.length ≤ xs.length+i.val),
    Nat.add_sub_cancel_left,Nat.add_assoc] using k

end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryEpoch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing VPVNP.VerifierNetwork

variable {k b : ℕ} {A : ℕ → Type*} {W G : ℕ → Type}
variable [∀ j, Fintype (W j)] [∀ j, Fintype (G j)] {S : System k b A}

noncomputable def leafFrames (k b : ℕ) (T : Type) [Fintype T] :=
  leavesEquiv k (Frame (Fin (k^b) × T) T) b (fun i => Frame.initial fun j => (i,j))

/-- A full inner traversal as a single physical epoch frame on its row-major child state wires. -/
noncomputable def flatEpoch (step : Steps k b W G) :
    Frame (LocalPins (k^b) (W 0) (Slot k G b)) (Result (W b)) :=
  compile step b le_rfl (leafFrames k b (W 0))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryOuter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing VPVNP.VerifierNetwork

variable {K T : ℕ} {A : ℕ → Type*} {W G : ℕ → Type}
variable [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]

/-- Identical bottom bundles at every leaf. -/
def repeatLeaf {U : Type*} (K : ℕ) (u : U) : (n : ℕ) → Leaves K U n
  | 0 => u
  | n+1 => fun _ => repeatLeaf K u n

variable {σ : Type*} [Fintype σ]

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryAdapters
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Crossing VPVNP.VerifierNetwork

variable {k b : ℕ} {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
variable {X V : Type} [Fintype X] [Fintype V]
variable (pre : Frame X (Fin (k^b) × W 0)) (step : Steps k b W G) (post : Frame (X ⊕ W b) V)

noncomputable def inputStage : Frame (X ⊕ Slot k G b) (LocalPins (k^b) (W 0) (Slot k G b)) :=
  (pre.subst (Frame.initial Sum.inl)).withInput.select (Sum.elim Sum.inr (fun j => .inl (.inr j)))

noncomputable def outputStage :
    Frame ((X ⊕ Slot k G b) ⊕ Result (W b)) (Result V) :=
  parallelFrame
    (post.subst (Frame.initial (Sum.elim (fun i => .inl (.inl i)) (fun j => .inr (.inl j)))))
    (Frame.initial (fun _ : Unit => .inr (.inr ())))

/-- Actual public Boolean epoch with input subdivisions and output site placement. -/
noncomputable def wrappedEpoch : Frame (X ⊕ Slot k G b) (Result V) :=
  (outputStage (G := G) post).subst (((flatEpoch step).subst (inputStage pre)).withInput)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNativeTransport
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open VPVNP.VerifierNetwork

/-- Transport a public state family to an equal numeric port arity. The original
circuit still reads its native guess pins and produces the same acceptance flag. -/
def resizeSteps {k b a c : ℕ} (h : a=c) (W : ℕ → ℕ → Type) (G : ℕ → Type)
    [∀ p i, Fintype (W p i)] [∀ i, Fintype (G i)] (f : Steps k b (W a) G) : Steps k b (W c) G :=
  h ▸ f

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankBoxOrdinal
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankBoxOrdinal

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped BigOperators

variable {s k w : ℕ} {α : Type*}

def entries (owner : Fin s → ℕ) (boxes : Fin s → List α) (cell : ℕ) :=
  List.ofFn fun i => if owner i = cell then boxes i else []

/-- One cell's merged box table in increasing public site-row order. -/
def table (owner : Fin s → ℕ) (boxes : Fin s → List α) (cell : ℕ) : List α :=
  (entries owner boxes cell).flatten

end Packing.BankBoxOrdinal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeUnitWiring
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped BigOperators Classical

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- One team's unit test on the original exterior assignment and the live pin. -/
def LocalUnit (u : Fin (R+1)) (pin advised : Fin d → Bool) (ext : Exterior R r link → Bool) : Prop :=
  (∀ v : Fin (R+1), ∀ hv : u ≠ v, ∀ a : Fin r, ∀ b : Fin link, ext (blockOf u v hv,a,b) = false) ∧
    (u = 0 → pin = advised)

variable (G : Wiring R r t d link inner n Edge)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryMarkers
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Markers

open PackedHistogram ParseBatchSort

/-- Source rows before the key/ordinal Batcher sort. -/
inductive Row (C N : ℕ) where
  | start (cell : Fin C)
  | data (word : Fin N)
  | stop (cell : Fin C)
  | pad

/-- The order is all left markers, all public payload words in ordinal order,
all right markers, and the remaining holes of the power-of-two rectangle. -/
def row (C N i : ℕ) : Row C N :=
  if h₁ : i < C then .start ⟨i,h₁⟩
  else if h₂ : i-C < N then .data ⟨i-C,h₂⟩
  else if h₃ : i-(C+N) < C then .stop ⟨i-(C+N),h₃⟩ else .pad

variable {C N b : ℕ} (fit : C+N+C ≤ 2^b)

/-- Hardwired source ordinal of the cell's left marker. -/
def start (c : Fin C) : Fin (2^b) := ⟨c.val,by have := c.isLt; omega⟩

/-- Hardwired source ordinal of the cell's right marker. -/
def stop (c : Fin C) : Fin (2^b) := ⟨C+N+c.val,by have := c.isLt; omega⟩

/-- Source ordinal of a physical payload word, independent of its cell. -/
def dataRow (j : Fin N) : Fin (2^b) := ⟨C+j.val,by have := j.isLt; omega⟩

@[simp] theorem row_start (c : Fin C) : row C N (start fit c).val = .start c := by simp [start,row,c.isLt]

@[simp] theorem row_stop (c : Fin C) : row C N (stop fit c).val = .stop c := by
  simp [stop,row,Nat.not_lt.mpr (by omega : C ≤ C+N+c.val),
    Nat.not_lt.mpr (by omega : N ≤ C+N+c.val-C),c.isLt]

@[simp] theorem row_data (j : Fin N) : row C N (dataRow fit j).val = .data j := by
  simp [dataRow,row,Nat.not_lt.mpr (Nat.le_add_right _ _),j.isLt]

end CellPacketGeometry.Markers

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyMaterializeLoop
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyMaterialize

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

variable {w : ℕ}

/-- All physical source words referred to by this operand lie before a fresh output bank. -/
def Operand.before (o : Operand) (limit : ℕ) : Prop :=
  o.offsetAddr < limit ∧ o.placeAddr < limit ∧ o.digitsAddr+o.digits.length ≤ limit ∧
    ∀ r ∈ o.digits, r.1 < limit

/-- A consecutive input descriptor region and its separate indirect sources. -/
def supplied (m : Memory w) (limit : ℕ) : ℕ → List Operand → Prop
  | _, [] => True
  | p, o::os => p+5 ≤ limit ∧ o.before limit ∧ o.resident m p ∧ o.fits w ∧ supplied m limit (p+5) os

/-- Successive writes in the exact two-word layout read by the scatter routine. -/
def storeAll (m : Memory w) : ℕ → List Operand → Memory w
  | _, [] => m
  | dst, o::os => storeAll (storePair m dst o.pair) (dst+2) os

/-- Source addresses and earlier output records survive every remaining write. -/
theorem storeAll_before (m : Memory w) (dst i : ℕ) (os : List Operand) (hi : i < dst) :
    storeAll m dst os i = m i := by
  induction os generalizing m dst with
  | nil => rfl
  | cons o os ih =>
    rw [storeAll,ih _ _ (by omega)]
    simp [storePair,Function.update_of_ne (by omega : i ≠ dst+1),Function.update_of_ne hi.ne]

end DiagonalTallyMaterialize

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyPacketTable
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Tally

open DiagonalTallyGather VPVNP.BurstRAM VPVNP.TapeWord

variable {n b h K s : ℕ}

theorem exists_width_bound {α : Type*} [Fintype α] (f : α → ℕ) : ∃ M, ∀ x, f x ≤ M :=
  ⟨Finset.univ.sup f,fun x => Finset.le_sup (f := f) (Finset.mem_univ x)⟩

noncomputable def rowBound (n b h K s : ℕ) :
    {M : ℕ // ∀ (u : Selector n K h) (v : Vertex (n+1)), rowWidth u v b s ≤ M} :=
  let ex := exists_width_bound (fun z : Selector n K h × Vertex (n+1) => rowWidth z.1 z.2 b s)
  ⟨ex.choose,fun u v => ex.choose_spec (u,v)⟩

/-- Fixed width for any selected local row in this cube identity. -/
noncomputable def maximumWidth (n b h K s : ℕ) : ℕ := (rowBound n b h K s).val

theorem rowWidth_le (u : Selector n K h) (v : Vertex (n+1)) (b s : ℕ) :
    rowWidth u v b s ≤ maximumWidth n b h K s := (rowBound n b h K s).property u v

/-- Literal code bits in decreasing significance order, for a fixed finite set. -/
noncomputable def prefixDigits {α : Type*} [Fintype α] (order : α ≃ Fin (Fintype.card α))
    (a : α) : List Bool :=
  (wordBits (⟨(order a).val,(order a).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩ :
    Word (Nat.clog 2 (Fintype.card α)))).reverse

/-- All raw bits named by the native selected-ID lookup at this vertex. -/
noncomputable def lookupDigits
    (sel : Selector n K h ≃ Fin (Fintype.card (Selector n K h)))
    (vertex : Vertex (n+1) ≃ Fin (Fintype.card (Vertex (n+1)))) (e : TableEntry n b h K s) : List Bool :=
  prefixDigits sel e.1 ++ prefixDigits vertex e.2.1 ++
    List.replicate (maximumWidth n b h K s - rowWidth e.1 e.2.1 b s) false ++
      physicalDigits e.1 e.2.1 e.2.2

/-- Position in the finite directory indexed by selector, vertex and local row. -/
noncomputable def lookupIndex
    (sel : Selector n K h ≃ Fin (Fintype.card (Selector n K h)))
    (vertex : Vertex (n+1) ≃ Fin (Fintype.card (Vertex (n+1)))) (e : TableEntry n b h K s) : ℕ :=
  ((sel e.1).val*2^Nat.clog 2 (Fintype.card (Vertex (n+1))) + (vertex e.2.1).val) *
    2^maximumWidth n b h K s + (rowIndex e.1 e.2.1 b s e.2.2).val

/-- A fixed table of small natural IDs for the physical cube identity. It depends on the
identity and the two finite orders, and can be shared by all dynamic packet instances. -/
noncomputable def idTable
    (sel : Selector n K h ≃ Fin (Fintype.card (Selector n K h)))
    (vertex : Vertex (n+1) ≃ Fin (Fintype.card (Vertex (n+1))))
    (id : TableEntry n b h K s → ℕ) (k : ℕ) : ℕ := by
  classical
  exact if he : ∃ e, lookupIndex sel vertex e = k then id he.choose else 0

end Cube.Tally

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyPacketBank
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Tally

open VPVNP.MotifBase VPVNP.RAMSerialization

/-- Little-endian integer code of a cube corner's binary coordinate tuple. -/
def vertexOrder (a : ℕ) : Vertex a ≃ Fin (Fintype.card (Vertex a)) :=
  (finFunctionFinEquiv : (Fin a → Fin 2) ≃ Fin (2^a)).trans (finCongr (by simp [Vertex]))

/-- Consecutive directed edges at one corner, ordered by their direction. -/
def edgeOrder (a : ℕ) : Edge a ≃ Fin (Fintype.card (Edge a)) :=
  ((vertexOrder a).prodCongr (Equiv.refl _)).trans
    (finProdFinEquiv.trans (finCongr (by simp [Edge])))

/-- Consecutive source and destination endpoint slots at each antipodal pair. -/
def endOrder (n : ℕ) : Ends n ≃ Fin (Fintype.card (Ends n)) :=
  ((vertexOrder n).prodCongr finTwoEquiv.symm).trans
    (finProdFinEquiv.trans (finCongr (by simp [Ends])))

/-- Copy number followed by the radix edge code of the ordered sequence in the selector. -/
def selectorOrder (n K h : ℕ) : Selector n K h ≃ Fin (Fintype.card (Selector n K h)) :=
  let tuple := (Equiv.piCongrRight fun _ : Fin h => edgeOrder (n+1)).trans finFunctionFinEquiv
  ((Equiv.refl (Fin K)).prodCongr tuple).trans
    (finProdFinEquiv.trans (finCongr (by simp [Selector])))

variable {n b h K s D : ℕ}

/-- Width of the single physical selector field. -/
def selectorWidth (n K h : ℕ) : ℕ := Nat.clog 2 (Fintype.card (Selector n K h))

/-- Relative word address of one bit in a local demand endpoint. -/
def demandOffset (n b h K : ℕ) (e : Ends n) (j : Fin (h*b)) : ℕ :=
  selectorWidth n K h+(endOrder n e).val*(h*b)+j.val

/-- First supply word after the entire demand rectangle. -/
def supplyBase (n b h K : ℕ) : ℕ := selectorWidth n K h+Fintype.card (Ends n)*(h*b)

/-- Relative word address of one actual supply digit. The reservation uses the
uniform bound, so another term's narrower edge does not change this base. -/
def supplyOffset (n b h K s : ℕ) (e : Edge (n+1)) (j : ℕ) : ℕ :=
  supplyBase n b h K+(edgeOrder (n+1) e).val*(h*s)+j

/-- Total fixed reservation for one whole packet's publicly addressable bits. -/
def bankWidth (n b h K s : ℕ) : ℕ := supplyBase n b h K+Fintype.card (Edge (n+1))*(h*s)

/-- A relative packet address for each row digit. Incident half-edges at the two
vertices of a supply read the same edge-bit location. -/
def rowOffset (u : Selector n K h) (v : Vertex (n+1)) (k : RowBit u v b s) : ℕ :=
  match k with
  | .inl (.inl ⟨e,j⟩) => demandOffset n b h K (e.val,false) j
  | .inl (.inr ⟨e,j⟩) => demandOffset n b h K (e.val,true) j
  | .inr (.inl ⟨e,j⟩) => supplyOffset n b h K s e.val j.val
  | .inr (.inr ⟨e,j⟩) => supplyOffset n b h K s e.val j.val

end Cube.Tally

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryGuardedFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.VerifierNetwork ParseBatchVerifier
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V] {active reserve : ℕ}

def inputPin (order : S ≃ Fin active) (fit : active ≤ reserve) : σ ⊕ S → σ ⊕ Fin reserve :=
  Sum.elim Sum.inl (fun j => .inr ((order j).castLE fit))

def padPos (fit : active ≤ reserve) (j : Fin (reserve-active)) : Fin reserve := ⟨active+j.val,by omega⟩

def padCheck (fit : active ≤ reserve) : Expr ((σ ⊕ Fin reserve) ⊕ (V ⊕ Unit)) :=
  .and (.input (.inr (.inr ()))) (every fun j : Fin (reserve-active) => .not (.input (.inl (.inr (padPos fit j)))))

noncomputable def padPost (fit : active ≤ reserve) : Frame ((σ ⊕ Fin reserve) ⊕ (V ⊕ Unit)) (V ⊕ Unit) :=
  (((Frame.initial id).step (fun _ : Unit => padCheck fit)).withInput).select
    (Sum.elim (fun i => .inl (.inr (.inl i))) Sum.inr)

/-- A gate list taking the copied physical bits, retaining all live outputs and testing the
unused tail of the public profile array exactly once. -/
noncomputable def paddedFrame (f : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active)
    (fit : active ≤ reserve) : Frame (σ ⊕ Fin reserve) (V ⊕ Unit) :=
  (padPost fit).subst (f.subst (Frame.initial (inputPin order fit))).withInput

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryGeometryTable
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.VerifierNetwork GeometryFrameEncoding Crossing

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V] {active reserve o b : ℕ}

/-- All fixed public inputs are encoded in the advised gate descriptions. The varying
queries are exactly the bits copied from the physical profile reservation. -/
def profilePins (x : σ → Bool) : σ ⊕ Fin reserve → (Fin reserve ⊕ Fin 0) ⊕ Bool :=
  Sum.elim (Sum.inr ∘ x) (Sum.inl ∘ Sum.inl)

/-- Retain the exact profile validity wire while sharing its entire history evaluation among
all public sparse output rows. The emitter may refer back to an earlier raw profile field. -/
noncomputable def exportRows (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) : Frame (σ ⊕ Fin reserve) (Outputs o b) :=
  let take : (σ ⊕ Fin reserve) ⊕ V → (σ ⊕ Fin reserve) ⊕ (V ⊕ Unit) := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  let h := paddedFrame history order fit
  (parallelFrame (emit.subst (Frame.initial take)) (Frame.initial (Sum.inr ∘ Sum.inr))).subst h.withInput

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchPrewire
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.Prewire

open VPVNP BooleanTranscript TeamContraction
open scoped Classical

variable {R r t d link inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)

/-- Number of public positions per processor in literal, exterior, pin order. -/
def publicWidth := 2*(G.program.length+t) + R*link

/-- Variable or zero-clamp assigned to every original query input before
fanout is built. The public ordinal is processor-major then field-major. -/
def source (j : Fin r) (i : Fin n) : ((Fin r × Fin (publicWidth G)) ⊕ Edge) ⊕ Bool :=
  if hv : i.val < publicWidth G then .inl (.inl (j,⟨i.val,hv⟩))
  else if hi : i.val-publicWidth G < inner then
    (G.interior j ⟨i.val-publicWidth G,hi⟩).elim (.inr false) (.inl ∘ .inr)
  else .inr false

variable {X Y W I : Type} {s : ℕ}

/-- Substitute variables or Boolean constants directly at the operands. No
gate is added, including when many processor inputs use the same interior wire. -/
def gates (f : Projection Bool X Y) : {s : ℕ} → BooleanTranscript.Program X s → BooleanTranscript.Program Y s
  | _, .nil => .nil
  | _, .snoc p (.and a b) => .snoc (gates f p) (.and (a.subst f id) (b.subst f id))
  | _, .snoc p (.not a) => .snoc (gates f p) (.not (a.subst f id))

/-- Rewire the designated result by the same input substitution as the gates. -/
def circuit (f : Projection Bool X Y) (c : BooleanTranscript.Circuit X s) : BooleanTranscript.Circuit Y s :=
  ⟨gates f c.program,c.output.subst f id⟩

/-- Move every interior wire to the private side of the verifier while keeping
each original parse and histogram guess independently named. -/
def projection (f : X → (Y ⊕ I) ⊕ Bool) : Projection Bool (X ⊕ W) (Y ⊕ (I ⊕ W))
  | .inr w => .inl (.inr (.inr w))
  | .inl x => (f x).elim (fun yi => .inl (yi.map id Sum.inl)) Sum.inr

end ParseBatch.Prewire

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyPacketEmit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyPacketEmit

open VPVNP.BurstRAM RoutingISA

/-- A prefix of an output array as an actual memory update. -/
def written (dst : ℕ) (output : ℕ → ℕ) (m : ℕ → ℕ) (n a : ℕ) : ℕ :=
  if dst ≤ a ∧ a-dst<n then output (a-dst) else m a

theorem written_at (dst : ℕ) (output m : ℕ → ℕ) {n i : ℕ} (hi : i<n) :
    written dst output m n (dst+i) = output i := by simp [written,hi]

theorem written_before (dst : ℕ) (output m : ℕ → ℕ) {n i : ℕ} (hi : i<dst) :
    written dst output m n i = m i := by simp [written,Nat.not_le_of_lt hi]

/-- The next word write extends the physical prefix by one. -/
theorem written_step (dst : ℕ) (out m : ℕ → ℕ) (i : ℕ) :
    Function.update (written dst out m i) (dst+i) (out i) = written dst out m (i+1) := by
  funext a
  by_cases he : a=dst+i
  · subst a; simp [written]
  · rw [Function.update_of_ne he]
    unfold written; split_ifs <;> first | rfl | omega

/-- Read the native directory and prepare both flattened loop bounds. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,.constant 3 3,
  readFrame 4 62 63 46,readFrame 5 62 63 78,readFrame 6 62 63 79,readFrame 7 62 63 80,
  readFrame 8 62 63 45,readFrame 9 62 63 81,readFrame 10 62 63 82,readFrame 11 62 63 83,
  readFrame 12 62 63 84,.binary .add 13 4 4,.binary .mul 14 4 11,.copy 15 0]

/-- One half of a row descriptor: use the row number and side to compute its begin or end. -/
def descStep : Code := .block [
  .binary .div 16 15 2,.binary .mod 17 15 2,.binary .add 16 16 17,.binary .mul 16 16 11,
  .binary .add 16 7 16,.binary .add 17 8 15,.store 17 16,.binary .add 15 15 1]

/-- Use the flattened reference index to locate its triple and selected recipe slot. -/
def selectRef : Code := .block [
  .binary .div 16 15 11,.binary .mod 17 15 11,.binary .mul 16 3 16,.binary .add 16 5 16,
  .load 18 16,.binary .add 16 16 1,.load 19 16,.binary .add 16 16 1,.load 20 16,
  .binary .mul 19 19 12,.binary .add 19 19 20,.binary .mul 19 19 11,
  .binary .add 19 6 19,.binary .add 19 19 17,.load 21 19]

/-- Relocate a literal or relative packet address according to the static recipe. -/
def resolveRef : Code := .ifEq 21 0 (.copy 22 9) (.ifEq 21 1 (.copy 22 10)
  (.seq (.binary .sub 22 21 2) (.binary .add 22 18 22)))

/-- Store the computed absolute address and advance the flattened reference cursor. -/
def storeRef : Code := .block [.binary .add 23 7 15,.store 23 22,.binary .add 15 15 1]

/-- Compute and write the next actual packet argument source. -/
def refStep : Code := .seq selectRef (.seq resolveRef storeRef)

/-- Produce all reference operands from the triples, before reading the selected IDs. -/
def emitReferences : Code := .block [setup,.whileLt 15 13 descStep,.copy 15 0,.whileLt 15 14 refStep]

end DiagonalTallyPacketEmit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISASelectorRead
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SelectorRead

open RoutingISA VPVNP.BurstRAM VPVNP.RAMSerialization Finset

/-- The two increments are the cursor and the two-valued alphabet limit. -/
def init : RoutingISA.Code := .block [.constant 50 0,.constant 43 0,.constant 51 1,.constant 52 2]

/-- Reject a nonbinary word. A one increments the doubled accumulator. -/
def appendBit : RoutingISA.Code := .ifLt 54 52
  (.ifEq 54 51 (.binary .add 43 43 51) .nop) .reject

/-- Read the next reverse-indexed input word and double the accumulated prefix. -/
def fetchBit : RoutingISA.Code := .block [.binary .sub 53 41 51,.binary .sub 53 53 50,
  .binary .add 53 24 53,.load 54 53,.binary .add 43 43 43]

/-- Read one addressed source word, starting at the most significant position. -/
def step : RoutingISA.Code := .seq fetchBit (.seq appendBit (.binary .add 50 50 51))

/-- The final unsigned comparison rejects unused ranks. -/
def reader : RoutingISA.Code := .seq init (.seq (.whileLt 50 41 step) (requireLt 43 42))

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

open Tally

variable {n K h : ℕ}

end Cube.SelectorRead

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderDecodeModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderDecode

open VPVNP.BurstRAM Cube.DeclarationBits Cube.SelectorRead

/-- Read primary and secondary metadata; registers 30--34 are also the input
registers for the subsequent column-total computation. -/
def setup : Code := .block [
  readFrame 28 62 63 59, CubeLengths.field 29 2, CubeLengths.field 30 1, CubeLengths.field 31 3,
  CubeLengths.field 32 4, .binary .mul 33 28 28, CubeLengths.field 34 12,
  CubeLengths.field 20 10,CubeLengths.field 21 11,readFrame 22 62 63 63,.constant 62 5,
  .binary .add 22 22 62,readFrame 24 62 63 25,.constant 25 1,.binary .add 24 24 25,
  CubeLengths.field 62 9,.binary .add 24 24 62,.constant 23 0,.copy 41 20,.copy 42 32]

/-- Store the chosen coordinate, advance over its encoded bits, and install the
decoder's width and exclusive bound for the row fields. -/
def beginRows : Code := .block [.store 22 43,.binary .add 24 24 20,.copy 41 21,.binary .add 42 34 25]

/-- Decode the row and column symbol indices from the dense ordinal. -/
def classify : Code := .block [.binary .div 35 23 32,.binary .div 36 35 28,.binary .mod 37 35 28]

/-- A real upper field consumes exactly one width; a lower field only supplies zero. -/
def fieldValue : Code := .ifLt 37 36 (.constant 43 0) (.seq reader (.binary .add 24 24 21))

/-- Store the decoded value or padding zero and advance the dense ordinal. -/
def writeValue : Code := .block [.binary .add 27 30 23,.store 27 43,.binary .add 23 23 25]

/-- One dense table iteration. -/
def step : Code := .seq classify (.seq fieldValue writeValue)

/-- Full fixed instruction sequence for the compact header. -/
def decode : Code := .seq setup (.seq reader (.seq beginRows (.whileLt 23 29 step)))

end RoutingISA.HeaderDecode

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedVertexWriter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open Cube Cube.Physical Cube.Physical.VertexIndex VPVNP.BurstRAM

/-- Initialize the local rank and the three small arithmetic constants. -/
def setup : Code := .block [.constant 53 0, .constant 54 1, .constant 55 2, .constant 56 3]

/-- Emit one owned vertex triple. Input registers 24, 43, 44, 45, 46, 47
hold the packet base, selector, binary place, fixed bit, local count, and
directory base. The running local rank is register 53. -/
def body : Code := .block [
  .binary .div 50 53 44, .binary .mul 50 55 50, .binary .add 50 50 45,
  .binary .mul 50 44 50, .binary .mod 51 53 44, .binary .add 50 50 51,
  .binary .mul 51 56 53, .binary .add 51 47 51, .store 51 24, .binary .add 51 51 54,
  .store 51 43, .binary .add 51 51 54, .store 51 50, .binary .add 53 53 54]

/-- Complete sparse directory pass for one packet incident at one local grouping symbol. -/
def pass : Code := .seq setup (.whileLt 53 46 body)

variable {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedVertexPrepare
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open Cube Cube.Physical Cube.Physical.VertexIndex VPVNP.BurstRAM

/-- Group owner in 39, proposed grouping coordinate in 40, cube dimension
minus one in 48. The upper group and orientation come from packet registers
15 and 25. This initialization leaves the selector and packet base in place. -/
def shapeSetup : Code := .block [
  .constant 50 0, .constant 51 1, .constant 52 2, .copy 44 51, .copy 46 51,
  .ifEq 39 15 (.copy 45 51) (.copy 45 50),
  .ifEq 40 50 (.ifEq 25 51 (.binary .sub 45 51 45) .nop) .nop]

/-- Double the full half-cube count at each coordinate and the grouping place
only while below the declared grouping coordinate. -/
def shapeBody : Code := .block [
  .binary .mul 46 52 46, .ifLt 50 40 (.binary .mul 44 52 44) .nop, .binary .add 50 50 51]

/-- Prepare the inserted-bit arithmetic from the group and packet words. -/
def prepareShape : Code := .seq shapeSetup (.whileLt 50 48 shapeBody)

variable {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedVertexEmit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open Cube Cube.Physical Cube.Physical.VertexIndex VPVNP.BurstRAM

/-- Copy the persistent group, coordinate, dimension and output cursor to
the scratch inputs of the half-cube writer. -/
def moveShape : Code := .block [.copy 39 3,.copy 40 4,.copy 48 5,.copy 47 7]

/-- Advance the directory cursor by three words for each vertex just written. -/
def advanceDirectory : Code := .block [
  .constant 50 3, .binary .mul 50 50 46, .binary .add 7 7 50]

/-- Prepare and write the half-cube once its selector has passed validation. -/
def emitDecoded : Code := .seq moveShape (.seq prepareShape (.seq pass advanceDirectory))

/-- Full native callback for an owned packet, beginning with its actual bit prefix. -/
def emitPacket : Code := .seq SelectorRead.reader emitDecoded

/-- Tick allowance including selector validation, shape, all three stores per
vertex, and the final cursor advance. -/
def emitPacketCost (n width : ℕ) : ℕ :=
  SelectorRead.init.slots+width*(SelectorRead.step.slots+1)+1+(requireLt 43 42).slots +
    (4+(shapeSetup.slots+n*(shapeBody.slots+1)+1+(15*2^n+5+3)))

variable {w n d blocks : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISARowAccumDecoder
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RowAccum

open RoutingISA VPVNP.BurstRAM Physical Tally

/-- Fixed quotient, remainder and store sequence for the next edge ordinal. -/
def decodeStep : RoutingISA.Code := .block [
  .binary .mod 52 51 44, .binary .add 53 47 50, .store 53 52,
  .binary .div 51 51 44, .binary .add 50 50 55]

/-- Decode the word in register 43 in radix 44 into `r48` words at address `r47`. -/
def decodeLoop : RoutingISA.Code := .seq (.block [.constant 50 0,.constant 55 1,.copy 51 43])
  (.whileLt 50 48 decodeStep)

end Cube.RowAccum

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISARowAccumPhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RowAccum

open RoutingISA VPVNP.BurstRAM Physical Tally

/-- Decode the whole physical selector, then accumulate the actual local crossing widths. -/
def packetFromSelector : RoutingISA.Code := .seq decodeLoop packetLoop

end Cube.RowAccum

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderSpelling
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.DeclarationBits

open Physical RoutingISA RoutingISA.CubeLengths TeamContraction.JointHeader VPVNP.BurstRAM

variable {n d cap w : ℕ}

/-- The little-endian word of one genuine symbol-pair entry at a dense index. -/
def field (f : Broadcast n d cap) (t : Fin (d*d*(n+1))) : Physical.Code (cap+1) :=
  let p := (entryOrder d (n+1)).symm t
  f.2 (Sym2.mk p.1.1 p.1.2) p.2

/-- Bits emitted at one dense index, with an empty block below the diagonal. -/
def chunk (f : Broadcast n d cap) (t : Fin (d*d*(n+1))) : List Bool :=
  if upper d (n+1) t.val then List.ofFn (field f t) else []

/-- The concatenation of the first `k` row-major entry chunks. -/
def rowBits (f : Broadcast n d cap) : ℕ → List Bool
  | 0 => []
  | k+1 => rowBits f k ++ if hk : k < d*d*(n+1) then chunk f ⟨k,hk⟩ else []

/-- Compact bit spelling of one raw cube broadcast. -/
def spelling (f : Broadcast n d cap) : List Bool :=
  List.ofFn f.1 ++ rowBits f (d*d*(n+1))

/-- The prefix bit length counts exactly the genuine upper-triangle fields. -/
theorem length_rowBits (f : Broadcast n d cap) (k : ℕ) (hk : k ≤ d*d*(n+1)) :
    (rowBits f k).length = fieldsBefore d (n+1) k * Nat.clog 2 (cap+1) := by
  induction k with
  | zero => simp [rowBits, fieldsBefore]
  | succ k ih =>
    have hlt : k < d*d*(n+1) := hk
    by_cases h : upper d (n+1) k <;> simp [rowBits,hlt,chunk,h,ih hlt.le,fieldsBefore,Nat.add_mul]

theorem earlier {f : Broadcast n d cap} {k l : ℕ} (hkl : k ≤ l) {m : Memory w} {base : ℕ}
    (h : FlatAt m base (rowBits f l)) : FlatAt m base (rowBits f k) := by
  induction hkl with
  | refl => exact h
  | step _ ih => exact ih h.left

theorem ofFn_bit (hw : 0 < w) {m : Memory w} {source len : ℕ} {bits : Fin len → Bool}
    (h : FlatAt m source (List.ofFn bits)) (j : Fin len) :
    readings m (source+j.val) = (bits j).toNat := by
  have e := h ⟨j.val,by simp⟩
  change (m _).val = _
  rw [show m (source+j.val) = DiagonalResidueRAM.word w (bits j).toNat by simpa using e]
  exact DiagonalResidueRAM.word_val w _ ((Bool.toNat_le _).trans_lt (Nat.one_lt_two_pow hw.ne'))

/-- Actual copied physical bits of the leading coordinate field. -/
theorem coordinate_bits (hw : 0 < w) {f : Broadcast n d cap} {m : Memory w} {source : ℕ}
    (h : FlatAt m source (spelling f)) (j : Fin (Nat.clog 2 (n+1))) :
    readings m (source+j.val) = (f.1 j).toNat :=
  ofFn_bit hw h.left j

/-- Actual copied physical bits of a row field, read by the native cursor. -/
theorem row_bits (hw : 0 < w) {f : Broadcast n d cap} {m : Memory w} {source : ℕ}
    (h : FlatAt m source (spelling f)) (t : Fin (d*d*(n+1))) (hu : upper d (n+1) t.val)
    (j : Fin (Nat.clog 2 (cap+1))) :
    readings m (fieldStart source d (n+1) (Nat.clog 2 (n+1)) (Nat.clog 2 (cap+1)) t.val+j.val) =
      (field f t j).toNat := by
  have hrows : FlatAt m (source+Nat.clog 2 (n+1)) (rowBits f (d*d*(n+1))) := by
    simpa only [List.length_ofFn] using (FlatAt.right (xs := List.ofFn f.1) (ys := rowBits f _) h)
  have hp := earlier (k := t.val+1) t.isLt hrows
  rw [rowBits, dite_eq_left t.isLt] at hp
  have hc := FlatAt.right hp
  simpa only [chunk,ite_eq_left hu,length_rowBits f t.val t.isLt.le,fieldStart] using ofFn_bit hw
    (show FlatAt m ((source+Nat.clog 2 (n+1))+(rowBits f t.val).length) (List.ofFn (field f t)) by
      simpa only [chunk,ite_eq_left hu] using hc) j

end Cube.DeclarationBits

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

/-- Public quantities cached once, prior to traversing the directed label pairs. -/
structure Layout where
  /-- Address of the public RAM frame. -/
  frame : ℕ
  /-- Number of symbols at the selected product axis. -/
  groups : ℕ
  /-- Number of whole product labels. -/
  labels : ℕ
  /-- Positional radix power at the selected axis. -/
  place : ℕ
  /-- Base of the symbol-to-team owner table. -/
  owners : ℕ
  /-- Base of the actual occupied-width table for directed bins. -/
  widths : ℕ
  /-- Base of the three-word kind, packet and vertex directory. -/
  triples : ℕ
  /-- Base of the resident singleton bit bank. -/
  singles : ℕ
  /-- Base of the resident packet bit banks. -/
  packets : ℕ
  /-- Number of packet-sized blocks allocated per bin. -/
  blocks : ℕ
  /-- Width of one reserved block. -/
  bc : ℕ
  /-- Distance between successive packet banks. -/
  bankWidth : ℕ
  /-- Selector prefix before the first demand lane. -/
  selectorWidth : ℕ
  /-- Numeric identifier of the executing team. -/
  team : ℕ

/-- Number of ordered label pairs. -/
def Layout.count (l : Layout) := l.labels*l.labels

/-- Shared native register cache that survives both endpoint checks and cursor updates. -/
def Layout.Ready (l : Layout) (z : NatState) : Prop :=
  z.reg 0=0 ∧ z.reg 1=1 ∧ z.reg 2=2 ∧ z.reg 3=3 ∧ z.reg 4=l.groups ∧ z.reg 5=l.count ∧
  z.reg 6=l.place ∧ z.reg 7=l.labels ∧ z.reg 8=l.owners ∧ z.reg 9=l.widths ∧ z.reg 11=l.triples ∧
  z.reg 12=l.singles ∧ z.reg 24=l.packets ∧ z.reg 25=l.blocks ∧ z.reg 26=l.bc ∧ z.reg 27=l.bankWidth ∧
  z.reg 28=l.selectorWidth ∧ z.reg 29=l.team

end Cube.Padding

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterPaddingStage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM HostScatter

/-- Select the label of this end and look up the group owner for the native axis. -/
def ownerStep (side : Bool) : Code := .block [
  .binary (if side then .mod else .div) 33 13 7, .binary .div 33 33 6,
  .binary .mod 33 33 4, .binary .add 33 8 33, .load 33 33]

/-- Fill the native bit-checker registers with the unused suffix of one bin. -/
def cacheStep (side : Bool) : Code := .block [
  .binary .add 34 9 13, .load 17 34, .binary .mul 15 25 26, .binary .sub 15 15 17, .copy 16 13,
  .binary .mul 34 3 13, .binary .add 34 11 34, .load 18 34, .binary .add 34 34 1, .load 19 34,
  .binary .add 34 34 1, .load 20 34, .copy 21 (if side then 1 else 0), .copy 22 0]

end Cube.Padding

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteTraversal
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteTraversal

open TeamTapeHandoff TeamContraction.Wires TeamSiteConsistency

variable {r k w : ℕ} {A : Type*}

/-- An already validated array passes the same per-site predecessor and output tests. -/
theorem frame_conditions (raw : Fin (r-1) → Fin (frameWidth k w) → Bool) (first : Frame w k)
    (ins outs : Fin r → Frame w k) (frames : FrameChecks raw first ins outs)
    (final : ∀ j, j.val+1=r → (outs j).halted=true) (j : Fin r) :
    Reads raw first j (ins j) ∧ Writes raw j (outs j) := by
  constructor
  · by_cases hj : j.val=0
    · simpa [Reads,hj] using frames.initial j hj
    · simpa [Reads,hj] using frames.received j (Nat.pos_of_ne_zero hj)
  · by_cases hj : j.val+1<r
    · simpa [Writes,hj] using frames.sent j hj
    · simpa [Writes,hj] using final j (by have := j.isLt; omega)

end TeamSiteTraversal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamPrivateMeterReset
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateMeterReset

open VPVNP RAMTape
variable {g : ℕ}

/-- The two copy ports and the existing first-symbol loader's ports. -/
inductive Port (g : ℕ) where
  | template
  | copyScratch
  | loader (p : TeamPrivateInput.Port g)
  deriving DecidableEq, Fintype

/-- Copy the number of trusted remaining steps and restore the original template. -/
def copy (g : ℕ) : FiniteRoutine (Port g) :=
  FiniteRoutine.ofRoutine (Tally.copyAdd .template (.loader .raw) .copyScratch)

def source (g N : ℕ) : Tally.State (Port g)
  | .template => N
  | _ => 0

/-- The initial physical port image for a fresh call, with all clock-private scratch empty. -/
def initial (g N : ℕ) : Stacks (Port g) := Tally.encode (source g N)

def copied (g N : ℕ) : Stacks (Port g) :=
  Tally.encode (Function.update (source g N) (.loader .raw) N)

/-- The terminal physical stacks: the original template, empty scratch, and the encoded
right neighbors of the unary timer. The left timer stacks are outside this port set. -/
def filled (markBits : Fin g → Bool) (N : ℕ) : Stacks (Port g)
  | .template => List.replicate N true
  | .loader (.lane j) => List.replicate (N-1) (markBits j)
  | _ => []

/-- Fixed finite control that performs the copy followed by loading the unary symbols. -/
abbrev State (g : ℕ) := (copy g).State ⊕ TeamPrivateInput.State g

/-- On completion of the unary copy, the original clock-symbol input loader takes
control and records the first symbol in its finite state. -/
def code (markBits : Fin g → Bool) : StackCode (Port g) (State g)
  | .inl q => ((copy g).body.code q).rename id (Option.elim · (.inr .start) Sum.inl)
  | .inr q => (TeamPrivateInput.code (fun _ => markBits) q).rename Port.loader Sum.inr

/-- Entry to the native clock reset fragment. -/
def entry (g : ℕ) : State g := .inl (copy g).body.entry

/-- Exact physical reset steps, independent of the macro input and choices. -/
def steps (g N : ℕ) := (5*N+2) + ((g+4)*(N-1)+3)

/-- Embed the reset in the true clock-wrapped site. Its three temporary stacks
are disjoint from the real burst input and from every original private tape. -/
def wired (reg k m g : ℕ) : Port g → TeamClocked.Port (TeamSite.Layout.Port reg k ((m+1)*g))
  | .template => .tally .fuel
  | .copyScratch => .reader .tmp
  | .loader .raw => .reader .input
  | .loader .scratch => .reader .size
  | .loader (.lane j) => .user (TeamSite.Layout.site (.track (finProdFinEquiv ((0 : Fin (m+1)),j),true)))

end TeamPrivateMeterReset

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamPrivateMeterCallBanks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateMeterCall

open VPVNP.RAMTape TeamPrivateTape
variable {Q Γ : Type} {m g : ℕ}

/-- The caller's template, three reset stacks, and the entire private data bank. -/
inductive Port (m g : ℕ) where
  | template | copyScratch | meterRaw | meterScratch
  | native (p : TeamPrivateInput.NativePort (m+1) g)
  deriving DecidableEq, Fintype

/-- The physical data tape is shifted by one position to leave tape zero for the timer. -/
def dataPorts (i : Fin m) (p : TeamPrivateInput.Port g) : Port m g :=
  .native (TeamPrivateInput.ports i.succ p)

/-- The private track bank including the additional clock tape. -/
def trackPort (p : TeamPrivateTape.Port ((m+1)*g)) : Port m g := .native (.inr p)

/-- The reset routine writes the right neighbors of the first tape. -/
def meterPorts : TeamPrivateMeterReset.Port g → Port m g
  | .template => .template
  | .copyScratch => .copyScratch
  | .loader .raw => .meterRaw
  | .loader .scratch => .meterScratch
  | .loader (.lane j) => trackPort (finProdFinEquiv ((0 : Fin (m+1)),j),true)

/-- Install the call in the processor containing the startup-generated template. -/
def wired (reg k m g : ℕ) : Port m g → TeamClocked.Port (TeamSite.Layout.Port reg k ((m+1)*g))
  | .template => .tally .fuel
  | .copyScratch => .reader .tmp
  | .meterRaw => .reader .input
  | .meterScratch => .reader .size
  | .native p => .user (TeamSite.Layout.site (TeamSite.privateTape p))

/-- Before loading, the true burst and the trusted template are on disjoint stacks. -/
def initial (bs : List Bool) (N : ℕ) : Stacks (Port m g)
  | .template => List.replicate N true
  | .native p => TeamPrivateInput.initial bs p
  | _ => []

/-- Input has been loaded, the timer tape is still blank. -/
def loaded (M : TeamSite.Macro Q Γ m g) (bs : List Bool) (N : ℕ) : Stacks (Port m g)
  | .template => List.replicate N true
  | .native p => TeamPrivateInput.loaded M.alphabet M.digit M.inputTape.succ bs p
  | _ => []

/-- The actual binary tracks of the loaded data and the separate clock tape. -/
def timedInput (M : TeamSite.Macro Q Γ m g) (mark : Γ) (bs : List Bool) (N : ℕ) :=
  tracks M.alphabet (TeamPrivateTimeout.timedTapes M.alphabet.blank mark [] N
    (input M.alphabet.blank M.digit M.inputTape bs))

/-- The physical bank immediately before entering the bounded native simulator. -/
def clocked (M : TeamSite.Macro Q Γ m g) (mark : Γ) (bs : List Bool) (N : ℕ) : Stacks (Port m g)
  | .template => List.replicate N true
  | .native (.inr p) => bank (timedInput M mark bs N) p
  | _ => []

/-- After a return the persistent clock template is ready for the next call. -/
def finished (N : ℕ) : Stacks (Port m g)
  | .template => List.replicate N true
  | _ => []

/-- Initial scanned bits are computed from the first pop of each loader. -/
def timedHeads (M : TeamSite.Macro Q Γ m g) (mark : Γ) (data timer : Option Bool) :
    Fin ((m+1)*g) → Bool := fun i =>
  let (t,j) := finProdFinEquiv.symm i
  Fin.cases (M.alphabet.bits (timer.elim M.alphabet.blank (fun _ => mark)) j)
    (fun v => TeamPrivateInput.headBits M.alphabet M.digit M.inputTape data (finProdFinEquiv (v,j))) t

end TeamPrivateMeterCall

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.StackFrameCodec
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackFrame

open ParseBatchSort ParseBatchCounts
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)

theorem present_eval {w : ℕ} (j : Fin w) (x : Fin w → Bool) :
    (present j).eval x = decide (j.val < (value x).bits.length) := by
  apply Bool.eq_iff_iff.mpr
  simp only [present, Expr.eval_disjoin_true, List.mem_ofFn, exists_exists_eq_and,
    decide_eq_true_eq, Nat.size_eq_bits_len, Nat.lt_size]
  constructor
  · rintro ⟨k,hk⟩
    by_cases hj : j ≤ k
    · have hx : (value x).testBit k.val = true := by
        simpa [hj, Expr.eval, ParseBatchVerifier.value_testBit] using hk
      have hle : 2^k.val ≤ value x := by
        by_contra! h
        simp [Nat.testBit_eq_false_of_lt h] at hx
      exact (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hj).trans hle
    · simp [hj, Expr.eval] at hk
  · intro hj
    have hn : value x ≠ 0 := Nat.ne_of_gt ((Nat.two_pow_pos _).trans_le hj)
    let k : Fin w := ⟨(value x).log2, (Nat.log2_lt hn).mpr (value_lt _)⟩
    have hk : j ≤ k := (Nat.le_log2 hn).mpr hj
    refine ⟨k,?_⟩
    simpa [hk, Expr.eval, ← ParseBatchVerifier.value_testBit, k] using Nat.testBit_log2 hn

theorem present_size {w : ℕ} (j : Fin w) : (present j).size ≤ 2*w+1 := by
  apply (Expr.size_disjoin_le _ 1 ?_).trans
  · simp [Nat.mul_comm]
  · intro e he
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp he
    split <;> rfl

theorem natSlot_eval {w : ℕ} (x : Fin w → Bool) (i : Slots w) :
    (natSlot i).eval x = padded w (value x).bits i := by
  obtain ⟨j,b⟩ := i
  by_cases hj : j.val < (value x).bits.length
  · have hb : (value x).bits[j.val] = x j.rev :=
      (List.getI_eq_getElem _ hj).symm.trans <|
        (Nat.testBit_eq_inth _ _).symm.trans (ParseBatchVerifier.value_testBit x j)
    cases b with
    | none => simp [natSlot, Expr.eval, present_eval, hj, padded]
    | some b => cases b <;> simp [natSlot, Expr.eval, present_eval, hj, padded, hb]
  · cases b with
    | none => simp [natSlot, Expr.eval, present_eval, hj, padded]
    | some b => cases b <;> simp [natSlot, Expr.eval, present_eval, hj, padded]

/-- Every stack slot carries the exact symbol or absence flag of `Nat.bits`. -/
theorem natEncodeFrame_correct {w : ℕ} (x : Fin w → Bool) :
    (natEncodeFrame w).eval x = padded w (value x).bits := by
  funext i
  rw [natEncodeFrame, Frame.step_eval]
  have hi : (Frame.initial id).eval x = x := funext fun _ => by simp
  rw [hi]
  exact natSlot_eval x i

/-- The serializer uses quadratically many Boolean gates in the word width. -/
theorem natEncodeFrame_size (w : ℕ) :
    (natEncodeFrame w).size ≤ 12*w*(w+1) := by
  have hs (i : Slots w) : (natSlot i).size ≤ 2*w+4 := by
    obtain ⟨j,b⟩ := i
    have hp := present_size j
    cases b with
    | none => simp only [natSlot, Expr.size]; omega
    | some b => cases b <;> simp only [natSlot, Expr.size] <;> omega
  apply (Frame.step_size_le (Frame.initial id) _ _ hs).trans
  simp [Slots]
  nlinarith

/-- Deserialization recovers the canonical fixed-width representative. -/
theorem natDecodeFrame_correct {w : ℕ} (a : Fin (2^w)) :
    (natDecodeFrame w).eval (padded w a.val.bits) = (numberWords w).symm a := by
  funext j
  have h := ParseBatchVerifier.value_testBit ((numberWords w).symm a) j.rev
  rw [Fin.rev_rev, value_encode, Nat.testBit_eq_inth, List.getI_eq_getElem?_getD] at h
  rw [← h, natDecodeFrame, Frame.initial_eval]
  change decide (a.val.bits[j.rev.val]? = some true) = (a.val.bits[j.rev.val]?).getD false
  cases a.val.bits[j.rev.val]? with
  | none => rfl
  | some b => cases b <;> rfl

/-- The deserializer selects existing wires and introduces zero gates. -/
theorem natDecodeFrame_size (w : ℕ) : (natDecodeFrame w).size = 0 := rfl

end StackFrame

end BorderVNP
end Computability
end OAI

end


