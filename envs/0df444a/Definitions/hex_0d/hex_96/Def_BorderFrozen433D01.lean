-- Prove2me | Definitions.hex_0d.hex_96.Def_BorderFrozen433D01
-- name    : BorderFrozen433D01
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T20:11:33.924582+00:00
-- url     : https://prove2.me/theorems/0d965a36-b4f8-5866-befc-23992afcd939
-- title:
--   Seed slots and the shapes of bundles in a frozen calendar
-- statement:
--   The slot indices and bundle shapes describe the private views of the selected seed at the fixed calendar length. The cost functions bound access to a site and a lane. Adapted from OpenAI's Lean development under Apache 2.0 for the field-general stretch theorem.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/DiagonalFrozenCalendarWitness.lean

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
-- OAI.Computability.BorderVNP.CellPacketGeometrySort
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchLookup ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open PackedHistogram.Stable (first source code source_word code_rank source_size)

/-- The total overhead is linear in the number of physical words up to logarithmic
factors for the word widths and sorting depth. -/
theorem sortedFrame_size (b k w : ℕ) : (sortedFrame b k w).size ≤
    1 + 2^b * (((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) + (w+b) + b^2*(24*(w+b)+1)) := by
  have hh (i : Fin (2^b)) (j : Fin (w+b)) : (stampBits (k := k) i (position w i.val) j).size ≤ 1 := by
    let f (e : Expr (Expanded b k w)) := e.size
    have h := congrFun (prepend_map f (fun t => .input (i,ordinalPin k w t))
      (fun t => .const (position w i.val t))) j
    have eq : prepend (fun _ : Fin b => 1) (fun _ : Fin w => 1) = (fun _ => 1) := by
      have he := prepend_map (fun _ : Unit => (1 : ℕ)) (fun _ : Fin b => ()) (fun _ : Fin w => ())
      exact he.symm
    exact (h.trans (congrFun eq j)).le
  have hs := Frame.step_size_le (Frame.initial (id : Expanded b k w → _))
    (fun ij : Pins b (w+b) => stampBits ij.1 (position w ij.1.val) ij.2) 1 (fun ij => hh ij.1 ij.2)
  change (stamped b k w).size ≤ _ at hs
  simp only [Frame.initial_size, Pins,Fintype.card_prod,Fintype.card_fin,mul_one,zero_add] at hs
  have h₁ := expanded_size b k w
  have h₂ := phases_size b le_rfl (expanded b k w)
  have h₃ := phases_size b le_rfl (stamped b k w)
  have h₄ := source_size b k w
  simp only [sortedFrame, Frame.select_size,Frame.withInput_size,Frame.subst_size,inverse,first]
  nlinarith only [hs,h₁,h₂,h₃,h₄]

end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCableTriples
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Crossing CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

open scoped Classical

variable {s m n C d k w b : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- The export is linear in the number of sparse rows, times the word arithmetic
widths. The only nonlocal step is the shared batched endpoint lookup. -/
theorem frame_size (hk : k ≤ b) (hw : w ≤ b) :
    (frame F hk hw).size ≤ labelBound s m n d k + (m*3)*b*(30*k+30*w+11) := by
  have hs (i : Fin m) : (live F i).size ≤ 30*k+30*w+9 := by
    have a := OAI.Computability.BorderVNP.ParseRecords.eqWord_size (label (σ:=σ) (k:=k) (n:=n) i true) (label i false) (fun _ => le_rfl) (fun _ => le_rfl)
    have b := OAI.Computability.BorderVNP.ParseRecords.eqWord_size (width F i) (fun _ => .const false) (fun _ => le_rfl) (fun _ => le_rfl)
    simp only [live,StatementCircuit.Expr.size]; omega
  have bound (p : (Fin m × Fin 3) × Fin b) : (masked F hk hw p).size ≤ 30*k+30*w+11 := by
    have hcol : (column F hk hw p.1.1 p.1.2 p.2).size = 1 := by
      unfold column
      split <;> first | apply pad_size _ _ (fun _ => rfl) | (split <;> apply pad_size _ _ (fun _ => rfl))
    simp only [masked,StatementCircuit.Expr.size,hcol]
    have := hs p.1.1
    omega
  have hh := Frame.step_size_le (labels F).withInput (masked F hk hw) _ bound
  simp only [Frame.withInput_size,Fintype.card_prod,Fintype.card_fin] at hh
  exact hh.trans (Nat.add_le_add_right (labels_size F) _)

end Packing.CableTriples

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

/-- Stable-sort and scan gates per padded site. -/
def laneCost (b k w : ℕ) : ℕ :=
  ((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) + w*(60*k+40*w+63) + b^2*(24*(w+b)+1)

/-- The number of gates is linear in sites times a polynomial in the binary word widths. -/
theorem frame_size (s k w : ℕ) :
    (frame s k w).size ≤ 2 + 2*(s+1)*laneCost (Nat.clog 2 s) k w := by
  have h := Frame.step_size_le (Frame.initial (id : Input s k w → _)) (fun _ : Unit => .const false) 1 (fun _ => le_rfl)
  have hs : (source s k w).size ≤ 1 := by simpa [source] using h
  have hp : 2^Nat.clog 2 s ≤ 2*(s+1) := by
    by_cases hn : s = 0
    · simp [hn]
    · have hlt := layout_size (Fin s) (Fin 0) (by simpa using Nat.pos_of_ne_zero hn)
      simp only [Fintype.card_fin,Nat.add_zero] at hlt
      omega
  have hf : (Stable.frame (Nat.clog 2 s) k w).size ≤ 1 + 2^Nat.clog 2 s*laneCost (Nat.clog 2 s) k w :=
    Stable.frame_size _ _ _
  simp only [frame,Frame.select_size,Frame.subst_size]
  have hm := Nat.mul_le_mul_right (laneCost (Nat.clog 2 s) k w) hp
  omega

end Packing.BankBoxOrdinal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSuppliedOffsets
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SuppliedOffsets

open Crossing PackedHistogram ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressViews
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

open scoped Classical

variable {s m n C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- Sparse lookup and fixed-width subtraction are linear in padded row count
times a polynomial in the encoded address and offset widths. -/
theorem frame_size :
    let z := Nat.clog 2 (C+((m+m)+n))
    (frame F).size ≤ (CellAddressViews.frame F).size+(labels F).size+
      2^z*((k+1+w)+((w+z)+1+k)+z^2*(24*((w+z)+1+k)+1)+w*(60*k+16*w+33)+z^2*(24*(w+z)+1))+
      (((m+m)+n)+C)*w*(100*(w+1)) := by
  intro z
  have sub (i : Result m n C × Fin w) : (relative (s:=s) (k:=k) i).size ≤ 100*(w+1) := by
    have tiny (j : Fin w ⊕ Fin w) : (operand (s:=s) (k:=k) i.1 j).size ≤ 1 := by cases j <;> exact le_rfl
    exact (plugExpr_size _ _ (by decide : 1 ≤ 1) tiny).trans (by simpa using OAI.Computability.BorderVNP.Packing.Word.formula_size w Word.Op.sub i.2)
  have q := queries_size (layout (Fin C) (End m n)) (fun u => fixed (F.cells u))
    (marker (s:=s) (w:=w) 1) (query (m:=m) (n:=n)) 1 (by decide)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  have h := Frame.step_size_le (prepared F) relative _ sub
  simp only [Result,End,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,prepared,Frame.subst_size,
    Frame.withInput_size,joint,parallelFrame_size,fetch,PackedLookup.lookup] at h
  simp only [End,Fintype.card_fin,Fintype.card_sum,Nat.mul_one] at q
  change (frame F).size ≤ _ at h
  dsimp only [z]
  omega

end Packing.SuppliedOffsets

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoutingOutputs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddressCircuit CellAddressViews ParseBatchSort VPVNP.VerifierNetwork GeometryFrameEncoding
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

open scoped Classical

variable {s m n C d k w J A o : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- Sharing the two address circuits, the routing suffix uses at most one additional
expression node per result bit. -/
theorem tail_size (hk : k ≤ w) (old : Fin J → Fin s) (ports : Fin A → Fin n) :
    (tail F hk old ports).size ≤ (labels F).size+(SuppliedOffsets.frame F).size+(count m C J A)*w := by
  have h (i : Column m C J A) (j : Fin w) : (bits F hk old ports i j).size ≤ 1 := by
    rcases i with ((((⟨i,c⟩ | c) | c) | ⟨i,c⟩) | ⟨i,c⟩)
    all_goals simp only [bits]
    all_goals first | exact le_rfl | (split <;> first | exact le_rfl | exact le_of_eq (OAI.Computability.BorderVNP.Packing.CableTriples.pad_size _ _ (fun _ => rfl) _))
  have hh := Frame.step_size_le (prepared F) (fun q : Fin (count m C J A) × Fin w =>
    bits F hk old ports (order.symm q.1) q.2) 1 (fun q => h _ _)
  simpa only [tail,prepared,Frame.withInput_size,parallelFrame_size,Fintype.card_prod,Fintype.card_fin,Nat.mul_one] using hh

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryPhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryFrameEncoding GeometryAdvice RoutingISA.CellPacket

variable {σ : Type*} [Fintype σ] {b k w u : ℕ}

/-- No extra logic is needed to retain the validity flag or to number the two banks. -/
theorem geometry_size (source : Frame σ (Stable.Input b k w ⊕ Unit)) :
    (geometry source).size = source.size + (sortedFrame b k w).size := by
  simp [geometry,Frame.subst_size]

end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoutingPrivateViews
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open CellAddressCircuit CellAddressViews CellAddressPhysical Crossing ParseBatchSort
open GeometryFrameEncoding VPVNP.VerifierNetwork

variable {s m n C d k w J A o : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- Appending these views leaves the geometry validity check and all subsequent words accessible. -/
noncomputable def withPrivateViews (old : Fin J → Fin s) (rest : Frame σ (Outputs o w)) :
    Frame σ (Outputs ((C+(J+C))+o) w) := GeometryOutput.prepend (privateViews F old) rest

/-- Only references to the address scan are selected. -/
theorem privateViews_size (old : Fin J → Fin s) : (privateViews F old).size = (CellAddressViews.frame F).size := rfl

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {x : σ → Bool} (net : Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ c, CellAddresses.guessedSize N cell c+CellAddresses.siteSize N cell c aux+
  CellAddresses.suppliedSize N cell c < 2^w)

include net fit

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryDirectory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork GeometryFrameEncoding Packing.Word

variable {σ E : Type*} [Fintype σ] [Fintype E] {p d k w : ℕ}

theorem valuesFrame_size (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) :
    (valuesFrame (k := k) (w := w) expr).size ≤ 1 + (∑ i, (expr i).nodes)*(100*(w+1)^2) := by
  let leaf := fun i => ((expr i).frame w).subst (Frame.initial (pin (d := d) (k := k)))
  have hs := (Crossing.exists_parallelFrames (out := fun _ : Fin (2^d) => Fin w) leaf).choose_spec.1
  have hl (i) : (leaf i).size ≤ (expr i).nodes*(100*(w+1)^2) := by
    simpa only [leaf,Frame.subst_size,Frame.initial_size,zero_add] using (expr i).frame_size w
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
  rw [← Finset.sum_mul] at hsum
  exact hs.trans (Nat.add_le_add_left hsum 1)

/-- Two Batcher frames and one arithmetic expression of constant size per
descriptor word suffice. All incoming geometry gates are charged exactly once. -/
theorem joint_size (source : Frame σ (Columns p d k w E))
    (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) :
    (joint source expr).size ≤ source.size + (sortedFrame p k w).size + (sortedFrame d k w).size +
      1 + (∑ i, (expr i).nodes)*(100*(w+1)^2) := by
  have hs := valuesFrame_size (k := k) (w := w) expr
  simp only [joint,Frame.subst_size,Frame.select_size,Frame.withInput_size,pre,
    Frame.initial_size,zero_add,descRows]
  omega

end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryGateBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open VPVNP.VerifierNetwork PackedHistogram ParseBatchSort Packing.Word
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

namespace LiveWords

end LiveWords

namespace Schema

/-- Inserting real markers and padding, expanding owner keys over triples and
retaining the operand bank all cost one gate per emitted input bit. -/
theorem source_size {σ E : Type*} [Fintype σ] [Fintype E] {N M k w : ℕ} (C p d : ℕ)
    (upstream : Frame σ (Pins N M k w E)) :
    (source C p d upstream).size ≤ upstream.size + 2^p*(k+w) + 2^d*k + Fintype.card E*w+1 := by
  have h (i : Columns p d k w E) : (OAI.Computability.BorderVNP.CellPacketGeometry.Schema.field C N M p d k w E i).size ≤ 1 := by
    rcases i with ⟨i,j|j⟩ | ⟨i,j⟩ | ⟨e,j⟩ | u
    · cases he : Markers.row C N i.val <;> simp [OAI.Computability.BorderVNP.CellPacketGeometry.Schema.field,OAI.Computability.BorderVNP.CellPacketGeometry.Schema.keyPin,he,StatementCircuit.Expr.size]
    · cases he : Markers.row C N i.val <;> simp [OAI.Computability.BorderVNP.CellPacketGeometry.Schema.field,OAI.Computability.BorderVNP.CellPacketGeometry.Schema.valuePin,he,StatementCircuit.Expr.size]
    · cases he : Markers.row C (coords M).length i.val <;> simp [OAI.Computability.BorderVNP.CellPacketGeometry.Schema.field,OAI.Computability.BorderVNP.CellPacketGeometry.Schema.keyPin,he,StatementCircuit.Expr.size]
    · rfl
    · rfl
  have h := Frame.step_size_le upstream (OAI.Computability.BorderVNP.CellPacketGeometry.Schema.field C N M p d k w E) 1 h
  simp only [Columns,Stable.Input,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,
    mul_one] at h
  exact h.trans_eq (by omega)

/-- The inclusive span uses a subtraction and an addition. Other descriptor
fields use fewer expression nodes, even for a private box. -/
theorem expression_nodes_le {C N M p : ℕ} {E : Type*} (d : ℕ) (fit : C+N+C ≤ 2^p)
    (dest H : ℕ) (ref : Fin M → Reference N E) (i : Fin (2^d)) :
    (expression C d fit dest H ref i).nodes ≤ 5 := by
  unfold expression
  cases Markers.row C (coords M).length i.val with
  | data z =>
    let r := (coords M)[z.val]
    change ((ref r.1).fields fit dest H r.2).nodes ≤ 5
    rcases r with ⟨t,j⟩
    cases he : ref t <;> fin_cases j <;> norm_num [Reference.fields,publicDescriptor,privateDescriptor,
      addressExpr,extentExpr,WidthExpr.nodes]
  | _ => exact (by decide : 1 ≤ 5)

/-- Full sorter and three-word descriptor arithmetic after the sparse live word
pins. Both Batcher circuits retain the same upstream frame by fanout. -/
theorem joint_budget {σ E : Type*} [Fintype σ] [Fintype E] {C N M k w p d : ℕ}
    (upstream : Frame σ (Pins N M k w E)) (fit : C+N+C ≤ 2^p) (dest H : ℕ)
    (ref : Fin M → Reference N E) :
    (joint (source C p d upstream) (expression C d fit dest H ref)).size ≤
      upstream.size + 2^p*(k+w) + 2^d*k + Fintype.card E*w + 1 +
      (sortedFrame p k w).size + (sortedFrame d k w).size + 1 + 5*2^d*(100*(w+1)^2) := by
  have h := joint_size (source C p d upstream) (expression C d fit dest H ref)
  have hs := source_size C p d upstream
  have hn := Finset.sum_le_sum (s := Finset.univ) (fun i _ => expression_nodes_le d fit dest H ref i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hn
  change (∑ i, (expression C d fit dest H ref i).nodes) ≤ 2^d*5 at hn
  rw [Nat.mul_comm (2^d) 5] at hn
  exact h.trans (Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ hn))

end Schema
end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFinalReportFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FinalReports

open Crossing CellAddresses CellAddressViews CellAddressPhysical CellAddressCircuit ParseBatchSort
open VPVNP.VerifierNetwork CellPacketGeometry.LiveWords DiagonalTallyCellReports
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

variable {s m n C g digits w : ℕ}

/-- The added gates are linear in the count-field list length and quadratic
in the arithmetic word width. The shared address program is charged once. -/
theorem frame_size {σ : Type*} [Fintype σ] (base : Frame σ (View s m n C × Fin w)) :
    (frame (g := g) (digits := digits) base).size ≤
      base.size + (C+C*g*digits)*w*(100*(w+1)) := by
  have h (ij : Pin C g digits × Fin w) : (emit (s := s) (m := m) (n := n) ij).size ≤ 100*(w+1) := by
    rcases ij with ⟨c|⟨c,i,j⟩,a⟩
    · change 1 ≤ _; omega
    · have t := sumWord_size_le false (marker (s := s) (m := m) (n := n) c 2) (constant (i.val*digits+j.val)) 1
        (fun _ => le_refl 1) (fun _ => le_refl 1) a
      exact t.trans (by omega)
  have bound := Frame.step_size_le base emit _ h
  simpa only [frame,Pin,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Nat.mul_assoc] using bound

variable {D d k : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
  (portID : P ↪ Fin n) {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
  {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x)
  (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)

include h fit

end Packing.FinalReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryTotals
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet
variable {C : ℕ} {S Orig : Type} {A : Type*}

end CellPacketGeometry.SiteWords

namespace CellPacketGeometry.LiveWords

open CellSparse CellSparse.Packet
variable {s C p d : ℕ} {E I Orig : Type}

/-- The number of emitted header, box, and reserved tail descriptors, before grouping. -/
theorem Template.chunkLabels_length (T : Template E I Orig s C) :
    T.chunkLabels.length = 5*C+((List.finRange s).flatMap T.boxes).length := by
  simp [Template.chunkLabels,List.length_flatMap,Nat.mul_comm]
  omega

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometrySiteSort
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteSort

open PackedHistogram ParseBatchLookup ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {N M R p q k w start : ℕ} {E : Type*} [Fintype E]

/-- Exact finite gate cost of the extra sort up to the packed scalar input pins. -/
theorem frame_size (room : start+R ≤ N) (fit : R ≤ 2^p) (pad : Fin (2^q)) :
    (frame (M := M) (k := k) (w := w) (E := E) room fit pad).size ≤
      2^p*(q+(w+k))+(sortedFrame p q (w+k)).size := by
  have each (v : Stable.Input p q (w+k)) : (load (M := M) (E := E) room pad v).size ≤ 1 := by
    rcases v with ⟨i,j⟩
    by_cases h : i.val<R
    · simp [load,h,StatementCircuit.Expr.size]
    · cases j <;> simp [load,h,StatementCircuit.Expr.size]
  have h := Frame.step_size_le (Frame.initial (id : Input N M R q k w E → _)) (load room pad) 1 each
  simpa only [frame,Frame.select_size,Frame.withInput_size,Frame.subst_size,packed,Frame.initial_size,
    Stable.Input,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,mul_one,zero_add] using
    Nat.add_le_add_right h (sortedFrame p q (w+k)).size

end CellPacketGeometry.SiteSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryBankPlaced
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket

open Word Inherited CellSparse

variable {I : Type*}

/-- The scalar address tags are precisely those used by the true physical relocation pass. -/
theorem RecordCode.placed_words (off idx : WidthExpr I) (r : RecordCode I) :
    (r.placed off idx).words = (markedCode r).map (placedWord off idx) := by
  cases r with
  | zero | equal | box => rfl
  | profile n p w h rs =>
    have raw (xs : List (WidthExpr I)) : (rawCode xs).map (placedWord off idx) = xs := by
      simp [rawCode,List.map_map,Function.comp_def,placedWord]
    have port (z : PortCode I) : (portCode z).map (placedWord off idx) = OAI.Computability.BorderVNP.Packing.BankPacket.portWords (z.placed off) := rfl
    have route (z : RouteCode I) : (routeCode z).map (placedWord off idx) = OAI.Computability.BorderVNP.Packing.BankPacket.routeWords (z.placed off) := rfl
    simp [placed,words,markedCode,List.map_flatMap,List.flatMap_map,raw,port,route,placedWord]

/-- The output gate charge grows by at most two nodes per serialized word
when both final offsets come directly from shared source fields. -/
theorem moved_nodes (off idx : I) (k : Kind) (v : WidthExpr I) :
    (placedWord (.field off) (.field idx) (k,v)).nodes ≤ v.nodes+2 := by
  cases k <;> simp [placedWord,WidthExpr.nodes] <;> omega

end Packing.BankPacket

namespace Packing.BankJoint

open BankPacket Crossing Shortening.StaticRows CellSparse Word

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryBoundaries
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Schema

open CellSparse CellSparse.Packet

variable {C p d H dest : ℕ} {S Orig E : Type} {D : SiteWords.Directory S Orig C}
variable {pin : Orig → E} {arg : E → ℕ} {mem : ℕ → ℕ}
variable {fit : C+D.words.length+C ≤ 2^p} {space : C+(coords (D.referenceRows pin).length).length+C ≤ 2^d}
variable {π : Equiv.Perm (Fin (2^p))}

end CellPacketGeometry.Schema

namespace CellPacketGeometry.LiveWords

open CellSparse CellSparse.Packet

variable {E I Orig : Type} {s C : ℕ}

/-- The length-only control gives the exact word count of the real report section. -/
theorem Template.reportWordCount_eq (T : Template E I Orig s C) (owner : Fin s → Fin C)
    (args : E → ℕ) (fields : Fin s → I → ℕ) (c : Fin C) :
    T.reportWordCount c = (fieldList vector ((T.directory owner args fields).reports c)).length := by
  simp [Template.reportWordCount,Template.directory,fieldList,vector,List.length_flatMap,List.map_map,
    Function.comp_def,Nat.add_comm]

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnFragmentPairSize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

namespace PairGate

theorem load_size {w : ℕ} (p : Mid w) :
    (loadBit p).size ≤ 16*w+22 := by
  rcases p with p | ⟨k,j⟩
  · change 1 ≤ _; omega
  · exact sumWord_size_le false (inputWord false k.succ) (inputWord (decide (k = 1)) 2) 1
      (fun _ => le_rfl) (fun _ => le_rfl) j

theorem merge_size (w : ℕ) : (merge (w := w)).size ≤ 90*w+25 := by
  have site := OAI.Computability.BorderVNP.ParseRecords.eqWord_size (rawWord (w := w) false 0) (rawWord true 0) (fun _ => le_rfl) (fun _ => le_rfl)
  have old := OAI.Computability.BorderVNP.ParseRecords.eqWord_size (sumWord (w := w) 0) (rawWord true 1) (fun _ => le_rfl) (fun _ => le_rfl)
  have source := OAI.Computability.BorderVNP.ParseRecords.eqWord_size (sumWord (w := w) 2) (rawWord true 3) (fun _ => le_rfl) (fun _ => le_rfl)
  simp only [merge,sameSource,flag,StatementCircuit.Expr.size]
  omega

theorem output_size {w : ℕ} (p : Raw w) : (outputBit p).size ≤ 180*w+56 := by
  have hm := merge_size w
  rcases p with ⟨b,t | ⟨k,j⟩⟩
  · cases b <;> cases t <;> simp only [outputBit,flag,StatementCircuit.Expr.size] <;> omega
  · cases b
    · by_cases hk : k = 2 <;> simp [outputBit,hk,mux,rawWord,sumWord,StatementCircuit.Expr.size]
      omega
    · change 1 ≤ _; omega

end PairGate

/-- Gate count of both batches, including all the address adders and every output bit. -/
theorem pair_size_quadratic (w : ℕ) : (pair w).size ≤ 2000*(w+1)^2 := by
  open PairGate in
  have h := Frame.step_size_le (Frame.initial (id : Raw w → _)) loadBit _ load_size
  open PairGate in
  have hout := Frame.step_size_le (PairGate.loaded w) outputBit _ output_size
  simp only [PairGate.Mid,PairGate.Raw,Column,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_bool,Frame.initial_size,zero_add] at h hout
  change (PairGate.loaded w).size ≤ _ at h
  change (pair w).size ≤ _ at hout
  exact hout.trans ((Nat.add_le_add_right h _).trans (by nlinarith))

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnFragmentCanonical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {n w : ℕ}

/-- Only the existing source bits need one gate each to clear clamped words. -/
theorem canonical_size : (canonical n w).size ≤ n*(2+4*w)*3 := by
  have h (z : Pin n w) : (zeroClamp z).size ≤ 3 := by
    rcases z with ⟨i,c|⟨k,j⟩⟩
    · change 1 ≤ 3; decide
    · by_cases h : k=3 <;> simp [zeroClamp,h,StatementCircuit.Expr.size]
  simpa only [canonical,Frame.initial_size,Nat.zero_add,Pin,Column,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin] using Frame.step_size_le (Frame.initial (id : Pin n w → _)) zeroClamp 3 h

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnFragmentScan
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork

variable {w n : ℕ} (p : Frame (Bool × Column w) (Bool × Column w))

/-- The coalescing pass uses at most one local pair circuit per reserved fragment. -/
theorem scan_size (n : ℕ) : (scan p n).size ≤ n*p.size := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    cases n with
    | zero => simp [scan]
    | succ n =>
      calc
        _ = (scan p (n+1)).size+p.size := by simp only [scan,advance,Frame.subst_size,Frame.initial_size,
          Frame.select_size,Frame.withInput_size,Nat.zero_add]
        _ ≤ (n+1)*p.size+p.size := Nat.add_le_add_right ih _
        _ = _ := (Nat.succ_mul (n+1) p.size).symm

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnWireFragments
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.WireFragments

open Crossing PackedHistogram CellAddressCircuit CellAddressViews Inherited ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin

open scoped Classical

variable {s m n M N C k w : ℕ} {σ τ : Type} [Fintype σ] [Fintype τ]
variable (before : Fields s m n C w k w σ) (after : Fields s M N C w k w τ)
variable (old : σ → τ) (present : Fin m → σ) (retained : Fin m → Fin M)

/-- The only additional gates after the two scans are the word comparisons and sparse output pins. -/
theorem frame_size :
    (frame before after old present retained).size ≤ (Views.frame before).size+(Views.frame after).size+
      (2*m)*(2+4*w)*(60*w+20) := by
  have cmp {u v : Fin w → Expr (Pins τ s m n M N w)} (hu : ∀ j, (u j).size ≤ 1) (hv : ∀ j, (v j).size ≤ 1) :=
    OAI.Computability.BorderVNP.ParseRecords.eqWord_size u v hu hv
  have bound (i : Fin m) (b : Bool) : (live (M := M) (N := N) before old present i b).size ≤ 60*w+20 := by
    have p := cmp (u := ptr before old i true) (v := ptr before old i false) (fun _ => le_rfl) (fun _ => le_rfl)
    have z := cmp (u := width before old i) (v := fun _ => .const false) (fun _ => le_rfl) (fun _ => le_rfl)
    cases b <;> simp only [live,Bool.false_eq_true,ite_false,ite_true,StatementCircuit.Expr.size] <;> omega
  have all (z : Fragment.Pin (2*m) w) :
      (select before old present retained (ordinal.symm z.1).1 (ordinal.symm z.1).2 z.2 :
        Expr (Pins τ s m n M N w)).size ≤ 60*w+20 := by
    rcases z with ⟨i,b|⟨f,j⟩⟩
    · cases b
      · exact bound _ _
      · simp [select,StatementCircuit.Expr.size]
    · fin_cases f <;> simp [select,ptr,width,StatementCircuit.Expr.size]
  have h := Frame.step_size_le (starts before after old) _ (60*w+20) all
  simpa only [frame,starts,Frame.withInput_size,parallelFrame_size,Frame.subst_size,Frame.initial_size,zero_add,
    Fragment.Pin,Fragment.Column,Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin,Nat.mul_assoc] using h

end Packing.SewnField.WireFragments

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

/-- Incremental cost beyond the live source pins and the actual site-anchor frame. -/
theorem Template.orderedPins_size (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C)
    (fit : T.recordSlots.length ≤ 2^b) (pad : s < 2^q) :
    (T.orderedPins up anchors baseOwner fit pad).size ≤ (T.sourcePins up).size+anchors.size+
      2^b*(q+(w+k))+(sortedFrame b q (w+k)).size := by
  have h := SiteSort.frame_size (M := T.chunkLabels.length) (k := k) (w := w) (E := T.Fields)
    (T.recordRoom baseOwner) fit ⟨s,pad⟩
  simp only [Template.orderedPins,Frame.subst_size,withAnchors,Frame.select_size,Crossing.parallelFrame_size]
  omega

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnFragmentSort
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork ParseBatchSort ParseBatchCounts PackedHistogram
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {n w : ℕ}

theorem bound_prepend {α : Type*} {a l : ℕ} (P : α → Prop) (h : Fin a → α) (t : Fin l → α)
    (hh : ∀ i,P (h i)) (ht : ∀ i,P (t i)) (i : Fin (l+a)) : P (ParseBatchLookup.prepend h t i) := by
  induction a with
  | zero => exact ht i
  | succ a ih =>
    refine Fin.cases (hh 0) (fun j => ?_) i
    simpa only [ParseBatchLookup.prepend,Fin.cons_succ] using ih (fun k => h k.succ) (fun k => hh k.succ) j

theorem encode_size (i : Fin (2^level n)) (j : Fin (totalBits w)) : (encode i j).size ≤ 2 := by
  have h (c : Column w) : (raw i c).size = 1 := by unfold raw; split <;> rfl
  apply bound_prepend (fun e : Expr (Pin n w) => e.size ≤ 2)
  · intro k
    refine Fin.cases (by decide : (1:ℕ) ≤ 2) (fun m => ?_) k
    refine Fin.cases (by change (raw i (.inl false : Column w)).size+1 ≤ 2; rw [h]) (fun a => ?_) m
    change (ParseBatchLookup.prepend (fun j => raw i (.inr (0,j))) (fun j => raw i (.inr (1,j))) a : Expr (Pin n w)).size ≤ 2
    exact bound_prepend (fun e : Expr (Pin n w) => e.size ≤ 2) _ _ (fun b => (h _).le.trans (by decide))
      (fun b => (h _).le.trans (by decide)) _
  · intro k; exact (h _).le.trans (by decide)

/-- The sort costs a linear number of rows times a polynomial in word width and
the ceiling of the binary logarithm of the number of rows, including an empty input. -/
theorem sortedFrame_size (n w : ℕ) : (sortedFrame n w).size ≤
    n*(2+4*w)*(30*w+6) + 2*(n+1)*(6*w+4)*(2) +
    (Nat.clog 2 n)^2*(2*(n+1)*(24*(6*w+4)+1)) := by
  have norms (q : Pin n w) : (normBit q).size ≤ 30*w+6 := by
    rcases q with ⟨i,b|c⟩
    · cases b
      · have h := OAI.Computability.BorderVNP.ParseRecords.eqWord_size (widthWord (w := w) i) (fun _ => .const false) (fun _ => le_rfl) (fun _ => le_rfl)
        simp only [normBit,enable,StatementCircuit.Expr.size]; omega
      · change 1 ≤ _; omega
    · change 1 ≤ _; omega
  have hn := Frame.step_size_le (Frame.initial (id : Pin n w → _)) normBit _ norms
  have hl := Frame.step_size_le (normalize n w) (fun q : Pins (level n) (totalBits w) => encode q.1 q.2) 2
    (fun q => encode_size q.1 q.2)
  have hs := phases_size (level n) le_rfl (loaded n w)
  have hbits : totalBits w = 6*w+4 := by simp [totalBits,bits,rankBits,Column]; omega
  have hpad : 2^level n ≤ 2*(n+1) := by
    cases n with
    | zero => decide
    | succ m => exact (TeamSorting.padding_lt_twice (Nat.succ_pos m)).le.trans (by omega)
  simp only [Pin,Column,Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin,Frame.initial_size,
    zero_add] at hn
  change (normalize n w).size ≤ _ at hn
  simp only [Pins,Fintype.card_prod,Fintype.card_fin,hbits] at hl
  change (loaded n w).size ≤ _ at hl
  simp only [sortedFrame,Frame.select_size]
  apply hs.trans
  apply Nat.add_le_add (hl.trans (Nat.add_le_add hn (by gcongr)))
  rw [hbits]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpad)

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalCellOrdinals
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Crossing Cover Cover.AddressCircuit Shortening Shortening.PublicCapacity
open PackedHistogram ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

variable {D q d V E w C b : ℕ} {I : Type} [Fintype I] (enum : Fin q ≃ I)
    (number : (I → Deck (d+1)) ≃ Fin C) (fit : C ≤ 2^b)

variable {P K : Type*} {bits : P → ℕ} (N : Pack D P bits K) {L : ℝ} (r : SiteRoutes N I d L)
    {S : Shape} (rows : Rows S N.layout) (dummy : Fin S.edges → N.layout.Site)
    (x : RouteRows.Pins (allowedMoves I L) q (d+1) S.sites S.edges w → Bool)
    (ready : RouteRows.Ready enum N r rows dummy x)

omit [Fintype I] in
/-- The lookup cost depends on the cell and site counts, plus their binary sort
and encoding widths. -/
theorem frame_size (Move : Type*) [Fintype Move] :
    let h := Nat.clog 2 (C+V)
    let k := keyWidth q (d+1)
    (frame (V:=V) (E:=E) (w:=w) enum number fit Move).size ≤
      2^h*((k+1+b)+((b+h)+1+k)+h^2*(24*((b+h)+1+k)+1)+b*(60*k+16*b+33)+h^2*(24*(b+h)+1)) := by
  have equivalent : (Fin q → Deck (d+1)) ≃ Fin C := (Equiv.arrowCongr enum (Equiv.refl _)).trans number
  have card := Fintype.card_congr equivalent
  rw [Fintype.card_fin] at card
  have bounds := queries_size (layout (Fin q → Deck (d+1)) (Fin V)) (fun z => fixed (productKey q (d+1) z))
    (fun z => fixed ((number (z ∘ enum.symm)).castLE fit)) (query (Move:=Move) (E:=E) (w:=w)) 1
    (by decide) (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [frame,PackedLookup.lookup,Nat.mul_one,card,Fintype.card_fin] using bounds

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenTapeAssembly
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open ParseBatchSort VPVNP.VerifierNetwork Crossing
open scoped Classical

variable {R B R' B' σ : Type*} {d k : ℕ} (S : Schema R B) (T : Schema R' B')

variable [Fintype R] [Fintype B] [Fintype R'] [Fintype B'] [Fintype σ]

/-- No gate rewrites an existing row while assembling the two output blocks. -/
theorem appendFrame_size (f : Frame σ (Pins R B d)) (g : Frame σ (Pins R' B' d)) :
    (appendFrame f g).size = f.size+g.size := by simp [appendFrame]

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryVolume
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open CellSparse CellSparse.Packet Packing.BankPacket SiteWords

variable {s C : ℕ} {E I Orig : Type} [Fintype E]

omit [Fintype E] in
/-- The chronological word count is the sum of the fixed body lengths after
removing each source site's own record count. -/
theorem Template.recordSlots_sum (T : Template E I Orig s C) :
    T.recordSlots.length = ∑ i, ((tape (T.format i)).length-1) := by
  simp [Template.recordSlots,List.length_flatMap,←List.ofFn_eq_map,List.sum_ofFn]

/-- Site-tape and raw scalar source columns occur once in the source frame. -/
theorem Template.fields_count (T : Template E I Orig s C) :
    Fintype.card T.Fields = Fintype.card E+s+T.recordSlots.length := by
  have each (i : Fin s) : (tape (T.format i)).length = 1+((tape (T.format i)).length-1) := by simp [tape,Nat.add_comm]
  have summed := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => each i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,
    mul_one,←Template.recordSlots_sum] at summed
  simp only [Template.Fields,Template.RowPin,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,summed]
  omega

omit [Fintype E] in
/-- Raw source stream arity counts public boxes, fixed record fields and actual
report address vectors. Opaque factor payloads contribute no words. -/
theorem Template.atoms_count (T : Template E I Orig s C) (baseOwner : Fin s → Fin C) :
    T.atoms.length = 3*C+(∑ i, (boxWords (T.boxes i)).length)+T.recordSlots.length+
      ∑ c, T.reportWordCount c := by
  let args : E → ℕ := fun _ => 0
  let fields : Fin s → I → ℕ := fun _ _ => 0
  let D := T.directory baseOwner args fields
  have raw := D.recordPieces_words id
  have records : D.recordRows.length = T.recordSlots.length := by
    rw [← raw,List.length_map]
    exact T.recordSlots_length id args fields
  have boxes : D.boxRows.length = ∑ i, (boxWords (T.boxes i)).length := by
    simp only [Directory.boxRows,siteRows_length,D,Template.directory,←List.ofFn_eq_map,List.sum_ofFn]
  have reports : D.reportRows.length = ∑ c, T.reportWordCount c := by
    simp only [Directory.reportRows,cellRows,siteRows_length,←List.ofFn_eq_map,List.sum_ofFn]
    exact Finset.sum_congr rfl fun c _ => (T.reportWordCount_eq baseOwner args fields c).symm
  have eqn : D.words.length = T.atoms.length := T.wordCapacity baseOwner args fields
  simp only [Directory.words,List.length_append,OAI.Computability.BorderVNP.CellPacketGeometry.SiteWords.headers_length,OAI.Computability.BorderVNP.CellPacketGeometry.SiteWords.counts_length,boxes,records,reports] at eqn
  omega

/-- Expanded public volume in the exact true input shapes. The formula can be
applied before site assignments are known, including inactive sparse row slots. -/
theorem Template.publicVolume_fields (T : Template E I Orig s C) (baseOwner : Fin s → Fin C) :
    T.publicVolume = 1+2*s+9*C+3*T.recordSlots.length+Fintype.card E+
      (∑ i, (T.boxes i).length)+(∑ i, (boxWords (T.boxes i)).length)+(∑ c, T.reportWordCount c)+
      ∑ z : T.RowPin, (tape (T.format z.1))[z.2].nodes := by
  rw [Template.publicVolume,T.atoms_count baseOwner,T.chunkLabels_length,T.fields_count]
  simp only [List.length_flatMap,←List.ofFn_eq_map,List.sum_ofFn]
  omega

/-- A bounded number of expression nodes per scalar gives a pure sparse
shape estimate suitable for the physical time envelope. -/
theorem Template.publicVolume_le (T : Template E I Orig s C) (baseOwner : Fin s → Fin C) (nodes : ℕ)
    (fields : ∀ z : T.RowPin, (tape (T.format z.1))[z.2].nodes ≤ nodes) :
    T.publicVolume ≤ 1+2*s+9*C+3*T.recordSlots.length+Fintype.card E+
      (∑ i, (T.boxes i).length)+(∑ i, (boxWords (T.boxes i)).length)+(∑ c, T.reportWordCount c)+
      (s+T.recordSlots.length)*nodes := by
  rw [T.publicVolume_fields baseOwner]
  apply Nat.add_le_add_left
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => fields i)
  have card : Fintype.card T.RowPin = s+T.recordSlots.length := by
    have eqn := T.fields_count
    simp only [Template.Fields,Fintype.card_sum] at eqn
    omega
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,card] using h

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnFragmentJoin
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open Crossing VPVNP.VerifierNetwork

variable {σ : Type} [Fintype σ] {n m w : ℕ}
variable (left : Frame σ (Pin n w)) (right : Frame σ (Pin m w))

theorem joinFrame_size : (joinFrame left right).size = left.size + right.size := by simp [joinFrame]

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFinalTieFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing CellAddressCircuit PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {s m np C d k w : ℕ} {σ : Type*} [Fintype σ]
    (F : Fields s m np C d k w σ) (work : Fin s → Fin w → σ)

variable (occupied : Fin m → σ) (portUsed : Fin np → Bool)

/-- Number of gates charged to the row selectors after computing both scans and lookups. -/
theorem inputs_size : (inputs F work occupied portUsed).size ≤
    (Views.frame F).size+((CellAddressViews.frame F).size+(Layer.prefixFrame F work).size)+
      (sitePrefixes F).size + (2*m+np)*(1+d+6*w)*(30*d+8) := by
  have hd (i : Fin m) : (different F i).size ≤ 30*d+4 := by
    have h := OAI.Computability.BorderVNP.ParseRecords.eqWord_size (ptr F (Layer.edgeEnd i true)) (ptr F (Layer.edgeEnd i false))
      (fun _ => le_rfl) (fun _ => le_rfl)
    simp only [different,StatementCircuit.Expr.size]; omega
  have hs (a : Row m np × Layer.Column d w) : (select F occupied portUsed a).size ≤ 30*d+8 := by
    rcases a with ⟨⟨i,side⟩ | p,c⟩
    all_goals rcases c with u | j | ⟨a,j⟩
    all_goals try cases u
    all_goals first | cases side <;> cases a | cases side | cases a | skip
    all_goals simp only [select,active,operand,ptr,StatementCircuit.Expr.size]
    all_goals first | omega | have h := hd i; omega
  have h := Frame.step_size_le (pins F work) (select F occupied portUsed) (30*d+8) hs
  have ha : Fintype.card Layer.Arg = 6 := by decide
  simp only [inputs,pins,Frame.subst_size,Frame.withInput_size,front,parallelFrame_size,Row,
    Subdivision.Gates.Old,Layer.Column,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_bool,Fintype.card_unit,ha] at *
  simpa only [Nat.mul_comm m 2,Nat.add_assoc] using h

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnRecordEmitter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField ParseBatchSort VPVNP.VerifierNetwork CellSparse

open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {n w : ℕ}

theorem plus_size (i : Fin n) (b : Bool) (k : Fin 4) (j : Fin w) :
    (plus i b k j).size ≤ 16*w+22 := sumWord_size_le false _ _ 1 (fun _ => le_rfl) (fun _ => le_rfl) _

/-- Every output has a direct bounded formula. Neither widths nor site capacities index gates. -/
theorem frame_size : (frame n w).size ≤ (2*n*(1+w)+9*n*w)*(16*w+22) := by
  have hb (r) : (expr (n:=n) (w:=w) r).size ≤ 16*w+22 := by
    rcases r with ⟨⟨i,b⟩,u | j⟩ | ⟨i,k,j⟩
    · cases u; cases b <;> simp [expr,StatementCircuit.Expr.size]
    · change 1 ≤ _; omega
    · fin_cases k <;> first | exact plus_size .. | (change 1 ≤ _; omega) | (change 3 ≤ _; omega)
  have h := Frame.step_size_le (Frame.initial (id : Input n w → _)) expr _ hb
  simpa only [frame,Frame.initial_size,zero_add,Pins,Row,Payload,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool,Fintype.card_unit,Nat.mul_comm 2 n,Nat.mul_comm 9 n,Nat.mul_assoc] using h

end Packing.Inherited.FrozenTape.Sewn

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

variable {σ : Type*} [Fintype σ] {C N b k w : ℕ}

/-- Emitting the raw sort input uses at most one gate per bit. -/
theorem source_size (C b : ℕ) (up : Frame σ (Pins N k w)) :
    (source C b up).size ≤ up.size + 2^b*(k+w) + 1 := by
  have h (i : Stable.Input b k w ⊕ Unit) : (field C N b k w i).size ≤ 1 := by
    rcases i with ⟨i,j|j⟩ | u
    · cases hr : Markers.row C (6*N) i.val <;> simp [field,OAI.Computability.BorderVNP.CellPacketGeometry.Schema.keyPin,hr,StatementCircuit.Expr.size]
    · cases hr : Markers.row C (6*N) i.val <;> simp [field,OAI.Computability.BorderVNP.CellPacketGeometry.Schema.valuePin,hr,StatementCircuit.Expr.size]
    · rfl
  simpa only [source,Stable.Input,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,mul_one,
    Nat.add_assoc] using Frame.step_size_le up (field C N b k w) 1 h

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

variable {σ : Type*} [Fintype σ] {N C k w : ℕ}

/-- The word encoder is linear in the number of scalar bits up to the sparse sort and
the fixed-width addition circuit. -/
theorem headerFrame_size (codes : Fin C ↪ Fin (2^k)) (shape : Fin N → Shape) (up : Frame σ (Operands N C k w)) :
    (headerFrame codes shape up).size ≤ up.size +
      CellPacketGeometry.LiveWords.histogramBudget C N k w + (N*(k+6*w)+1)*(100*(w+1)) := by
  have hs := queries_size (layout (Fin C) (Fin N)) (fun c => fixed (codes c)) (recv (N := N) (w := w)) request
    1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  have hp : (pointers (N:=N) (w:=w) codes).size ≤ CellPacketGeometry.LiveWords.histogramBudget C N k w := by
    simpa only [pointers,PackedLookup.lookup,CellPacketGeometry.LiveWords.histogramBudget,Fintype.card_fin,mul_one]
      using hs
  have bound (q : Pins N k w) : (emit (C:=C) shape q).size ≤ 100*(w+1) := by
    rcases q with ⟨i,j|⟨f,j⟩⟩ | u
    · change 1 ≤ _; omega
    · fin_cases f
      · have he := plugExpr_size (addPin (C:=C) (k:=k) i) (OAI.Computability.BorderVNP.Packing.Word.formula w Word.Op.add j) (D:=1) le_rfl
          (fun a => by cases a <;> rfl)
        exact he.trans (by simpa only [mul_one] using OAI.Computability.BorderVNP.Packing.Word.formula_size w Word.Op.add j)
      all_goals change 1 ≤ _; omega
    · change 1 ≤ _; omega
  have h := Frame.step_size_le (pointers (N:=N) (w:=w) codes).withInput (emit shape) (100*(w+1)) bound
  simp only [Pins,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,Frame.withInput_size] at h
  rw [headerFrame,Frame.subst_size]
  exact (Nat.add_le_add_left (h.trans (Nat.add_le_add_right hp _)) _).trans_eq (by omega)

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

/-- Gates charged for padding, both Batcher sorts, and one segmented exclusive scan. -/
theorem descriptionPrefix_size (N k w desc : ℕ) : let b := Exponent N
    (descriptionPrefix N k w desc).size ≤ 2^b*(k+w) + 1 + 2^b *
      (((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) + w*(60*k+40*w+63) + b^2*(24*(w+b)+1)) := by
  intro b
  have bound (r : Stable.Input b k w) : (sourceBit (N:=N) desc r).size ≤ 1 := by
    rcases r with ⟨r,j|j⟩ <;> unfold sourceBit <;> split <;> rfl
  have h := Frame.step_size_le (Frame.initial (id : Fin N × Fin k → _)) (sourceBit desc) 1 bound
  simp only [Frame.initial_size,zero_add,Stable.Input,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,mul_one] at h
  rw [descriptionPrefix,Frame.select_size,Frame.subst_size]
  change (beforeScan N k w desc).size ≤ 2^b*(k+w) at h
  exact (Nat.add_le_add h (Stable.frame_size b k w)).trans_eq (Nat.add_assoc _ _ _).symm

end Packing.BottomReports.BundleSort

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

variable {σ : Type*} {p m n w slots : ℕ} [Fintype σ] (f : Inputs σ p m n w)

omit [Fintype σ] in
theorem plus_size (v : Fin w → σ) (a : ℕ) (j : Fin w) : (plus v a j).size ≤ 16*w+22 :=
  sumWord_size_le false _ _ 1 (fun _ => le_rfl) (fun _ => le_rfl) _

/-- All probes cost linearly in the number of rows and quadratically in
the word width, including every inactive slot. -/
theorem frame_size (rows : Fin slots → Option (Item p m n)) :
    (frame f rows).size ≤ slots*(2+4*w)*(16*w+22) := by
  have each (i : Pin slots w) : (expr f rows i).size ≤ 16*w+22 := by
    obtain ⟨r,b|⟨k,j⟩⟩ := i
    · cases h : rows r <;> cases b <;> simp [expr,h,StatementCircuit.Expr.size]
    · cases h : rows r with
      | none => simp [expr,h,StatementCircuit.Expr.size]
      | some a =>
        simp only [expr,h]
        fin_cases k <;> first | exact plus_size .. | (change 1≤16*w+22; omega) | skip
        change ((match a.endpoint with | none => lit 0 | some e => plus (f.newStart e) a.displacement) j).size ≤ _
        cases a.endpoint <;> first | exact plus_size .. | (change 1≤16*w+22; omega)
  simpa only [frame,Frame.initial_size,zero_add,Pin,Column,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    Fintype.card_sum] using Frame.step_size_le (Frame.initial (id : σ → σ)) (expr f rows) _ each

end Packing.SewnField.Fragment.Tile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryStoredCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket.Stored

open Inherited CellSparse Word

variable {I : Type*}

theorem shape_words_length (s : Shape) (f : ℕ → WidthExpr I) :
    (s.code f).words.length = s.tags.length := by
  cases s with
  | zero | equal | box => rfl
  | profile h r =>
    simp [Shape.code,RecordCode.words,Shape.tags,OAI.Computability.BorderVNP.Packing.BankPacket.Stored.routeTags,OAI.Computability.BorderVNP.Packing.BankPacket.portWords,OAI.Computability.BorderVNP.Packing.BankPacket.routeWords,portAt,routeAt,
      List.length_flatMap,Function.comp_def]

/-- Even an inactive or malformed slot has a linear decoded word reservation.
The inferred route count is bounded by the number of supplied address tags. -/
theorem fromTags_length_le (ts : List Kind) (pin : Fin ts.length → I) :
    (fromTags ts pin).words.length ≤ 9*(ts.length+1) := by
  rw [fromTags,shape_words_length]
  unfold decodeShape
  split
  · change 5 ≤ _; omega
  · split
    · have hc := List.count_le_length (a := Kind.bitAddress) (l := ts)
      simp [Shape.tags,OAI.Computability.BorderVNP.Packing.BankPacket.Stored.routeTags,Nat.mul_comm]
      omega
    · split <;> first | change 6 ≤ _; omega | change 9 ≤ _; omega

theorem field_nodes (ts : List Kind) (pin : Fin ts.length → I) (j : ℕ) :
    (fieldOf ts pin j).nodes = 1 := by
  unfold fieldOf
  split <;> rfl

theorem shape_nodes (s : Shape) (f : ℕ → WidthExpr I) (nodes : ∀ i, (f i).nodes=1) :
    ∀ e ∈ (s.code f).words, e.nodes=1 := by
  cases s <;>
    simp [Shape.code,RecordCode.words,OAI.Computability.BorderVNP.Packing.BankPacket.portWords,OAI.Computability.BorderVNP.Packing.BankPacket.routeWords,portAt,routeAt,WidthExpr.nodes,nodes]
  intro e he
  rcases he with ⟨i,rfl⟩ | rfl | ⟨i,hi⟩
  · exact nodes _
  · rfl
  · rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact nodes _

/-- Every original immutable scalar compiles to a single field or constant leaf. -/
theorem fromTags_nodes (ts : List Kind) (pin : Fin ts.length → I) :
    ∀ e ∈ (fromTags ts pin).words, e.nodes=1 :=
  shape_nodes _ _ (field_nodes ts pin)

/-- Placing the final bit and box offsets preserves the serialized row length. -/
theorem placed_words_length (r : RecordCode I) (off box : WidthExpr I) :
    (r.placed off box).words.length = r.words.length := by
  rw [RecordCode.placed_words,←markedCode_words r]
  simp only [List.length_map]

/-- Final placement uses at most one binary addition with a shared offset leaf
for each frozen scalar. This includes private-box identifiers and route ends. -/
theorem placed_fromTags_nodes (ts : List Kind) (pin : Fin ts.length → I) (off box : I) :
    ∀ e ∈ ((fromTags ts pin).placed (.field off) (.field box)).words, e.nodes≤3 := by
  rw [RecordCode.placed_words]
  rintro e he
  obtain ⟨⟨k,v⟩,hm,rfl⟩ := List.mem_map.mp he
  have mem : v ∈ (fromTags ts pin).words := by
    rw [←markedCode_words]
    exact List.mem_map_of_mem hm
  simpa only [fromTags_nodes ts pin v mem] using moved_nodes off box k v

end Packing.BankPacket.Stored

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewFieldFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FieldExport

open Crossing Packing.CellAddressCircuit Packing.CellAddressPhysical VPVNP.VerifierNetwork

/-- The composed gate count charges the entire prior public history. -/
theorem withSewnFields_size {σ γ : Type*} [Fintype σ] [Fintype γ] (source : Frame γ σ) :
    (withSewnFields source).size ≤ source.size+2 := by
  rw [withSewnFields,Frame.subst_size]
  exact Nat.add_le_add_left (constants_size _) _

end Diagonal.ExternalSew.FieldExport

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

variable {J s m n C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- The implementation charges the current cell address and width frames once each,
one segmented prefix scan, and fixed-width arithmetic at every output lane. -/
theorem geometryOperands_size (old : Fin J → Fin s) (desc : ℕ) (cfg : Frame σ (Config C w)) :
    (geometryOperands F old desc cfg).size ≤
      ((descriptionPrefix J k w desc).size+cfg.size + ((CellAddressViews.frame F).size+(SuppliedOffsets.frame F).size)) +
      (J*(k+2*w)+(C*w+1))*(100*(w+1)) := by
  have h (q : Operands J C k w) : (emitGeometry F old q).size ≤ 100*(w+1) := by
    rcases q with ⟨i,j|⟨u,j⟩⟩ | ⟨c,j⟩ | u
    · change 1 ≤ _; omega
    · cases u <;> change 1 ≤ _ <;> omega
    · have he := plugExpr_size (supplyArg (σ:=σ) (J:=J) (s:=s) (m:=m) (n:=n) c)
          (OAI.Computability.BorderVNP.Packing.Word.formula w Word.Op.add j) (D:=1) le_rfl (fun a => by cases a <;> rfl)
      exact he.trans (by simpa only [mul_one] using OAI.Computability.BorderVNP.Packing.Word.formula_size w Word.Op.add j)
    · change 1 ≤ _; omega
  simpa only [geometryOperands,work,Frame.withInput_size,parallelFrame_size,Frame.subst_size,Frame.initial_size,zero_add,
    Operands,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_unit] using
    Frame.step_size_le (work F old desc cfg) (emitGeometry F old) (100*(w+1)) h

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

/-- One constant gate per configured pointer bit and one validity wire. -/
theorem bankConfig_size (banks : CellBanks.Layout) (gap : ℕ) (valid : Frame σ Unit) :
    (bankConfig (w:=w) banks gap valid).size ≤ valid.size+banks.cells*w+1 := by
  have h (p : Config banks.cells w) : (configPin banks gap p).size ≤ 1 := by cases p <;> rfl
  simpa only [bankConfig,Config,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,
    mul_one,Nat.add_assoc] using Frame.step_size_le valid (configPin banks gap) 1 h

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

-- OAI.Computability.BorderVNP.PackedTerminalRoutingFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Crossing Cover Cover.AddressCircuit Shortening Shortening.PublicCapacity
open Shortening.PublicEndpoints Packing.CellAddressCircuit Packing.CellAddressPhysical
open Diagonal.ExternalSew.FieldExport ParseBatchSort VPVNP.VerifierNetwork

open scoped Classical

variable {D q d V E n C w b : ℕ} {I : Type} {Move σ : Type*} [Fintype I] [Fintype Move] [Fintype σ]
    (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C)

omit [Fintype I] in
/-- The sparse cell lookup is shared across all current endpoints. -/
theorem boundFrame_size (cf : C ≤ 2^b) (route : Frame σ (RouteRows.Pins Move q (d+1) V E w))
    (aux : Frame σ (Fin V × Fin w)) :
    (boundFrame enum number cf route aux).size ≤ route.size+aux.size+(frame (V:=V) (E:=E) (w:=w) enum number cf Move).size+2 := by
  simp only [boundFrame,Frame.subst_size,Frame.withInput_size,parallelFrame_size,Frame.initial_size,Nat.zero_add]
  exact Nat.add_le_add_left (constants_size _) _

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalRetainedEmitter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open Crossing Packing Packing.CellAddressCircuit Packing.RoutingOutputs GeometryFrameEncoding VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {Z H Γ A : Type*} [Fintype Z] [Fintype H] [Fintype Γ] [Fintype A]
variable {s m n C d k w J P o u v : ℕ}

theorem privateControls_size (F : Fields s m n C d k w (Z ⊕ Bool)) (old : Fin J → Fin s)
    (controls : Fin v → Fin (2^w)) (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w)) :
    (privateControls F old controls packet).size = (privateViews F old).size+packet.size := by
  simp [privateControls,joinedControls]

variable (F : Fields s m n C d k w Z) (hk : k≤w) (old : Fin J → Fin s) (ports : Fin P → Fin n)
variable (rest : Frame (Z ⊕ H) (Outputs o w)) (src : Frame Γ Z) (keep : Frame Γ H)

theorem emitter_size : (emitter F hk old ports rest src keep).size =
    src.size+keep.size+(CableTriples.frame F hk le_rfl).size+(tail F hk old ports).size+rest.size := by
  simp [emitter]
  omega

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryHistoryKeys
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Packing.Inherited FrozenTape ParseBatchSort ParseBatchLookup PackedHistogram VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {a k w d t q : ℕ} {R B U V E σ A : Type}

theorem widen_pin_size {s z : ℕ} (h : s≤z) (f : Fin s → σ) (j : Fin z) :
    (widen h (fun i => .input (f i)) j).size = 1 := by
  let e := prepend_map StatementCircuit.Expr.size (fun _ : Fin (z-s) => (StatementCircuit.Expr.const false : Expr σ))
    (fun i : Fin s => .input (f i))
  have he := prepend_map (fun _ : Unit => (1:ℕ)) (fun _ : Fin (z-s) => ()) (fun _ : Fin s => ())
  exact congrFun (e.trans he.symm) (j.cast (by omega))

variable (A₀ : Access R B U V E σ a d t k w) (hd : d≤q) (ht : t≤q) (room : a<2^q)

theorem request_size (r : Slot a R U) (j : Fin q) : (request A₀ hd ht room r j).size ≤ 8 := by
  rcases r with i | _ | r | u <;> simp [request,mux,StatementCircuit.Expr.size,widen_pin_size,fixed]

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryHistoryLookup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Packing.Inherited FrozenTape ParseBatchSort ParseBatchCounts PackedHistogram VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {a C k w d t q : ℕ} {R B U V E σ : Type} [Fintype σ]
variable (S : Schema R B) (L : Schema U V) (A₀ : Access R B U V E σ a d t k w)
variable (hd : d≤q) (ht : t≤q) (room : a<2^q) (croom : C<2^k)

/-- True finite gate cost of the sparse owner lookup; no scalar-field cap
or private description length enters this count. -/
def siteCost (a slots q k w : ℕ) :=
  let b := Nat.clog 2 ((a+1)+slots)
  let u := k+2*w
  2^b*((q+1+u)*8 + ((u+b)+1+q) + b^2*(24*((u+b)+1+q)+1) + u*(60*q+16*u+33) + b^2*(24*(u+b)+1))

theorem sites_size :
    (sites S L A₀ hd ht room croom).size ≤ siteCost a (roster a S L).length q k w := by
  have tabs (i : Fin (a+1)) (j : Fin (k+2*w)) : (table A₀ croom i j).size ≤ 8 := by
    unfold table
    split
    · simp [StatementCircuit.Expr.size]
    · cases (columnID k w).symm j <;> simp [fixed,StatementCircuit.Expr.size]
  have h := queries_size (layout (Fin (a+1)) (Fin (roster a S L).length)) (fun i => fixed (siteID room i))
    (table A₀ croom) (fun i => request A₀ hd ht room ((roster a S L).get i)) 8 (by decide)
    (fun _ _ => by simp [fixed,StatementCircuit.Expr.size]) tabs (fun i j => request_size A₀ hd ht room ((roster a S L).get i) j)
  simpa only [sites,Frame.select_size,PackedLookup.lookup,siteCost,Fintype.card_fin] using h

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFinalTieTerminal
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity CellAddresses CellAddressCircuit CellAddressPhysical
open ParseBatchSort VPVNP.VerifierNetwork FrozenTape

variable {s : Shape} {np C d k w : ℕ} {σ : Type*} [Fintype σ]
    (F : Fields s.sites s.edges np C d k w σ)
    (occupied : Fin s.edges → σ) (portUsed : Fin np → Bool)

/-- Work recovery, shared allocation scans, and the one sparse equality per incident word. -/
theorem terminalTape_size : (terminalTape F occupied portUsed).size ≤
    (Views.frame F).size + 1 + s.sites*3*(100*(w+1)^2) +
    ((inputs (retained F) recoveredPins (Sum.inl ∘ occupied) portUsed).size + 1 +
      (2*s.edges+np)*(4500*(w+1)^2)) := by
  have emitCost := (Classical.choose_spec (Layer.emit d w
    (inputs (retained F) recoveredPins (Sum.inl ∘ occupied) portUsed))).1
  rw [terminalTape,Frame.subst_size,Frame.withInput_size,codeTape,NineWords.adapt_size,numeric]
  apply Nat.add_le_add (Classical.choose_spec (recover F)).1
  simpa only [Row,Subdivision.Gates.Old,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,Nat.mul_comm s.edges 2] using emitCost

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (rows : Rows s N) (ports : P ↪ Fin np) (cell : N.Site → Fin C) (state : N.Site → Site)
    (x : σ → Bool) (rep : Represents N cell (fun u => (state u).size) rows.site rows.edge ports F x)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c (fun u => (state u).size) + suppliedSize N cell c < 2^w)
    (hin : ∀ v, (state v).incoming = incoming N v) (one : 1 < 2^w)
    (live : ∀ i, x (occupied i) = true ↔ i ∈ Set.range rows.edge)
    (used : ∀ i, portUsed i = true ↔ i ∈ Set.range ports)

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenBundleShape
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing Cover Packing BottomReports Inherited CellSparse Diagonal.ExternalSew
open ParseBatch ParseBatchVerifier Prewire TeamContraction VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Static copy count, padded fine width, incoming width and reserved report
lanes used by the source site's concrete six-word header emitter. -/
noncomputable def seedBundleShape (c : Fin q → Deck (depth+2)) (copies : ℕ) : BundleSort.Shape :=
  ⟨copies,3*seedSiteCapacity n r q depth,incoming (W.seedGrouped position) c,seedSiteCapacity n r q depth⟩

/-- Row-major source of one bundle per original tile in every public leaf. -/
noncomputable def frozenBundleShapes (leaves copies : ℕ)
    (j : Fin (leaves*GridHosts.tileCount q depth)) : BundleSort.Shape :=
  W.seedBundleShape position (order (finProdFinEquiv.symm j).2) copies

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenLayerCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.LayerRows

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals CellAddressCircuit CellAddressViews
open PackedHistogram VPVNP.VerifierNetwork

variable {s old np C d k w R W : ℕ} {σ : Type*} [Fintype σ] (F : Fields s old np C d k w σ)

/-- A physical cell allocation scan fits the same cubic word budget as a virtual-site scan. -/
theorem cellView_cubic (rows : 1+CellAddressCircuit.count s old np C ≤ R)
    (widths : d ≤ W ∧ k ≤ W ∧ w ≤ W ∧ Nat.clog 2 R ≤ W) :
    (CellAddressViews.frame F).size ≤ 3200*R*(W+1)^3 := by
  have bound := addressBound_cubic rows widths
  exact (CellAddressViews.frame_size F).trans (by omega)

theorem prefix_size (col : Fin s → Fin w → σ) :
    (Layer.prefixFrame F col).size ≤ lookupCost s (old+old+np) d w := by
  have h := queries_size (layout (Fin s) (End old np)) (fun i => fixed (σ := σ) (F.sites i))
    (fun i j => .input (col i j)) (fun r j => .input (F.ptr r j))
    1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [Layer.prefixFrame,PackedLookup.lookup,lookupCost,End,Fintype.card_sum,Fintype.card_fin,Nat.mul_one] using h

variable {D m seeds C' d' k' : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable (newF : Fields (siteCapacity e s seeds) (edgeCapacity e old seeds) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w)) (work extent : Fin s → Fin w → σ)

end Packing.Inherited.FrozenTape.LayerRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryHistoryTables
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.TerminalTable

open Crossing Packing CellAddressCircuit CellAddresses Inherited FrozenTape CellSparse CellSparse.Packet
open PackedHistogram ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {a m n C d k w : ℕ} {σ Orig : Type} [Fintype σ] (F : Fields a m n C d k w σ)

theorem owners_size : (owners F).size ≤ lookupCost C a k k := by
  have h := queries_size (layout (Fin C) (Fin a)) (fun c => fixed (σ := σ) (F.cells c))
    (fun c => fixed (c.castLE (cellRoom F))) (fun i j => .input (F.owner i j)) 1 le_rfl
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [owners,lookupCost,Fintype.card_fin,Nat.mul_one] using h

theorem counts_size (boxes : Fin a → List (Source.Box Orig)) :
    (counts (k := k) (w := w) boxes).size ≤ a*(k+w) := by
  unfold counts
  apply (Frame.step_size_le _ _ 1 (fun ⟨i,j⟩ => by cases j <;> exact le_rfl)).trans
  simp [BankBoxOrdinal.Input]

variable (boxes : Fin a → List (Source.Box Orig))

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (actual : N.Site → Fin C) (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable (state : N.Site → Site) {x : σ → Bool}

/-- Gate count of the full physical table and its retained address views is
linear in the sewn site, edge, port, and cell rows times a cubic width factor. -/
theorem bank_cubic (R W : ℕ) (rows : 1+CellAddressCircuit.count a m n C ≤ R)
    (widths : d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    (bank F boxes).size ≤ 5500*R*(W+1)^3 := by
  have view := LayerRows.cellView_cubic F rows widths
  have addRows : C+a+1 ≤ R := by unfold CellAddressCircuit.count at rows; omega
  have sourceRows : a+1 ≤ R := by omega
  have wb := (Nat.clog_mono_right 2 (by omega : a ≤ R)).trans widths.2.2.2
  have wl := (Nat.clog_mono_right 2 (by omega : C+a ≤ R)).trans widths.2.2.2
  have own := (owners_size F).trans (lookupCost_cubic C a k k W wl widths.2.1 widths.2.1)
  have ownCap := own.trans (Nat.mul_le_mul_right ((W+1)^3) (Nat.mul_le_mul_left 1000 addRows))
  have per : BankBoxOrdinal.laneCost (Nat.clog 2 a) k w ≤ 500*(W+1)^3 := by
    unfold BankBoxOrdinal.laneCost
    calc
      _ ≤ ((W+W)+1+W)+W^2*(24*((W+W)+1+W)+1)+W*(60*W+40*W+63)+W^2*(24*(W+W)+1) := by
        obtain ⟨_,hk,hw,_⟩ := widths; gcongr
      _ ≤ _ := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have boxCap := (BankBoxOrdinal.frame_size a k w).trans
    (Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 2 sourceRows) per) 2)
  have kw : k+w ≤ 2*(W+1)^3 := by
    obtain ⟨_,hk,hw,_⟩ := widths
    nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have cb := (counts_size (k := k) (w := w) boxes).trans (Nat.mul_le_mul (by omega : a≤R) kw)
  have unit : 1 ≤ R*((W+1)^3) := Nat.mul_le_mul (by omega : 1 ≤ R) (Nat.one_le_pow 3 (W+1) (by omega))
  simp only [bank,parallelFrame_size,boxBank,Frame.subst_size,Frame.withInput_size]
  rw [show 2*R*(500*(W+1)^3) = 1000*(R*((W+1)^3)) by ring] at boxCap
  rw [show R*(2*(W+1)^3) = 2*(R*((W+1)^3)) by ring] at cb
  simp only [Nat.mul_assoc] at view ownCap ⊢
  omega

end CellPacketGeometry.History.Native.TerminalTable

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryOpaqueSlots
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.OpaqueSlots

open Crossing Packing Packing.Inherited.FrozenTape CellAddressCircuit CellAddresses
open PackedHistogram ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork RoutingISA
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {J C k w : ℕ} {σ A : Type*} [Fintype σ] [Fintype A]

theorem arithmetic_size (op : Word.Op) (arg : A → Fin w ⊕ Fin w → Expr σ)
    (tiny : ∀ i j, (arg i j).size ≤ 1) : (arithmetic op arg).size ≤ Fintype.card A*w*(100*(w+1)) := by
  unfold arithmetic
  have size (ij : A × Fin w) := (plugExpr_size (arg ij.1) (OAI.Computability.BorderVNP.Packing.Word.formula w op ij.2) le_rfl (tiny ij.1)).trans
    (by simpa only [mul_one] using OAI.Computability.BorderVNP.Packing.Word.formula_size w op ij.2)
  simpa only [Frame.initial_size,Fintype.card_prod,Fintype.card_fin,zero_add] using Frame.step_size_le (Frame.initial (id : σ → σ)) _ _ size

/-- Total Boolean gates for the scan, lookup and three word operations. The
description length affects the values of fixed pins and contributes zero additional gates. -/
theorem frame_cubic (codes : Fin C ↪ Fin (2^k)) (base : Fin C → ℕ) (desc R W : ℕ)
    (rows : C+J+1 ≤ R) (widths : k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    (frame (J:=J) (w:=w) codes base desc).size ≤ 2500*R*(W+1)^3 := by
  obtain ⟨hk,hw,hlog⟩ := widths
  let u := R*(W+1)^3
  have common : w*(100*(w+1)) ≤ 100*(W+1)^3 := by
    calc
      _ ≤ W*(100*(W+1)) := by gcongr
      _ ≤ _ := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have scaled (r : ℕ) (hr : r≤R) : r*w*(100*(w+1)) ≤ 100*u := by
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul hr common).trans_eq (by unfold u; ring)
  have s₁ := arithmetic_size .sub (marker (J:=J) (C:=C) (k:=k) (w:=w)) (fun _ t => by cases t <;> rfl)
  have s₂ := arithmetic_size .add (cellArg (w:=w) base) (fun _ t => by cases t <;> rfl)
  have s₃ := arithmetic_size .add (lastArg (J:=J) (w:=w)) (fun _ t => by cases t <;> rfl)
  simp only [Fintype.card_fin] at s₁ s₂ s₃
  have sc := scaled C (by omega)
  have sj := scaled J (by omega)
  have raw := Frame.step_size_le (Frame.initial (id : Input J C k w → _))
    (fun ij : BankBoxOrdinal.Input J k w => ij.2.elim (fun j => .input (.inl (ij.1,j))) (fixed (Fin.ofNat (2^w) desc))) 1
    (fun ⟨_,t⟩ => by cases t <;> rfl)
  have weight : (weights (J:=J) (C:=C) (k:=k) (w:=w) desc).size ≤ J*(k+w) := by
    simpa only [weights,Frame.initial_size,zero_add,BankBoxOrdinal.Input,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,mul_one] using raw
  have small := (Nat.mul_le_mul (show J≤R by omega) (show k+w≤2*(W+1)^3 by nlinarith [Nat.zero_le (W^3),Nat.zero_le (W^2)])).trans_eq
    (show R*(2*(W+1)^3) = 2*u by unfold u; ring)
  have hl := (Nat.clog_mono_right 2 (by omega : J≤R)).trans hlog
  have lane : BankBoxOrdinal.laneCost (Nat.clog 2 J) k w ≤ 500*(W+1)^3 := by
    unfold BankBoxOrdinal.laneCost
    calc
      _ ≤ ((W+W)+1+W)+W^2*(24*((W+W)+1+W)+1)+W*(60*W+40*W+63)+W^2*(24*(W+W)+1) := by gcongr
      _ ≤ _ := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have scaledLane := (Nat.mul_le_mul (show 2*(J+1)≤2*R by omega) lane).trans_eq
    (show 2*R*(500*(W+1)^3) = 1000*u by unfold u; ring)
  have scan := BankBoxOrdinal.frame_size J k w
  have query := queries_size (layout (Fin C) (Fin J)) (fun c => fixed (σ:=Pins J C k w) (codes c)) payload request
    1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  have get : (fetch (J:=J) (w:=w) codes).size ≤ lookupCost C J k w := by
    simpa only [fetch,PackedLookup.lookup,lookupCost,Fintype.card_fin,mul_one] using query
  have lookup := (lookupCost_cubic C J k w W ((Nat.clog_mono_right 2 (by omega : C+J≤R)).trans hlog) hk hw).trans
    (Nat.mul_le_mul_right ((W+1)^3) (Nat.mul_le_mul_left 1000 rows))
  have pos : 1 ≤ u := Nat.mul_le_mul (by omega : 1≤R) (Nat.one_le_pow 3 (W+1) (by omega))
  simp only [frame,Frame.subst_size,parallelFrame_size,Frame.withInput_size,starts,rank]
  change _ ≤ 2500*R*(W+1)^3
  rw [show 2500*R*(W+1)^3 = 2500*u by unfold u; ring]
  rw [show 1000*R*(W+1)^3 = 1000*u by unfold u; ring] at lookup
  omega

end CellPacketGeometry.History.Native.OpaqueSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnRecordMeasures
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open CellPacketGeometry.History Shortening.PublicCapacity PackedHistoryCircuit.Normalized.SelectedSchedule

/-- The actual old site lookup rows, both directions of each old cable, and all six
reserved original team/tile fragments fit the selected terminal routing rectangle. -/
theorem fragment_slots_le (s : Shape) (cells original replicas tiles : ℕ) :
    s.sites + (2*s.edges + 6*(replicas+1)*tiles) + 1 ≤ routingRows s cells original ((replicas+1)*tiles) := by
  unfold routingRows CellAddressCircuit.count
  rw [Nat.mul_assoc 6]
  omega

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSeedRouteHeader
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch Packing Shortening Diagonal EnrichedOuter TeamScales
open VPVNP VPVNP.VerifierNetwork TeamContraction TeamContraction.ProcessorSlots
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
variable {n r d T copies headerFactor Q : ℕ}

/-- The physical bit positions that are actually counted by the seed compiler. -/
abbrev SeedSlot (S : SiteSchedule e) (n r d T : ℕ) :=
  Slot (fan S) (Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n)) T

/-- All seed choices fit the actual sublinear sparse history bound, independent
of the private field data used by any later history. -/
theorem profile_card_lt (plan : SeedPlan S n r d T copies headerFactor Q) :
    (Fintype.card (SeedSlot S n r d T) : ℝ) < r*(n:ℝ)^(92/100:ℝ) := by
  let f : Frame Unit (Boundary.Pins S (d+1) (boundaryShape S (d+1)) (60*logWidth r n) 0) :=
    Frame.initial (fun _ => ())
  have small : f.size ≤ 2 := by simp [f]
  exact (Nat.cast_le (α := ℝ)).mpr (Nat.le_add_left _ _) |>.trans_lt (plan.within f small)

/-- The real child-then-root tree enumeration fits the uniform profile reservation. -/
theorem profile_order_fits (plan : SeedPlan S n r d T copies headerFactor Q) (widths : ℕ → ℕ)
    (order : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j)) :
    broadcastWidth (fan S) widths T ≤ profileReserve r n := by
  have card : Fintype.card (SeedSlot S n r d T) = broadcastWidth (fan S) widths T :=
    (Fintype.card_congr (broadcastOrder (fan S) widths order T)).trans (Fintype.card_fin _)
  rw [← card]
  exact Nat.le_floor (plan.profile_card_lt.le)

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

namespace Diagonal

open Filter TeamScales Crossing Epoch TeamContraction.ProcessorSlots
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule PackedHistoryCircuit.Normalized.EnrichedOuter
open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical

universe u
variable {D m : ℕ} [NeZero D] {F : Type u} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
variable {extra E dlog Q A B j : ℕ}

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASignedPhysicalRoomDirectories
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open CellPacketGeometry

/-- Read addresses in the joint private-packet geometry and the marked
bundle sort. The former starts after both banks of the public-word sort.
The latter starts after the 37 scalar controls and their preceding
additional output columns. -/
def GeometryDirectories.published (wordBase publicBits descriptorBits cells chunks
    control preceding bundleBits : ℕ) : GeometryDirectories where
  sorted := descriptorBank wordBase publicBits
  padded := 2^descriptorBits
  stops := cells+3*chunks
  bundlePayload := control+37+preceding
  bundleInverse := control+37+preceding+2^bundleBits

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSignedBundleOutput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open Crossing Packing Packing.BottomReports RoutingISA VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM
open RoutingISA.Evaluator GeometryFrameEncoding ParseBatchSort Packing.CellAddressCircuit
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

variable {Γ : Type} [Fintype Γ] {o extra w : ℕ}

theorem appendWords_size (first : Frame Γ (Fin o × Fin w)) (second : Frame Γ (Fin extra × Fin w)) :
    (appendWords first second).size = first.size+second.size := by
  simp [appendWords,parallelFrame_size]

end PackedHistoryCircuit.Retained

namespace PackedHistoryCircuit

open Crossing Packing Packing.BottomReports RoutingISA VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM
open RoutingISA.Evaluator GeometryFrameEncoding ParseBatchSort Packing.CellAddressCircuit
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

variable {X Y V Z : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype Z]
    {reserve active o w J s m n d k b : ℕ} (hist : Frame (X ⊕ Y) (V ⊕ Unit)) (ord : Y ≃ Fin active)
    (fit : active≤reserve) (x : X → Bool) (word : Fin reserve → Bool)
    (first : Frame ((X ⊕ Fin reserve) ⊕ V) (Fin o × Fin w)) (src : Frame ((X ⊕ Fin reserve) ⊕ V) Z)
    (banks : CellBanks.Layout) (F : Fields s m n banks.cells d k w Z)
    (old : Fin J → Fin s) (desc gap : ℕ) (shape : Fin J → BundleSort.Shape) (valid : Frame Z Unit)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalSignedHeaderDepth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open Inherited.FrozenTape CellPacketGeometry.History CellSparse.Packet

/-- The six words of each original bundle are sorted between the initial
and final marker of each cell. Both RAM banks use this common power-of-two
rectangle. -/
def markedDepth (cells originals : ℕ) : ℕ := Nat.clog 2 (cells+6*originals+cells)

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalFrozenCalendarWitness
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 7000
set_option maxHeartbeats 1900000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

local notation "r₁" => stretch b.ρ (l+1)
local notation "size₁" => stretch b.σ (l+1)
local notation "R₁" => b.physical.teamsPred (l+1)

local notation "ξ₁" => (scales.τ:ℝ)/5

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

local notation3 (prettyPrint := false) "blank₀" => (cal.blank chart reader chargeFit).choose

/-- Transporting the header to the exact processor link preserves its
length and zero initial traffic. -/
theorem SignedCalendarAt.frozenLayout_fields :
    let L := cal.frozenLayout chart reader chargeFit
    let symbols := _root_.OAI.Computability.BorderVNP.Cube.alphabet scales.α (l+1)
    let traffic := (R₁+1)*TeamScales.exterior (ξ₁) (r₁) (l+1)
    let blocks := _root_.OAI.Computability.BorderVNP.Cube.Physical.blocksFor traffic (cube.h*cube.b) (symbols^(cube.pred+1))
    let cap := _root_.OAI.Computability.BorderVNP.Cube.Physical.declarationCap cube.pred symbols blocks cube.b cube.h cube.width
    let dim := pairedTableParameters (l+1) (size₁)+
      Fintype.card (paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    L.header = JointHeader.PositiveFields.width (SeedPlan.profileReserve (r₁) (l+1)) cube.pred symbols cap
      (R₁+1) dim (b.physical.tally (l+1)) ∧ 0<L.header ∧ L.width=(fun _ _ => 0) := by
  have fields := (cal.blank chart reader chargeFit).choose_spec
  dsimp only
  have transport {R r x y : ℕ} (eqn : x=y) (L : Routing.WireLayout R r x) :
      (eqn ▸ L : Routing.WireLayout R r y).header=L.header ∧
      (eqn ▸ L : Routing.WireLayout R r y).width=L.width := by cases eqn; exact ⟨rfl,rfl⟩
  let kept := transport (signed_link_length (b:=b) (l:=l)) (blank₀)
  exact ⟨kept.1.trans fields.1,kept.1.symm ▸ fields.2.1,kept.2.trans fields.2.2.1⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalLocatedSignedGrid
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Epoch Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open Shortening.PublicCapacity EnrichedOuter ExternalSew TeamScales TeamContraction ProcessorSlots RoutingISA RoutingISA.Evaluator
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar FieldProcessor
open scoped Classical BorderVNP.Epoch.Cube

set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {G : PaidIdentity F D m}
    {S : SiteSchedule G} (cube : FixedCube K) {extra E deg Q A B j : ℕ}
    {scales : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} scales (E+1) deg Q A B j)
    (header n : ℕ)

local notation "batch" => stretch b.ρ n
local notation "axes" => Fintype.card (Epoch.Cube D)
local notation "start" => CoverScale.initialDepth (Epoch.Cube D) batch n
local notation "depth₀" => start-1
local notation "tileCount₀" => GridHosts.tileCount axes depth₀
local notation "tileBlock" => GridHosts.inputBlockWidth batch n axes depth₀
local notation "epochs₀" => epochs scales.τ n
local notation "copies₀" => width n scales.α
local notation "teams₀" => b.physical.teamsPred n
local notation "link₀" => b.physical.link n
local notation "word₀" => b.physical.word n

variable {cube b header n}

/-- Physical sites, cable blocks and retained source bundles in the selected
directory on a wiring whose true program-plus-literal length is known. -/
theorem LocatedSignedGridAt.directory (grid : LocatedSignedGridAt cube b header n)
    {time pins ell inner : ℕ} {Edge : Type} (wiring : Wiring teams₀ batch time pins ell inner n Edge)
    (literalSize : wiring.program.length+time = literal scales.α n) (linkEq : ell=link₀) (desc : ℕ) :
    freeDirectory teams₀ batch (wiring.program.length+time) ell tileCount₀ tileBlock
      ((fan S)^epochs₀*tileCount₀) desc = b.signedStartupDirectory n desc := by
  unfold JointSchedule.signedStartupDirectory
  unfold GridHosts.inputBlockWidth
  rw [literalSize,linkEq,grid.tiles_eq]
  rfl

/-- The emitted packet inputs for the very directory read by the frozen
table, including its actual paid-scalar numbering. This instantiates the
calendar's directory bounds through the physical wiring identity. -/
theorem LocatedSignedGridAt.packet_inputs (grid : LocatedSignedGridAt cube b header n)
    (φ : K →+* F) (q : ℕ) (adv : ℕ → ℕ) (c k factor volume : ℕ)
    (checked : CalendarOutputAt cube b φ q adv c k factor volume n)
    {time pins ell inner : ℕ} {Edge : Type} (wiring : Wiring teams₀ batch time pins ell inner n Edge)
    (literalSize : wiring.program.length+time = literal scales.α n) (linkEq : ell=link₀)
    (order : Fin tileCount₀ ≃ (Fin axes → Deck (depth₀+2)))
    (position : (Fin axes → Deck (depth₀+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖≤1}) (desc : ℕ) :
    let sites := tileCount₀
    let origins := (fan S)^epochs₀*sites
    let dir := freeDirectory teams₀ batch (wiring.program.length+time) ell sites tileBlock origins desc
    let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S (depth₀+1) epochs₀)
    let g := Fintype.card (G.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    SignedPacketInputBounds S (depth₀+1) epochs₀ cells ((teams₀+1)*sites) (60*logWidth batch n) word₀
      (logWidth batch n) E volume g (Boundary.seedFormat wiring order position copies₀)
      {dir with sites := sites,entries := origins} rfl (fun z => cube.scalarNumber G (.inl z)) := by
  intro sites origins dir cells g
  have eqn : dir=b.signedStartupDirectory n desc := grid.directory wiring literalSize linkEq desc
  rw [eqn]
  exact (checked.2.2 wiring order position desc (fun z => cube.scalarNumber G (.inl z))).2

/-- The actual zero-tail tape registered before the field literals has the
source program length, both cut fields, sorter setup and complete free field.
Its directory therefore uses the same description width, tile numbers, and
replicated entries as the one used for the signed startup. -/
theorem LocatedSignedGridAt.template_directory {k : ℕ} (grid : LocatedSignedGridAt cube b header (k+1))
    (pins : ℕ) :
    let n := k+1
    let r := stretch b.ρ n
    let d := CoverScale.initialDepth (Epoch.Cube D) r n-1
    let tiles := GridHosts.tileCount (Fintype.card (Epoch.Cube D)) d
    let blockSize := GridHosts.inputBlockWidth r n (Fintype.card (Epoch.Cube D)) d
    let T := epochs scales.τ n
    let R := b.physical.teamsPred n
    let w := b.physical.word n
    let ξ := (scales.τ:ℝ)/5
    let link := TeamScales.link ξ (R+1) n
    let ec := Wires.sortExponent (block ξ n)
    let eval := signedBody (cube.cubeID G)
    let physical := cube.signedSiteProgram G
    let len := freeWidth physical scales.α 32 64 r w n
    let tail := setupWidth (w+1) n+(prefixCapacity r 32 64 w n+1+len)
    let time := TeamContraction.cutWidth n+tail
    let cap := seedBoxCapacity n r (Fintype.card (Epoch.Cube D)) d
      (Fintype.card (DeckGrid.Direction (Fintype.card (Epoch.Cube D))))
    let desc := seedDescriptionWidth n r (Fintype.card (Epoch.Cube D)) d (header*logWidth r n) (BottomGridBank.bodyBudget cap)
    ∀ geo : Scale physical ((withStartup eval).slots+1) 64 32 scales.α ξ r n R w ec,
      let template := tapeTemplate (R:=R) (r:=r) (regs:=64) (w:=w) (e:=ec) (width:=w+1)
        (link:=link) (k:=k) (a:=tail) physical geo.fits pins
      template.program.length+time = literal scales.α n ∧
        freeDirectory R r (template.program.length+time) link tiles blockSize ((fan S)^T*tiles) desc =
          b.signedStartupDirectory n desc := by
  intro n r d tiles blockSize T R w ξ link ec eval physical len tail time cap desc geo template
  have length : template.program.length+time=literal scales.α n := geo.literalSize
  exact ⟨length,grid.directory template length grid.link_eq.symm desc⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end


