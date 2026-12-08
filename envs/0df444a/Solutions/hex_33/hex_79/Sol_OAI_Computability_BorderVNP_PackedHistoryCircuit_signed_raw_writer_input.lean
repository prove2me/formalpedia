-- Prove2me | solution 1 for OAI.Computability.BorderVNP.PackedHistoryCircuit.signed_raw_writer_input
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T22:20:08.989156+00:00
-- url     : https://prove2.me/submissions/41ca2bbf-d837-400c-9c10-a6d147f9eb11

import Definitions.hex_53.hex_c1.Def_BorderSignedRawWriterClaim433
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
-- OAI.Computability.BorderVNP.TransmissionPinsLoop
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Placing both scratch intervals after the processor inputs, in either disjoint order,
suffices for preservation of every live input. -/
theorem Separated.of_intervals (L : Layout) (hi : L.processors * L.stride ≤ L.ibase)
    (hh : L.processors * L.stride ≤ L.hbase)
    (disjoint : L.ibase + L.count ≤ L.hbase ∨ L.hbase + L.width ≤ L.ibase) : Separated L := by
  constructor
  · intro x hx y _ hy
    have := hy.2
    omega
  · intro x hx _ y _
    have := livePinAddress_lt L hx
    omega
  · intro x hx _ y _ _
    have := livePinAddress_lt L hx
    omega

/-- All physical slots of the substituted array are initialized, including the zero padding. -/
theorem preparedMemory_substitute (L : Layout) (guess : ℕ → Bool) (m : Memory w)
    (sep : Separated L) {k x : ℕ} (hk : k ≤ L.count) (hx : x < k) :
    preparedMemory L guess m k (L.ibase+x) =
      (if L.active x then Fin.ofNat _ (guess x).toNat else 0) := by
  classical
  induction k with
  | zero => omega
  | succ k ih =>
    rw [preparedMemory]
    by_cases he : x=k
    · subst x
      by_cases h : L.active k <;> simp [nextMemory, h]
    · rw [nextMemory_other L _ _ k _ (by omega) (sep.scratch x (by omega) k (by omega))]
      exact ih (by omega) (by omega)

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeMeanPhysicalTables
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open MeanChoice LabelIndex Crossing Finset

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable (N : Network D P bits) (cell : N.Site → Cell)
variable {A : Type*} [Fintype A] (recv : A → Cell) (dataWidth : A → ℕ)

omit [Fintype Cell] [DecidableEq Cell] [Fintype A] in
/-- The row and column conditions on the actual input that suffice for transporting the
physical load calculation. Zero-width rows may name any valid dummy endpoints. -/
theorem placement_of_columns (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m)
    (cells : Cell ≃ Fin l.cells) (edgeOrd : N.CrossingEdge cell ↪ Fin l.cableCount) (dataOrd : A ↪ Fin l.deliveryCount)
    (hc : ∀ e, let t := cableAt l m (edgeOrd e)
      (t.src = (cells (crossSrc N cell e)).val ∧ t.dst = (cells (crossDst N cell e)).val ∧ t.width = crossWidth N cell e) ∨
      (liveWidth t = 0 ∧ crossWidth N cell e = 0))
    (ha : ∀ a, let t := deliveryAt l m (dataOrd a)
      (t.1 = (cells (recv a)).val ∧ t.2 = dataWidth a) ∨ (t.2 = 0 ∧ dataWidth a = 0))
    (ec : ∀ i ∉ Set.range edgeOrd, liveWidth (cableAt l m i) = 0)
    (dc : ∀ i ∉ Set.range dataOrd, (deliveryAt l m i).2 = 0) :
    RowPlacement (networkRows N cell recv dataWidth) (fromTables l m ep) cells (edgeOrd.sumMap dataOrd) := by
  constructor
  · rintro (e|a)
    · let t := cableAt l m (edgeOrd e)
      rcases hc e with ⟨hs,hd,hw⟩ | hz
      · left
        have hdiff : t.src ≠ t.dst := by
          intro h
          exact e.property (cells.injective (Fin.ext (hs.symm.trans (h.trans hd))))
        change Traffic.cable ⟨t.src,_⟩ ⟨t.dst,_⟩ (liveWidth t) =
          Traffic.cable (cells (crossSrc N cell e)) (cells (crossDst N cell e)) (crossWidth N cell e)
        rw [liveWidth,ite_eq_right hdiff,hw]
        exact congrArg₂ (fun a b => Traffic.cable a b (crossWidth N cell e)) (Fin.ext hs) (Fin.ext hd)
      · exact Or.inr hz
    · rcases ha a with ⟨hr,hw⟩ | hz
      · left
        change Traffic.delivery ⟨(deliveryAt l m (dataOrd a)).1,_⟩ (deliveryAt l m (dataOrd a)).2 =
          Traffic.delivery (cells (recv a)) (dataWidth a)
        exact congrArg₂ Traffic.delivery (Fin.ext hr) hw
      · exact Or.inr hz
  · rintro (i|j) h
    · exact ec i (fun ⟨e,he⟩ => h ⟨.inl e,congrArg Sum.inl he⟩)
    · exact dc j (fun ⟨a,ha⟩ => h ⟨.inr a,congrArg Sum.inr ha⟩)

end Cube.Physical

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

/-- Cable word offset is three times the stable row plus its column. -/
theorem index_val (i : Fin m) (c : Fin 3) : (index i c).val = i.val*3+c.val := by
  change c.val+3*i.val = _
  omega

private theorem zero_value : ∀ a, value (fun _ : Fin a => false) = 0
  | 0 => rfl
  | a+1 => by simp [value,zero_value a]

/-- Every output word has the value specified by the original cable directory. -/
theorem frame_value (hk : k ≤ b) (hw : w ≤ b) (x : σ → Bool) (i : Fin m) (c : Fin 3) :
    value (fun j => (frame F hk hw).eval x (index i c,j)) = get (row F x i) c := by
  let y := (labels F).withInput.eval x
  let a := data F x
  have hl : wordValue y (label i true) = a.loc (.inl (.inl i)) := by
    simp [y,a,wordValue,label,StatementCircuit.Expr.eval,data]
  have hr : wordValue y (label i false) = a.loc (.inl (.inr i)) := by
    simp [y,a,wordValue,label,StatementCircuit.Expr.eval,data]
  have he : wordValue y (width F i) = a.edge i := by
    simp [y,a,wordValue,width,StatementCircuit.Expr.eval,data,Function.comp_def]
  have hz : wordValue y (fun _ : Fin w => .const false) = 0 := zero_value w
  have flag : (live F i).eval y = true ↔ ¬ (a.loc (.inl (.inl i)) = a.loc (.inl (.inr i)) ∨ a.edge i = 0) := by
    simp only [live,StatementCircuit.Expr.eval,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
      OAI.Computability.BorderVNP.ParseRecords.eqWord_eval,hl,hr,he,hz,not_or]
  simp only [frame,Frame.select_eval,index,Equiv.symm_apply_apply,Frame.step_eval,masked,
    StatementCircuit.Expr.eval]
  change value (fun j => (live F i).eval y && (column F hk hw i c j).eval y) = get (row F x i) c
  by_cases h : a.loc (.inl (.inl i)) = a.loc (.inl (.inr i)) ∨ a.edge i = 0
  · have hfalse := Bool.eq_false_iff.mpr (fun ht => flag.mp ht h)
    simp only [hfalse,Bool.false_and,zero_value]
    have rowEq : row F x i = ⟨0,0,0⟩ := ite_eq_left h
    simp [rowEq,get]
  · rw [show (live F i).eval y = true from flag.mpr h]
    have rowEq : row F x i = ⟨a.loc (.inl (.inl i)),a.loc (.inl (.inr i)),a.edge i⟩ := ite_eq_right h
    simp only [Bool.true_and,rowEq]
    change wordValue y (column F hk hw i c) = _
    fin_cases c <;> simp [column,get,pad_value,hl,hr,he]

end Packing.CableTriples

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCablePhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Crossing CellAddressCircuit CellAddressPhysical Cube.LabelIndex Function

open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}

/-- All three words for an occupied sparse slot on the actual network. -/
theorem row_edge (h : Represents N cell aux siteID edgeID portID F x)
    (code : ∀ c, (F.cells c).val = c.val) (e : N.Edge) :
    row F x (edgeID e) = if cell (N.src e) = cell (N.dst e) ∨ N.width e = 0 then ⟨0,0,0⟩
      else ⟨(cell (N.src e)).val,(cell (N.dst e)).val,N.width e⟩ := by
  have he : (data F x).edge (edgeID e) = N.width e := h.edge e
  simp only [row,OAI.Computability.BorderVNP.Packing.CellAddressPhysical.srcKey N cell aux siteID edgeID portID F h,OAI.Computability.BorderVNP.Packing.CellAddressPhysical.dstKey N cell aux siteID edgeID portID F h,
    he,code,Fin.val_inj]

/-- A positive-width crossing row supplies the true endpoints and compressed width. -/
theorem row_crossing (h : Represents N cell aux siteID edgeID portID F x)
    (code : ∀ c, (F.cells c).val = c.val) (e : N.CrossingEdge cell) :
    row F x (wireOrd N cell edgeID e) = if N.width e.val = 0 then ⟨0,0,0⟩
      else ⟨(cell (N.src e.val)).val,(cell (N.dst e.val)).val,N.width e.val⟩ := by
  simpa only [wireOrd,Embedding.trans_apply,Embedding.subtype_apply,e.property,false_or] using
    row_edge N cell aux siteID edgeID portID F h code e.val

/-- Vacant slots have zero width irrespective of the unresolved site pointer. -/
theorem row_hole (h : Represents N cell aux siteID edgeID portID F x)
    (i : Fin m) (hi : i ∉ Set.range edgeID) : row F x i = ⟨0,0,0⟩ := by
  exact ite_eq_left (Or.inr (h.edgeHole i hi))

/-- Every slot outside the crossing-edge embedding has three zero words. -/
theorem row_unused (h : Represents N cell aux siteID edgeID portID F x)
    (code : ∀ c, (F.cells c).val = c.val) (i : Fin m) (hi : i ∉ Set.range (wireOrd N cell edgeID)) :
    row F x i = ⟨0,0,0⟩ := by
  by_cases occupied : i ∈ Set.range edgeID
  · obtain ⟨e,rfl⟩ := occupied
    have same : cell (N.src e) = cell (N.dst e) := by
      by_contra ne
      exact hi ⟨⟨e,ne⟩,rfl⟩
    rw [row_edge N cell aux siteID edgeID portID F h code,ite_eq_left (Or.inl same)]
  · exact row_hole N cell aux siteID edgeID portID F h i occupied

/-- Every sparse cable row names legal cells, including the zero sentinel. -/
theorem row_endpoints (h : Represents N cell aux siteID edgeID portID F x)
    (code : ∀ c, (F.cells c).val = c.val) (pos : 0 < C) (i : Fin m) :
    (row F x i).src < C ∧ (row F x i).dst < C := by
  by_cases occupied : i ∈ Set.range edgeID
  · obtain ⟨e,rfl⟩ := occupied
    rw [row_edge N cell aux siteID edgeID portID F h code]
    split
    · exact ⟨pos,pos⟩
    · exact ⟨(cell _).isLt,(cell _).isLt⟩
  · rw [row_hole N cell aux siteID edgeID portID F h i occupied]
    exact ⟨pos,pos⟩

end Packing.CableTriples

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelProducerVolumes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Crossing CellAddressCircuit CellAddressPhysical Cube.LabelIndex
open scoped BigOperators Classical

/-- Even the *raw* width sum of all reserved slots counts only physical cables
between distinct final cells. Holes and absorbed rows have actual width word zero. -/
theorem raw_width_sum {D s m n C d k w : ℕ} {P : Type*} {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}
    (h : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val) :
    (∑ i, (row F x i).width) = ∑ e : N.CrossingEdge cell, N.width e.val := by
  let E := wireOrd N cell edgeID
  symm
  apply Fintype.sum_of_injective E E.injective
  · intro i hi
    rw [row_unused N cell aux siteID edgeID portID F h code i hi]
  · intro e
    rw [row_crossing N cell aux siteID edgeID portID F h code e]
    split <;> simp_all

end Packing.CableTriples

namespace Packing.Directory

open scoped BigOperators

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCableColumns
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Cube.LabelIndex CellAddressCircuit ParseBatchSort RoutingISA VPVNP.BurstRAM DiagonalResidueRAM

variable {s m n C d k w b W : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- Decoding the native geometry outputs yields the same triple as the endpoint lookup. -/
theorem cableAt_outputs (hk : k ≤ b) (hw : w ≤ b) (outFit : b ≤ W) (x : σ → Bool)
    (l : Cube.LabelIndex.Layout) (mz : Memory W)
    (outputs : ∀ a : Fin (m*3), mz (l.cables+a.val) = word W (value fun j => (frame F hk hw).eval x (a,j)))
    (i : Fin m) : cableAt l (readings mz) i = row F x i := by
  have col (c : Fin 3) : readings mz (l.cables+i.val*3+c.val) = get (row F x i) c := by
    have raw := outputs (index i c)
    rw [index_val,frame_value] at raw
    have hfit := (value_lt (fun j => (frame F hk hw).eval x (index i c,j))).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) outFit)
    rw [frame_value] at hfit
    change (mz (l.cables+i.val*3+c.val)).val = _
    rw [← Nat.add_assoc] at raw
    exact (congrArg Fin.val raw).trans (word_val _ _ hfit)
  have a := col 0
  have b := col 1
  have c := col 2
  cases r : row F x i with
  | mk v u t =>
    rw [r] at a b c
    change Cube.LabelIndex.Cable.mk _ _ _ = _
    congr 1

/-- The complete geometry output is unchanged at an address outside the compact data writes. -/
theorem published_outside (mz : Memory W) (head base : ℕ) (rows : List Directory.Row)
    (a : ℕ) (different : a ≠ head+9) (outside : a < base ∨ base+7*rows.length ≤ a) :
    Directory.ISA.publish mz head base rows a = mz a := by
  rw [Directory.ISA.publish,Function.update_of_ne different,Directory.ISA.putWords_outside]
  simpa only [Directory.ISA.encodeRows_length] using outside

/-- Cable columns are immutable during publication of the separate delivery directory. -/
theorem cableAt_publish (mz : Memory W) (head : ℕ) (l : Cube.LabelIndex.Layout) (rows : List Directory.Row)
    (header : head+9 < l.cables)
    (separate : l.cables+l.cableCount*3 ≤ l.deliveries ∨ l.deliveries+7*rows.length ≤ l.cables)
    (i : Fin l.cableCount) :
    cableAt l (readings (Directory.ISA.publish mz head l.deliveries rows)) i = cableAt l (readings mz) i := by
  have col (j : Fin 3) : Directory.ISA.publish mz head l.deliveries rows (l.cables+i.val*3+j.val) =
      mz (l.cables+i.val*3+j.val) := by
    have := i.isLt
    have := j.isLt
    exact published_outside mz head l.deliveries rows _ (by omega) (by omega)
  change Cube.LabelIndex.Cable.mk _ _ _ = Cube.LabelIndex.Cable.mk _ _ _
  have hs := congrArg Fin.val (col 0)
  have hd := congrArg Fin.val (col 1)
  have hw := congrArg Fin.val (col 2)
  congr 1

/-- For a nonempty data row, its destination lies in the finite cell table because
a real lane recovers a private description or an original team/site key. -/
theorem delivery_cell_lt (D : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (bound : D.DestinationBounds)
    (legal : ∀ key, (D.keyPlacement pp lp key).1 < C) (i : Fin (D.directory pp lp).length) :
    (D.directory pp lp)[i.val].cell < C := by
  have pos : 0 < (D.directory pp lp)[i.val].width := ((D.mem_directory_iff pp lp _).mp
    (List.getElem_mem i.isLt)).choose_spec.2.2
  let bit : D.PopulatedBit pp lp := ⟨i,⟨0,pos⟩⟩
  let raw := D.rawBit pp lp bit
  have eq := (D.destinationKey_placement pp lp bound raw).1
  have actual := congrArg Directory.Row.cell (D.populatedRow pp lp i)
  exact (actual.trans eq) ▸ legal _

end Packing.CableTriples

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoutingHeaders
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

/-- Inputs of the other native stages can be selected independently. -/
theorem extension_other {W : ℕ} (other : Fin 81 → Word W) (origin m C J : ℕ) (i : Fin 81)
    (outside : i.val+31 ∉ [64,65,87]) : extension other origin m C J i = other i := by
  unfold extension
  split <;> simp_all

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCableMeans
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Crossing BorderVNP.Cube Cube.Physical Cube.LabelIndex CellAddressCircuit CellAddressPhysical
open ParseBatchSort RoutingISA VPVNP.BurstRAM DiagonalResidueRAM Function

variable {D s n d k w b W : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (l : LabelIndex.Layout) (cell : N.Site → Fin l.cells) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin l.cableCount) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s l.cableCount n l.cells d k w σ) {x : σ → Bool}

/-- For the real geometry and compact directory outputs, the native sparse arrays
supply legal endpoints and the exact row placement for the physical chooser. -/
theorem published_placement (hk : k ≤ b) (hw : w ≤ b) (wordFit : b ≤ W)
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (cells : 0 < l.cells) (mz : Memory W) (head : ℕ)
    (geom : ∀ i : Fin (l.cableCount*3), mz (l.cables+i.val) = word W (value fun j => (frame F hk hw).eval x (i,j)))
    (dir : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (bound : dir.DestinationBounds)
    (legal : ∀ key, (dir.keyPlacement pp lp key).1 < l.cells) (count : (dir.directory pp lp).length = l.deliveryCount)
    (header : head+9 < l.cables) (before : head+9 < l.deliveries)
    (separate : l.cables+l.cableCount*3 ≤ l.deliveries ∨ l.deliveries+7*l.deliveryCount ≤ l.cables)
    (fits : ∀ i : Fin (dir.directory pp lp).length, ∀ a ∈ (dir.directory pp lp)[i.val].words, a < 2^W) :
    let rows := dir.directory pp lp
    let mem := readings (Directory.ISA.publish mz head l.deliveries rows)
    let recv (i : Fin rows.length) := (⟨rows[i.val].cell,delivery_cell_lt dir pp lp bound legal i⟩ : Fin l.cells)
    let size (i : Fin rows.length) := rows[i.val].width
    ∃ ep : Endpoints l mem,
      MeanChoice.RowPlacement (networkRows N cell recv size) (fromTables l mem ep) (Equiv.refl _)
        ((wireOrd N cell edgeID).sumMap (finCongr count).toEmbedding) := by
  intro rows mem recv size
  have hc (i : Fin l.cableCount) : cableAt l mem i = row F x i :=
    (cableAt_publish mz head l rows header (by simpa only [rows,count] using separate) i).trans
      (cableAt_outputs F hk hw wordFit x l mz geom i)
  have hd (i : Fin rows.length) : deliveryAt l mem i = (rows[i.val].cell,rows[i.val].width) :=
    deliveryAt_publish mz head l rows before i (fits i)
  have ep : Endpoints l mem := by
    constructor
    · intro i hi
      rw [hc ⟨i,hi⟩]
      exact row_endpoints N cell aux siteID edgeID portID F net code cells _
    · intro i hi
      let j : Fin rows.length := ⟨i,by simpa only [rows,count] using hi⟩
      rw [hd j]
      exact delivery_cell_lt dir pp lp bound legal j
  refine ⟨ep,placement_of_columns N cell recv size l mem ep (Equiv.refl _) (wireOrd N cell edgeID)
    (finCongr count).toEmbedding ?_ ?_ ?_ ?_⟩
  · intro e
    dsimp only
    rw [hc,row_crossing N cell aux siteID edgeID portID F net code]
    split
    · exact Or.inr ⟨rfl,by assumption⟩
    · exact Or.inl ⟨rfl,rfl,rfl⟩
  · intro i
    exact Or.inl ⟨congrArg Prod.fst (hd i),congrArg Prod.snd (hd i)⟩
  · intro i hi
    rw [hc,row_unused N cell aux siteID edgeID portID F net code i hi]
    rfl
  · intro i hi
    exact (hi ((finCongr count).surjective i)).elim

end Packing.CableTriples

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoutingTraffic
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA VPVNP.BurstRAM
open BorderVNP.Cube Cube.LabelIndex Cube.Physical DiagonalResidueRAM ParseBatchSort
open scoped Classical

variable {D s m n C d k w J A : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}

/-- Every cable word emitted by geometry survives the native private prefix pass. -/
theorem Image.cable_after_private {W : ℕ} (hk : k ≤ w) (wFit : w ≤ W) (old : Fin J → Fin s)
    (ports : Fin A → Fin n) (head origin desc gap : ℕ) (before : ℕ → ℕ) (mz : Memory W)
    (h : Image F old ports x origin before)
    (run : (privateLayout head origin m C J desc gap).Image before J (readings mz))
    (a : Fin (m*3)) : mz (origin+a.val) = word W (value fun j => (CableTriples.frame F hk le_rfl).eval x (a,j)) := by
  let u := finProdFinEquiv.symm a
  have ord : CableTriples.index u.1 u.2 = a := finProdFinEquiv.apply_symm_apply a
  have addr : a.val = u.1.val*3+u.2.val := (congrArg Fin.val ord).symm.trans (CableTriples.index_val ..)
  have preserve : readings mz (origin+a.val) = before (origin+a.val) := by
    apply run.outside
    · intro i hi
      dsimp [privateLayout,bases]
      have := a.isLt
      omega
    · left
      dsimp [privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]
      have := a.isLt
      omega
  apply Fin.ext
  rw [word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0<2) wFit))]
  calc
    _ = before (origin+a.val) := preserve
    _ = CableTriples.get (CableTriples.row F x u.1) u.2 := by simpa only [addr,Nat.add_assoc] using h.cable u.1 u.2
    _ = _ := by rw [←ord,CableTriples.frame_value]

/-- The real prefix and demand writers preserve the cable array and produce precisely
the incoming rows at their actual physical cells. -/
theorem after_private_placement {W : ℕ} (l : LabelIndex.Layout) (N : Network D P bits)
    (cell : N.Site → Fin l.cells) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (edgeID : N.Edge ↪ Fin l.cableCount) (portID : P ↪ Fin n)
    (F : Fields s l.cableCount n l.cells d k w σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (hk : k ≤ w) (wFit : w ≤ W) (cells : 0 < l.cells)
    (dir : Directory.Layout) (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (width : ∀ k, bits (live k) = dir.block) (bound : dir.DestinationBounds)
    (head gap : ℕ) (before : ℕ → ℕ) (mz : Memory W) :
    let q := privateLayout head l.cables l.cableCount l.cells dir.entries dir.description gap
    let pairs := bases l.cables l.cableCount l.cells dir.entries
    let pp := Directory.ISA.placement (readings mz) q.raw
    let lp := Directory.ISA.placement (readings mz) pairs.livePairs
    let rows := dir.directory pp lp
    let mem := readings (Directory.ISA.publish mz head l.deliveries rows)
    Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x l.cables before →
    q.Image before dir.entries (readings mz) → q.Fits W before →
    rows.length = l.deliveryCount → head+9 < l.cables → head+9 < l.deliveries →
    (l.cables+l.cableCount*3 ≤ l.deliveries ∨ l.deliveries+7*l.deliveryCount ≤ l.cables) →
    (∀ i : Fin rows.length, ∀ a ∈ rows[i.val].words, a < 2^W) →
    ∃ recv : Fin rows.length → Fin l.cells, (∀ i, (recv i).val = rows[i.val].cell) ∧
      ∃ ep : Endpoints l mem, ∃ dataOrd : Fin rows.length ≃ Fin l.deliveryCount,
        MeanChoice.RowPlacement (networkRows N cell recv (fun i => rows[i.val].width)) (fromTables l mem ep)
          (Equiv.refl _) ((CableTriples.wireOrd N cell edgeID).sumMap dataOrd.toEmbedding) := by
  intro q pairs pp lp rows mem h run room count headC headD sep rawFit
  let place := h.networkPlacement N cell aux siteID edgeID portID F net code fit dir original live width
    head l.cables gap before (readings mz) run room
  have legal (key : dir.DestinationKey) : (dir.keyPlacement pp lp key).1 < l.cells := by
    have eq := congrArg Prod.fst (place.entry key)
    exact eq ▸ Fin.isLt _
  have cable := h.cable_after_private F hk wFit _ _ head l.cables dir.description gap before mz run
  obtain ⟨ep,chosen⟩ := CableTriples.published_placement N l cell aux siteID edgeID portID F hk le_rfl wFit
    net code cells mz head cable dir pp lp bound legal count headC headD sep rawFit
  exact ⟨_,fun _ => rfl,ep,finCongr count,chosen⟩

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoutingChooserHeader
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open RoutingISA VPVNP.BurstRAM DiagonalResidueRAM Cube.LabelIndex

/-- Frame 6 is the actual geometry result, 7 the full physical cable count, 8 the
demand base, 9 its populated length, and 11 the true cell count after publication. -/
theorem chooser_header {W head origin m C J desc gap base : ℕ} (before : ℕ → ℕ)
    (after : Memory W) (rows : List Directory.Row) (initial : Header head origin m C J before)
    (f8 : before (head+8) = base) (headGeom : head+11 < origin) (headDemand : head+11 < base)
    (run : (privateLayout head origin m C J desc gap).Image before J (readings after))
    (fit : rows.length < 2^W) :
    let mem := readings (Directory.ISA.publish after head base rows)
    let l := Cube.LabelIndex.layout head mem
    l.cables = origin ∧ l.cableCount = m ∧ l.deliveries = base ∧
      l.deliveryCount = rows.length ∧ l.cells = C := by
  intro mem l
  have kept (i : ℕ) (hi : i ≤ 11) (ne : i ≠ 9) : mem (head+i) = before (head+i) := by
    have d := CableTriples.published_outside after head base rows (head+i) (by omega) (Or.inl (by omega))
    have p := private_before_ends run (head+i) (by dsimp [bases]; omega)
    exact (congrArg Fin.val d).trans p
  have cnt := (Directory.ISA.publish_read after head base rows (by omega)).1
  exact ⟨(kept 6 (by decide) (by decide)).trans initial.cables,
    (kept 7 (by decide) (by decide)).trans initial.edges,
    (kept 8 (by decide) (by decide)).trans f8,(congrArg Fin.val cnt).trans (word_val _ _ fit),
    (kept 11 (by decide) (by decide)).trans initial.cells⟩

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelPublishedVolume
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Crossing CellAddressCircuit CellAddressPhysical ParseBatchSort RoutingISA VPVNP.BurstRAM
open Cube.LabelIndex DiagonalResidueRAM
open scoped BigOperators Classical

/-- The three-word geometry output and the seven-word compact directory carry at
most the physical intercell wire volume plus the total delivery capacity. -/
theorem published_inputWidth {D s n C d k w b W : ℕ} (l : Cube.LabelIndex.Layout)
    {P : Type} {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin l.cableCount) (portID : P ↪ Fin n)
    {σ : Type*} [Fintype σ] (F : Fields s l.cableCount n C d k w σ) (x : σ → Bool)
    (physical : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (hk : k ≤ b) (hw : w ≤ b) (wide : b ≤ W) (m : Memory W)
    (outputs : ∀ a : Fin (l.cableCount*3), m (l.cables+a.val) =
      word W (value fun j => (frame F hk hw).eval x (a,j)))
    (src : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (head : ℕ)
    (hp : 0 < src.processors) (hf : 0 < src.fields) (hb : 0 < src.block)
    (tails : src.entries*src.description ≤ src.teams*src.processors*(src.literal/2))
    (count : l.deliveryCount = (src.directory pp lp).length) (before : head+9 < l.deliveries)
    (hframe : head+9 < l.cables)
    (separate : l.cables+l.cableCount*3 ≤ l.deliveries ∨ l.deliveries+7*l.deliveryCount ≤ l.cables)
    (fits : ∀ i : Fin (src.directory pp lp).length, ∀ a ∈ (src.directory pp lp)[i.val].words, a < 2^W) :
    let rows := src.directory pp lp
    let pub := Directory.ISA.publish m head l.deliveries rows
    inputWidth l (readings pub) ≤ Diagonal.ExternalSew.intercellWidth N cell +
      src.teams*((src.fields+1)*(src.processors*src.literal)) := by
  intro rows pub
  change l.deliveryCount = rows.length at count
  have cables (i : Fin l.cableCount) : cableAt l (readings pub) i = row F x i :=
    (cableAt_publish m head l rows hframe (by simpa only [← count] using separate) i).trans
      (cableAt_outputs F hk hw wide x l m outputs i)
  have sumc : sumWidth (Cube.LabelIndex.Cable.width ∘ cableAt l (readings pub)) l.cableCount =
      Diagonal.ExternalSew.intercellWidth N cell := by
    rw [sumWidth_eq_fin]
    simp only [Function.comp_apply,cables,raw_width_sum N cell aux siteID edgeID portID F physical code]
    unfold Diagonal.ExternalSew.intercellWidth Shortening.testedWidth
    apply Fintype.sum_of_injective (fun e : N.CrossingEdge cell => e.val) Subtype.val_injective
    · intro e he
      have h : ¬ cell (N.src e) ≠ cell (N.dst e) := fun hc => he ⟨⟨e,hc⟩,rfl⟩
      simp [h]
    · intro e
      simp [e.property]
  have datum (i : Fin rows.length) : (deliveryAt l (readings pub) i).2 = (rows.get i).width :=
    congrArg Prod.snd (deliveryAt_publish m head l rows before i (fits i))
  have sumd : sumWidth (Prod.snd ∘ deliveryAt l (readings pub)) l.deliveryCount = (rows.map Directory.Row.width).sum := by
    rw [count,sumWidth_eq_fin]
    change (∑ i : Fin rows.length, (deliveryAt l (readings pub) i).2) = _
    simp only [datum]
    conv_rhs => rw [← List.ofFn_get rows,List.map_ofFn,List.sum_ofFn]
    rfl
  unfold inputWidth
  rw [sumc,sumd]
  exact Nat.add_le_add_left (src.populated_width pp lp hp hf hb tails) _

end Packing.CableTriples

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISALocalRowPinnedBoot
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open CubeHeaderInstall TeamContraction.JointHeader TeamContraction.ProcessorSlots
open PackedHistoryCircuit

variable {w : ℕ} {pub : Arg → Word w} {f : BroadcastFrame} {ext : Fin 81 → Word w}
variable {bits : List Bool} {m : Memory w}

/-- Private-slot placement and the compacting delivery writer preserve the joint boot
operands, including the common-header bits beyond the primary frame. -/
theorem BootPins.placedDirectory {m' : Memory w} (pins : BootPins pub f ext bits m)
    (origin cableCount cells entries desc gap deliveries : ℕ) (rows : List Packing.Directory.Row)
    (place : (Packing.RoutingOutputs.privateLayout (pub 0).val origin cableCount cells entries desc gap).Image
      (readings m) entries (readings m'))
    (frame : (pub 0).val+112 ≤ origin) (stream : f.dst+bits.length ≤ origin)
    (before : (pub 0).val+112 ≤ deliveries) (copied : f.dst+bits.length ≤ deliveries)
    (apart : (pub 0).val+9 < f.dst ∨ f.dst+bits.length ≤ (pub 0).val+9) :
    BootPins pub f ext bits (Packing.Directory.ISA.publish m' (pub 0).val deliveries rows) := by
  have low (a : ℕ) (h : a < origin) : readings m' a = readings m a :=
    Packing.RoutingOutputs.private_before_ends place a (by dsimp [Packing.RoutingOutputs.bases]; omega)
  have prev := pins.below frame stream low
  apply prev.congr
  · intro k hk
    simp at hk
    exact Packing.CableTriples.published_outside m' _ _ _ _ (by omega) (.inl (by omega))
  · intro j
    exact Packing.CableTriples.published_outside m' _ _ _ _ (by omega) (.inl (by have := j.isLt; omega))
  · intro j
    have := j.isLt
    exact Packing.CableTriples.published_outside m' _ _ _ _ (by omega) (.inl (by omega))

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISALocalRowLabelArena
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube VPVNP.BurstRAM CubeHeaderInstall

/-- Recover the chooser and directed-interval room from the physical pin vector
and the counts in the published sparse frame. The only content-dependent bounds
are on the incoming sparse row names and their total encoded width. -/
theorem BootPins.labelPrefixFits {w : ℕ} {pub : Arg → Word w} {f : BroadcastFrame}
    {bits : List Bool} {m : Memory w} (a : CubeArena.Layout) (old : Fin 81 → Word w)
    (fresh profile gates outputs width off ell : ℕ)
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits m) :
    let base := (pub 0).val
    let before := readings m
    let t := LabelIndex.layout base before
    LabelIndex.Endpoints t before → t.cableCount = a.cables → t.cells = a.cells →
    t.cables+t.cableCount*3 ≤ a.publicBase → t.deliveries+t.deliveryCount*7 ≤ a.publicBase →
    base+58 < a.header.header → 0 < a.header.d → a.stop < 2^w →
    LabelIndex.wordEnvelope a.alphabet (LabelIndex.inputWidth t before) < 2^w →
    LabelPrefixFits base w before := by
  intro base before t ep count cells cab del frame positive top env
  obtain ⟨header,labels,heads,nodes,demand,cable,data,alphabet,widths,ordinals⟩ := label_arena_order a
  have endPower := (arenaExtents a).2.2
  have field (k v : ℕ) (eq : a.operand k = some v) (le : v ≤ a.powerBase) : before (base+k) = v :=
    pins.arenaOperand a old fresh profile gates outputs width off ell eq (by omega)
  have p48 := field 48 _ (show a.operand 48 = some a.publicBase from rfl) (by omega)
  have p49 : t.heads = a.heads := field 49 _ rfl (by omega)
  have p50 : t.nodes = a.nodes := field 50 _ rfl (by omega)
  have p51 : t.data = a.demands := field 51 _ rfl (by omega)
  have p52 : t.cableMean = a.cableMean := field 52 _ rfl (by omega)
  have p53 : t.dataMean = a.dataMean := field 53 _ rfl (by omega)
  have p56 : t.labels = a.alphabet := field 56 _ rfl (by omega)
  have p57 : before (base+57) = a.widthBase := field 57 _ rfl (by omega)
  have p58 : before (base+58) = a.ordinalBase := field 58 _ rfl (by omega)
  have alloc : LabelIndex.Allocated t := by
    refine ⟨by omega,by omega,?_,?_,?_,?_⟩
    · rw [p49,cells,p50]; rfl
    · rw [p50,count,p51,Nat.mul_comm a.cables 8]; rfl
    · rw [p51,cells,p52]; rfl
    · rw [p52,p56,p53,← pow_two]; rfl
  refine ⟨ep,alloc,p56 ▸ pow_pos positive _,?_,?_,?_,?_,by change LabelIndex.wordEnvelope t.labels _ < _; rwa [p56],?_,?_,?_⟩
  · rwa [p48]
  · rw [p48]; omega
  · change before (base+48)+t.cells ≤ t.heads
    rw [p48,cells,p49]; rfl
  · change t.dataMean+t.labels ≤ 2^w
    rw [p53,p56]; exact (show a.widthBase ≤ 2^w by omega)
  · change before (base+48)+t.cells ≤ before (base+57)
    rw [p48,p57,cells]; exact (show a.heads ≤ a.widthBase by omega)
  · change before (base+57)+t.labels^2 ≤ before (base+58)
    rw [p57,p56,p58]; rfl
  · change before (base+58)+t.cableCount ≤ 2^w
    rw [p58,count]; exact (show a.powerBase ≤ 2^w by omega)

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISALocalRowLabelPublished
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open Crossing Packing Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical
open VPVNP.BurstRAM BorderVNP.Cube CubeHeaderInstall

/-- The actual memory returned by the delivery writer meets all requirements
of the two public label passes, using the physical intercell volume and the
maximum literal demand of all teams for the arithmetic envelope. -/
theorem labelPrefixFits_published {W D s n d k b : ℕ} {pub : Arg → Word W} {f : BroadcastFrame}
    {raw : List Bool} (a : CubeArena.Layout) (old : Fin 81 → Word W)
    (fresh profile gates outputs width off ell : ℕ) (start mid : Memory W)
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) raw start)
    {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin a.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin a.cables) (portID : P ↪ Fin n)
    {σ : Type*} [Fintype σ] (F : Fields s a.cables n a.cells d k b σ) {x : σ → Bool}
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (small : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (hb : b ≤ W) (positive : 0 < a.cells)
    (dir : Directory.Layout) (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (block : ∀ key, bits (live key) = dir.block) (bounds : dir.DestinationBounds)
    (fields : 0 < dir.fields) (tails : dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2))
    (origin dest gap : ℕ)
    (img : RoutingOutputs.Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings start))
    (header : RoutingOutputs.Header (pub 0).val origin a.cables a.cells dir.entries (readings start))
    (demand : readings start ((pub 0).val+8) = dest)
    (prior : (pub 0).val+112 ≤ dest) (copy : f.dst+raw.length ≤ dest)
    (clear : (pub 0).val+9 < f.dst ∨ f.dst+raw.length ≤ (pub 0).val+9)
    (cables : origin+a.cables*3 ≤ a.publicBase) (frame : (pub 0).val+58 < a.header.header)
    (alpha : 0 < a.header.d) (top : a.stop < 2^W)
    (envelope : LabelIndex.wordEnvelope a.alphabet (Diagonal.ExternalSew.intercellWidth N cell +
      dir.teams*((dir.fields+1)*(dir.processors*dir.literal))) < 2^W) :
    let base := (pub 0).val
    let q := RoutingOutputs.privateLayout base origin a.cables a.cells dir.entries dir.description gap
    let tables := RoutingOutputs.bases origin a.cables a.cells dir.entries
    let pp := Directory.ISA.placement (readings mid) q.raw
    let lp := Directory.ISA.placement (readings mid) tables.livePairs
    let rows := dir.directory pp lp
    let result := Directory.ISA.publish mid base dest rows
    q.Image (readings start) dir.entries (readings mid) → q.Fits W (readings start) →
    dest+7*rows.length ≤ origin → rows.length < 2^W →
    (∀ i : Fin rows.length, ∀ v ∈ rows[i.val].words, v < 2^W) →
    LabelPrefixFits base W (readings result) := by
  intro base q tables pp lp rows result placed room sep cnt rawFit
  let t := LabelIndex.layout base (readings result)
  obtain ⟨co,cc,loc,rc,cn⟩ := RoutingOutputs.chooser_header (readings start) mid rows header demand
    (show base+11 < origin by omega) (show base+11 < dest by omega) placed cnt
  change t.cables = origin at co
  change t.cableCount = a.cables at cc
  change t.deliveries = dest at loc
  change t.deliveryCount = rows.length at rc
  change t.cells = a.cells at cn
  let l : LabelIndex.Layout := { t with
    cables := origin
    cableCount := a.cables
    deliveries := dest
    deliveryCount := rows.length
    cells := a.cells }
  have same : l = t := by dsimp only [l]; rw [← co,← cc,← loc,← rc,← cn]
  obtain ⟨_,_,ep,_⟩ := RoutingOutputs.after_private_placement l N cell aux siteID edgeID portID F x
    net code small hk hb positive dir original live block bounds base gap (readings start) mid
    img placed room rfl (by change base+9 < origin; omega) (by change base+9 < dest; omega)
    (.inr sep) rawFit
  have volume := CableTriples.published_inputWidth l N cell aux siteID edgeID portID F x net code hk le_rfl hb mid
    (img.cable_after_private F hk hb _ _ base origin dir.description gap (readings start) mid placed)
    dir pp lp base bounds.processors fields bounds.block tails rfl (by change base+9 < dest; omega)
    (by change base+9 < origin; omega) (.inr sep) rawFit
  change LabelIndex.Endpoints l (readings result) at ep
  change LabelIndex.inputWidth l (readings result) ≤ _ at volume
  rw [same] at ep volume
  have finalPins := pins.placedDirectory origin a.cables a.cells dir.entries dir.description gap dest rows
    placed (by omega) (by omega) prior copy clear
  apply finalPins.labelPrefixFits a old fresh profile gates outputs width off ell ep cc cn
    (show t.cables+t.cableCount*3 ≤ a.publicBase by omega)
    (show t.deliveries+t.deliveryCount*7 ≤ a.publicBase by omega) frame alpha top
  change LabelIndex.wordEnvelope a.alphabet (LabelIndex.inputWidth t (readings result)) < 2^W
  apply lt_of_le_of_lt _ envelope
  unfold LabelIndex.wordEnvelope
  gcongr

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoutingControls
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM GeometryFrameEncoding ParseBatchSort
open ParseBatchCounts (numberWords value_encode)
open CellAddressCircuit Diagonal.ExternalSew.FieldExport RoutingISA DiagonalResidueRAM

variable {σ γ : Type*} [Fintype σ] [Fintype γ] {s m n C d k w J A v o W u : ℕ}

open BinPackingGames.Foundations.Complexity.CookLevin
open OAI.Computability.VPVNP.VerifierNetwork (spliceCore)

/-- Every other field retains its previous routing or stage-specific value. -/
theorem controlsExtension_other (other : Fin 81 → Word W) (origin m C J A : ℕ) (i : Fin 81)
    (ne : i.val+31 ≠ 92) : controlsExtension other origin m C J A i = extension other origin m C J i :=
  ite_eq_right ne

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryRoutingFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction TeamContraction.ProcessorSlots GeometryAdvice
open Packing RoutingOutputs DiagonalResidueRAM

variable {w d : ℕ} (arena : StartupArena) (team : Fin arena.teams) (slot : ℕ) (p : ReferencePacket w d)
local notation "B" => arena.operands team slot p
variable {f : BroadcastFrame} {A : AdviceLayout}
variable {bits : List Bool} {bank : Bank w} {saved after : Memory w}

/-- Recover the routing and secondary control pointers from the 112 returned words
of either native bootstrap. The seven-word delivery reserve may precede the geometry. -/
theorem routing_frame_of_words (ops : PacketOperands) (other : Arg → Word w) (old : Fin 81 → Word w)
    (origin edges cells entries live fresh reserve gates outputs width off ell : ℕ) (after : Memory w)
    (room : controlsBase origin edges cells entries live < 2^w) :
    let args := core other origin edges cells
    let pub := ops.bank args
    (∀ i : Fin 31, after ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) →
    (∀ i : Fin 81, after ((pub 0).val+31+i.val) =
      Allocation.fields (controlsExtension old origin edges cells entries live) fresh reserve gates outputs width off ell i) →
    RoutingFrame (pub 0).val origin edges cells entries live old after := by
  intro args pub ordinary extended
  have c1 := (ordinary 6).trans (ops.bank_passthrough args 7 (by decide) (by decide))
  have c2 := (ordinary 7).trans (ops.bank_passthrough args 8 (by decide) (by decide))
  have c3 := (ordinary 11).trans (ops.bank_passthrough args 12 (by decide) (by decide))
  have ext (i : Fin 81) (skip : i.val+31 ∉ [96,97,98,99,100,101,104,105,106,107,108]) :
      after ((pub 0).val+(31+i.val)) = controlsExtension old origin edges cells entries live i := by
    rw [← Nat.add_assoc,extended,Allocation.fields_other _ _ _ _ _ _ _ _ i skip]
  have numeric := room
  dsimp [controlsBase,bases] at numeric
  constructor
  · constructor
    · exact (congrArg Fin.val c1).trans (word_val _ _ (by omega))
    · exact (congrArg Fin.val c2).trans (word_val _ _ (by omega))
    · exact (congrArg Fin.val c3).trans (word_val _ _ (by omega))
    · exact (congrArg Fin.val (ext 33 (by decide))).trans (word_val _ _ (by dsimp [bases]; omega))
    · exact (congrArg Fin.val (ext 34 (by decide))).trans (word_val _ _ (by dsimp [bases]; omega))
    · exact (congrArg Fin.val (ext 56 (by decide))).trans (word_val _ _ (by dsimp [bases]; omega))
  · exact (congrArg Fin.val (ext 61 (by decide))).trans (word_val _ _ room)
  · intro i skip
    have geo : i.val+31 ∉ [96,97,98,99,100,101,104,105,106,107,108] := fun bad =>
      skip (by simp only [List.mem_cons] at bad ⊢; tauto)
    have ctl : i.val+31 ≠ 92 := fun eq => skip (by simp [eq])
    have routing : i.val+31 ∉ [64,65,87] := fun bad =>
      skip (by simp only [List.mem_cons] at bad ⊢; tauto)
    rw [Nat.add_assoc,ext i geo,controlsExtension_other _ _ _ _ _ _ _ ctl,extension_other _ _ _ _ _ _ routing]

/-- The routing pointers in the real public bank and selected reader extension feed
the original, live and end-offset tables through the complete signed native prefix.
No physical frame slot needs to be supplied separately at its end. -/
theorem routing_header {F : Pins.ProcessorFields (arena.operands team slot p).layout} (other : Arg → Word w) (old : Fin 81 → Word w) (origin edges cells entries live : ℕ)
    (reserve gates outputs width off ell : ℕ) (guess : ℕ → Bool) (fits : (B).Fits w)
    (room : controlsBase origin edges cells entries live < 2^w)
    {fresh : ℕ} (packed : p.extension = Allocation.fields (controlsExtension old origin edges cells entries live)
      fresh reserve gates outputs width off ell) :
    let args := core other origin edges cells
    let pub := (B).bank args
    JointHeader.BootHeaderState F f A p pub bits bank saved →
    (∀ j < arena.next, after j = Pins.preparedMemory (B).layout guess saved (B).layout.count j) →
    RoutingFrame arena.frame origin edges cells entries live old after := by
  intro args pub boot resident
  have base : (pub 0).val = arena.frame := (B).frameBase_word args fits
  obtain ⟨ordinary,extended⟩ := resident_frames arena team slot p guess base boot resident
  rw [packed] at extended
  exact base ▸ routing_frame_of_words (B) other old origin edges cells entries live fresh reserve gates outputs width off ell
    after room ordinary extended

/-- With the directory's length-only operands in the chosen extension, the real routing
header also supplies all five actual delivery dimensions. -/
theorem routing_directory {head origin edges cells live : ℕ} (old : Fin 81 → Word w) (D : Directory.Layout)
    (h : RoutingFrame head origin edges cells D.entries live (directoryFields old D) after)
    (room : D.entries < 2^w ∧ D.sites < 2^w ∧ D.block < 2^w ∧ D.description < 2^w ∧ D.fields-1 < 2^w) :
    Header head origin edges cells D.entries (readings after) ∧
      readings after (head+92) = controlsBase origin edges cells D.entries live ∧ DirectoryHeader D head after := by
  have atWord (i : Fin 81) (free : i.val+31 ∉ [64,65,87,92,96,97,98,99,100,101,104,105,106,107,108]) :
      (after (head+(31+i.val))).val = (directoryFields old D i).val := by
    simpa only [Nat.add_assoc] using congrArg Fin.val (h.other i free)
  refine ⟨h.header,h.control,?_,?_,?_,?_,?_⟩
  · exact (atWord 35 (by decide)).trans (word_val _ _ room.1)
  · exact (atWord 36 (by decide)).trans (word_val _ _ room.2.1)
  · exact (atWord 37 (by decide)).trans (word_val _ _ room.2.2.1)
  · exact (atWord 38 (by decide)).trans (word_val _ _ room.2.2.2.1)
  · exact (atWord 39 (by decide)).trans (word_val _ _ room.2.2.2.2)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteProfileInputs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots Packing

variable {w d : ℕ} {P : Pins.Layout}

variable {f : BroadcastFrame} {pub : Arg → Word w} {guess : ℕ → Bool} {m after : Memory w}

/-- A prepared native memory retains the original input and seven broadcast operands
and has exactly the selected pin array. This form applies also to a finite profile
startup that reads the broadcast without installing a reference packet. -/
theorem profileRouteInputs_of_prepared {F : Pins.ProcessorFields P} {fresh : ℕ}
    (input : F.ContainsInput m) (frame : f.At (readings pub) (readings m)) (sep : Pins.Separated P)
    (inputClear : PinClear P 0 F.header.length) (frameClear : PinClear P (pub 0).val 112)
    (tapeRoom : F.header.length ≤ fresh) (frameRoom : (pub 0).val+112 ≤ fresh)
    (pinRoom : P.ibase+P.count ≤ fresh)
    (resident : ∀ j < fresh, after j = Pins.preparedMemory P guess m P.count j) :
    ProfileRouteInputs F f pub guess after := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have keep := PinClear.read inputClear guess m x hx
    rw [Nat.zero_add] at keep
    exact (resident x (hx.trans_le tapeRoom)).trans (keep.trans (input x hx))
  · intro j hj
    exact (resident _ (by omega)).trans (Pins.preparedMemory_substitute P guess m sep le_rfl hj)
  · have keep (k : ℕ) (hk : k < 112) :
        frameField (readings pub) (readings after) k = frameField (readings pub) (readings m) k :=
      congrArg Fin.val ((resident ((pub 0).val+k) (by omega)).trans (PinClear.read frameClear guess m k hk))
    simpa only [BroadcastFrame.At,keep 0 (by decide),keep 1 (by decide),keep 2 (by decide),
      keep 3 (by decide),keep 4 (by decide),keep 5 (by decide),keep 25 (by decide)] using frame

variable (a : StartupArena) (team : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d)
local notation "L" => PacketOperands.layout (a.operands team slot packet)

private theorem pinSeparated : Pins.Separated L := by
  have stride : (L).stride = a.stride := by
    change a.literal+(a.teams-1)*a.link+a.literal = 2*a.literal+(a.teams-1)*a.link
    omega
  apply Pins.Separated.of_intervals
  · rw [stride]
    change a.frame ≤ a.frame+112+a.copied+a.header
    omega
  · rw [stride]
    change a.frame ≤ a.frame+112+a.copied+a.header+a.count
    omega
  · exact .inl le_rfl

variable {F : Pins.ProcessorFields (a.operands team slot packet).layout}
variable {A : AdviceLayout} {bits : List Bool} {z : Bank w} {saved : Memory w}

/-- At any true geometry return, the signed boot and concrete prepared-memory
residence recover all three routing inputs for exactly that path's pin choices. -/
theorem profileRouteInputs_of_boot (base : (pub 0).val = a.frame)
    (boot : JointHeader.BootHeaderState F f A packet pub bits z saved)
    (resident : ∀ j < a.next, after j = Pins.preparedMemory L guess saved (L).count j) :
    ProfileRouteInputs F f pub guess after := by
  obtain ⟨input,fr,_,last⟩ := routeInput_room a team slot packet F
  have clear := arena_pin_clear a team slot packet
  exact profileRouteInputs_of_prepared boot.input boot.frame.broadcast (pinSeparated a team slot packet)
    (F.header_length ▸ clear.1) (base ▸ clear.2.1) (by omega) (base ▸ fr) last resident

/-- After the real private placement and directory publication, every word below
the first delivery record survives except the field where publication stores the count. -/
theorem directoryPublished_low {frame origin edges cells entries desc gap next : ℕ}
    {before placed : Memory w} (rows : List Directory.Row)
    (place : (RoutingOutputs.privateLayout frame origin edges cells entries desc gap).Image
      (readings before) entries (readings placed)) (room : next ≤ origin)
    (x : ℕ) (hx : x < next) (other : x ≠ frame+9) :
    Directory.ISA.publish placed frame next rows x = before x := by
  rw [CableTriples.published_outside placed frame next rows x other (Or.inl hx)]
  apply Fin.ext
  exact RoutingOutputs.private_before_ends place x (by dsimp [RoutingOutputs.bases]; omega)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoutingDemandHeader
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction.ProcessorSlots Packing Packing.RoutingOutputs DiagonalResidueRAM

/-- The actual ordinary and extended startup frame decodes the intended directory layout.
The native program writes its seven-word rows at the beginning of the reserved workspace. -/
theorem decoded_demand_header {W : ℕ} (D : Directory.Layout) (B : PacketOperands)
    (other : Arg → Word W) (base origin edges cells : ℕ) (mem : Memory W)
    (dims : D.teams = B.layout.teams ∧ D.processors = B.layout.processors ∧
      D.literal = B.layout.literal ∧ D.link = B.layout.link)
    (fit : B.Fits W) (baseFit : base < 2^W) (fields : 0 < D.fields) :
    let args := core (withDemandBase other base) origin edges cells
    let pub := B.bank args
    (∀ i : Fin 31, mem ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) →
    DirectoryHeader D (pub 0).val mem →
    Directory.ISA.frameLayout (readings pub) (readings mem) = D ∧
      frameField (readings pub) (readings mem) 8 = base := by
  intro args pub stored ext
  have first (i : Fin 31) : frameField (readings pub) (readings mem) i.val =
      readings pub (Fin.ofNat 32 (i.val+1)) := congrArg Fin.val (stored i)
  have r1 : frameField (readings pub) (readings mem) 1 = D.teams :=
    (first 1).trans ((OAI.Computability.BorderVNP.TeamContraction.ProcessorSlots.read_claim B args 2 rfl (fit _ (by simp [PacketOperands.values]))).trans dims.1.symm)
  have r2 : frameField (readings pub) (readings mem) 2 = D.processors :=
    (first 2).trans ((OAI.Computability.BorderVNP.TeamContraction.ProcessorSlots.read_claim B args 3 rfl (fit _ (by simp [PacketOperands.values]))).trans dims.2.1.symm)
  have r3 : frameField (readings pub) (readings mem) 3 = D.literal :=
    (first 3).trans ((OAI.Computability.BorderVNP.TeamContraction.ProcessorSlots.read_claim B args 4 rfl (fit _ (by simp [PacketOperands.values]))).trans dims.2.2.1.symm)
  have r4 : frameField (readings pub) (readings mem) 4 = D.link :=
    (first 4).trans ((OAI.Computability.BorderVNP.TeamContraction.ProcessorSlots.read_claim B args 5 rfl (fit _ (by simp [PacketOperands.values]))).trans dims.2.2.2.symm)
  refine ⟨?_,?_⟩
  · dsimp only [Directory.ISA.frameLayout]
    rw [r1,r2,r3,r4]
    have high : frameField (readings pub) (readings mem) 70+1 = D.fields :=
      (congrArg (·+1) ext.fields).trans (Nat.sub_add_cancel fields)
    change ⟨D.teams,D.processors,D.literal,D.link,_,_,_,_,_⟩ = D
    rw [high]
    change ⟨D.teams,D.processors,D.literal,D.link,readings mem ((pub 0).val+67),
      readings mem ((pub 0).val+68),readings mem ((pub 0).val+69),readings mem ((pub 0).val+66),D.fields⟩ = D
    rw [ext.sites,ext.block,ext.description,ext.entries]
  · refine (first 8).trans ?_
    change (B.bank args 9).val = base
    rw [B.bank_passthrough args 9 (by decide) (by decide)]
    change (withDemandBase other base 9).val = base
    rw [withDemandBase, Function.update_self,word_val _ _ baseFit]

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedPublicationPins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.BurstRAM RoutingISA TeamContraction ProcessorSlots Packing
open RoutingISA.LocalRow RoutingOutputs

variable {w d : ℕ} (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d)
    {f : BroadcastFrame} {A : AdviceLayout} {F : Pins.ProcessorFields (a.operands u slot packet).layout}
    {pub : Arg → Word w} {z : Bank w} {saved actual : Memory w}
    {bits : List Bool} (guess : ℕ → Bool)
local notation "L" => PacketOperands.layout (a.operands u slot packet)

/-- A real positive startup preserves all public scalar fields and every bit
of its parsed header on the selected pin. This holds for arbitrary payload
and padding outside the common header. -/
theorem signed_profile_pins (frame : (pub 0).val=a.frame)
    (boot : JointHeader.BootHeaderState F f A packet pub bits z saved)
    (resident : ∀ j < a.next, actual j=Pins.preparedMemory L guess saved (L).count j)
    (dst : f.dst=a.broadcastBase) (length : bits.length=a.header) :
    BootPins pub f packet.extension bits actual := by
  have inputs := profileRouteInputs_of_boot a u slot packet frame boot resident
  have extension := (resident_frames a u slot packet guess frame boot resident).2
  refine ⟨inputs.broadcast.1,inputs.broadcast.2.1,inputs.broadcast.2.2.2.2.2.2,extension,?_⟩
  intro i
  have bound : a.broadcastBase+a.header ≤ a.next := by
    unfold StartupArena.next StartupArena.hbase StartupArena.ibase
    omega
  have fit : i.val < a.header := length ▸ i.isLt
  rw [dst]
  refine (resident _ (by omega)).trans ?_
  exact (PinClear.read (arena_pin_clear a u slot packet).2.2 guess saved i.val fit).trans (dst ▸ boot.header i)

end PackedHistoryCircuit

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

/-- Physical consumer directories agree on the bank, stride and supplemental
locations. These equalities also pin the two marked bundle-sort result bases. -/
theorem Layout.consumer_words (l : Layout) :
    l.controls 7=l.before.tailWidths ∧ l.controls 8=l.p.privateGap ∧
    l.controls 9=l.cube.cellBank ∧ l.controls 10=l.cube.cellStride ∧
    l.controls 17=l.before.six ∧ l.controls 18=l.before.ranges ∧ l.controls 19=l.before.bundleTable ∧
    l.controls 20=l.p.bundlePayload ∧ l.controls 21=l.p.bundleInverse ∧
    l.controls 25=l.after.packed ∧ l.controls 26=l.after.refs :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteProfileControls
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM VerifierNetwork RoutingISA GeometryFrameEncoding DiagonalResidueRAM ParseBatchSort
open Packing Packing.RoutingOutputs Diagonal.ExternalSew.FieldExport

variable {W frame origin edges cells entries desc gap live next : ℕ} {before placed : Memory W}

/-- Every addressed secondary control survives private-slot assignment and publication
of the positive-width directory in its reserved interval before the geometry output. -/
theorem directoryPublished_control (rows : List Directory.Row)
    (place : (privateLayout frame origin edges cells entries desc gap).Image (readings before) entries (readings placed))
    (lower : frame+112 ≤ next) (room : next+7*rows.length ≤ origin) (j : ℕ) :
    let c := controlsBase origin edges cells entries live+j
    Directory.ISA.publish placed frame next rows c = before c := by
  intro c
  have large : origin ≤ c := by dsimp [c,controlsBase,bases]; omega
  rw [CableTriples.published_outside placed frame next rows c (by omega) (Or.inr (by omega))]
  apply Fin.ext
  apply place.outside
  · intro j' hj
    dsimp [c,controlsBase,privateLayout,bases]
    omega
  · right
    dsimp [c,controlsBase,privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]
    omega

/-- The original indirect pointer and every physical control word at the actual
pre-schedule memory, including both cell-bank controls. -/
theorem directoryPublished_controls (D : Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (values : Fin 28 → ℕ) (lower : frame+112 ≤ next) (room : next+7*D.candidates ≤ origin)
    (place : (privateLayout frame origin edges cells D.entries D.description gap).Image
      (readings before) D.entries (readings placed))
    (pointer : readings before (frame+92) = controlsBase origin edges cells D.entries (D.teams*D.sites))
    (words : ∀ j : Fin 28, readings before (controlsBase origin edges cells D.entries (D.teams*D.sites)+j.val) = values j) :
    let mem := readings (Directory.ISA.publish placed frame next (D.directory pp lp))
    mem (frame+92) = controlsBase origin edges cells D.entries (D.teams*D.sites) ∧
      ∀ j : Fin 28, mem (mem (frame+92)+j.val) = values j := by
  intro mem
  have p := (congrArg Fin.val (directoryPublished_low (D.directory pp lp) place (by omega : next ≤ origin)
    (frame+92) (by omega) (by omega))).trans pointer
  change mem (frame+92) = controlsBase origin edges cells D.entries (D.teams*D.sites) at p
  refine ⟨p,fun j => ?_⟩
  rw [p]
  have size := Nat.mul_le_mul_left 7 (D.directory_length_le pp lp)
  exact (congrArg Fin.val (directoryPublished_control (live := D.teams*D.sites) (D.directory pp lp) place lower
    (by omega) j.val)).trans (words j)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteJointPacket
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA CubeHeaderInstall Packing RoutingOutputs GeometryAdvice

variable {w : ℕ}

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
/-- The natural-valued tally frame already contains each original cube operand.
A second cube overlay recovers the same stored machine word, including its residue. -/
theorem cube_over_signed (task : SignedTaskArena.Layout) (raw team subtotalWidth : ℕ) (old : Fin 81 → Word w) :
    task.cube.extension (task.extension raw team subtotalWidth old) = task.extension raw team subtotalWidth old := by
  have repack (x : Word w) : TeamTapeInputEmit.word w x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  funext i
  fin_cases i <;> first | rfl | exact (repack (TeamTapeInputEmit.word w _)).symm

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
/-- Geometry/placement and static cube/header overlays commute on every one of
the 81 positions. This calculation depends only on the published address layout. -/
private theorem commute (ar : CubeArena.Layout) (old : Fin 81 → Word w) (D : Directory.Layout)
    (origin edges cells header d a bc blocks profile cap : ℕ) :
    pinFields (ar.extension (routingExtension old D origin edges cells)) header d a bc blocks profile cap =
      routingExtension (pinFields (ar.extension old) header d a bc blocks profile cap) D origin edges cells := by
  funext i
  fin_cases i <;> rfl

/-- The chosen packet is exactly the extension required by the profile's geometry,
private placement, and populated directory. Its remaining words are the same
tally/cube packet with the secondary cube bootstrap operands installed. -/
theorem signedProfileExtension_geometry (task : SignedTaskArena.Layout) (old : Fin 81 → Word w)
    (D : Directory.Layout) (origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell : ℕ) :
    signedProfileExtension task old D origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell =
      Allocation.fields (controlsExtension (directoryFields
        (pinFields (task.extension raw team subtotalWidth old) (Allocation.stop fresh profile gates outputs width w)
          task.cube.header.d (task.cube.n+1) (task.cube.h*task.cube.b) task.cube.header.blocks profile
          (Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)) D)
        origin edges cells D.entries (D.teams*D.sites)) fresh profile gates outputs width off ell := by
  unfold signedProfileExtension jointFields
  rw [commute,cube_over_signed]
  rfl

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedPublicationFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots
open Packing RoutingOutputs DiagonalResidueRAM GeometryAdvice
open scoped Classical

/-- The global demand-table address bound covers each scalar in the directory
frame, including the occupied extent and the supplied-bit block length. -/
theorem publication_dimensions {w : ℕ} (dir : Directory.Layout) (pb lb extent : ℕ)
    (fields : dir.fields≤2) (wordFit : 1<2^w)
    (room : Directory.ISA.wordBound (Directory.ISA.placementBound dir pb lb extent) < 2^w) :
    dir.entries < 2^w ∧ dir.sites < 2^w ∧ dir.block < 2^w ∧ dir.description < 2^w ∧ dir.fields-1 < 2^w := by
  let M := Directory.ISA.placementBound dir pb lb extent
  have small : M < 2^w := by
    apply lt_of_le_of_lt _ room
    change M ≤ Directory.ISA.wordBound M
    unfold Directory.ISA.wordBound
    nlinarith [Nat.zero_le (M^4),Nat.zero_le (M^3),Nat.zero_le (M^2)]
  dsimp only [M,Directory.ISA.placementBound,Directory.Layout.candidates] at small
  omega

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
/-- Read the actual host address, complete directory dimensions and geometry
control bank from the single combined signed extension on this returning pin.
All 31 ordinary operands and the booked pair/host intervals use the original
native bootstrap and the same live geometry directory. -/
theorem signed_publication_fields {w d : ℕ} (task : SignedTaskArena.Layout) (dir : Directory.Layout)
    (arena : StartupArena) (u : Fin arena.teams) (slot : ℕ) (packet : ReferencePacket w d)
    (other : Arg → Word w) (old : Fin 81 → Word w)
    (origin raw team subtotalWidth fresh reserve gates outputs width off ell extent : ℕ)
    (guess : ℕ → Bool) {f : BroadcastFrame} {advice : AdviceLayout} {hdr : List Bool}
    {z : Bank w} {saved after : Memory w} :
    let B := arena.operands u slot packet
    let args := withDemandBase (task.routeBank arena.frame other) arena.next
    let pub := B.bank (core args origin task.cube.cables task.cube.cells)
    let live := dir.teams*dir.sites
    let controls := controlsBase origin task.cube.cables task.cube.cells dir.entries live
    let addr := bases origin task.cube.cables task.cube.cells dir.entries
    packet.extension = signedProfileExtension task old dir origin task.cube.cables task.cube.cells raw team
      subtotalWidth fresh reserve gates outputs width off ell →
    controls+8 < 2^w → 1<2^w → dir.fields≤2 → task.cube.stop < 2^w →
    Directory.ISA.wordBound (Directory.ISA.placementBound dir addr.privatePairs addr.livePairs extent) < 2^w →
    B.Fits w → ∀ {F : Pins.ProcessorFields B.layout}, JointHeader.BootHeaderState F f advice packet pub hdr z saved →
    (∀ i < arena.next, after i=Pins.preparedMemory B.layout guess saved B.layout.count i) →
    Header arena.frame origin task.cube.cables task.cube.cells dir.entries (readings after) ∧
      readings after (arena.frame+92)=controls ∧ DirectoryHeader dir arena.frame after ∧
      (packet.extension (41 : Fin 81)).val=task.cube.hostDirectory := by
  intro B args pub live controls addr installed ctrl word fields cubeFit room fits F boot resident
  have packed := installed.trans (signedProfileExtension_geometry task old dir origin task.cube.cables
    task.cube.cells raw team subtotalWidth fresh reserve gates outputs width off ell)
  have frame := routing_header arena u slot packet args _ origin task.cube.cables task.cube.cells dir.entries live
    reserve gates outputs width off ell guess fits (by change controls < 2^w; omega) packed boot resident
  obtain ⟨header,ptr,dimensions⟩ := routing_directory _ dir frame
    (publication_dimensions dir addr.privatePairs addr.livePairs extent fields word room)
  refine ⟨header,ptr,dimensions,?_⟩
  rw [installed]
  change task.cube.hostDirectory % 2^w = task.cube.hostDirectory
  apply Nat.mod_eq_of_lt
  have start : task.cube.hostDirectory ≤ task.cube.records := by unfold CubeArena.Layout.records; omega
  have pair : task.cube.records ≤ task.cube.pairBase := by unfold CubeArena.Layout.pairBase TableLayout.reserveEnd; omega
  exact (start.trans (pair.trans (show task.cube.pairBase ≤ task.cube.stop by
    unfold CubeArena.Layout.stop CubeArena.Layout.cellBank; omega))).trans_lt cubeFit

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteProfilePublishedLabels
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open PackedHistoryCircuit Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

variable {w : ℕ}

/-- Every occupied natural descriptor from the slotted writer is encoded
without wrapping, by its own real key and the size of that key's cell. -/
theorem slotted_row_words {a : CubeArena.Layout} {D : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pins : Pins.Layout} {pub : Arg → Word w} {mid : Memory w} {base : ℕ}
    {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {width : I → ℕ}
    (write : SlottedWriter a D pp lp pins pub mid base cell id width)
    (teams : D.teams ≤ 2^w) (procs : D.processors ≤ 2^w) (fields : D.fields ≤ 2^w)
    (literal : D.literal<2^w) (cells : a.cells ≤ 2^w) (stride : a.cellStride ≤ 2^w) :
    ∀ i : Fin (D.directory pp lp).length,∀ j ∈ (D.directory pp lp)[i.val].words,j<2^w := by
  apply D.populated_words_fit_of_slabs pp lp write.destinations write.fields write.tailRoom teams procs fields literal
  · intro key
    rw [write.placement.entry]
    exact (cell (write.placement.key key)).isLt.trans_le cells
  · intro key
    rw [write.placement.entry,←write.placement.width_eq]
    exact (DataSlabs.base_end_le cell id width (write.placement.key key)).trans ((write.slabs _).trans stride)

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteEvaluatorPinnedRawInput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.LabelIndex
open RoutingISA RoutingISA.Evaluator RoutingISA.LocalRow CubeHeaderInstall
open TeamContraction TeamContraction.JointHeader VPVNP.BurstRAM
open PackedHistoryCircuit RoutingOutputs

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

variable {R r lit link inner n w nt ng o : ℕ} {Edge : Type} {Q Γ : Type} {K : Type*} [Field K]
    (G : Wiring R r lit 0 link inner n Edge) (u : Fin (R+1)) (ext : Exterior R r link → Bool)
    (ib hb sb header dst : ℕ) (pub : Arg → Word w) (bank : Bank w)
    (lib : Fin 8 → TeamSite.Macro Q Γ nt ng) (ret : FieldProcessor.Returns Q Γ K nt 8) (fuel : ℕ)

end FiniteDiagonal

namespace RoutingISA.Evaluator

open Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.LabelIndex
open RoutingISA.LocalRow CubeHeaderInstall TeamContraction TeamContraction.JointHeader VPVNP.BurstRAM
open PackedHistoryCircuit RoutingOutputs FiniteDiagonal

variable {W e s n d k b : ℕ} {pub : Arg → Word W} {f : BroadcastFrame} (task : SignedTaskArena.Layout)
    (old : Fin 81 → Word W) (dir : Directory.Layout)
    (fresh gates outputs width off ell raw team subtotal : ℕ) (historyBits : List Bool)
    (claims : List (List Bool)) (pad : ℕ) (word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
    (R X origin next gap : ℕ) (start mid : Memory W)
    {P : Type} [Fintype P] {bits : P → ℕ} (N : Network e P bits) (cell : N.Site → Fin task.cube.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin n)
    {σ : Type*} [Fintype σ] (F : Fields s task.cube.cables n task.cube.cells d k b σ) {x : σ → Bool}
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)

local notation3 (prettyPrint := false) "a" => SignedTaskArena.Layout.cube task
local notation3 (prettyPrint := false) "frame" => (pub 0).val
local notation3 (prettyPrint := false) "addr" => controlsBase origin (a).cables (a).cells dir.entries (dir.teams*dir.sites)
local notation3 (prettyPrint := false) "q" => privateLayout frame origin (a).cables (a).cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "t" => bases origin (a).cables (a).cells dir.entries
local notation3 (prettyPrint := false) "pp" => Directory.ISA.placement (readings mid) (q).raw
local notation3 (prettyPrint := false) "lp" => Directory.ISA.placement (readings mid) (t).livePairs
local notation3 (prettyPrint := false) "rows" => dir.directory pp lp
local notation3 (prettyPrint := false) "after" => Directory.ISA.publish mid frame next rows
local notation3 (prettyPrint := false) "prev" => routingExtension (task.extension raw team subtotal old) dir origin (a).cables (a).cells
local notation3 (prettyPrint := false) "extra" => signedProfileExtension task old dir origin (a).cables (a).cells raw team subtotal fresh historyBits.length gates outputs width off ell
local notation3 (prettyPrint := false) "copy" => padded (spelling (historyBits++DeclarationBits.spelling word) claims) pad

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2400000 in
/-- After the reached private table and seven-word publication, the header
addresses, chooser rows and the two physical cube-buffer operands meet the
scheduler input predicate even on an incorrect declaration. -/
theorem SlottedWriter.signed_pinned_input
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (small : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (hb : b ≤ W) (positive : 0<(a).cells)
    (block : ∀ key, bits (live key)=dir.block) (destinations : dir.DestinationBounds)
    (fields : 0 < dir.fields) (tails : dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2))
    {pins : Pins.Layout} {I : Type*} [Fintype I] {host : I → Fin task.cube.cells} {id : I ↪ ℕ} {size : I → ℕ}
    (writer : SlottedWriter a dir pp lp pins pub mid next host id size)
    (beforeBoot : BootPins pub f extra copy start) (publishedBoot : BootPins pub f extra copy after)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings start))
    (hdr : Header frame origin (a).cables (a).cells dir.entries (readings start))
    (demand : readings start (frame+8)=next) (pointer : readings start (frame+92)=addr)
    (controls : ∀ i : Fin 28, readings start (addr+i.val)=task.controls i.val)
    (prior : frame+112 ≤ next) (front : frame+112 ≤ f.dst) (copied : f.dst+(copy).length ≤ next)
    (span : next+7*dir.candidates ≤ origin) (endCables : origin+(a).cables*3 ≤ (a).publicBase)
    (placed : (q).Image (readings start) dir.entries (readings mid)) (fit : (q).Fits W (readings start))
    (dims : dir.teams≤2^W ∧ dir.processors≤2^W ∧ dir.fields≤2^W ∧ dir.literal<2^W ∧
      (a).cells≤2^W ∧ (a).cellStride≤2^W) (count : (rows).length<2^W)
    (shape : (a).header=geometryInputs fresh historyBits.length gates outputs width W (a).header.d (a).n (a).header.blocks (a).b (a).h (a).s)
    (secondary : addr+10 < (a).header.header) (two : 2 ≤ (a).header.d)
    (replay : (a).ReplayRoom W frame) (teamCount : f.teams=R+1) (teamArena : (a).teams=R+1)
    (budget : (prev 0).val=X) (million : 1000000 < 2^W) (scaled : 1000000*X*(R+1) < 2^W)
    (processors : 0 < dir.processors) (payload : 0 < dir.block) (fieldsMax : dir.fields≤2)
    (rawSpace : 1000000*((a).stop+3*dir.teams*(dir.processors*dir.literal))+2*(a).stop < 2^W)
    (records : (rows).length+(a).header.d.choose 2 ≤ (a).maxRows)
    (envelope : LabelIndex.wordEnvelope (a).alphabet (Diagonal.ExternalSew.intercellWidth N cell+
      dir.teams*((dir.fields+1)*(dir.processors*dir.literal))) < 2^W) :
    SignedPrep.PinnedRawInput (ar := task.cube) (D := dir) («pp» := pp) («lp» := lp) (pub := pub)
      (slotted := mid) (base := next) f prev fresh gates outputs width off ell addr historyBits claims pad word R X := by
  have hlen := dir.directory_length_le pp lp
  have room : next+7*(rows).length ≤ origin := (Nat.add_le_add_left (Nat.mul_le_mul_left 7 hlen) next).trans span
  have geo : origin ≤ addr := by simp [controlsBase,bases]; omega
  have low : next ≤ origin := (Nat.le_add_right ..).trans span
  have numbers := slotted_row_words writer dims.1 dims.2.1 dims.2.2.1 dims.2.2.2.1 dims.2.2.2.2.1 dims.2.2.2.2.2
  have lab := labelPrefixFits_published a prev fresh historyBits.length gates outputs width off ell start mid beforeBoot
    N cell aux siteID edgeID portID F net ids small hk hb positive dir original live block destinations fields tails
    origin next gap img hdr demand prior copied (.inl (by omega)) endCables
    (by have h := replay.primary; omega) replay.alphabet replay.stopFit envelope placed fit room count numbers
  obtain ⟨_,_,_,_,cellCount⟩ := chooser_header (readings start) mid rows hdr demand (by omega) (by omega) placed count
  obtain ⟨ptr,ctrl⟩ := directoryPublished_controls dir pp lp (fun j => task.controls j.val) prior span placed pointer controls
  rw [ptr] at ctrl
  exact ⟨publishedBoot,shape,replay.primary,by omega,two,Nat.pos_of_mul_pos_right replay.payload,replay.positive,
    replay.stopFit,lab,cellCount,teamCount,teamArena,budget,million,scaled,secondary,
    ⟨ptr,(ctrl 9).trans task.consumer_words.2.2.1,(ctrl 10).trans task.consumer_words.2.2.2.1⟩,
    processors,payload,fieldsMax,rawSpace,records⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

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

variable {w dim s p depth k b d : ℕ} (task : SignedTaskArena.Layout) (dir : Directory.Layout)
  (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (other : Arg → Word w)
  (old : Fin 81 → Word w) (raw team subtotal fresh gates outputs width off ell origin gap : ℕ)
  (profile : List Bool) (claims : List (List Bool)) (pad : ℕ)
  (word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
  (R X : ℕ) (start mid : Memory w)
  {P : Type} [Fintype P] {bits : P → ℕ} (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
  (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
  {σ : Type*} [Fintype σ] (F : Fields s task.cube.cables p task.cube.cells depth k b σ) {x : σ → Bool}
  (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
  {ad : AdviceLayout} {f : BroadcastFrame} {z : Bank w} {saved : Memory w} (guess : ℕ → Bool)

local notation "ar" => SignedTaskArena.Layout.cube task
local notation "B" => a.operands u slot packet
local notation3 (prettyPrint := false) "pub" => (B).bank (core (withDemandBase (task.routeBank a.frame other) a.next)
  origin (ar).cables (ar).cells)
local notation3 (prettyPrint := false) "control" => controlsBase origin (ar).cables (ar).cells dir.entries (dir.teams*dir.sites)
local notation3 (prettyPrint := false) "loc" => privateLayout a.frame origin (ar).cables (ar).cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "tabs" => bases origin (ar).cables (ar).cells dir.entries
local notation3 (prettyPrint := false) "pp" => Directory.ISA.placement (readings mid) (loc).raw
local notation3 (prettyPrint := false) "lp" => Directory.ISA.placement (readings mid) (tabs).livePairs
local notation3 (prettyPrint := false) "prev" => routingExtension (task.extension raw team subtotal old) dir origin (ar).cables (ar).cells
local notation3 (prettyPrint := false) "ext" => signedProfileExtension task old dir origin (ar).cables (ar).cells raw team subtotal
  fresh profile.length gates outputs width off ell
local notation3 (prettyPrint := false) "copy" => padded (spelling (profile++DeclarationBits.spelling word) claims) pad
local notation3 (prettyPrint := false) "result" => Directory.ISA.publish mid a.frame a.next (dir.directory pp lp)

/-- The actual signed boot, geometry, scalar controls and attained directory
supply the raw guard on any header declaration. No execution of the group
scheduler is needed to obtain its input. -/
private theorem condensedProofsigned_raw_writer_input
    (net : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k≤b) (hb : b≤w) (positive : 0<(ar).cells)
    (liveWidth : ∀ q, bits (live q)=dir.block) (bounds : dir.DestinationBounds) (fields : 0<dir.fields)
    (tail : dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2))
    {I : Type*} [Fintype I] {host : I → Fin (ar).cells} {id : I ↪ ℕ} {size : I → ℕ}
    (writer : SlottedWriter ar dir pp lp (B).layout pub mid a.next host id size)
    {field : Pins.ProcessorFields (B).layout}
    (boot : BootHeaderState field f ad packet pub copy z saved)
    (resident : ∀ j<a.next, start j=Pins.preparedMemory (B).layout guess saved (B).layout.count j)
    (installed : packet.extension=ext) (dst : f.dst=a.broadcastBase) (len : (copy).length=a.header)
    (after : BootPins pub f packet.extension copy result) (operands : (B).Fits w)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings start))
    (gapControl : ∀ i : Fin 28, readings start (control+i.val)=task.controls i.val)
    (placed : (loc).Image (readings start) dir.entries (readings mid)) (fit : (loc).Fits w (readings start))
    (span : a.next+7*dir.candidates≤origin) (controlLo : control+28≤(ar).header.header)
    (dimension : dir.teams=(B).layout.teams ∧ dir.processors=(B).layout.processors ∧
      dir.literal=(B).layout.literal ∧ dir.link=(B).layout.link)
    (room : Directory.ISA.wordBound (Directory.ISA.placementBound dir (tabs).privatePairs (tabs).livePairs (ar).cellStride)<2^w)
    (sh : (ar).header=geometryInputs fresh profile.length gates outputs width w (ar).header.d (ar).n (ar).header.blocks (ar).b (ar).h (ar).s)
    (two : 2≤(ar).header.d) (replay : (ar).ReplayRoom w a.frame)
    (count : f.teams=R+1) (teams : (ar).teams=R+1) (budget : (prev 0).val=X)
    (million : 1000000<2^w) (scaled : 1000000*X*(R+1)<2^w)
    (proc : 0<dir.processors)
    (rawSpace : 1000000*((ar).stop+3*dir.teams*(dir.processors*dir.literal))+2*(ar).stop<2^w)
    {α ξ : ℝ} {n link : ℕ} (route : Diagonal.RouteTableInputs ar dir α ξ n w a.frame link)
    (envelope : LabelIndex.wordEnvelope (ar).alphabet (Diagonal.ExternalSew.intercellWidth N cell+
      dir.teams*((dir.fields+1)*(dir.processors*dir.literal))) < 2^w) :
    SignedPrep.PinnedRawInput («ar» := ar) (D:=dir) («pp» := pp) («lp» := lp) («pub» := pub) (slotted:=mid) (base:=a.next)
      f prev fresh gates outputs width off ell control profile claims pad word R X := by
  have base : (pub 0).val=a.frame := (B).frameBase_word _ operands
  have before := signed_profile_pins a u slot packet guess base boot resident dst len
  have low : a.frame+112 ≤ a.broadcastBase := by unfold StartupArena.broadcastBase StartupArena.dense; omega
  have «through» : a.broadcastBase+a.header ≤ a.next := by unfold StartupArena.next StartupArena.hbase StartupArena.ibase; omega
  have controls : control+8<2^w :=
    (by omega : control+8 < (ar).header.header).trans
      ((LocalRow.header_le_publicBase ar).trans_lt (by have order := (ar).writer_order; omega))
  obtain ⟨header,pointer,dirHead,_⟩ := signed_publication_fields task dir a u slot packet other old
    origin raw team subtotal fresh profile.length gates outputs width off ell (ar).cellStride guess installed controls
    (by omega : 1<2^w) bounds.fields replay.stopFit room operands boot resident
  have small : Directory.ISA.placementBound dir (tabs).privatePairs (tabs).livePairs (ar).cellStride < 2^w := by
    let v := Directory.ISA.placementBound dir (tabs).privatePairs (tabs).livePairs (ar).cellStride
    change 32*(v+1)^4 < 2^w at room
    nlinarith only [room,Nat.zero_le (v^4),Nat.zero_le (v^3),Nat.zero_le (v^2)]
  have nc : dir.candidates < 2^w := by dsimp only [Directory.ISA.placementBound] at small; omega
  have tFit : dir.teams ≤ 2^w := dimension.1 ▸ (operands (B).layout.teams (by simp [PacketOperands.values])).le
  have pFit : dir.processors ≤ 2^w := dimension.2.1 ▸ (operands (B).layout.processors (by simp [PacketOperands.values])).le
  have lit : dir.literal < 2^w := dimension.2.2.1 ▸ operands (B).layout.literal (by simp [PacketOperands.values])
  have nd : a.next < 2^w := by
    have o : origin ≤ control := by dsimp only [controlsBase,bases]; omega
    omega
  obtain ⟨_,demand⟩ := decoded_demand_header dir B (task.routeBank a.frame other) a.next origin (ar).cables (ar).cells
    start dimension operands nd fields (resident_frames a u slot packet guess base boot resident).1 (base ▸ dirHead)
  have border : origin+(ar).cables*3 ≤ (ar).publicBase := by
    have bound : origin+(ar).cables*3 ≤ control := by dsimp only [controlsBase,bases]; omega
    exact bound.trans ((Nat.le_add_right _ _).trans (controlLo.trans (LocalRow.header_le_publicBase ar)))
  rw [installed] at before after
  apply writer.signed_pinned_input task old dir fresh gates outputs width off ell raw team subtotal profile claims pad word R X
    origin a.next gap start mid N cell aux siteID edgeID portID F original live net ids wireFit hk hb positive liveWidth
    bounds fields tail before
  · simpa only [base] using after
  · exact img
  · simpa only [base] using header
  · exact demand
  · simpa only [base] using pointer
  · exact gapControl
  · rw [base]; omega
  · rw [base,dst]; exact low
  · rw [dst,len]; exact «through»
  · exact span
  · exact border
  · simpa only [base] using placed
  · simpa only [base] using fit
  · exact ⟨tFit,pFit,(by have h := bounds.fields; omega),lit,(by have h:=replay.stopFit; have h' := (ar).writer_order; dsimp only [CubeArena.Layout.stop] at h; omega),
      (by dsimp only [Directory.ISA.placementBound] at small; omega)⟩
  · exact (dir.directory_length_le ..).trans_lt nc
  · exact sh
  · omega
  · exact two
  · simpa only [base] using replay
  · exact count
  · exact teams
  · exact budget
  · exact million
  · exact scaled
  · exact proc
  · exact bounds.block
  · exact bounds.fields
  · exact rawSpace
  · apply (route.tables ..).1
  · exact envelope

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end
set_option maxRecDepth 16000
set_option maxHeartbeats 24000000
theorem solution : OAI.Computability.BorderVNP.PackedHistoryCircuit.SignedRawWriterClaim := @OAI.Computability.BorderVNP.PackedHistoryCircuit.condensedProofsigned_raw_writer_input
