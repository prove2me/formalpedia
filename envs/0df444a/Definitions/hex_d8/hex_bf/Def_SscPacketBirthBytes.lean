-- Prove2me | Definitions.hex_d8.hex_bf.Def_SscPacketBirthBytes
-- name    : SscPacketBirthBytes
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:20:35.703243+00:00
-- url     : https://prove2.me/theorems/d8bfe9a2-8ad2-5de4-a7d8-70a7d25b79bf
-- title:
--   Correctness of serialized packet data
-- statement:
--   The constructed bit string is exactly the serialized vertex record, including every local selector, exponent, port and coefficient.

import Definitions.hex_c2.hex_69.Def_SscPacketBirth

namespace Ssc.D1.PacketBirth.Data

set_option maxHeartbeats 900000

open WordCode WordFunction WordSelection ModeCoordinates PacketWriter

variable {l r n a d k p : ℕ} (S : Data l r n a d k p) (key : Key (n:=n) (a:=a))
theorem mappedFlat {α β γ : Type} (xs : List α) (f : α→β) (g : β→List γ) :
    (xs.map f).flatMap g=xs.flatMap (fun x=>g (f x)) := List.flatMap_map f g xs
theorem mappedLength {α β : Type} (xs : List α) (f : α→β) : (xs.map f).length=xs.length := List.length_map _

abbrev coeff := TapeCodec.block d k (p+1)
abbrev rowIds := (List.finRange (portsIn S.L.rowSide S.B.target).card).filter (fun j=>decide (S.L.rowPacket S.B.target j=key))
abbrev parent (j : Fin (portsIn S.L.rowSide S.B.target).card) := groupedPosition S.L.rowSide ⟨S.B.target,j⟩

theorem rowIndices :
    WordSelection.indices n (keepRow (S.env key))=(rowIds S key).map (fun j=>(S.parent j).val) := by
  let pred := fun j=>decide (LayoutView.keyAt S.B.tape j=PlacementDigits.keyNumber key)
  have choose (j : ℕ) : keepRow (S.env key) j=(S.B.leftPred j && pred j) := by
    obtain ⟨_,_,_,h₁,h₂,_,_,h₃,h₄,_⟩ := S.fields key
    rw [keepRow,inGroup,h₁,h₂,h₃,h₄]; rfl
  have chosen := FilteredPorts.ordered (portsIn S.L.rowSide S.B.target) S.B.leftPred (fun j=>by
    have h : S.B.leftPred j.val=true ↔ S.L.rowSide j=S.B.target := (S.B.sidePred j).1
    simpa [portsIn] using h)
  have base : (List.finRange (portsIn S.L.rowSide S.B.target).card).map (fun j=>(S.parent j).val)=WordSelection.indices n S.B.leftPred := chosen
  have next (js : List ℕ) : js.filter (keepRow (S.env key))=(js.filter S.B.leftPred).filter pred := by
    induction js with
    | nil => rfl
    | cons j js ih => rw [List.filter_cons,List.filter_cons,choose]; cases h : S.B.leftPred j <;> cases h' : pred j <;> simp [h,h',ih]
  change (List.range n).filter _=_
  rw [next,show (List.range n).filter S.B.leftPred=WordSelection.indices n S.B.leftPred from rfl,←base,List.filter_map]
  apply congrArg (List.map (fun j=>(S.parent j).val))
  apply List.filter_congr; intro j _
  change decide (LayoutView.keyAt S.B.tape (S.parent j).val=PlacementDigits.keyNumber key)=decide (S.L.rowPacket S.B.target j=key)
  have addr := (LayoutView.locations S.B.colors S.B.place (S.parent j)).1
  change LayoutView.keyAt S.B.tape (S.parent j).val=_ at addr
  simp only [addr,PacketWeights.keyEq]; rfl

theorem formBytes (weight : ℕ→List Bool) (actual : Fin n→SampleBlock d k (p+1))
    (same : ∀j : Fin n,weight j.val=(coeff (d:=d) (k:=k) (p:=p)).write (actual j)) :
    form (S.env key) weight=((coeff (d:=d) (k:=k) (p:=p)).form).write (S.L.portForm S.ops S.B.target key actual) := by
  obtain ⟨_,_,_,_,_,_,n',_,_,_⟩ := S.fields key
  unfold form TileLayout.portForm TapeCodec.form TapeCodec.list
  simp only [n',List.length_map,List.length_finRange,List.flatMap_map]
  apply congrArg (TapeCodec.natural.write n ++ ·)
  rw [show List.range n=(List.finRange n).map Fin.val by simp,List.flatMap_map]
  apply List.flatMap_congr; intro j _
  change pairAt (S.env key) j.val (weight j.val)=(TapeCodec.natural.pair coeff).write (if h : S.L.colSide j=S.B.target then _ else _)
  have side := S.side key true j
  change inGroup true (S.env key) j.val=true ↔ S.L.colSide j=S.B.target at side
  by_cases hit : S.L.colSide j=S.B.target
  · rw [pairAt,if_pos (side.mpr hit),dif_pos hit,S.address,PacketPortMachine.column,same]
    rfl
  · rw [pairAt,if_neg (fun h=>hit (side.mp h)),dif_neg hit,S.zeroExact]; rfl

theorem targetBytes :
    (modes false (S.env key)).flatMap (fun v=>TapeCodec.natural.write (exponent (S.env key) v))=
      (TapeCodec.natural.vector _).write (S.table key).target := by
  rw [S.indices]; unfold table TileLayout.storePacket TapeCodec.vector
  simp only [Vector.toList_ofFn,List.ofFn_eq_map,List.flatMap_map]
  try rw [mappedFlat (List.finRange _) (S.index key false) _]
  apply List.flatMap_congr; intro j _
  apply congrArg TapeCodec.natural.write
  rw [S.digitAt]
  change _=(S.digit (S.L.address S.B.target (S.ins key j).val.1 (S.ins key j).val.2)).val
  rw [S.inAddress] <;> rfl

theorem rowBytes (sound : TowerFunction.Sound) (odd : PacketWeights.Integral a) (j : Fin (portsIn S.L.rowSide S.B.target).card) :
    row (S.env key) (S.parent j).val=
      (TapeCodec.row coeff _).write (S.L.storeRow S.ops S.W S.Q S.B.target key (S.ins key) j) := by
  unfold row TapeCodec.row TapeCodec.contramap TapeCodec.pair
  change _=TapeCodec.natural.write (S.L.selectorIndex S.B.target key j)++
    (((coeff (d:=d) (k:=k) (p:=p)).form).write (S.L.portForm S.ops S.B.target key (S.W (S.parent j)))++
    (coeff.vector _).write (Vector.ofFn _))
  have pos : addr false (S.env key) (S.parent j).val=S.L.selectorIndex S.B.target key j :=
    (S.address key false _).trans (PacketPortMachine.selector S.B key j)
  rw [pos,S.formBytes key _ _ (S.matrixExact key sound odd (S.parent j)),S.indices]
  apply congrArg (fun x=>TapeCodec.natural.write (S.L.selectorIndex S.B.target key j)++
    ((coeff.form.write (S.L.portForm S.ops S.B.target key (S.W (S.parent j))))++x))
  simp only [TapeCodec.vector,Vector.toList_ofFn,List.ofFn_eq_map,List.flatMap_map]
  try rw [mappedFlat (List.finRange _) (S.index key false) _]
  apply List.flatMap_congr; intro m _
  exact S.crossingExact key sound odd (S.parent j) m

theorem sourceBytes (j : Fin (localOrder S.L true (p+1) S.B.target key).size) :
    source (S.env key) (S.index key true j)=(TapeCodec.natural.pair coeff.form).write
      (S.L.storeSource S.ops (fun v=>S.scalar (v:ZMod (2^(p+1)))) S.B.target key S.β (S.outs key j)) := by
  unfold source TileLayout.storeSource TapeCodec.pair
  apply congrArg₂ List.append
  · apply congrArg TapeCodec.natural.write
    rw [S.digitAt]
    change _=(S.digit (S.L.address (S.outs key j).val.1 S.B.target (S.outs key j).val.2)).val
    rw [S.outAddress] <;> rfl
  · apply S.formBytes
    exact S.momentExact key j

theorem bytes (sound : TowerFunction.Sound) (odd : PacketWeights.Integral a) (l₀ r₀ : ℕ) :
    contents (S.env key)=(S.record key l₀ r₀).write := by
  let u := S.env key
  let ins := localOrder S.L false (p+1) S.B.target key
  let outs := localOrder S.L true (p+1) S.B.target key
  have inSize : (modes false u).length=ins.size := by rw [S.indices,mappedLength (List.finRange _) (S.index key false),List.length_finRange]
  have outSize : (modes true u).length=outs.size := by rw [S.indices,List.length_map,List.length_finRange]
  have rowSize : (WordSelection.indices (edges u) (keepRow u)).length=(rowIds S key).length := by rw [(S.fields key).2.2.2.2.2.2.1,S.rowIndices,List.length_map]
  have rows : (WordSelection.indices (edges u) (keepRow u)).flatMap (row u)=
      ((S.table key).rows).flatMap (TapeCodec.row coeff ins.size).write := by
    rw [(S.fields key).2.2.2.2.2.2.1,S.rowIndices,List.flatMap_map]
    change _=((rowIds S key).map _).flatMap _
    rw [List.flatMap_map]; apply List.flatMap_congr; intro j _; exact S.rowBytes key sound odd j
  have sources : (modes true u).flatMap (source u)=((S.table key).sources).flatMap (TapeCodec.natural.pair coeff.form).write := by
    rw [S.indices,mappedFlat (List.finRange _) (S.index key true) _]
    change _=((List.finRange outs.size).map _).flatMap _
    rw [List.flatMap_map]; apply List.flatMap_congr; intro j _; exact S.sourceBytes key j
  change [true]++(TapeCodec.natural.write (prec u)++(TapeCodec.natural.write (modes false u).length++
    ((modes false u).flatMap (fun j=>TapeCodec.natural.write (exponent u j))++
    ((TapeCodec.natural.write (WordSelection.indices (edges u) (keepRow u)).length++(WordSelection.indices (edges u) (keepRow u)).flatMap (row u))++
    (TapeCodec.natural.write (modes true u).length++(modes true u).flatMap (source u))))))=_
  rw [(S.fields key).1,inSize,outSize,rowSize,rows,sources,S.targetBytes]
  have lr : (S.table key).rows.length=(rowIds S key).length := List.length_map _
  have ls : (S.table key).sources.length=outs.size := by change ((List.finRange outs.size).map _).length=_; simp
  change _=true::(TapeCodec.natural.write (p+1)++(TapeCodec.natural.write ins.size++
    ((TapeCodec.natural.vector ins.size).write (S.table key).target++
    ((TapeCodec.natural.write (S.table key).rows.length++(S.table key).rows.flatMap (TapeCodec.row coeff ins.size).write)++
    (TapeCodec.natural.write (S.table key).sources.length++(S.table key).sources.flatMap (TapeCodec.natural.pair coeff.form).write)))))
  rw [lr,ls]; rfl

end Ssc.D1.PacketBirth.Data


