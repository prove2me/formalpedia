-- Prove2me | Definitions.hex_dd.hex_dd.Def_SscChildGeometry
-- name    : SscChildGeometry
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:18:16.614253+00:00
-- url     : https://prove2.me/theorems/dddd2d83-a7c9-5049-9725-af65eb1096d3
-- title:
--   Correspondence of computed and mathematical child addresses
-- statement:
--   Relates the physical grouping predicates, edge counts, new numbers and packet membership to the formal tile layout.

import Definitions.hex_a7.hex_09.Def_SscChildFrame

namespace Ssc.D1.ChildGeometry

open WordCode WordFunction WordSelection WordRecords ChildMembership ChildFrame PortDirectory EndpointMachine LayoutView

structure Group (l r e a : ℕ) where
  colors : Coloring l r (64^a)
  place : Fin e→(Fin (packetCopies e a)×Labels a 64)×Fin (2^a)
  coord : Fin a
  target : Fin 64

namespace Group

variable {l r e a : ℕ} (B : Group l r e a)

abbrev Key := Fin (packetCopies e a)×Labels a 64
def layout : TileLayout (Key (e:=e) (a:=a)) e a 64 := ⟨B.place,fun k=>k.2 B.coord,B.coord⟩
def tape := stored B.colors B.place
def leftColors (v : Fin l) := finFunctionFinEquiv.symm (B.colors.1 v) B.coord
def rightColors (v : Fin r) := finFunctionFinEquiv.symm (B.colors.2 v) B.coord
def leftPred := belongs false B.tape a B.coord.val B.target.val
def rightPred := belongs true B.tape a B.coord.val B.target.val

theorem sidePred (j : Fin e) :
    (B.leftPred j.val=true ↔ B.layout.rowSide j=B.target) ∧ (B.rightPred j.val=true ↔ B.layout.colSide j=B.target) := by
  have pair := sidesOf B.colors B.place B.coord j
  change (decide (wireGroup false B.tape a B.coord.val j.val=B.target.val)=true ↔ _) ∧
    (decide (wireGroup true B.tape a B.coord.val j.val=B.target.val)=true ↔ _)
  rw [show wireGroup false B.tape a B.coord.val j.val=(B.layout.rowSide j).val from pair.1,
    show wireGroup true B.tape a B.coord.val j.val=(B.layout.colSide j).val from pair.2]
  simp only [decide_eq_true_eq,Fin.val_inj,and_self]

theorem vertexPred :
    (∀j : Fin l,selected false B.tape B.coord.val B.target.val j.val=true ↔ B.leftColors j=B.target) ∧
    (∀j : Fin r,selected true B.tape B.coord.val B.target.val j.val=true ↔ B.rightColors j=B.target) := by
  obtain ⟨x,y⟩ := labelsOf B.colors B.place B.coord
  constructor
  · intro j; unfold selected; rw [decide_eq_true_eq,show vertexGroup false B.tape B.coord.val j.val=(B.leftColors j).val from x j,Fin.val_inj]
  · intro j; unfold selected; rw [decide_eq_true_eq,show vertexGroup true B.tape B.coord.val j.val=(B.rightColors j).val from y j,Fin.val_inj]

theorem edgeCount : childCount B.tape a B.coord.val B.target.val e=B.layout.edgeCount B.target := by
  have L := FilteredPorts.count (portsIn B.layout.rowSide B.target) B.leftPred (fun i=>by simpa [portsIn] using (B.sidePred i).1)
  have R := FilteredPorts.count (portsIn B.layout.colSide B.target) B.rightPred (fun i=>by simpa [portsIn] using (B.sidePred i).2)
  exact congrArg₂ Nat.add L R

theorem rowId (j : Fin e) (ok : B.layout.rowSide j=B.target) :
    childId false B.tape a B.coord.val B.target.val e j.val=((B.layout.numberedPorts B.target).symm (.inl ⟨j,ok⟩)).val :=
  (FilteredPorts.leftIndex B.layout B.target B.leftPred (fun i=>(B.sidePred i).1) j ok).symm

theorem colId (j : Fin e) (ok : B.layout.colSide j=B.target) :
    childId true B.tape a B.coord.val B.target.val e j.val=((B.layout.numberedPorts B.target).symm (.inr ⟨j,ok⟩)).val :=
  (FilteredPorts.rightIndex B.layout B.target B.leftPred B.rightPred (fun i=>(B.sidePred i).1) (fun i=>(B.sidePred i).2) j ok).symm

def originalEdge (j : Fin (B.layout.edgeCount B.target)) : Fin e :=
  Sum.elim Subtype.val Subtype.val (B.layout.numberedPorts B.target j)

theorem parentEq (j : Fin (B.layout.edgeCount B.target)) :
    parent B.tape a B.coord.val B.target.val e j.val=(B.originalEdge j).val := by
  have h := ChildMembership.source B.layout B.target B.leftPred B.rightPred (fun i=>(B.sidePred i).1) (fun i=>(B.sidePred i).2) j
  refine h.trans ?_
  unfold originalEdge
  cases B.layout.numberedPorts B.target j <;> rfl

theorem childKey (j : Fin (B.layout.edgeCount B.target)) :
    (B.layout.childSlot B.target j).1=(B.place (B.originalEdge j)).1 := by
  unfold TileLayout.childSlot originalEdge
  cases B.layout.numberedPorts B.target j <;> rfl

theorem packetPred (key : Key (e:=e) (a:=a)) (j : Fin (B.layout.edgeCount B.target)) :
    inPacket B.tape a B.coord.val B.target.val e (PlacementDigits.keyNumber key) j.val=true ↔
      (B.layout.childSlot B.target j).1=key := by
  unfold inPacket
  rw [decide_eq_true_eq,B.parentEq,B.childKey]
  have stored := (locations B.colors B.place (B.originalEdge j)).1
  change keyAt B.tape (B.originalEdge j).val=_ at stored
  rw [stored]
  exact ⟨fun eq=>(NetworkOrder.keys (packetCopies e a) a 64).decode.symm.injective (Fin.ext eq),congrArg PlacementDigits.keyNumber⟩

end Group
end Ssc.D1.ChildGeometry


