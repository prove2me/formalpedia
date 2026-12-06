-- Prove2me | Definitions.hex_3a.hex_3a.Def_SscLeafInstall
-- name    : SscLeafInstall
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:17:25.703931+00:00
-- url     : https://prove2.me/theorems/3a3aca04-a8d9-50d3-b8c1-b835a80072c3
-- title:
--   Leaf arithmetic configuration
-- statement:
--   Initialize the coefficient kernel, zero, one and binary assignment counter on the work tape.

import Definitions.hex_6a.hex_39.Def_SscLeafFields
import Definitions.hex_67.hex_2e.Def_SscLeafContext
import Definitions.hex_df.hex_86.Def_SscCoefficientWires

namespace Ssc.D1.LeafInstall

open WordCode WordCode.Block WordCode.Resources LeafProduct LeafSumMachine WordPlan CoefficientProgram

set_option maxRecDepth 4096
attribute [local irreducible] CoefficientMachine.tower LeafFields.prepare

abbrev Size := LeafProduct.Size+32
def inner : Fin LeafProduct.Size ↪ Fin Size := Fin.castAddEmb 32
def outer : Fin 32 ↪ Fin Size := Fin.natAddEmb LeafProduct.Size
def kernelPort := (internal 139).trans arithmetic

def wires : List (Fin LeafProduct.Size×Fin 32) := Wiring.embed kernelPort LeafFields.view CoefficientWires.table++[
  (data 2,30),(data 3,8),(data 4,9),(data 5,10),(data 6,11),(data 8,LeafFields.view 7),
  (extra 1,0),(extra 2,2),(extra 3,4),(reg 3,LeafFields.view 10),(reg 4,LeafFields.view 8)]

def install := Wiring.program inner outer wires
def prepare := seq (Allocation.place outer LeafFields.prepare) install

theorem poly : Poly prepare := poly_seq (Allocation.polynomial outer LeafFields.poly) (Wiring.poly _ _ _)

theorem separate (i : Fin LeafProduct.Size) (j : Fin 32) : inner i≠outer j := by
  intro e; have t := congrArg Fin.val e; change i.val=LeafProduct.Size+j.val at t; have := i.isLt; omega

theorem ready {n d k} (q : ℕ) (I : D1.Input) (w : Fin (d+1)→Bool)
    (rows : List (Row n I.left I.right d k)) (tail : List Bool) (l r : ℕ) (s : Store Size) (num : rows.length=l+r)
    (input : s (outer 0)=TapeCodec.natural.write n++(TapeCodec.natural.write l++(TapeCodec.natural.write r++tape rows tail)))
    (net : s (outer 30)=NativeStack.bodyBits (encode I)) (modulus : s (outer 8)=List.ofFn w) (order : (s (outer 9)).length=k+1)
    (precision : (s (outer 10)).length=q+1) (original : (s (outer 11)).length=I.prec) :
    let a := prepare.proc.result s ∘ inner
    Header I w (q+1) rows tail a ∧ a (reg 4)=(TapeCodec.block d k (q+1)).write (RingCode.tower (t:=k) (q+1) (RingCode.bitVector w)).zero ∧
    a (extra 3)=List.replicate n false := by
  let src := s ∘ outer
  let h := LeafFields.prepare.proc.result src
  let b := (Allocation.place outer LeafFields.prepare).proc.result s
  let a := install.proc.result b ∘ inner
  let v := h ∘ LeafFields.view
  let low := RingCode.bitVector (p:=q+1) w
  have fields := LeafFields.run n l r (tape rows tail) src input
  change src 8=List.ofFn w at modulus
  change (src 10).length=q+1 at precision
  change (src 9).length=k+1 at order
  rw [modulus,precision,order] at fields
  have wire (i : Fin LeafProduct.Size) (j : Fin 32) (pin : Wiring.lookup i wires=some j) : a i=h j :=
    (Wiring.routed inner outer separate wires b pin).trans (Allocation.atPort outer s h j)
  have old (j : Fin 32) (lo : ¬∃i,PacketHead.first i=j) (hi : ¬∃i,PacketHead.words i=j) : h j=src j := LeafFields.saved src j lo hi
  have cfg : Config (CoefficientMachine.parameters d k (q+1) low) a :=
    CoefficientWires.correct w v (a ∘ arithmetic ∘ internal 139) fields.tower
      (fun i j hw=>wire (kernelPort i) (LeafFields.view j) (Wiring.found kernelPort LeafFields.view CoefficientWires.table _ hw))
  have row : v 7=TowerWords.mask ((d+1)*(q+1)) := by simpa only [v,List.length_ofFn] using fields.tower.row
  have unit : v 10=TowerWords.unitWord ((k+1)*((d+1)*(q+1))) := by simpa only [v,List.length_ofFn] using fields.tower.unit
  have zero : v 8=TowerWords.mask ((k+1)*((d+1)*(q+1))) := by simpa only [v,List.length_ofFn] using fields.tower.zero
  have width : (a (data 8)).length=(d+1)*(q+1) :=
    (congrArg List.length ((wire _ (LeafFields.view 7) rfl).trans row)).trans (by simp [TowerWords.mask])
  have cnt : (a (extra 2)).length=rows.length :=
    (congrArg List.length ((wire _ 2 rfl).trans fields.countWord)).trans (by simp [num])
  have one : a (reg 3)=(TapeCodec.block d k (q+1)).write (RingCode.towerScalar low 1) :=
    (wire _ (LeafFields.view 10) rfl).trans (unit.trans (TowerWords.blockUnit low).symm)
  have z : a (reg 4)=(TapeCodec.block d k (q+1)).write (RingCode.tower (t:=k) (q+1) low).zero :=
    (wire _ (LeafFields.view 8) rfl).trans (zero.trans (TowerWords.blockZero low).symm)
  change Header I w (q+1) rows tail a ∧ _ ∧ _
  exact ⟨⟨(wire _ 30 rfl).trans ((old 30 (by decide) (by decide)).trans net),
    (wire _ 8 rfl).trans ((old 8 (by decide) (by decide)).trans modulus),
    (congrArg List.length ((wire _ 9 rfl).trans (old 9 (by decide) (by decide)))).trans order,
    (congrArg List.length ((wire _ 10 rfl).trans (old 10 (by decide) (by decide)))).trans precision,
    (congrArg List.length ((wire _ 11 rfl).trans (old 11 (by decide) (by decide)))).trans original,
    width,(wire _ 0 rfl).trans fields.stream,cnt,one,cfg⟩,z,(wire _ 4 rfl).trans fields.start⟩

end Ssc.D1.LeafInstall


