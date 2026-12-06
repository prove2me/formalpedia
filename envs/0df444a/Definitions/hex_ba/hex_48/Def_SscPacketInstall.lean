-- Prove2me | Definitions.hex_ba.hex_48.Def_SscPacketInstall
-- name    : SscPacketInstall
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:11:12.046064+00:00
-- url     : https://prove2.me/theorems/ba48134c-762a-5ac5-9929-6a1eb92df4c2
-- title:
--   Configure arithmetic from the packet header
-- statement:
--   Install every required packed ring parameter and the current output precision from the source registers.

import Definitions.hex_20.hex_9c.Def_SscPacketHead
import Definitions.hex_c0.hex_7e.Def_SscPacketConvert
import Definitions.hex_df.hex_86.Def_SscCoefficientWires

namespace Ssc.D1.PacketInstall

open WordCode WordCode.Block WordCode.Resources PacketTerm PacketCallback CoefficientProgram WordPlan

abbrev Size := PacketConvert.Size+32
def callee : Fin PacketConvert.Size ↪ Fin Size := Fin.castAddEmb 32
def caller : Fin 32 ↪ Fin Size := Fin.natAddEmb PacketConvert.Size
def kernelPort := (((internal 139).trans (core 139)).trans (bank 139)).trans PacketConvert.sub

def routes : List (Fin PacketConvert.Size × Fin 32) := Wiring.embed kernelPort PacketHead.word CoefficientWires.table++[
  (PacketConvert.io 0,0),(PacketConvert.io 1,2),(PacketConvert.io 2,PacketHead.word 8),
  (PacketConvert.io 3,PacketHead.word 8),(PacketConvert.io 8,PacketHead.word 10),(PacketConvert.io 10,4),
  (PacketConvert.slots 1,PacketHead.word 3),(PacketConvert.slots 2,10),(PacketConvert.slots 4,PacketHead.word 11)]

def install := Wiring.program callee caller routes
def prepare := seq (Allocation.place caller PacketHead.prepare) install

theorem poly : Poly prepare := poly_seq (Allocation.polynomial caller PacketHead.poly) (Wiring.poly _ _ _)

theorem disjoint (i : Fin PacketConvert.Size) (j : Fin 32) : callee i≠caller j := by
  intro h; have t := congrArg Fin.val h; change i.val=PacketConvert.Size+j.val at t; have := i.isLt; omega

theorem assigned (s : Store Size) {i : Fin PacketConvert.Size} {j : Fin 32} (h : Wiring.lookup i routes=some j) :
    install.proc.result s (callee i)=s (caller j) := Wiring.routed callee caller disjoint routes s h

structure Installed {d k p m : ℕ} (word : Fin (d+1)→Bool) (q : ℕ) (bits payload : List Bool) (s : Store Size) : Prop where
  environment : PacketTerm.Frame (w:=(k+1)*((d+1)*(p+1))) (m:=m) CoefficientMachine.tower
    (CoefficientMachine.parameters d k (p+1) (RingCode.bitVector word))
    (RingCode.tower (t:=k) (p+1) (RingCode.bitVector word)) (TapeCodec.block d k (p+1))
    (RingCode.towerScalar (t:=k) (p:=p+1) (RingCode.bitVector word) 1) bits
    ((s ∘ callee ∘ PacketConvert.sub) ∘ bank 139)
  stream : s (callee (PacketConvert.io 0))=payload
  old : (s (callee (PacketConvert.slots 1))).length=p+1
  current : (s (callee (PacketConvert.slots 2))).length=q
  cells : (s (callee (PacketConvert.slots 4))).length=(k+1)*(d+1)

theorem ready {d k p m q : ℕ} (word : Fin (d+1)→Bool) (bits payload : List Bool) (s : Store Size)
    (h : PacketHead.Header (List.ofFn word) bits payload (p+1) m q (k+1) (s ∘ caller)) :
    Installed (k:=k) (p:=p) (m:=m) word q bits payload (install.proc.result s) := by
  let t := install.proc.result s
  let low := RingCode.bitVector (p:=p+1) word
  let w := (k+1)*((d+1)*(p+1))
  let r := s ∘ caller ∘ PacketHead.word
  have prec : r 3=TowerWords.mask (p+1) := h.config.precision
  have zero : r 8=TowerWords.mask w := by simpa only [r,w,Function.comp_apply,List.length_ofFn] using h.config.zero
  have one : r 10=TowerWords.unitWord w := by simpa only [r,w,Function.comp_apply,List.length_ofFn] using h.config.unit
  have cnt : r 11=TowerWords.mask ((k+1)*(d+1)) := by simpa only [r,w,Function.comp_apply,List.length_ofFn] using h.config.count
  have wire (i : Fin PacketConvert.Size) (j : Fin 32) (a : Wiring.lookup i routes=some j) :
      t (callee i)=s (caller j) := assigned s a
  have copy (i : Fin PacketConvert.Size) (j : Fin 12) (a : Wiring.lookup i routes=some (PacketHead.word j)) :
      t (callee i)=r j := wire i _ a
  have z : r 8=(TapeCodec.block d k (p+1)).write (RingCode.tower (t:=k) (p+1) low).zero :=
    zero.trans (TowerWords.blockZero low).symm
  have u : r 10=(TapeCodec.block d k (p+1)).write (RingCode.towerScalar low 1) := one.trans (TowerWords.blockUnit low).symm
  have conf (i : Fin 139) (hi : i∈CoefficientMachine.tower.settings) :
      t (callee (kernelPort i))=CoefficientMachine.parameters d k (p+1) low i :=
    CoefficientWires.correct word r (fun j=>t (callee (kernelPort j))) h.config
      (fun i j hw=>copy (kernelPort i) j (Wiring.found kernelPort PacketHead.word CoefficientWires.table _ hw)) i hi
  have width : (t (callee (PacketConvert.io 2))).length=w := by rw [copy _ 8 (by rfl),zero,List.length_replicate]
  have modes : (t (callee (PacketConvert.io 10))).length=m := by
    rw [wire _ 4 (by rfl),show s (caller 4)=List.replicate m true from h.modes,List.length_replicate]
  have old : (t (callee (PacketConvert.slots 1))).length=p+1 := by rw [copy _ 3 (by rfl),prec,List.length_replicate]
  have cells : (t (callee (PacketConvert.slots 4))).length=(k+1)*(d+1) := by rw [copy _ 11 (by rfl),cnt,List.length_replicate]
  exact ⟨⟨conf,(wire _ 2 (by rfl)).trans h.arguments,width,(copy _ 8 (by rfl)).trans z,(copy _ 10 (by rfl)).trans u,modes⟩,
    (wire _ 0 (by rfl)).trans h.cursor,old,(congrArg List.length (wire _ 10 (by rfl))).trans h.nextWidth,cells⟩

end Ssc.D1.PacketInstall


