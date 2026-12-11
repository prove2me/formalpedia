-- Prove2me | Definitions.hex_a4.hex_12.Def_DynApproxIdx_Main_NativeRunQuerySidePackets
-- name    : DynApproxIdx_Main_NativeRunQuerySidePackets
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T23:22:31.933028+00:00
-- url     : https://prove2.me/theorems/a412889e-261b-5a0f-8ed7-dcd8c6b31b17
-- title:
--   Sample query symbols and restore the parser state
-- statement:
--   A native fragment samples the emitted symbols with mixed permanent and temporary side caches, preserves its heap frame, and restores the actual parser registers.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_96.hex_a0.Def_DynApproxIdx_Main_NativeQuerySideControl
import Definitions.hex_15.hex_7d.Def_DynApproxIdx_Main_NativeSideVisitComposition

namespace DynApproxIdx.Main.NativeRunQuerySidePackets
open DynBrooks RangeTree.RAM
open TemporarySideJournal NativeLazyParseSide NativeAllQuerySides
open NativeQuerySideControl (saved request prepare finish)
open NativeNumericFormation (wordsAt)

def values (p : Planes) (cursor work top : ℕ) := [p.persistentSide,p.persistentFlag,p.querySide,p.queryFlag,cursor,work,top]
def sampleAt (pc : ℕ) := pc+prepare.emit.size
def restoreAt (pc : ℕ) := NativePermanentSidePackets.endAt (sampleAt pc)
def endAt (pc : ℕ) := restoreAt pc+finish.emit.size
def code (pc : ℕ) : Program :=
  prepare.emit.code pc ++ NativePermanentSidePackets.code (sampleAt pc) ++ finish.emit.code (restoreAt pc)
def budget (n : ℕ) := (prepare.emit.size+2)*14+NativePermanentSidePackets.budget n+(finish.emit.size+2)*5

structure Placed (P : Program) (pc : ℕ) : Prop where
  pre : At P pc (prepare.emit.code pc)
  sample : At P (sampleAt pc) (NativePermanentSidePackets.code (sampleAt pc))
  resume : At P (restoreAt pc) (finish.emit.code (restoreAt pc))

structure Ready {w : ℕ} (σ frame N base src cursor work top : ℕ) (ids : List ℕ) (p : Planes) (perm temp : Cache)
    (c : Config w) : Prop where
  runway : 128 ≤ frame ∧ frame+17< cap σ ∧ (c.mem 63).toNat=frame
  frameAt : wordsAt (observe c).mem (frame+10) (values p cursor work top)
  registers : ∀j∈saved.map (observe c).mem++values p cursor work top,j< cap σ
  widths : 8*(prepare.degree+1)*Nat.clog 2 (σ+3)≤ w ∧ 8*(finish.degree+1)*Nat.clog 2 (σ+3)≤ w
  lower : 128 ≤ top ∧ 128 ≤ work ∧ 128 ≤ cursor
  separation : cursor+3*ids.length≤ frame ∧ work+N≤ frame ∧ top+2*ids.length≤ frame ∧
    p.persistentSide+N≤ frame ∧ p.persistentFlag+N≤ frame ∧ p.querySide+N≤ frame ∧ p.queryFlag+N≤ frame
  input : ∀d : Config w, (d.mem 63).toNat=frame →
    request.map (observe d).mem=values p cursor work top →
    (d.mem 30).toNat=(c.mem 61).toNat → (d.mem 29).toNat=(c.mem 59).toNat → (d.mem 57).toNat=cursor →
    (∀j,128 ≤ j → (j < frame+6 ∨ frame+10≤ j) → d.mem j=c.mem j) →
    NativeEmittedQuerySides.Arg σ N base src cursor work top ids p perm temp d

def Spec : Prop :=
  ∀ (σ w frame N base src cursor work top pc : ℕ) (ids : List ℕ) (p : Planes) (perm temp : Cache)
    (P : Program) (ω : ℕ → BitVec w) (c : Config w),Ready σ frame N base src cursor work top ids p perm temp c →
      c.pc=pc → At P pc (code pc) →
      let trace:=visit p perm ω ids temp c.coinPos
      ∃ (cost : ℕ),cost≤ budget ids.length ∧ let d:=run P ω c cost
        d.pc=endAt pc ∧ d.coinPos=trace.coins ∧ (d.mem 63).toNat=frame ∧
        cached d.mem p.persistentSide p.persistentFlag N perm ∧ cached d.mem p.querySide p.queryFlag N trace.cache ∧
        (∀i∈ids,∃b,(perm i).or (trace.cache i)=some b ∧ d.mem (work+i)=word b) ∧
        (d.mem (frame+16)).toNat=top+trace.log.length ∧ logAt top trace.log (observe d).mem ∧
        saved.map (observe d).mem=saved.map (observe c).mem ∧ d.input=c.input ∧ d.output=c.output ∧
        (∀j,128 ≤ j → (j < cursor ∨ cursor+3*ids.length ≤ j) → (∀i∈ids,j≠work+i) →
          (j < top ∨ top+trace.log.length ≤ j) → j∉trace.log →
          (j < frame+6 ∨ frame+10 ≤ j) → j≠frame+16 → d.mem j=c.mem j) ∧
        (∀j< cost,¬IsCompleted P (run P ω c j)) ∧ ∀j≤ cost,usedCells (run P ω c j)≤ usedCells c+cost
end DynApproxIdx.Main.NativeRunQuerySidePackets


