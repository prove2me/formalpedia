-- Prove2me | Definitions.hex_8c.hex_59.Def_DynApproxIdx_Main_NativeRotationArenas
-- name    : DynApproxIdx_Main_NativeRotationArenas
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T19:56:32.659929+00:00
-- url     : https://prove2.me/theorems/8c5992e0-df0b-504b-aab4-e8f5ed465242
-- title:
--   Persisting physical arrays, source banks and supervisor state through rotation
-- statement:
--   The persistent boundary records all five real buffer addresses, the complete seed for the next snapshot, and exact arrays after exchanging the old and new roles. The other sparse banks are framed, the new empty background bank is safe to reuse, the measured occupancy of the retired source determines its sweep quota, and only the stated low registers and two marked-program-counter intervals may change.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Physical phase-boundary invariant for asynchronous FIFO replay.

import Definitions.hex_1f.hex_da.Def_DynApproxIdx_Main_NativeSnapshotArenas
import Definitions.hex_41.hex_08.Def_DynApproxIdx_Main_PhaseLaunchImage

namespace DynApproxIdx.Main.NativeFIFO.SnapshotArenas
open DynBrooks

/-- The five supervisor words locating the four role-swapped areas and the
common temporary array. -/
def Pointers {w : ℕ} (a : Layout) (f : ℕ→BitVec w) : Prop:=
  f Reg.oldText=BitVec.ofNat w a.previous ∧ f Reg.nextText=BitVec.ofNat w a.result ∧
  f Reg.frozenLog=BitVec.ofNat w a.frozen ∧ f Reg.openLog=BitVec.ofNat w a.active ∧ f Reg.treeScratch=BitVec.ofNat w a.scratch

/-- Scratch and control registers that phase launch is permitted to change.
High addresses are separately framed around the two source-PC mark ranges. -/
def changedAtRotation : List ℕ:=[20,24,25,27,64,65,90,91,92,93,95,96,97,98,99,100,102,103,104,105,106,107,110,111,112,113]

/-- The actual new-phase image, including a measured retired bank, preserved
live and free-source storage and a full persistent worker seed. -/
def RotationState {w : ℕ} (R : Program) (a : Layout) (T : List ℕ) (edits : List Op) (scale : ℕ) (bg ret : Fin 3)
    (u d : BankConfig w) : Prop:=
  let x:=workerView d 0;let n:=(edits.foldl (fun t o=>o.apply t) T).length;let m:=(bankKeys u ret.val).card
  let next:=a.rotate
  Pointers next d.cpu.mem ∧ Seed next x T edits ∧ Frozen next x T edits ∧ EditArray x next.active next.size n [] ∧ Confined next x ∧
  (∀ b≠snapshotBank,∀ i,d.cells (b,i)=u.cells (b,i)) ∧ (∀ i≥31,d.cells (snapshotBank,i)=u.cells (snapshotBank,i)) ∧
  (∀ b≠snapshotBank,bankKeys d b=bankKeys u b) ∧ (bankKeys d ret.val).card=m ∧
  (∀ i,d.cells (bg.val,i)=0) ∧ (bankKeys d bg.val).card=0 ∧
  SourcePCMarks d (workerMarks R) seededSnapshot.length 0 ∧ SourcePCMarks d (sourceMarks R bg) R.length 0 ∧
  (∀ r<128,r∉changedAtRotation → d.cpu.mem r=u.cpu.mem r) ∧
  (∀ r≥128,¬inSpan (workerMarks R) seededSnapshot.length r → ¬inSpan (sourceMarks R bg) R.length r → d.cpu.mem r=u.cpu.mem r) ∧
  d.cpu.mem Reg.frozenCount=BitVec.ofNat w edits.length ∧ d.cpu.mem Reg.openCount=0 ∧
  d.cpu.mem Reg.workQuota=BitVec.ofNat w (131072*(1+Nat.clog 2 scale)) ∧ d.cpu.mem Reg.sweepQuota=BitVec.ofNat w (sweepQuota m (phaseLength scale)) ∧
  d.cpu.mem Reg.baseLength=BitVec.ofNat w n ∧ d.cpu.mem Reg.snapCursor=0 ∧ d.cpu.mem Reg.snapLimit=BitVec.ofNat w (2*scale-n) ∧
  d.cpu.mem Reg.head=0 ∧ d.cpu.mem Reg.tail=0 ∧ d.cpu.mem Reg.workReady=0 ∧ d.cpu.mem Reg.initReady=0 ∧ d.cpu.mem Reg.rawLeft=0 ∧
  d.cpu.mem Reg.bgTag=u.cpu.mem Reg.k ∧ d.cpu.mem Reg.bgPos=BitVec.ofNat w scale ∧ d.cpu.mem Reg.bgLetter=0 ∧ d.cpu.mem Reg.bgPending=2

end DynApproxIdx.Main.NativeFIFO.SnapshotArenas


