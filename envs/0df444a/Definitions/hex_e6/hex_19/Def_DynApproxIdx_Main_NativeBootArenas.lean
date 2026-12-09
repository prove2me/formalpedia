-- Prove2me | Definitions.hex_e6.hex_19.Def_DynApproxIdx_Main_NativeBootArenas
-- name    : DynApproxIdx_Main_NativeBootArenas
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T19:50:04.093727+00:00
-- url     : https://prove2.me/theorems/e6194b7e-d607-5a9d-96c6-7bdd760f4d2a
-- title:
--   Physical initial snapshot, retired banks, and complete scheduler controls
-- statement:
--   At the first external blocking read, the two text buffers, both logs and all five physical arena headers describe the empty initial phase. The worker starts at its first instruction with the ten correct seed words and the prescribed time budget, and the empty retired bank has unit sweep quota. The queued source and retired data banks contain zero words. The fixed control registers include the underlying word geometry and all constants used by the source, service, and sweep dispatchers.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Persistent base case for the online phase induction.

import Definitions.hex_1f.hex_da.Def_DynApproxIdx_Main_NativeSnapshotArenas
import Definitions.hex_5d.hex_f3.Def_DynApproxIdx_Main_NativeLaneBoundary

namespace DynApproxIdx.Main.NativeFIFO.SnapshotArenas
open DynBrooks

/-- Low control registers that survive the initial phase launch. These include
all fixed constants used by the phase clock, retired-bank sweeper, two
background engines and the five physical array bases. -/
def initialFixed (k cap slice w : ℕ) : List (ℕ×ℕ) :=
  let s:=2^k;let u:=2^(w-5)
  [(3,0),(4,1),(5,0),(32,0),(33,phaseLength s),(34,s),(36,1),(37,0),(38,cap),
   (41,0),(42,1),(43,2),(45,7),(46,8),(47,s),(51,0),(52,1),(66,1),(67,0),(80,k),(83,cap),
   (84,2),(85,3),(86,5),(87,7),(88,8),(89,u),(90,u),(91,2*u),(92,3*u),(93,4*u),(94,5*u),(95,0),(96,0),(101,slice),(114,131072),(115,2^w-1)]

/-- Complete initial memory and controls at the first external blocking read.
Only the live source and the ten low worker-seed words may occupy sparse
banks. The initial text and both logs are empty at their real physical bases. -/
def InitialState {w : ℕ} (R : Program) (k cap slice : ℕ) (d : BankConfig w) : Prop:=
  let a:=physical w false;let u:=workerView d 0;let s:=2^k
  Seed a u [] [] ∧ Frozen a u [] [] ∧ EditArray u a.active a.size 0 [] ∧ Confined a u ∧
  (∀ i≥31,d.cells (snapshotBank,i)=0) ∧ (∀ b≠0,b≠snapshotBank → ∀ i,d.cells (b,i)=0) ∧
  (bankKeys d 2).card=0 ∧ SourcePCMarks d (workerMarks R) seededSnapshot.length 0 ∧
  (∀ r n,(r,n)∈initialFixed k cap slice w → d.cpu.mem r=BitVec.ofNat w n) ∧
  d.cpu.mem Reg.booting=0 ∧ d.cpu.mem Reg.workReady=0 ∧ d.cpu.mem Reg.initReady=0 ∧
  d.cpu.mem Reg.workQuota=BitVec.ofNat w (131072*(1+Nat.clog 2 s)) ∧ d.cpu.mem Reg.sweepQuota=1 ∧
  d.cpu.mem Reg.baseLength=0 ∧ d.cpu.mem Reg.snapCursor=0 ∧ d.cpu.mem Reg.snapLimit=BitVec.ofNat w (2*s) ∧
  d.cpu.mem Reg.head=0 ∧ d.cpu.mem Reg.tail=0 ∧ d.cpu.mem Reg.rawLeft=0 ∧ d.cpu.mem Reg.bgTag=BitVec.ofNat w k ∧
  d.cpu.mem Reg.bgPos=BitVec.ofNat w s ∧ d.cpu.mem Reg.bgLetter=0 ∧ d.cpu.mem Reg.bgPending=2

end DynApproxIdx.Main.NativeFIFO.SnapshotArenas


