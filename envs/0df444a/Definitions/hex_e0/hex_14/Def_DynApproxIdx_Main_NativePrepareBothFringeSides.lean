-- Prove2me | Definitions.hex_e0.hex_14.Def_DynApproxIdx_Main_NativePrepareBothFringeSides
-- name    : DynApproxIdx_Main_NativePrepareBothFringeSides
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:56:01.893606+00:00
-- url     : https://prove2.me/theorems/e014bc7c-30ae-59b0-8410-f347452a1505
-- title:
--   Prepare both serialized substring fringes with one shared query-side cache
-- statement:
--   The two compact fringe jobs run successive side scans and retain one common partition. The machine returns both jobs ready for compression and restores the original job pointer. The cache and exact concatenated journal follow the chronological visit over both request lists.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Joint compact substring recompression on the random word RAM.

import Definitions.hex_54.hex_1a.Def_DynApproxIdx_Main_NativeFringeArmPointer

namespace DynApproxIdx.Main.NativePrepareBothFringeSides
open DynBrooks RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides
open NativeSubstringArmExecution NativeSubstringJobPair NativeReadyPartitionInvocation NativeJointFringePartition NativeFringePhaseTransport

def moveAt (pc : ℕ) := NativePrepareSerializedSidePlan.endAt pc
def rightAt (pc : ℕ) := moveAt pc+(NativeFringeArmPointer.move false).emit.size
def backAt (pc : ℕ) := NativePrepareSerializedSidePlan.endAt (rightAt pc)
def endAt (pc : ℕ) := backAt pc+(NativeFringeArmPointer.move true).emit.size

def code (pc : ℕ) : Program :=
  NativePrepareSerializedSidePlan.code pc ++
    ((NativeFringeArmPointer.move false).emit.code (moveAt pc) ++
      (NativePrepareSerializedSidePlan.code (rightAt pc) ++ (NativeFringeArmPointer.move true).emit.code (backAt pc)))

def cost (a : Batch) :=
  NativePrepareSerializedSidePlan.cost a.left.job.n+((NativeFringeArmPointer.move false).emit.size+2)+
    NativePrepareSerializedSidePlan.cost a.right.job.n+((NativeFringeArmPointer.move true).emit.size+2)

structure ArmBounds (σ w N : ℕ) (top : ℕ) (p : Planes) (a : Invocation) (c : Config w) : Prop where
  separate : Disjoint a p N top
  idsSmall : ∀j∈a.job.plan.items,j.1<N
  binary : ∀j∈a.job.plan.items,(c.mem (a.job.plan.sideBase+j.1)).toNat≤1
  sideCap : a.job.plan.sideBase+N ≤ a.job.plan.dst
  packetCap : a.job.plan.dst+3*a.job.n ≤ p.persistentSide
  signFits : 2*(a.job.plan.dst+3*a.job.n)<2^w

structure Args (σ w N base top : ℕ) (a : Batch) (p : Planes) (perm temp : Cache) (c : Config w) : Prop where
  positive : 0<w
  sideWidth : NativePrepareSerializedSidePlan.Budget σ w
  pointerWidth : ∀back,8*((NativeFringeArmPointer.move back).degree+1)*Nat.clog 2 (σ+3) ≤ w
  radix : base≤2^w
  heaps : Layout (cap σ) N base p
  joint : a.layout (cap σ)
  leftReady : a.left.ready (cap σ) (hypothetical a.left (observe c))
  rightReady : a.right.ready (cap σ) (hypothetical a.right ((observe c).put 62 a.right.instruction))
  leftBounds : ArmBounds σ w N top p a.left c
  rightBounds : ArmBounds σ w N top p a.right c
  leftClear : Clear a.left a.right p
  rightClear : Clear a.right a.left p
  topFloor : base ≤ top
  topCap : top+2*(a.left.job.n+a.right.job.n) < cap σ
  r40 : (c.mem 40).toNat=p.persistentSide
  r41 : (c.mem 41).toNat=p.persistentFlag
  r42 : (c.mem 42).toNat=p.querySide
  r43 : (c.mem 43).toNat=p.queryFlag
  r60 : (c.mem 60).toNat=top
  persistent : cached c.mem p.persistentSide p.persistentFlag N perm
  temporary : cached c.mem p.querySide p.queryFlag N temp

def Spec := ∀ (σ w N base top pc : ℕ) (a : Batch) (p : Planes) (perm temp : Cache) (P : Program) (ω : ℕ→BitVec w) (c : Config w),
  Args σ w N base top a p perm temp c → At P pc (code pc) → c.pc=pc →
  let b:=Joint a p perm temp ω c.coinPos
  let v:=visit p perm ω (ids a.left++ids a.right) temp c.coinPos
  ∃ k,k ≤ cost a ∧ let d:=run P ω c k
    d.pc=endAt pc ∧ b.ready (cap σ) (observe d) ∧ b.left.partition=b.right.partition ∧ d.coinPos=v.coins ∧
    cached d.mem p.persistentSide p.persistentFlag N perm ∧ cached d.mem p.querySide p.queryFlag N v.cache ∧
    (d.mem 60).toNat=top+v.log.length ∧ logAt top v.log (observe d).mem ∧ d.input=c.input ∧ d.output=c.output ∧
    (∀j<k,¬IsCompleted P (run P ω c j)) ∧ ∀j≤k,usedCells (run P ω c j) ≤ usedCells c+↑k+↑(7*(a.left.job.n+a.right.job.n))
end DynApproxIdx.Main.NativePrepareBothFringeSides


