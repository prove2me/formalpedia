-- Prove2me | Definitions.hex_50.hex_0d.Def_DynApproxIdx_Main_NativeRealizeArmPartition
-- name    : DynApproxIdx_Main_NativeRealizeArmPartition
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:49:28.753787+00:00
-- url     : https://prove2.me/theorems/500dcbd9-58b1-524f-a795-fe35ef76de4c
-- title:
--   Choose the canonical ghost partition for every physical coin tape
-- statement:
--   The chronological side visit determines a partition on the finite canonical vocabulary. Every requested identifier has a selected bit. Replacing the ghost partition with these choices preserves the job’s structural and layout assumptions.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Shared-vocabulary substring recompression on a word RAM.

import Definitions.hex_12.hex_51.Def_DynApproxIdx_Main_NativeSampledFringeArm

namespace DynApproxIdx.Main.NativeRealizeArmPartition
open DynBrooks RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides
open NativeSubstringArmExecution NativeReadyPartitionInvocation

def partition (a : Invocation) (side : ℕ→Bool) :=
  a.vocab.toFinset.filter fun x=>side (a.vocab.idxOf x)=true

def replace (a : Invocation) (side : ℕ→Bool) : Invocation :=
  {a with job:={a.job with side:=side},partition:=partition a side}

def chosenArm {w : ℕ} (a : Invocation) (p : Planes) (perm temp : Cache) (ω : ℕ→BitVec w) (coin : ℕ) :=
  let v:=visit p perm ω (a.job.plan.items.map Prod.fst) temp coin
  replace a (fun i=>((perm i).or (v.cache i)).getD false)

/-- The ghost invocation for the actual tape can be chosen from the finite
canonical vocabulary. This does not impose a probability assumption. -/
def Spec := ∀ (R w N topLog : ℕ) (a : Invocation) (p : Planes) (perm temp : Cache)
    (ω : ℕ→BitVec w) (c : Config w),
  Disjoint a p N topLog → a.ready R (hypothetical a (TemporarySideJournal.observe c)) →
  let b:=chosenArm a p perm temp ω c.coinPos
  let v:=visit p perm ω (a.job.plan.items.map Prod.fst) temp c.coinPos
  b.ready R (hypothetical b (TemporarySideJournal.observe c)) ∧ Disjoint b p N topLog ∧
  ∀d∈b.job.plan.items,(perm d.1).or (v.cache d.1)=some (b.job.side d.1)
end DynApproxIdx.Main.NativeRealizeArmPartition


