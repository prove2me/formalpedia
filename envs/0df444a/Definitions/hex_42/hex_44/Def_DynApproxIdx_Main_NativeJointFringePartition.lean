-- Prove2me | Definitions.hex_42.hex_44.Def_DynApproxIdx_Main_NativeJointFringePartition
-- name    : DynApproxIdx_Main_NativeJointFringePartition
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:51:37.086509+00:00
-- url     : https://prove2.me/theorems/42448c74-5c98-5c72-852a-103848af3f3b
-- title:
--   Choose one partition for two neighboring fringe jobs
-- statement:
--   Both compact jobs use a common finite canonical partition. The first job’s selected choices agree with the final shared choices, and the second job uses the extended query-side cache.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Composition of physically sampled substring fringes.

import Definitions.hex_b7.hex_cb.Def_DynApproxIdx_Main_NativeSubstringJobPair
import Definitions.hex_2a.hex_2b.Def_DynApproxIdx_Main_NativeFringePartitionChange
import Definitions.hex_15.hex_7d.Def_DynApproxIdx_Main_NativeSideVisitComposition

namespace DynApproxIdx.Main.NativeJointFringePartition
open DynBrooks RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides
open NativeSubstringArmExecution NativeSubstringJobPair NativeRealizeArmPartition NativeReadyPartitionInvocation

def ids (a : Invocation) := a.job.plan.items.map Prod.fst

def Joint {w : ℕ} (a : Batch) (p : Planes) (perm temp : Cache) (ω : ℕ→BitVec w) (coin : ℕ) :=
  let v:=visit p perm ω (ids a.left++ids a.right) temp coin
  let bit:=fun i=>((perm i).or (v.cache i)).getD false
  Batch.mk (replace a.left bit) (replace a.right bit)

def Spec := ∀ (R w N top : ℕ) (a : Batch) (p : Planes) (perm temp : Cache)
    (ω : ℕ→BitVec w) (coin : ℕ) (s : NatState),
  a.layout R → Disjoint a.left p N top → Disjoint a.right p N top →
  a.left.ready R (hypothetical a.left s) →
  a.right.ready R (hypothetical a.right (s.put 62 a.right.instruction)) →
  let b:=Joint a p perm temp ω coin
  let first:=visit p perm ω (ids a.left) temp coin
  let last:=visit p perm ω (ids a.right) first.cache first.coins
  b.layout R ∧ b.left.ready R (hypothetical b.left s) ∧
  b.right.ready R (hypothetical b.right (s.put 62 b.right.instruction)) ∧ b.left.partition=b.right.partition ∧
  (∀i∈ids a.left,(perm i).or (first.cache i)=some (b.left.job.side i)) ∧
  (∀i∈ids a.right,(perm i).or (last.cache i)=some (b.right.job.side i)) ∧
  (∀i∈ids a.left,(perm i).or (last.cache i)=some (b.left.job.side i))
end DynApproxIdx.Main.NativeJointFringePartition


