-- Prove2me | solution 1 for DynApproxIdx.Main.native_choose_joint_fringe_partition
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:53:24.099501+00:00
-- url     : https://prove2.me/submissions/e2cb83eb-ced8-4df3-8da5-30f54165a289

import Definitions.hex_42.hex_44.Def_DynApproxIdx_Main_NativeJointFringePartition
import Theorems.hex_a2.hex_f2.Thm_DynApproxIdx_Main_native_change_fringe_partition
import Theorems.hex_17.hex_dc.Thm_DynApproxIdx_Main_native_compose_query_side_visits
open DynBrooks DynApproxIdx.Main RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides
open NativeSubstringArmExecution NativeSubstringJobPair NativeRealizeArmPartition NativeJointFringePartition
set_option maxHeartbeats 2600000

private theorem hasChoice {w : ℕ} (p : Planes) (perm temp : Cache) (ω : ℕ→BitVec w) (xs : List ℕ) (coin i : ℕ) (h:i∈xs) :
    ∃v,(perm i).or ((visit p perm ω xs temp coin).cache i)=some v := by
  induction xs generalizing temp coin with
  | nil=>cases h
  | cons x xs ih=>
    rw [visit]
    rcases List.mem_cons.mp h with same|later
    · subst x
      let a:=perm i
      let before:=a.or (temp i)
      let val:=chosen before (ω coin)
      let next:=if a.isSome then temp else Function.update temp i (some val)
      have known : (perm i).or (next i)=some val := by
        cases e:perm i <;> simp [e,a,before,val,next,chosen]
      have mono:=(native_compose_query_side_visits w p perm next ω (coin+draws before) xs).2.1
      exact ⟨val,mono i val known⟩
    · exact ih _ _ later

theorem solution : NativeJointFringePartition.Spec := by
  intro R w N top a p perm temp ω coin s lo lg rg li ri
  let first:=visit p perm ω (ids a.left) temp coin
  let last:=visit p perm ω (ids a.right) first.cache first.coins
  let v:=visit p perm ω (ids a.left++ids a.right) temp coin
  let side:=fun i=>((perm i).or (v.cache i)).getD false
  let b:=Joint a p perm temp ω coin
  have comp : v=⟨last.cache,last.coins,first.log++last.log⟩ :=
    (native_compose_query_side_visits w p perm temp ω coin (ids a.left)).1 (ids a.right)
  have old := lo
  obtain ⟨_,_,_,_,_,_,_,vocab,_⟩:=old
  have chosenLast (i : ℕ) (bit : Bool) (hit:(perm i).or (last.cache i)=some bit) : side i=bit := by
    change ((perm i).or (v.cache i)).getD false=bit
    rw [comp];change ((perm i).or (last.cache i)).getD false=bit
    rw [hit];rfl
  have laterKeeps := (native_compose_query_side_visits w p perm first.cache ω first.coins (ids a.right)).2.1
  have L (i : ℕ) (h:i∈ids a.left) : (perm i).or (first.cache i)=some (side i) := by
    obtain ⟨bit,exactBit⟩:=hasChoice p perm temp ω (ids a.left) coin i h
    change (perm i).or (first.cache i)=some bit at exactBit
    rw [chosenLast i bit (laterKeeps i bit exactBit)]
    exact exactBit
  have Rs (i : ℕ) (h:i∈ids a.right) : (perm i).or (last.cache i)=some (side i) := by
    obtain ⟨bit,exactBit⟩:=hasChoice p perm first.cache ω (ids a.right) first.coins i h
    change (perm i).or (last.cache i)=some bit at exactBit
    rw [chosenLast i bit exactBit]
    exact exactBit
  have partitionSame : b.left.partition=b.right.partition := by
    change partition a.left side=partition a.right side
    unfold partition
    rw [vocab]
  exact ⟨lo,native_change_fringe_partition R N top a.left p s side lg li,
    native_change_fringe_partition R N top a.right p _ side rg ri,partitionSame,L,Rs,fun i h=>laterKeeps i _ (L i h)⟩
