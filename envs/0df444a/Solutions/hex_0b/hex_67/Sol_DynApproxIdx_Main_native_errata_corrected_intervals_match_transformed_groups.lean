-- Prove2me | solution 1 for DynApproxIdx.Main.native_errata_corrected_intervals_match_transformed_groups
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:40:11.459047+00:00
-- url     : https://prove2.me/submissions/7077a206-17c3-489f-bd01-df17c4e75a33

import Definitions.hex_f5.hex_43.Def_DynApproxIdx_Main_NativeErrataCorrectedIntervals
import Theorems.hex_66.hex_01.Thm_DynApproxIdx_Main_native_errata_bucket_payload_rank_intervals
import Theorems.hex_98.hex_5e.Thm_DynApproxIdx_Main_native_errata_transforms_bucket_payloads_once

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataCorrectedIntervals
open DynApproxIdx.Main.ErrataBuckets (Bucket weights grouped)
open DynApproxIdx.Main.NativeErrataPayloadRanks (extent)
open DynApproxIdx.Main.NativeErrataTransformBuckets (rows)
open DynApproxIdx.Main.WeightedGroups (mass)

private theorem byMass (xs : List Bucket) : (extent xs).length=mass (weights xs) := by
  induction xs with
  | nil => rfl
  | cons b tail ih =>
    change (b.2++extent tail).length=b.2.length+mass (weights tail)
    rw [List.length_append,ih]

private theorem selectSpan (xs : List Bucket) (lo len : ℕ) :
    let shift:=mass ((weights xs).take lo)
    let size:=mass ((weights xs).take (lo+len))-shift
    ((extent xs).drop shift).take size=extent ((xs.drop lo).take len) := by
  intro shift size
  let before:=xs.take lo
  let middle:=(xs.drop lo).take len
  let after:=xs.drop (lo+len)
  have prefixJoin : before++middle=xs.take (lo+len) := by simp [before,middle,List.take_add]
  have join : before++middle++after=xs := by rw [prefixJoin];exact List.take_append_drop ..
  have first : shift=(extent before).length := by simp [shift,before,byMass,weights,List.map_take]
  have count : size=(extent middle).length := by
    unfold size
    rw [first,show (weights xs).take (lo+len)=weights (before++middle) from by rw [prefixJoin];simp [weights,List.map_take],←byMass]
    simp [extent,List.flatMap_append]
  change ((extent xs).drop shift).take size=extent middle
  rw [first,count,←join]
  simp only [extent,List.flatMap_append,List.append_assoc]
  rw [List.drop_left,List.take_left]

theorem solution : NativeErrataCorrectedIntervals.Spec := by
  intro f bs lo len good range tags corrected w shift size
  have source := native_errata_bucket_payload_rank_intervals.2 bs lo len good range
  dsimp only at source
  rw [selectSpan] at source
  change BatchedErrata.transform f (grouped bs (((weights bs).drop lo).take len))= _
  rw [source]
  have physical : ((extent corrected).drop shift).take size=extent ((corrected.drop lo).take len) :=
    selectSpan corrected lo len
  rw [physical]
  have eq : (corrected.drop lo).take len=rows f ((bs.drop lo).take len) := by simp [corrected,rows,List.map_take,List.map_drop]
  rw [eq]
  exact (native_errata_transforms_bucket_payloads_once f ((bs.drop lo).take len)).2.2.1.symm
