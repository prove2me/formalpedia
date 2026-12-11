-- Prove2me | solution 1 for DynApproxIdx.Main.native_bound_errata_depth_and_symbol_passes
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:54:10.644226+00:00
-- url     : https://prove2.me/submissions/0d10992c-807b-4cac-877a-55e93b8d8aff

import Definitions.hex_b4.hex_26.Def_DynApproxIdx_Main_NativeErrataRoutingPassBounds
import Theorems.hex_4d.hex_53.Thm_DynApproxIdx_Main_native_bound_errata_routing_scan_work

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataRoutingPassBounds
open DynApproxIdx.Main.NativeErrataRoutedWalkStart (ordered)
open DynApproxIdx.Main.NativeErrataSubtreeRanks (width)
open DynApproxIdx.Main.NativeErrataDepthHandlePass (pivotWidth)
open DynApproxIdx.Main.WeightedGroups (mass)
set_option maxHeartbeats 1500000

theorem solution : NativeErrataRoutingPassBounds.Spec := by
  intro g n stride bs trace shape perm h
  let log:=ordered g n bs
  let sub:=(log.map fun j=>width bs j.1).sum
  let pivot:=(log.map pivotWidth).sum
  let weight:=mass bs
  have length : log.length=trace.length := perm.length_eq.symm
  obtain ⟨subBound,pivExact⟩:=native_bound_errata_routing_scan_work.2.1 g n bs shape
  change sub ≤ h*weight at subBound
  change pivot=weight at pivExact
  have bill := native_bound_errata_routing_scan_work.2.2 bs log
  constructor
  · have main := bill 17 63 17 63
    have correct := bill 0 46 0 41
    simp only [Nat.zero_mul,Nat.zero_add,Nat.add_zero] at correct
    change (log.map (NativeErrataCatalogWalkRouting.budget (fun _=>46) (fun _=>41))).sum=129*log.length at correct
    unfold NativeErrataDepthHandlePass.work
    change 10*trace.length+26+(log.map (NativeErrataCatalogWalkRouting.budget (fun j=>17*width bs j.1+63)
      (fun j=>17*pivotWidth j+63))).sum+
        (log.map (NativeErrataCatalogWalkRouting.budget (fun _=>46) (fun _=>41))).sum ≤ depthBound weight h trace.length
    rw [main,correct,length]
    change 10*trace.length+26+(168*trace.length+17*sub+17*pivot)+129*trace.length ≤ _
    have use := Nat.mul_le_mul_left 17 subBound
    rw [pivExact]
    unfold depthBound
    ring_nf at use ⊢
    -- Collect the charge of the visited subtrees and singleton pivots.
    omega
  · have raw := bill 3 44 3 44
    have lower := bill (factor stride) 65 (factor stride) 65
    have same := bill 0 0 (factor stride) 65
    simp only [Nat.zero_mul,Nat.zero_add,Nat.add_zero] at same
    change (log.map (NativeErrataCatalogWalkRouting.budget (fun _=>0) (fun j=>factor stride*pivotWidth j+65))).sum=
      107*log.length+factor stride*pivot at same
    change 10*trace.length+28+
      (log.map (NativeErrataCatalogWalkRouting.budget (fun j=>3*width bs j.1+44) (fun j=>3*pivotWidth j+44))).sum+
      (log.map (NativeErrataCatalogWalkRouting.budget (fun j=>factor stride*width bs j.1+65) (fun j=>factor stride*pivotWidth j+65))).sum+
      (log.map (NativeErrataCatalogWalkRouting.budget (fun _=>0) (fun j=>factor stride*pivotWidth j+65))).sum ≤
      symbolBound stride weight h trace.length
    rw [raw,lower,same,length]
    change 10*trace.length+28+(130*trace.length+3*sub+3*pivot)+(172*trace.length+factor stride*sub+factor stride*pivot)+
      (107*trace.length+factor stride*pivot) ≤ _
    rw [pivExact]
    unfold symbolBound
    have use := Nat.mul_le_mul_left (3+factor stride) subBound
    ring_nf at use ⊢
    omega
