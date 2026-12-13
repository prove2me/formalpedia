-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_fallback_query_gate_entry
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T22:28:37.128845+00:00
-- url     : https://prove2.me/submissions/2ed3d28f-8e4e-4a4a-a2dc-069c010ee292

import Definitions.hex_10.hex_9e.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryGateEntry
import Theorems.hex_0f.hex_73.Thm_DynApproxIdx_Main_native_bounded_fallback_input_gate_frame
import Theorems.hex_16.hex_06.Thm_DynApproxIdx_Main_native_select_rejected_query_path

open DynApproxIdx.Main
open DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeBoundedFallbackQueryInput (Input)
open DynApproxIdx.Main.NativeRejectedHardQuery (flagCell)

set_option maxHeartbeats 1500000

theorem solution : DynApproxIdx.Main.NativeBoundedFallbackQueryGateEntry.Spec := by
  intro σ bits frame a b tmp root inv k n κ P tail s R η hard rejected c input cutoff patternLen flag cpc code hmatches hwidth
  have addrFit : flagCell < cap σ := by
    change flagCell < (σ+3)^8
    calc
      flagCell < 3^8 := by norm_num [flagCell,NativeRejectedHardQuery.flagCell,FixedScaleController.header]
      _ ≤ (σ+3)^8 := Nat.pow_le_pow_left (by omega) 8
  have clogPos : 0 < Nat.clog 2 (σ+3) := Nat.clog_pos (by decide) (by omega)
  have bitsPos : 0 < bits := by
    have hbase : 0 < 8*((NativeFallbackGate.loadFlag flagCell).degree+1) := by omega
    exact lt_of_lt_of_le (Nat.mul_pos hbase clogPos) hwidth
  have hGateRun := native_select_rejected_query_path
    (σ := σ) (w := bits) (addr := flagCell) (entry := hard) (rejected := rejected)
    (flag := true) (R := R) (η := η) (c := c) (s := s)
    (by decide) addrFit bitsPos hwidth cpc code hmatches flag
  obtain ⟨ticks,tickBound,pc,inputEq,outputEq,heap,early,peak⟩ := hGateRun
  let d := DynBrooks.run R η c ticks
  let s' : NatState := ⟨fun j=>(d.mem j).toNat,d.input,d.output⟩
  have frameMem : ∀j,Outside 64 j → j≠7 → j≠8 → s'.mem j=s.mem j := by
    intro j out n7 n8
    change (d.mem j).toNat=s.mem j
    have h := heap j out n7 n8
    have hm := hmatches.mem j out
    exact (congrArg BitVec.toNat h).trans hm
  have stateInput : s'.input=s.input := by
    change d.input=s.input
    exact inputEq.trans hmatches.input
  have input' : Input (cap σ) frame a b tmp root inv k n κ P tail s' :=
    native_bounded_fallback_input_gate_frame (cap σ) frame a b tmp root inv k n κ P tail s s' input frameMem stateInput
  have match' : Matches s' (view d) := ⟨fun _ _=>rfl,rfl,rfl⟩
  exact ⟨ticks,d,s',tickBound,rfl,by simpa using pc,input',match',stateInput,outputEq.trans hmatches.output⟩
