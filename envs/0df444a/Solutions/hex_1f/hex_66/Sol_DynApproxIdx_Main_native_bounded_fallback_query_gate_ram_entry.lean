-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_fallback_query_gate_ram_entry
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T22:41:51.712054+00:00
-- url     : https://prove2.me/submissions/a3be3fe8-116b-482a-b651-08fa8dc5d059

import Definitions.hex_b7.hex_1a.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryGateRAMEntry
import Theorems.hex_16.hex_06.Thm_DynApproxIdx_Main_native_select_rejected_query_path
import Theorems.hex_0f.hex_73.Thm_DynApproxIdx_Main_native_bounded_fallback_input_gate_frame
import Theorems.hex_44.hex_43.Thm_DynApproxIdx_Main_native_bounded_fallback_cutoff_input

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeBoundedFallbackQueryRAM (Input)
open DynApproxIdx.Main.NativeRejectedHardQuery (flagCell)

theorem solution : NativeBoundedFallbackQueryGateRAMEntry.Spec := by
  intro σ bits frame B top root inv a b tmp k x names P T tail κ s R η hard rejected c input flag cpc code hmatches hwidth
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
  have stateOutput : s'.output=s.output := by
    change d.output=s.output
    exact outputEq.trans hmatches.output
  have read' := native_bounded_fallback_input_gate_frame (cap σ) frame a b tmp root inv k T.length κ P tail s s' input.read frameMem stateInput
  have input' : Input (cap σ) frame B top root inv a b tmp k x names P T tail κ s' :=
    ⟨read',input.snapshot⟩
  have cutoff' := native_bounded_fallback_cutoff_input (cap σ) frame a b tmp root inv k T.length κ P tail s' read'
  have match' : Matches s' (view d) := ⟨fun _ _=>rfl,rfl,rfl⟩
  exact ⟨ticks,d,s',tickBound,rfl,by simpa using pc,input',cutoff',match',stateInput,stateOutput,frameMem⟩
