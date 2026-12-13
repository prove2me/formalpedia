-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_fallback_dispatch_branch
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T19:56:59.278871+00:00
-- url     : https://prove2.me/submissions/bbaa0b60-2d6a-4542-91b7-4766f3bc1a3a

import Definitions.hex_4a.hex_0b.Def_DynApproxIdx_Main_NativeBoundedFallbackDispatchBranch
import Theorems.hex_55.hex_6c.Thm_DynApproxIdx_Main_native_bounded_fallback_dispatch_code
import Theorems.hex_bf.hex_66.Thm_DynApproxIdx_Main_native_branch_on_two_bounded_words

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeBoundedFallbackDispatchBranch
open DynApproxIdx.Main.NativeBoundedFallbackDispatchCode
open DynApproxIdx.Main.NativeBranchBoundedUnsigned
open DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

private theorem lengthCode (b : Block) (pc : ℕ) : (b.code pc).length=b.size := by
  induction b generalizing pc <;> simp [Block.code,Block.size, *] <;> omega

theorem solution : NativeBoundedFallbackDispatchBranch.Spec := by
  intro frame pc commit w R η c x y pcEq whole ax ay hx hy
  let branch := NativeBranchBoundedUnsigned.code 8 7 0 (longPc pc) (shortPc frame pc)
  have hroute := native_bounded_fallback_dispatch_code frame pc commit |>.1
  have hprefix : (NativeQueryPatternCutoff.program.emit.code pc).length=
      NativeQueryPatternCutoff.program.emit.size := by
    have hc := lengthCode (NativeQueryPatternCutoff.program.emit) pc
    exact hc
  have hbranchlen : branch.length=3 := by
    simp [branch,NativeBranchBoundedUnsigned.code]
  have hfrag : At R (pc+NativeQueryPatternCutoff.program.emit.size) branch := by
    intro i hi
    have hbound : NativeQueryPatternCutoff.program.emit.size+i <
        (NativeBoundedFallbackDispatchCode.code frame pc commit).length := by
      simp [branch,NativeBoundedFallbackDispatchCode.code,NativeBoundedFallbackDispatchCode.longCommand,
        NativeBoundedFallbackDispatchCode.shortCommand,NativeBoundedFallbackDispatchCode.longPc,
        NativeBoundedFallbackDispatchCode.shortPc,NativeBoundedFallbackDispatchCode.branchPc,
        NativeBoundedFallbackDispatchCode.longOffset,
        NativeBoundedFallbackDispatchCode.shortOffset,NativeBranchBoundedUnsigned.code,
        List.length_append,hprefix]
      <;> omega
    have hwhole := whole (NativeQueryPatternCutoff.program.emit.size+i) hbound
    have hpart := hroute i hi
    change R[(pc+NativeQueryPatternCutoff.program.emit.size)+i]?=branch[i]?
    calc
      R[(pc+NativeQueryPatternCutoff.program.emit.size)+i]? =
          R[pc+(NativeQueryPatternCutoff.program.emit.size+i)]? := by congr 1 <;> omega
      _ = (NativeBoundedFallbackDispatchCode.code frame pc commit)[NativeQueryPatternCutoff.program.emit.size+i]? := hwhole
      _ = branch[i]? := hpart
  have result := native_branch_on_two_bounded_words w
    (pc+NativeQueryPatternCutoff.program.emit.size) 8 7 0 x y
    (longPc pc) (shortPc frame pc) R η c hfrag pcEq ax ay hx hy
  simpa [NativeBoundedFallbackDispatchBranch.Spec,NativeBranchBoundedUnsigned.ticks,
    NativeBranchBoundedUnsigned.target] using result
