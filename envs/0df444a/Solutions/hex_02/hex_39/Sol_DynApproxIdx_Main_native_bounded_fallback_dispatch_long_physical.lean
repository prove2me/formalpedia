-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_fallback_dispatch_long_physical
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T20:00:21.911034+00:00
-- url     : https://prove2.me/submissions/2a7f2296-3f89-42cc-98e2-7cf376e0759e

import Definitions.hex_1e.hex_91.Def_DynApproxIdx_Main_NativeBoundedFallbackDispatchLongPhysical
import Theorems.hex_55.hex_6c.Thm_DynApproxIdx_Main_native_bounded_fallback_dispatch_code
import Theorems.hex_00.hex_e9.Thm_DynApproxIdx_Main_native_streaming_long_fallback_physical_flag

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeBoundedFallbackDispatchLongPhysical
open DynApproxIdx.Main.NativeBoundedFallbackDispatchCode
open DynApproxIdx.Main.NativeBoundedFallbackQueryInput (Input cutoff)
open DynApproxIdx.Main.NativeStreamingLongFallbackPhysicalFlag (program)
open DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

private theorem lengthCode (b : Block) (pc : ℕ) : (b.code pc).length=b.size := by
  induction b generalizing pc <;> simp [Block.code,Block.size, *] <;> omega

theorem solution : NativeBoundedFallbackDispatchLongPhysical.Spec := by
  intro σ bits frame a b tmp root inv k n P T tail κ s input nEq long wide R η pc commit c pcEq whole start
  have hdispatch := native_bounded_fallback_dispatch_code frame pc commit
  have hfragment := hdispatch.2.1
  have hprefix : (NativeQueryPatternCutoff.program.emit.code pc).length=
      NativeQueryPatternCutoff.program.emit.size := lengthCode _ _
  have hlong : (NativeBoundedFallbackDispatchCode.longCommand.emit.code
      (NativeBoundedFallbackDispatchCode.longPc pc)).length=
      NativeBoundedFallbackDispatchCode.longCommand.emit.size := lengthCode _ _
  have hbound : NativeBoundedFallbackDispatchCode.longOffset+
      (NativeBoundedFallbackDispatchCode.longCommand.emit.code
        (NativeBoundedFallbackDispatchCode.longPc pc)).length ≤
      (NativeBoundedFallbackDispatchCode.code frame pc commit).length := by
    simp [NativeBoundedFallbackDispatchCode.code,NativeBoundedFallbackDispatchCode.longOffset,
      NativeBoundedFallbackDispatchCode.longCommand,NativeBoundedFallbackDispatchCode.shortCommand,
      NativeBoundedFallbackDispatchCode.longPc,NativeBoundedFallbackDispatchCode.shortPc,
      NativeBoundedFallbackDispatchCode.branchPc,NativeBranchBoundedUnsigned.code,
      List.length_append,hprefix,hlong]
    omega
  have hroute : At R (pc+NativeBoundedFallbackDispatchCode.longOffset)
      (NativeBoundedFallbackDispatchCode.longCommand.emit.code
        (NativeBoundedFallbackDispatchCode.longPc pc)) := by
    intro i hi
    have hwhole := whole (NativeBoundedFallbackDispatchCode.longOffset+i) (by omega)
    have hpart := hfragment i hi
    change R[(pc+NativeBoundedFallbackDispatchCode.longOffset)+i]? =
      (NativeBoundedFallbackDispatchCode.longCommand.emit.code
        (NativeBoundedFallbackDispatchCode.longPc pc))[i]?
    calc
      R[(pc+NativeBoundedFallbackDispatchCode.longOffset)+i]? =
          R[pc+(NativeBoundedFallbackDispatchCode.longOffset+i)]? := by congr 1 <;> omega
      _ = (NativeBoundedFallbackDispatchCode.code frame pc commit)[NativeBoundedFallbackDispatchCode.longOffset+i]? := hwhole
      _ = (NativeBoundedFallbackDispatchCode.longCommand.emit.code
          (NativeBoundedFallbackDispatchCode.longPc pc))[i]? := hpart
  have pcEq' : c.pc=pc+NativeBoundedFallbackDispatchCode.longOffset := by
    simpa [NativeBoundedFallbackDispatchCode.longPc,
      NativeBoundedFallbackDispatchCode.longOffset,
      NativeBoundedFallbackDispatchCode.branchPc,NativeBranchBoundedUnsigned.code] using pcEq
  exact native_streaming_long_fallback_physical_flag σ bits frame a b tmp root inv k n P T tail κ s
    input nEq long wide R η (pc+NativeBoundedFallbackDispatchCode.longOffset) c pcEq' hroute start
