-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_fallback_dispatch_short_physical
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T20:08:07.676504+00:00
-- url     : https://prove2.me/submissions/5d2cf360-79d9-425d-9d1d-10d3466cb502

import Definitions.hex_66.hex_76.Def_DynApproxIdx_Main_NativeBoundedFallbackDispatchShortPhysical
import Theorems.hex_55.hex_6c.Thm_DynApproxIdx_Main_native_bounded_fallback_dispatch_code
import Theorems.hex_73.hex_dc.Thm_DynApproxIdx_Main_native_bounded_fallback_query_physical

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeBoundedFallbackDispatchShortPhysical
open DynApproxIdx.Main.NativeBoundedFallbackDispatchCode
open DynApproxIdx.Main.NativeBoundedFallbackQueryPhysical (command)
open DynApproxIdx.Main.NativeBoundedFallbackQueryInput (cutoff)
open DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

private theorem lengthCode (b : Block) (pc : ℕ) : (b.code pc).length=b.size := by
  induction b generalizing pc <;> simp [Block.code,Block.size, *] <;> omega

theorem solution : NativeBoundedFallbackDispatchShortPhysical.Spec := by
  intro σ bits frame B top root inv a b tmp k x names P T tail κ s input short wide R η pc commit c pcEq whole start
  have hdispatch := native_bounded_fallback_dispatch_code frame pc commit
  have hfragment := hdispatch.2.2
  have hprefix : (NativeQueryPatternCutoff.program.emit.code pc).length=
      NativeQueryPatternCutoff.program.emit.size := lengthCode _ _
  have hshort : ((NativeBoundedFallbackQueryRAM.program frame).emit.code
      (NativeBoundedFallbackDispatchCode.shortPc frame pc)).length=
      (NativeBoundedFallbackQueryRAM.program frame).emit.size := lengthCode _ _
  have hlong : (NativeBoundedFallbackDispatchCode.longCommand.emit.code
      (NativeBoundedFallbackDispatchCode.longPc pc)).length=
      NativeBoundedFallbackDispatchCode.longCommand.emit.size := lengthCode _ _
  have hlong' : (NativeStreamingLongFallbackPhysicalFlag.program.emit.code
      (NativeBoundedFallbackDispatchCode.longPc pc)).length=
      NativeStreamingLongFallbackPhysicalFlag.program.emit.size := lengthCode _ _
  have hlongSize : NativeBoundedFallbackDispatchCode.longCommand.emit.size=
      NativeStreamingLongFallbackPhysicalFlag.program.emit.size := by
    calc
      NativeBoundedFallbackDispatchCode.longCommand.emit.size =
          (NativeBoundedFallbackDispatchCode.longCommand.emit.code
            (NativeBoundedFallbackDispatchCode.longPc pc)).length := hlong.symm
      _ = NativeStreamingLongFallbackPhysicalFlag.program.emit.size := by
        simpa [NativeBoundedFallbackDispatchCode.longCommand] using hlong'
  have hbranchlen : (NativeBranchBoundedUnsigned.code 8 7 0
      (NativeBoundedFallbackDispatchCode.longPc pc)
      (NativeBoundedFallbackDispatchCode.shortPc frame pc)).length=3 := by
    simp [NativeBranchBoundedUnsigned.code]
  have hcodeLen : (NativeBoundedFallbackDispatchCode.code frame pc commit).length =
      (NativeQueryPatternCutoff.program.emit.code pc).length +
        (NativeBranchBoundedUnsigned.code 8 7 0 (NativeBoundedFallbackDispatchCode.longPc pc)
          (NativeBoundedFallbackDispatchCode.shortPc frame pc)).length +
        (NativeBoundedFallbackDispatchCode.longCommand.emit.code
          (NativeBoundedFallbackDispatchCode.longPc pc)).length + 1 +
        ((NativeBoundedFallbackQueryRAM.program frame).emit.code
          (NativeBoundedFallbackDispatchCode.shortPc frame pc)).length + 1 := by
    simp [NativeBoundedFallbackDispatchCode.code,NativeBoundedFallbackDispatchCode.longCommand,
      NativeBoundedFallbackDispatchCode.shortCommand,NativeBranchBoundedUnsigned.code,
      List.length_append]
    omega
  have hbound : NativeBoundedFallbackDispatchCode.shortOffset+
      ((NativeBoundedFallbackQueryRAM.program frame).emit.code
        (NativeBoundedFallbackDispatchCode.shortPc frame pc)).length ≤
      (NativeBoundedFallbackDispatchCode.code frame pc commit).length := by
    rw [hcodeLen,hprefix,hlong,hshort,hlongSize,hbranchlen]
    simp [NativeBoundedFallbackDispatchCode.shortOffset,NativeBoundedFallbackDispatchCode.longOffset,
      NativeBoundedFallbackDispatchCode.branchPc,NativeBranchBoundedUnsigned.code]
    omega
  have hroute : At R (pc+NativeBoundedFallbackDispatchCode.shortOffset)
      ((NativeBoundedFallbackQueryRAM.program frame).emit.code
        (NativeBoundedFallbackDispatchCode.shortPc frame pc)) := by
    intro i hi
    have hwhole := whole (NativeBoundedFallbackDispatchCode.shortOffset+i) (by omega)
    have hpart := hfragment i hi
    change R[(pc+NativeBoundedFallbackDispatchCode.shortOffset)+i]? =
      ((NativeBoundedFallbackQueryRAM.program frame).emit.code
        (NativeBoundedFallbackDispatchCode.shortPc frame pc))[i]?
    calc
      R[(pc+NativeBoundedFallbackDispatchCode.shortOffset)+i]? =
          R[pc+(NativeBoundedFallbackDispatchCode.shortOffset+i)]? := by congr 1 <;> omega
      _ = (NativeBoundedFallbackDispatchCode.code frame pc commit)[NativeBoundedFallbackDispatchCode.shortOffset+i]? := hwhole
      _ = ((NativeBoundedFallbackQueryRAM.program frame).emit.code
          (NativeBoundedFallbackDispatchCode.shortPc frame pc))[i]? := hpart
  have pcMatch : pc+NativeBoundedFallbackDispatchCode.shortOffset=
      NativeBoundedFallbackDispatchCode.shortPc frame pc := by
    simp [NativeBoundedFallbackDispatchCode.shortPc,NativeBoundedFallbackDispatchCode.shortOffset,
      NativeBoundedFallbackDispatchCode.longPc,NativeBoundedFallbackDispatchCode.longOffset,
      NativeBoundedFallbackDispatchCode.branchPc,NativeBoundedFallbackDispatchCode.longCommand,
      NativeBranchBoundedUnsigned.code,Nat.add_assoc]
  have pcEq' : c.pc=NativeBoundedFallbackDispatchCode.shortPc frame pc := by
    rw [← pcMatch]
    exact pcEq
  have hroute' : At R (NativeBoundedFallbackDispatchCode.shortPc frame pc)
      ((NativeBoundedFallbackQueryPhysical.command frame).emit.code
        (NativeBoundedFallbackDispatchCode.shortPc frame pc)) := by
    rw [pcMatch] at hroute
    simpa [NativeBoundedFallbackQueryPhysical.command] using hroute
  have result := native_bounded_fallback_query_physical σ bits frame B top root inv a b tmp k x names P T tail κ s
    input wide R η (NativeBoundedFallbackDispatchCode.shortPc frame pc) c pcEq' hroute' start
  simpa [NativeBoundedFallbackQueryPhysical.command,pcMatch,Nat.add_assoc] using result
