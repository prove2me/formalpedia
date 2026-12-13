-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_fallback_long_route_at
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T19:36:40.641758+00:00
-- url     : https://prove2.me/submissions/33c8c789-0c0a-4123-a3bc-a48967efc286

import Definitions.hex_60.hex_24.Def_DynApproxIdx_Main_NativeBoundedFallbackLongRouteAt
import Theorems.hex_46.hex_7d.Thm_DynApproxIdx_Main_native_bounded_fallback_long_route_code
open DynApproxIdx.Main
open DynApproxIdx.Main.NativeBoundedFallbackLongRouteAt
open DynApproxIdx.Main.NativeBoundedFallbackQueryInput
open DynApproxIdx.Main.NativeBoundedFallbackLongRouteCode (longOffset longPc)
open DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

private theorem lengthCode (b : Block) (pc : ℕ) : (b.code pc).length=b.size := by
  induction b generalizing pc <;> simp [Block.code,Block.size, *] <;> omega

theorem solution : NativeBoundedFallbackLongRouteAt.Spec := by
  intro frame pc R whole
  have sub := native_bounded_fallback_long_route_code frame pc
  have wholeLen := lengthCode (NativeBoundedFallbackQueryInput.program frame).emit pc
  have longLen := lengthCode NativeBoundedFallbackQueryInput.longRoute.emit (longPc frame pc)
  have subBound : longOffset frame +
      (NativeBoundedFallbackQueryInput.longRoute.emit.code (longPc frame pc)).length ≤
      (NativeBoundedFallbackQueryInput.program frame).emit.size := by
    rw [longLen]
    simp [longOffset,NativeBoundedFallbackQueryInput.program,
      NativeBoundedFallbackQueryInput.route,NativeBoundedFallbackQueryInput.shortRoute,
      NativeBoundedFallbackQueryInput.longRoute,NativeQueryPatternCutoff.program,
      Cmd.emit,Block.size,testCode,Expr.emit]
    omega
  intro i hi
  have hwhole := whole (longOffset frame+i) (by rw [wholeLen]; omega)
  have hsub := sub i hi
  change R[pc+(longOffset frame+i)]? =
    ((NativeBoundedFallbackQueryInput.program frame).emit.code pc)[longOffset frame+i]? at hwhole
  change ((NativeBoundedFallbackQueryInput.program frame).emit.code pc)[longOffset frame+i]? =
    (NativeBoundedFallbackQueryInput.longRoute.emit.code (longPc frame pc))[i]? at hsub
  calc
    R[(pc+longOffset frame)+i]? = R[pc+(longOffset frame+i)]? := by congr 1 <;> omega
    _ = ((NativeBoundedFallbackQueryInput.program frame).emit.code pc)[longOffset frame+i]? := hwhole
    _ = (NativeBoundedFallbackQueryInput.longRoute.emit.code (longPc frame pc))[i]? := hsub
