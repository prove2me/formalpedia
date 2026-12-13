-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_handler_core_bounded_update_layout
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T21:39:09.597241+00:00
-- url     : https://prove2.me/submissions/f0b543c9-ab9a-42c3-8170-8be836acb2e9

import Definitions.hex_a2.hex_8d.Def_DynApproxIdx_Main_NativeGoodHandlerCoreBoundedUpdateLayout

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.FixedScaleDispatch (startPc endPc commitPc routine)
open DynApproxIdx.Main.NativeGoodHandlerCoreBounded (machineOf)
open DynApproxIdx.Main.NativeBoundedFixedScaleResidualDispatch (handler)
open DynApproxIdx.Main.NativeBoundedInstallUpdateHandlers (updates)
open DynApproxIdx.Main.FixedScaleController (initProgram)

private theorem lengthCode (b : Block) (pc : ℕ) : (b.code pc).length=b.size := by
  induction b generalizing pc <;> simp [Block.code,Block.size, *] <;> omega

private theorem partAt (left body right : Program) : At (left++body++right) left.length body := by
  intro i ib
  rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_left ib]

theorem solution : NativeGoodHandlerCoreBoundedUpdateLayout.Spec := by
  intro levels power goodEdit goodQuery
  dsimp [NativeGoodHandlerCoreBoundedUpdateLayout.Spec]
  let next:=startPc levels power
  let entry:=endPc next
  let up:=NativeBoundedInstallUpdateHandlers.updates (commitPc next) goodEdit entry
  let ret:=commitPc next
  let hard:=entry+up.length
  let preCode:=(initProgram levels power).emit.code 0++routine next entry hard
  have preCodeLength : preCode.length=entry := by
    simp only [preCode,routine,List.length_append,lengthCode,List.length_cons,List.length_nil,
      startPc,entry,next]
    change (initProgram levels power).emit.size+(_+2+34+DynApproxIdx.Main.FixedScaleDispatch.increment.emit.size+1)=_
    unfold endPc commitPc DynApproxIdx.Main.FixedScaleDispatch.frontPc
    omega
  have machineEq : machineOf levels power goodEdit goodQuery =
      preCode++up++handler NativeFallbackEditFrame.base hard (commitPc next) goodQuery := by
    simp only [machineOf,NativeBoundedFixedScaleResidualDispatch.program,
      FixedScaleDispatch.machine,preCode,up,hard,next,entry]
  have hAtBlock:=partAt preCode up (handler NativeFallbackEditFrame.base hard (commitPc next) goodQuery)
  rw [preCodeLength] at hAtBlock
  simpa only [machineEq] using hAtBlock
