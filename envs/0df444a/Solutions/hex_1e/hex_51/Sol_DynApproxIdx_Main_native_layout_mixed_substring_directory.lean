-- Prove2me | solution 1 for DynApproxIdx.Main.native_layout_mixed_substring_directory
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:16:31.2212+00:00
-- url     : https://prove2.me/submissions/7783d78b-b02f-4565-848e-347e599cf349

import Definitions.hex_92.hex_f9.Def_DynApproxIdx_Main_NativeMixedFringeDirectory
open DynBrooks DynApproxIdx.Main RangeTree.RAM NativeNumericFormation SubstringFringeView NativeHalfFringeDispatch NativeMixedFringeDirectory
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000
private theorem blen (code : Block) (pc : ℕ) : (code.code pc).length=code.size := by
  induction code generalizing pc <;> simp [Block.code, Block.size, *] <;> omega
private theorem leftAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P e A := by
  intro j hj;exact (h j (by simp;omega)).trans (List.getElem?_append_left hj)
private theorem afterAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P (e+A.length) B := by
  intro j hj;have where_:=h (A.length+j) (by simp;omega)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at where_
  simpa only [Nat.add_assoc] using where_
private theorem prepLength (pc : ℕ) :
    pc+(NativePrepareSerializedSidePlan.code pc).length=NativePrepareSerializedSidePlan.endAt pc := by
  let a:=NativePartitionArmArguments.program.emit.size
  let b:=NativeSideRequestInput.program.emit.size
  let c:=NativePreparePartitionPlane.cursors.emit.size
  let d:=TemporarySideJournal.route.emit.size
  let e:=NativeMaterializedQuerySide.save.emit.size
  let f:=NativeReadSideBatch.advance.emit.size
  rw [NativePrepareSerializedSidePlan.code,List.length_append,blen,NativePreparePartitionPlane.code,List.length_append,blen,List.length_append,blen,
    NativeReadSideBatch.code,List.length_append,List.length_append,List.length_append,blen,NativeMaterializedQuerySide.code,List.length_append,blen,
    TemporarySideJournal.lookupCode,List.length_append,blen]
  change pc+(a+(b+(c+(4+(d+12+e)+f+1))))=pc+a+b+c+4+d+12+e+f+1
  omega

private theorem beforePairLength (pc : ℕ) :
    pc+(NativePrepareBothFringeSides.code pc).length=NativePrepareBothFringeSides.endAt pc := by
  rw [NativePrepareBothFringeSides.code,List.length_append,List.length_append,List.length_append,blen,blen]
  have first:=prepLength pc
  have second:=prepLength (NativePrepareBothFringeSides.rightAt pc)
  unfold NativePrepareBothFringeSides.endAt NativePrepareBothFringeSides.backAt
  rw [←second]
  unfold NativePrepareBothFringeSides.rightAt NativePrepareBothFringeSides.moveAt
  rw [←first]
  omega

private theorem tagLen (pc both : ℕ) :
    pc+(NativeFringeModeDispatch.code pc both).length=oneAt pc := by
  rw [NativeFringeModeDispatch.code,List.length_append,blen]
  rfl
private theorem soloLen (pc : ℕ) :
    oneAt pc+(NativeRefreshSampledSolo.program (oneAt pc) .pairs).length=oneEnd pc := by
  rw [NativeRefreshSampledSolo.program,List.length_append,List.length_append,blen,blen,NativeSampledFringeArm.program,List.length_append,blen]
  have pre:=prepLength (oneAt pc)
  unfold oneEnd NativeRefreshSampledSolo.refreshAt NativeRefreshSampledSolo.publishAt
  rw [←pre]
  omega

private theorem pairLen (pc : ℕ) :
    pc+(NativeRefreshSampledPair.program pc .pairs).length=NativeRefreshSampledPair.refreshAt pc .pairs+NativeRefreshJournaledFringes.program.emit.size := by
  rw [NativeRefreshSampledPair.program,List.length_append,blen,NativeRunSampledFringePair.program,List.length_append,blen]
  have main:=beforePairLength pc
  unfold NativeRefreshSampledPair.refreshAt
  rw [←main]
  omega

private theorem dispatchLen (pc : ℕ) : pc+(NativeHalfFringeDispatch.code pc).length=NativeHalfFringeDispatch.endAt pc := by
  have pr:=tagLen pc (NativeHalfFringeDispatch.bothAt pc)
  have sr:=soloLen pc
  have br:=pairLen (NativeHalfFringeDispatch.bothAt pc)
  change _=NativeHalfFringeDispatch.endAt pc at br
  have j : NativeHalfFringeDispatch.bothAt pc=oneEnd pc+1 := rfl
  simp only [NativeHalfFringeDispatch.code,List.length_append,List.length_cons,List.length_nil]
  omega

private theorem halfLen (pc : ℕ) : pc+(NativeRunSampledLayer.code pc).length=NativeRunSampledLayer.endAt pc := by
  have h:=dispatchLen (NativePrepareSampledLayer.endAt pc)
  change (pc+NativePrepareSampledLayer.program.emit.size)+_=NativeRunSampledLayer.endAt pc at h
  rw [NativeRunSampledLayer.code,List.length_append,blen]
  omega

private theorem guardLen (pc : ℕ) : pc+(NativeFringePhaseControl.guard pc (selectAt pc) (exitAt pc)).length=selectAt pc := by
  rw [NativeFringePhaseControl.guard,List.length_append,blen];simp [selectAt,NativeBranchBoundedUnsigned.code];omega

private theorem selectLen (pc : ℕ) : (selectAt pc)+(NativeWordFringePhaseSelect.code (selectAt pc) (halfAt pc) (runAt pc)).length=runAt pc := by
  rw [NativeWordFringePhaseSelect.code,List.length_append,blen];simp [runAt,NativeBranchBoundedUnsigned.code];omega

theorem solution : NativeMixedFringeDirectory.Layout := by
  intro pc P here
  have first := leftAt here
  have sel := afterAt (A:=NativeFringePhaseControl.guard pc (selectAt pc) (exitAt pc)) here
  rw [guardLen] at sel
  have selCode:=leftAt sel
  have body:=afterAt (A:=NativeWordFringePhaseSelect.code (selectAt pc) (halfAt pc) (runAt pc)) sel
  rw [selectLen] at body
  have runCode:=leftAt body
  have skip:=afterAt (A:=NativeRunJournaledLayer.program.emit.code (runAt pc)) body
  rw [blen] at skip
  change At P (runEnd pc) _ at skip
  have jump : P[runEnd pc]?=some (.jmp (advanceAt pc)) := by simpa using skip 0 (by simp)
  have half:=afterAt (A:=[(Instr.jmp (advanceAt pc))]) skip
  change At P (halfAt pc) _ at half
  have halfCode:=leftAt half
  have next:=afterAt (A:=NativeRunSampledLayer.code (halfAt pc)) half
  rw [halfLen] at next
  refine ⟨first,selCode,runCode,jump,halfCode,next,?_⟩
  have g:=guardLen pc
  have s:=selectLen pc
  have h:=halfLen (halfAt pc)
  have hr : halfAt pc=runAt pc+NativeRunJournaledLayer.program.emit.size+1 := rfl
  change (halfAt pc)+_=advanceAt pc at h
  have final : exitAt pc=advanceAt pc+NativeFringePhaseControl.advanceCursor.emit.size+1 := rfl
  simp only [NativeMixedFringeDirectory.code,NativeFringePhaseControl.advance,List.length_append,List.length_cons,List.length_nil,blen]
  omega
