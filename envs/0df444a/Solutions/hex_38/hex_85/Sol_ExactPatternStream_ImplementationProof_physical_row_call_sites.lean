-- Prove2me | solution 1 for ExactPatternStream.ImplementationProof.physical_row_call_sites
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:56:42.971425+00:00
-- url     : https://prove2.me/submissions/5da4cef0-e903-407d-973b-bff3760e57c2

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation

/- Stage.StraightLine -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem inline_append (pre Q next : Program) (i : ℕ) (hi : i< Q.length) :
    (pre++Q++next)[pre.length+i]?=Q[i]? := by
  rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]

end ExactPatternStream.MachineProof
end

/- Stage.InlineBoundary -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem atBoundary_append (pre Q post : Program) (s : ℕ) (hs : s≤ Q.length) :
    AtBoundary (pre ++ (Q.take s).map (offsetInstr pre.length) ++ post) Q pre.length s := by
  intro i hi
  rw [inline_append pre _ post i (by simpa [List.length_take,Nat.min_eq_left hs] using hi)]
  simp [hi]

end ExactPatternStream.MachineProof
end

/- Stage.ProjectionJobScanCode -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem job_scan_append (pre post : Program) (hit miss : ℕ) :
    JobScanAt (pre++jobScanCode pre.length hit miss++post) pre.length hit miss := by
  let a:=stackPadTest miss
  let b:=jobTagArgs.map Assignment.instr
  let c:=getFieldCode
  let d:=slotDispatchCode (pre.length+32)
  let e : Program := [.bor 20 30 30,.jmp hit,.sub 30 30 23,.jmp pre.length]
  have al : a.length=4 := rfl
  have bl : b.length=5 := rfl
  have cl : c.length=16 := rfl
  have dl : d.length=5 := rfl
  have tail (j : ℕ) (small : j<4) : (pre++jobScanCode pre.length hit miss++post)[pre.length+30+j]?=e[j]? := by
    have atEnd:=inline_append (pre++a++b++c++d) e post j (show j< e.length from small)
    rw [List.length_append,List.length_append,List.length_append,List.length_append,al,bl,cl,dl] at atEnd
    simpa only [jobScanCode,a,b,c,d,e,List.append_assoc] using atEnd
  constructor
  · intro j h
    simpa only [jobScanCode,a,b,c,d,e,List.append_assoc] using
      inline_append pre a (b++c++d++e++post) j (al ▸ h)
  · intro j h
    have a2:=inline_append (pre++a) b (c++d++e++post) j (bl ▸ h)
    rw [List.length_append,al] at a2
    simpa only [jobScanCode,a,b,c,d,e,List.append_assoc,List.getElem?_map] using a2
  · intro j h
    have a3:=inline_append (pre++a++b) c (d++e++post) j (cl ▸ h)
    rw [List.length_append,List.length_append,al,bl] at a3
    simpa only [jobScanCode,a,b,c,d,e,List.append_assoc] using a3
  · intro j h
    have a4:=inline_append (pre++a++b++c) d (e++post) j (dl ▸ h)
    rw [List.length_append,List.length_append,List.length_append,al,bl,cl] at a4
    simpa only [jobScanCode,a,b,c,d,e,List.append_assoc] using a4
  · exact tail 0 (by decide)
  · exact tail 1 (by decide)
  · exact tail 2 (by decide)
  · exact tail 3 (by decide)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobSearchABI -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

private theorem lemma92ProjectionJobSearchABI_job_search_exit_append (pre post : Program) (dst : ℕ) :
    JobSearchExitAt (pre++jobSearchExit dst++post) pre.length dst := by
  let a:=jobSearchRestore.map Assignment.instr
  have al : a.length=2 := rfl
  constructor
  · intro j h
    simpa only [jobSearchExit,a,List.append_assoc,List.getElem?_map] using
      inline_append pre a ([.jmp dst]++post) j (al ▸ h)
  · have j:=inline_append (pre++a) [.jmp dst] post 0 (by change 0<1; decide)
    rw [List.length_append,al,Nat.add_zero,show ([.jmp dst]:Program)[0]?=some (.jmp dst) from rfl] at j
    simpa only [jobSearchExit,a,List.append_assoc] using j

theorem job_search_append (pre post : Program) (hit miss : ℕ) :
    JobSearchAt (pre++jobSearchCode pre.length hit miss++post) pre.length hit miss := by
  let a:=jobSearchEnter.map Assignment.instr
  let b:=jobScanCode (pre.length+6) (pre.length+40) (pre.length+43)
  let c:=jobSearchExit hit
  let d:=jobSearchExit miss
  have al : a.length=6 := rfl
  have bl : b.length=34 := rfl
  have cl : c.length=3 := rfl
  constructor
  · intro j h
    simpa only [jobSearchCode,a,b,c,d,List.append_assoc,List.getElem?_map] using
      inline_append pre a (b++c++d++post) j (al ▸ h)
  · have atScan:=job_scan_append (pre++a) (c++d++post) (pre.length+40) (pre.length+43)
    rw [List.length_append,al] at atScan
    simpa only [jobSearchCode,a,b,c,d,List.append_assoc] using atScan
  · have found:=lemma92ProjectionJobSearchABI_job_search_exit_append (pre++a++b) (d++post) hit
    rw [List.length_append,List.length_append,al,bl] at found
    simpa only [jobSearchCode,a,b,c,d,List.append_assoc] using found
  · have empty:=lemma92ProjectionJobSearchABI_job_search_exit_append (pre++a++b++c) post miss
    rw [List.length_append,List.length_append,List.length_append,al,bl,cl] at empty
    simpa only [jobSearchCode,a,b,c,d,List.append_assoc] using empty

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobPopWrite -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem job_pop_write_append (pre post : Program) :
    JobPopWriteAt (pre++jobPopWriteCode++post) pre.length := by
  let args:=jobPopStoreOps.map Assignment.instr
  have pl : popJobCode.length=13 := rfl
  have al : args.length=6 := rfl
  constructor
  · intro j h
    simpa only [jobPopWriteCode,args,List.append_assoc] using
      inline_append pre popJobCode (args++putFieldCode++post) j (pl ▸ h)
  · intro j h
    have pos:=inline_append (pre++popJobCode) args (putFieldCode++post) j (al ▸ h)
    rw [List.length_append,pl] at pos
    simpa only [jobPopWriteCode,args,List.append_assoc,List.getElem?_map] using pos
  · intro j h
    have pos:=inline_append (pre++popJobCode++args) putFieldCode post j h
    rw [List.length_append,List.length_append,pl,al] at pos
    simpa only [jobPopWriteCode,args,List.append_assoc] using pos

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobBankPop -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem job_bank_pop_append (pre post : Program) :
    JobBankPopAt (pre++jobBankPopCode++post) pre.length := by
  let ops:=jobBankAddressOps.map Assignment.instr
  have al : ops.length=4 := rfl
  have gl : getFieldCode.length=16 := rfl
  constructor
  · intro j h
    simpa only [jobBankPopCode,ops,List.append_assoc,List.getElem?_map] using
      inline_append pre ops (getFieldCode++jobPopWriteCode++post) j (al ▸ h)
  · intro j h
    have atRead := inline_append (pre++ops) getFieldCode (jobPopWriteCode++post) j (gl ▸ h)
    rw [List.length_append,al] at atRead
    simpa only [jobBankPopCode,ops,List.append_assoc] using atRead
  · have finish := job_pop_write_append (pre++ops++getFieldCode) post
    rw [List.length_append,List.length_append,al,gl] at finish
    simpa only [jobBankPopCode,ops,List.append_assoc] using finish

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobDispatchRAM -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem job_dispatch_append (pre post : Program) (empty : ℕ) :
    JobDispatchAt (pre++jobDispatchCode pre.length empty++post) pre.length empty := by
  let s:=jobSearchCode pre.length (pre.length+46) empty
  have sl : s.length=46 := rfl
  constructor
  · simpa only [jobDispatchCode,List.append_assoc] using job_search_append pre (jobBankPopCode++post) (pre.length+46) empty
  · have loc:=job_bank_pop_append (pre++s) post
    rw [List.length_append,sl] at loc
    simpa only [s,jobDispatchCode,List.append_assoc] using loc

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobTerminal -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof

theorem job_terminal_append (pre post : Program) (frame scan : ℕ) :
    JobTerminalAt (pre++jobTerminalCode frame scan++post) pre.length frame scan := by
  let a : Program := [.sub 35 34 17,.bltz 35 frame]
  let b := jobTerminalOps.map Assignment.instr
  have al : a.length=2 := rfl
  have bl : b.length=5 := rfl
  have start (j : ℕ) (h : j<2) :
      (pre++jobTerminalCode frame scan++post)[pre.length+j]?=a[j]? := by
    simpa only [jobTerminalCode,a,b,List.append_assoc] using inline_append pre a (b++([.jmp scan]++post)) j (al ▸ h)
  constructor
  · simpa only [a,Nat.add_zero,List.getElem?_cons_zero] using start 0 (by decide)
  · exact start 1 (by decide)
  · intro j h
    have atOp:=inline_append (pre++a) b ([.jmp scan]++post) j (bl ▸ h)
    rw [List.length_append,al] at atOp
    simpa only [jobTerminalCode,a,b,List.append_assoc,List.getElem?_map] using atOp
  · have atJ:=inline_append (pre++a++b) [.jmp scan] post 0 (by change 0<1; decide)
    rw [List.length_append,List.length_append,al,bl,Nat.add_zero,show ([.jmp scan]:Program)[0]?=some (.jmp scan) from rfl] at atJ
    simpa only [jobTerminalCode,a,b,List.append_assoc] using atJ

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobHead -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem job_kernel_head_append (pre post : Program) (frame empty : ℕ) :
    JobKernelHeadAt (pre++jobKernelHead pre.length frame empty++post) pre.length frame empty := by
  let a:=jobDispatchCode pre.length empty
  have al : a.length=111 := rfl
  constructor
  · simpa only [jobKernelHead,List.append_assoc] using job_dispatch_append pre (jobTerminalCode frame pre.length++post) empty
  · have t:=job_terminal_append (pre++a) post frame pre.length
    rw [List.length_append,al] at t
    simpa only [a,jobKernelHead,List.append_assoc] using t

end ExactPatternStream.HashProof
end

/- Stage.ProjectionInteriorReturn -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem frame_tail_append (pre post : Program) (scan : ℕ) :
    JobFrameTailAt (pre++frameTailCode pre.length scan++post) pre.length scan := by
  let a:=frameTagOps.map Assignment.instr
  let b : Program := [.bltz 35 (pre.length+4),.jmp (pre.length+43)]
  let e:=jobChildrenArgs.map Assignment.instr
  let f:=putFieldCode
  let g:=frameResumeOps.map Assignment.instr
  let h : Program := [.jmp scan]
  have atBlock (x y z : Program) (eqn : x++y++z=frameTailCode pre.length scan)
      (j : ℕ) (hj : j < y.length) :
      (pre++frameTailCode pre.length scan++post)[pre.length+x.length+j]?=y[j]? := by
    have hh:=inline_append (pre++x) y (z++post) j hj
    simpa only [←eqn,List.length_append,List.append_assoc] using hh
  have atA:=atBlock [] a (b++e++f++g++h) (by simp [frameTailCode,jobChildrenCode,a,b,e,f,g,h,List.append_assoc])
  have atB:=atBlock a b (e++f++g++h) (by simp [frameTailCode,jobChildrenCode,a,b,e,f,g,h,List.append_assoc])
  have atE:=atBlock (a++b) e (f++g++h) (by simp [frameTailCode,jobChildrenCode,a,b,e,f,g,h,List.append_assoc])
  have atF:=atBlock (a++b++e) f (g++h) (by simp [frameTailCode,jobChildrenCode,a,b,e,f,g,h,List.append_assoc])
  have atG:=atBlock (a++b++e++f) g h (by simp [frameTailCode,jobChildrenCode,a,b,e,f,g,h,List.append_assoc])
  have atH:=atBlock (a++b++e++f++g) h [] (by simp [frameTailCode,jobChildrenCode,a,b,e,f,g,h,List.append_assoc])
  have a0 : ([]:Program).length=0 := rfl
  have ab : (a++b).length=4 := rfl
  have abef : (a++b++e++f).length=43 := rfl
  exact ⟨fun j hj=> by simpa only [a0,Nat.add_zero,a,List.getElem?_map] using atA j hj,
    atB 0 (by change 0 < 2; decide),atB 1 (by change 1 < 2; decide),
    fun j hj=> by simpa only [ab,e,List.getElem?_map] using atE j hj,fun j hj=> atF j hj,
    fun j hj=> by simpa only [abef,g,List.getElem?_map] using atG j hj,atH 0 (by change 0 < 1; decide)⟩

end ExactPatternStream.HashProof
end

/- Stage.ProjectionFrameCall -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem frame_call_append (pre post : Program) :
    FrameCallAt (pre++frameCallCode pre.length++post) pre.length := by
  let args := projectionFrameArgs.map Assignment.instr
  have len : args.length=15 := rfl
  constructor
  · intro j h
    have a := inline_append pre args (packedRoundUpdateCode.map (offsetInstr (pre.length+15))++post) j
      (by simpa [args] using h)
    simpa only [frameCallCode,args,List.append_assoc,List.getElem?_map] using a
  · have k := atBoundary_append (pre++args) packedRoundUpdateCode post packedRoundUpdateCode.length le_rfl
    simpa only [List.length_append,len,args,frameCallCode,List.take_length,List.append_assoc] using k

end ExactPatternStream.HashProof
end

/- Stage.ProjectionJobStart -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem job_start_append (pre post : Program) (scan : ℕ) :
    JobStartAt (pre++jobStartCode scan++post) pre.length scan := by
  let a:=jobStartOps.map Assignment.instr
  let b:=putFieldCode
  let tail : Program := [.bor 12 19 19,.jmp scan]
  have al : a.length=9 := rfl
  have bl : b.length=26 := rfl
  have atEnd (j : ℕ) (h : j<2) : (pre++jobStartCode scan++post)[pre.length+35+j]?=tail[j]? := by
    have atJ:=inline_append (pre++a++b) tail post j (show j< tail.length from h)
    rw [List.length_append,List.length_append,al,bl] at atJ
    simpa only [a,b,tail,jobStartCode,List.append_assoc] using atJ
  constructor
  · intro j h
    simpa only [a,b,tail,jobStartCode,List.append_assoc,List.getElem?_map] using
      inline_append pre a (b++(tail++post)) j (al ▸ h)
  · intro j h
    have pos:=inline_append (pre++a) b (tail++post) j (bl ▸ h)
    rw [List.length_append,al] at pos
    simpa only [a,b,tail,jobStartCode,List.append_assoc] using pos
  · exact atEnd 0 (by decide)
  · exact atEnd 1 (by decide)

end ExactPatternStream.HashProof
end

/- Stage.ProjectionPushRAM -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem projection_push_append (pre post : Program) (done : ℕ) :
    ProjectionPushAt (pre++projectionPushCode pre.length done++post) pre.length done := by
  let a:=jobStartCode (pre.length+37)
  let b:=jobKernelHead (pre.length+37) (pre.length+156) done
  let c:=frameCallCode (pre.length+156)
  let e:=frameTailCode (pre.length+272) (pre.length+37)
  have al : a.length=37 := rfl
  have bl : b.length=119 := rfl
  have cl : c.length=116 := rfl
  have ab : (pre++a++b).length=pre.length+156 := by rw [List.length_append,List.length_append,al,bl]
  have abc : (pre++a++b++c).length=pre.length+272 := by rw [List.length_append,ab,cl]
  constructor
  · simpa only [projectionPushCode,a,b,c,e,List.append_assoc] using job_start_append pre (b++(c++(e++post))) (pre.length+37)
  · have h:=job_kernel_head_append (pre++a) (c++(e++post)) (pre.length+156) done
    rw [List.length_append,al] at h
    simpa only [projectionPushCode,a,b,c,e,List.append_assoc] using h
  · have f:=frame_call_append (pre++a++b) (e++post)
    rw [ab] at f
    simpa only [projectionPushCode,a,b,c,e,List.append_assoc] using f
  · have tail:=frame_tail_append (pre++a++b++c) post (pre.length+37)
    rw [abc] at tail
    simpa only [projectionPushCode,a,b,c,e,List.append_assoc] using tail

end ExactPatternStream.HashProof
end

/- Stage.ProjectionParserRoute -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem projection_bit_append (pre post : Program) (done : ℕ) :
    ProjectionBitAt (pre++projectionBitCode pre.length done++post) pre.length done := by
  let a:=projectionBitOps.map Assignment.instr
  let b : Program := [.bltz 55 done]
  let e:=projectionBitEmitOps.map Assignment.instr
  let f:=projectionPushCode (pre.length+10) done
  have al : a.length=6 := rfl
  have bl : b.length=1 := rfl
  have el : e.length=3 := rfl
  constructor
  · intro j hj
    simpa only [projectionBitCode,a,b,e,f,List.append_assoc,List.getElem?_map] using
      inline_append pre a (b++e++f++post) j (al ▸ hj)
  · have h:=inline_append (pre++a) b (e++f++post) 0 (show 0 < b.length by change 0 < 1; decide)
    rw [List.length_append,al,Nat.add_zero] at h
    simpa only [projectionBitCode,a,b,e,f,List.append_assoc,List.getElem?_cons_zero] using h
  · intro j hj
    have h:=inline_append (pre++a++b) e (f++post) j (el ▸ hj)
    rw [List.length_append,List.length_append,al,bl] at h
    simpa only [projectionBitCode,a,b,e,f,List.append_assoc,List.getElem?_map] using h
  · have h:=projection_push_append (pre++a++b++e) post done
    rw [List.length_append,List.length_append,List.length_append,al,bl,el] at h
    simpa only [projectionBitCode,a,b,e,f,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionLabelPause -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem pause_label_append (pre post : Program) : PauseLabelAt (pre++pauseLabelCode++post) pre.length := by
  let a:=pauseLabelArgs.map Assignment.instr
  let b:=putFieldCode
  let e:Program:=[.bor 12 19 19]
  have al : a.length=14 := rfl
  have bl : b.length=26 := rfl
  constructor
  · intro j hj
    simpa only [a,b,e,pauseLabelCode,List.append_assoc,List.getElem?_map] using
      inline_append pre a (b++(e++post)) j (al ▸ hj)
  · intro j hj
    have h:=inline_append (pre++a) b (e++post) j (bl ▸ hj)
    rw [List.length_append,al] at h
    simpa only [pauseLabelCode,a,b,e,List.append_assoc] using h
  · have h:=inline_append (pre++a++b) e post 0 (show 0 < e.length by decide)
    rw [List.length_append,List.length_append,al,bl,Nat.add_zero] at h
    simpa only [pauseLabelCode,a,b,e,List.append_assoc,Nat.add_assoc,List.getElem?_cons_zero] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionLabelResume -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem resume_label_append (pre post : Program) : ResumeLabelAt (pre++resumeLabelCode++post) pre.length := by
  let a:=resumeLabelArgs.map Assignment.instr
  let b:=getFieldCode
  let e:=resumeLabelDecode.map Assignment.instr
  have al : a.length=9 := rfl
  have bl : b.length=16 := rfl
  constructor
  · intro j hj
    simpa only [resumeLabelCode,a,b,e,List.append_assoc,List.getElem?_map] using inline_append pre a (b++e++post) j (al ▸ hj)
  · intro j hj
    have h:=inline_append (pre++a) b (e++post) j (bl ▸ hj)
    rw [List.length_append,al] at h
    simpa only [resumeLabelCode,a,b,e,List.append_assoc] using h
  · intro j hj
    have h:=inline_append (pre++a++b) e post j (show j < e.length from hj)
    rw [List.length_append,List.length_append,al,bl] at h
    simpa only [resumeLabelCode,a,b,e,List.append_assoc,List.getElem?_map] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionWordLoop -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem projection_word_append (pre post : Program) (done : ℕ) :
    ProjectionWordAt (pre++projectionWordCode pre.length done++post) pre.length done := by
  let a:=projectionWordCount.map Assignment.instr
  let b : Program := [.bltz 54 done]
  let e:=projectionWordSelect.map Assignment.instr
  let f:=projectionBitCode (pre.length+6) pre.length
  have al : a.length=2 := rfl
  have bl : b.length=1 := rfl
  have el : e.length=3 := rfl
  constructor
  · intro j hj
    simpa only [projectionWordCode,a,b,e,f,List.append_assoc,List.getElem?_map] using
      inline_append pre a (b++e++f++post) j (al ▸ hj)
  · have h:=inline_append (pre++a) b (e++f++post) 0 (show 0 < b.length by change 0 < 1; decide)
    rw [List.length_append,al,Nat.add_zero] at h
    simpa only [projectionWordCode,a,b,e,f,List.append_assoc,List.getElem?_cons_zero] using h
  · intro j hj
    have h:=inline_append (pre++a++b) e (f++post) j (el ▸ hj)
    rw [List.length_append,List.length_append,al,bl] at h
    simpa only [projectionWordCode,a,b,e,f,List.append_assoc,List.getElem?_map] using h
  · have h:=projection_bit_append (pre++a++b++e) post pre.length
    rw [List.length_append,List.length_append,List.length_append,al,bl,el] at h
    simpa only [projectionWordCode,a,b,e,f,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionCallbackContinue -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM SoundProof

set_option maxRecDepth 4096 in
theorem projection_callback_continue_append (pre post : Program) :
    ProjectionCallbackContinueAt (pre++projectionCallbackContinueCode pre.length++post) pre.length := by
  let w:=projectionWordCode (pre.length+34) (pre.length+373)
  have rl : resumeLabelCode.length=34 := rfl
  have wl : w.length=339 := rfl
  constructor
  · simpa only [projectionCallbackContinueCode,List.append_assoc] using resume_label_append pre (w++pauseLabelCode++post)
  · have h:=projection_word_append (pre++resumeLabelCode) (pauseLabelCode++post) (pre.length+373)
    rw [List.length_append,rl] at h
    simpa only [projectionCallbackContinueCode,List.append_assoc] using h
  · have h:=pause_label_append (pre++resumeLabelCode++w) post
    rw [List.length_append,List.length_append,rl,wl,show pre.length+34+339=pre.length+373 by omega] at h
    simpa only [w,projectionCallbackContinueCode,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionFlushTransfer -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem flush_transfer_append (pre post : Program) :
    FlushTransferAt (pre++flushTransferCode++post) pre.length := by
  constructor <;> first
  | intro j hj
    have h:=inline_append pre flushTransferCode post
    first
    | simpa [flushTransferCode,List.getElem?_append_left (show j < (flushLoadArgs.map Assignment.instr).length from hj),
        List.getElem?_map] using h j (show j < flushTransferCode.length by change j < 62; omega)
    | simpa only [flushTransferCode,List.append_assoc,Nat.add_assoc,
        List.getElem?_append_right (show (flushLoadArgs.map Assignment.instr).length ≤ 4+j by change 4 ≤ 4+j; omega),
        show (flushLoadArgs.map Assignment.instr).length=4 from rfl,Nat.add_sub_cancel_left,
        List.getElem?_append_left (show j < getFieldCode.length from hj)] using
        h (4+j) (show 4+j < flushTransferCode.length by change 4+j < 62; omega)
    | have A : (pre++flushLoadArgs.map Assignment.instr++getFieldCode).length=pre.length+20 := by simp only [List.length_append]; rfl
      have B:=inline_append (pre++flushLoadArgs.map Assignment.instr++getFieldCode) (flushMoveOps.map Assignment.instr)
        (putFieldCode++([.bor 12 19 19]++post)) j (show j < (flushMoveOps.map Assignment.instr).length from hj)
      rw [A] at B
      simpa only [flushTransferCode,List.append_assoc,List.getElem?_map] using B
    | have A : (pre++flushLoadArgs.map Assignment.instr++getFieldCode++flushMoveOps.map Assignment.instr).length=pre.length+35 := by simp only [List.length_append]; rfl
      have B:=inline_append (pre++flushLoadArgs.map Assignment.instr++getFieldCode++flushMoveOps.map Assignment.instr)
        putFieldCode ([.bor 12 19 19]++post) j (show j < putFieldCode.length from hj)
      rw [A] at B
      simpa only [flushTransferCode,List.append_assoc] using B
  | have A : (pre++flushLoadArgs.map Assignment.instr++getFieldCode++flushMoveOps.map Assignment.instr++putFieldCode).length=pre.length+61 := by simp only [List.length_append]; rfl
    have B:=inline_append (pre++flushLoadArgs.map Assignment.instr++getFieldCode++flushMoveOps.map Assignment.instr++putFieldCode)
      [.bor 12 19 19] post 0 (by decide)
    rw [A] at B
    simpa only [flushTransferCode,List.append_assoc,Nat.add_zero,List.getElem?_cons_zero] using B

end ExactPatternStream.HashProof
end

/- Stage.ProjectionFlushLoop -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem flush_projection_append (pre post : Program) (done : Nat) :
    FlushProjectionAt (pre++flushProjectionCode pre.length done++post) pre.length done := by
  let a:=flushGuardOps.map Assignment.instr
  let b : Program:=[.bltz 10 done]
  let c:=flushTransferCode
  let d:=jobKernelHead (pre.length+65) (pre.length+184) pre.length
  let e:=frameCallCode (pre.length+184)
  let f:=frameTailCode (pre.length+300) (pre.length+65)
  have al : a.length=2 := rfl
  have bl : b.length=1 := rfl
  have cl : c.length=62 := rfl
  have dl : d.length=119 := rfl
  have el : e.length=116 := rfl
  have ab : (pre++a++b).length=pre.length+3 := by rw [List.length_append,List.length_append,al,bl]
  have abc : (pre++a++b++c).length=pre.length+65 := by rw [List.length_append,ab,cl]
  have abcd : (pre++a++b++c++d).length=pre.length+184 := by rw [List.length_append,abc,dl]
  have abcde : (pre++a++b++c++d++e).length=pre.length+300 := by rw [List.length_append,abcd,el]
  constructor
  · intro j hj
    simpa only [flushProjectionCode,a,b,c,d,e,f,List.append_assoc,List.getElem?_map] using
      inline_append pre a (b++c++d++e++f++post) j (show j < a.length from hj)
  · have h:=inline_append (pre++a) b (c++d++e++f++post) 0 (show 0 < b.length from Nat.zero_lt_succ 0)
    rw [List.length_append,al,Nat.add_zero] at h
    simpa only [flushProjectionCode,a,b,c,d,e,f,List.append_assoc,List.getElem?_cons_zero] using h
  · have h:=flush_transfer_append (pre++a++b) (d++e++f++post)
    rw [ab] at h
    simpa only [flushProjectionCode,a,b,c,d,e,f,List.append_assoc] using h
  · have h:=job_kernel_head_append (pre++a++b++c) (e++f++post) (pre.length+184) pre.length
    rw [abc] at h
    simpa only [flushProjectionCode,a,b,c,d,e,f,List.append_assoc] using h
  · have h:=frame_call_append (pre++a++b++c++d) (f++post)
    rw [abcd] at h
    simpa only [flushProjectionCode,a,b,c,d,e,f,List.append_assoc] using h
  · have h:=frame_tail_append (pre++a++b++c++d++e) post (pre.length+65)
    rw [abcde] at h
    simpa only [flushProjectionCode,a,b,c,d,e,f,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionHeapHashEnd -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof

theorem heap_hash_end_append (pre post : Program) :
    HeapHashEndAt (pre++heapHashEndCode++post) pre.length := by
  constructor
  · intro j hj
    have left : j < heapHashEndCode.length := by change j < 12; omega
    rw [List.getElem?_append_left (by simp [left]),List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    rw [heapHashEndCode,List.getElem?_map,List.getElem?_append_left hj]
  · intro j hj
    have left : 5+j < heapHashEndCode.length := by change 5+j < 12; omega
    rw [Nat.add_assoc,List.getElem?_append_left (by simp [left]),List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    rw [heapHashEndCode,List.getElem?_map,List.getElem?_append_right (show heapHashEndArgs.length ≤ 5+j by change 5 ≤ 5+j; omega)]
    simp [heapHashEndArgs]

end ExactPatternStream.HashProof
end

/- Stage.ProjectionParserPadding -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem projection_pad_append (pre post : Program) (done : ℕ) :
    ProjectionPadAt (pre++projectionPadCode pre.length done++post) pre.length done := by
  let a:=projectionPadOps.map Assignment.instr
  have al : a.length=5 := rfl
  constructor
  · intro j hj
    simpa only [a,projectionPadCode,List.append_assoc,List.getElem?_map] using
      inline_append pre a (projectionWordCode (pre.length+5) done++post) j (al ▸ hj)
  · have h:=projection_word_append (pre++a) post done
    rw [List.length_append,al] at h
    simpa only [projectionPadCode,a,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionParsedHashReturn -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

set_option maxRecDepth 4096 in
theorem projection_hash_return_append (pre post : Program) :
    ProjectionHashReturnAt (pre++projectionHashReturnCode pre.length++post) pre.length := by
  let a:=projectionPadCode pre.length (pre.length+344)
  let b:=flushProjectionCode (pre.length+344) (pre.length+695)
  let c:=heapHashEndCode
  have al : a.length=344 := rfl
  have bl : b.length=351 := rfl
  have ab : (pre++a++b).length=pre.length+695 := by rw [List.length_append,List.length_append,al,bl]
  constructor
  · simpa only [projectionHashReturnCode,a,b,c,List.append_assoc] using
      projection_pad_append pre (b++c++post) (pre.length+344)
  · have h:=flush_projection_append (pre++a) (c++post) (pre.length+695)
    rw [List.length_append,al] at h
    simpa only [projectionHashReturnCode,a,b,c,List.append_assoc] using h
  · have h:=heap_hash_end_append (pre++a++b) post
    rw [ab] at h
    simpa only [projectionHashReturnCode,a,b,c,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionLabelReturn -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof SoundProof PackedRAM

set_option maxRecDepth 4096 in
theorem projection_last_label_append (pre post : Program) :
    ProjectionLastLabelAt (pre++projectionLastLabelCode pre.length++post) pre.length := by
  let a:=projectionWordCode pre.length (pre.length+339)
  let b:=projectionHashReturnCode (pre.length+339)
  have al : a.length=339 := rfl
  constructor
  · simpa only [projectionLastLabelCode,a,b,List.append_assoc] using
      projection_word_append pre (b++post) (pre.length+339)
  · have h:=projection_hash_return_append (pre++a) post
    rw [List.length_append,al] at h
    simpa only [projectionLastLabelCode,a,b,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionCallbackHashReturn -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof SoundProof PackedRAM

theorem projection_callback_end_append (pre post : Program) :
    ProjectionCallbackEndAt (pre++projectionCallbackEndCode pre.length++post) pre.length := by
  have len : resumeLabelCode.length=34 := rfl
  constructor
  · simpa only [projectionCallbackEndCode,List.append_assoc] using
      resume_label_append pre (projectionLastLabelCode (pre.length+34)++post)
  · have site:=projection_last_label_append (pre++resumeLabelCode) post
    rw [List.length_append,len] at site
    simpa only [projectionCallbackEndCode,List.append_assoc] using site

end ExactPatternStream.HashProof
end

/- Stage.FirstLearnedGroupDispatch -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof

set_option maxRecDepth 8192 in
theorem replay_group_append (pre post : Program) :
    ReplayGroupAt (pre++replayGroupCode pre.length++post) pre.length := by
  let a:=replayDispatchOps.map Assignment.instr
  let b:Program:=[.bltz 59 (pre.length+424)]
  let m:=projectionCallbackContinueCode (pre.length+9)
  let j:Program:=[.jmp pre.length]
  let z:=projectionCallbackEndCode (pre.length+424)
  have al:a.length=8 := rfl
  have ml:m.length=414 := rfl
  have atB:(pre++a).length=pre.length+8 := by rw [List.length_append,al]
  have atM:(pre++a++b).length=pre.length+9 := by rw [List.length_append,atB];rfl
  have atJ:(pre++a++b++m).length=pre.length+423 := by rw [List.length_append,atM,ml]
  have atZ:(pre++a++b++m++j).length=pre.length+424 := by rw [List.length_append,atJ];rfl
  constructor
  · intro i hi
    have h:=inline_append pre a (b++m++j++z++post) i (al ▸ hi)
    simpa only [a,replayGroupCode,List.append_assoc,List.getElem?_map] using h
  · have h:=inline_append (pre++a) b (m++j++z++post) 0 (by change 0 < 1;decide)
    rw [atB,Nat.add_zero] at h
    simpa only [b,replayGroupCode,List.append_assoc,List.getElem?_cons_zero] using h
  · have h:=projection_callback_continue_append (pre++a++b) (j++z++post)
    rw [atM] at h
    simpa only [replayGroupCode,List.append_assoc] using h
  · have h:=inline_append (pre++a++b++m) j (z++post) 0 (by change 0 < 1;decide)
    rw [atJ,Nat.add_zero] at h
    simpa only [j,replayGroupCode,List.append_assoc,List.getElem?_cons_zero] using h
  · have h:=projection_callback_end_append (pre++a++b++m++j) post
    rw [atZ] at h
    simpa only [replayGroupCode,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.FirstLearnedGroupHash -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM SoundProof

set_option maxRecDepth 8192 in
theorem learned_group_append (pre post : Program) :
    LearnedGroupAt (pre++learnedGroupCode pre.length++post) pre.length := by
  let a:=projectionCallbackContinueCode pre.length
  let b:=replayGroupCode (pre.length+414)
  constructor
  · simpa only [learnedGroupCode,a,b,List.append_assoc] using projection_callback_continue_append pre (b++post)
  · have h:=replay_group_append (pre++a) post
    rw [List.length_append,show a.length=414 from rfl] at h
    simpa only [learnedGroupCode,a,b,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedSlot -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem seed_slot_append (pre post : Program) : SeedSlotAt (pre++seedSlotCode++post) pre.length := by
  let a:=seedLoadArgs.map Assignment.instr
  let b:=getFieldCode
  let c:=seedStoreArgs.map Assignment.instr
  have al : a.length=4 := rfl
  have bl : b.length=16 := rfl
  have cl : c.length=8 := rfl
  constructor
  · intro j h
    simpa only [seedSlotCode,a,b,c,List.append_assoc,List.getElem?_map] using inline_append pre a (b++(c++(putFieldCode++post))) j (al ▸ h)
  · intro j h
    have item:=inline_append (pre++a) b (c++(putFieldCode++post)) j (bl ▸ h)
    rw [List.length_append,al] at item
    simpa only [seedSlotCode,a,b,c,List.append_assoc] using item
  · intro j h
    have item:=inline_append (pre++a++b) c (putFieldCode++post) j (cl ▸ h)
    rw [List.length_append,List.length_append,al,bl] at item
    simpa only [seedSlotCode,a,b,c,List.append_assoc,List.getElem?_map] using item
  · intro j h
    have item:=inline_append (pre++a++b++c) putFieldCode post j h
    rw [List.length_append,List.length_append,List.length_append,al,bl,cl] at item
    simpa only [seedSlotCode,a,b,c,List.append_assoc] using item

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedClear -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

theorem seed_clear_append (pre post : Program) : SeedClearAt (pre++seedClearCode++post) pre.length := by
  let a:=seedClearArgs.map Assignment.instr
  have al : a.length=5 := rfl
  constructor
  · intro j h
    simpa only [seedClearCode,a,List.append_assoc,List.getElem?_map] using inline_append pre a (putFieldCode++post) j (al ▸ h)
  · intro j h
    have atJ:=inline_append (pre++a) putFieldCode post j h
    rw [List.length_append,al] at atJ
    simpa only [seedClearCode,a,List.append_assoc] using atJ

end ExactPatternStream.HashProof
end

/- Stage.ProjectionSeedControl -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM

private theorem lemma92ProjectionSeedControl_seed_choose_append (pre post : Program) (body done : ℕ) :
    SeedChooseAt (pre++seedChooseCode body done++post) pre.length body done := by
  let a:=seedChooseOps.map Assignment.instr
  let tail : Program := [.bltz 35 body,.jmp done]
  have al : a.length=4 := rfl
  have endAt (j : ℕ) (h : j<2) : (pre++seedChooseCode body done++post)[pre.length+4+j]?=tail[j]? := by
    have pos:=inline_append (pre++a) tail post j (show j< tail.length from h)
    rw [List.length_append,al] at pos; simpa only [seedChooseCode,a,tail,List.append_assoc] using pos
  constructor
  · intro j h
    simpa only [seedChooseCode,a,tail,List.append_assoc,List.getElem?_map] using inline_append pre a (tail++post) j (al ▸ h)
  · exact endAt 0 (by decide)
  · exact endAt 1 (by decide)

private theorem lemma92ProjectionSeedControl_seed_next_append (pre post : Program) (loop : ℕ) :
    SeedNextAt (pre++seedNextCode loop++post) pre.length loop := by
  let a:=seedNextOps.map Assignment.instr
  have al : a.length=8 := rfl
  constructor
  · intro j h
    simpa only [seedNextCode,a,List.append_assoc,List.getElem?_map] using inline_append pre a ([.jmp loop]++post) j (al ▸ h)
  · have pos:=inline_append (pre++a) [.jmp loop] post 0 (show 0<1 from by decide)
    rw [List.length_append,al,Nat.add_zero,show ([.jmp loop]:Program)[0]?=some (.jmp loop) from rfl] at pos
    simpa only [seedNextCode,a,List.append_assoc] using pos

theorem seed_loop_append (pre post : Program) (done : ℕ) :
    SeedLoopAt (pre++seedInitLoop pre.length done++post) pre.length done := by
  let a:=seedClearCode
  let b:=seedChooseCode (pre.length+37) done
  let c:=seedSlotCode
  let e:=seedNextCode pre.length
  have al : a.length=31 := rfl
  have ab : (pre++a++b).length=pre.length+37 := by rw [List.length_append,List.length_append,al]; rfl
  have abc : (pre++a++b++c).length=pre.length+91 := by rw [List.length_append,ab]; rfl
  constructor
  · simpa only [a,b,c,e,seedInitLoop,List.append_assoc] using seed_clear_append pre (b++(c++(e++post)))
  · have pos:=lemma92ProjectionSeedControl_seed_choose_append (pre++a) (c++(e++post)) (pre.length+37) done
    rw [List.length_append,al] at pos; simpa only [a,b,c,e,seedInitLoop,List.append_assoc] using pos
  · have pos:=seed_slot_append (pre++a++b) (e++post)
    rw [ab] at pos; simpa only [a,b,c,e,seedInitLoop,List.append_assoc] using pos
  · have pos:=lemma92ProjectionSeedControl_seed_next_append (pre++a++b++c) post pre.length
    rw [abc] at pos; simpa only [a,b,c,e,seedInitLoop,List.append_assoc] using pos

theorem projection_seed_init_append (pre post : Program) (done : ℕ) :
    ProjectionSeedInitAt (pre++projectionSeedInitCode pre.length done++post) pre.length done := by
  let a:=seedBeginOps.map Assignment.instr
  have al : a.length=6 := rfl
  constructor
  · intro j h
    simpa only [a,projectionSeedInitCode,List.append_assoc,List.getElem?_map] using inline_append pre a (seedInitLoop (pre.length+6) done++post) j (al ▸ h)
  · have pos:=seed_loop_append (pre++a) post done
    rw [List.length_append,al] at pos; simpa only [a,projectionSeedInitCode,List.append_assoc] using pos

end ExactPatternStream.HashProof
end

/- Stage.ProjectionGroupStart -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem projection_group_start_append (pre post : Program) :
    ProjectionGroupStartAt (pre++projectionGroupStartCode pre.length++post) pre.length := by
  let a:=projectionSeedInitCode pre.length (pre.length+106)
  let b:=emptyParserOps.map Assignment.instr
  have al : a.length=106 := rfl
  have bl : b.length=2 := rfl
  constructor
  · simpa only [projectionGroupStartCode,a,b,List.append_assoc] using
      projection_seed_init_append pre (b++pauseLabelCode++post) (pre.length+106)
  · intro j hj
    have h:=inline_append (pre++a) b (pauseLabelCode++post) j (bl ▸ hj)
    rw [List.length_append,al] at h
    simpa only [projectionGroupStartCode,a,b,List.append_assoc,List.getElem?_map] using h
  · have h:=pause_label_append (pre++a++b) post
    rw [List.length_append,List.length_append,al,bl] at h
    simpa only [projectionGroupStartCode,a,b,List.append_assoc,Nat.add_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionGroupFirst -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof CounterProof PackedRAM

theorem projection_group_first_append (pre post : Program) :
    ProjectionGroupFirstAt (pre++projectionGroupFirstCode pre.length++post) pre.length := by
  let a:Program:=[.bor 56 37 37]
  let b:=projectionGroupStartCode (pre.length+1)
  let c:Program:=[.bor 37 56 56]
  have al : a.length=1 := rfl
  have bl : b.length=149 := rfl
  constructor
  · have h:=inline_append pre a (b++c++post) 0 (by decide)
    simpa only [projectionGroupFirstCode,a,b,c,List.append_assoc,Nat.add_zero,List.getElem?_cons_zero] using h
  · have h:=projection_group_start_append (pre++a) (c++post)
    rw [List.length_append,al] at h
    simpa only [projectionGroupFirstCode,a,b,c,List.append_assoc] using h
  · have h:=inline_append (pre++a++b) c post 0 (by decide)
    rw [List.length_append,List.length_append,al,bl,Nat.add_zero] at h
    simpa only [projectionGroupFirstCode,a,b,c,List.append_assoc,Nat.add_assoc,List.getElem?_cons_zero] using h

end ExactPatternStream.HashProof
end

/- Stage.FirstLearnedGroupFromRecord -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof

set_option maxRecDepth 8192 in
theorem learned_record_group_append (pre post : Program) :
    LearnedRecordGroupAt (pre++learnedRecordGroupCode pre.length++post) pre.length := by
  let a:=projectionGroupFirstCode pre.length
  let b:=learnedGroupCode (pre.length+151)
  constructor
  · simpa only [learnedRecordGroupCode,a,b,List.append_assoc] using projection_group_first_append pre (b++post)
  · have h:=learned_group_append (pre++a) post
    rw [List.length_append,show a.length=151 from rfl] at h
    simpa only [learnedRecordGroupCode,a,b,List.append_assoc] using h

end ExactPatternStream.HashProof
end

/- Stage.ProjectionScannedCallback -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof ImplementationProof

theorem scanned_callback_append (pre post : Program) :
    ScannedCallbackAt (pre++scannedCallbackCode pre.length++post) pre.length := by
  let a:=scannedGroupCode
  let b:=(hashRoundCountCode.take 21).map (offsetInstr (pre.length+34))
  let c:=scannedBankOps.map Assignment.instr
  let g:Program:=[.bor 37 56 56]
  have al:a.length=34 := rfl
  have bl:b.length=21 := rfl
  have cl:c.length=10 := rfl
  have atA:(pre++a).length=pre.length+34 := by rw [List.length_append,al]
  have atB:(pre++a++b).length=pre.length+55 := by rw [List.length_append,atA,bl]
  have atC:(pre++a++b++c).length=pre.length+65 := by rw [List.length_append,atB,cl]
  constructor
  · intro j hj
    simpa only [scannedCallbackCode,a,b,c,g,List.append_assoc] using inline_append pre a (b++c++g++post) j (al ▸ hj)
  · have h:=atBoundary_append (pre++a) hashRoundCountCode (c++g++post) 21 (by decide)
    rw [atA] at h
    simpa only [a,b,c,g,scannedCallbackCode,List.append_assoc] using h
  · intro j hj
    have h:=inline_append (pre++a++b) c (g++post) j (cl ▸ hj)
    rw [atB] at h
    simpa only [a,b,c,g,scannedCallbackCode,List.append_assoc,List.getElem?_map] using h
  · have h:=inline_append (pre++a++b++c) g post 0 (by decide)
    rw [atC,Nat.add_zero] at h
    simpa only [a,b,c,g,scannedCallbackCode,List.append_assoc,List.getElem?_cons_zero] using h

end ExactPatternStream.HashProof
end

/- Stage.FirstLearnedScanned -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof ImplementationProof

theorem scanned_learned_append (pre post : Program) :
    ScannedLearnedAt (pre++scannedLearnedCode pre.length++post) pre.length := by
  let a:=scannedCallbackCode pre.length
  let b:=scannedReplayArgs.map Assignment.instr
  let c:=learnedRecordGroupCode (pre.length+69)
  have al : a.length=66 := rfl
  have bl : b.length=3 := rfl
  constructor
  · simpa only [a,b,c,scannedLearnedCode,List.append_assoc] using scanned_callback_append pre (b++c++post)
  · intro j hj
    have eq:=inline_append (pre++a) b (c++post) j (bl ▸ hj)
    rw [List.length_append,al] at eq
    simpa only [a,b,c,scannedLearnedCode,List.getElem?_map,List.append_assoc] using eq
  · have eq:=learned_record_group_append (pre++a++b) post
    rw [List.length_append,List.length_append,al,bl,Nat.add_assoc] at eq
    simpa only [a,b,c,scannedLearnedCode,List.append_assoc] using eq

end ExactPatternStream.HashProof
end

/- Stage.FirstCounterMergeValue -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem parent_value_layout {Q : Program} {e x y dst : ℕ}
    (site : ∀ i<17,Q[e+i]?=(parentValueCode e x y dst)[i]?) : ParentValueAt Q e x y dst := by
  constructor
  · intro i hi;rw [site _ (by omega)];interval_cases i <;> rfl
  · intro i hi
    rw [Nat.add_assoc,site (4+i) (by omega)]
    interval_cases i <;> rfl
  · rw [site 16 (by decide)];rfl

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstCounterLoopControl -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof

set_option maxRecDepth 5000 in
theorem parent_loop_layout {Q : Program} {e : ℕ}
    (site : ∀ i<78,Q[e+i]?=(parentLoopCode e)[i]?) : ParentLoopAt Q e := by
  constructor
  · intro i hi;rw [site i (by omega)];interval_cases i <;> rfl
  · rw [site 2 (by decide)];rfl
  · intro i hi;rw [Nat.add_assoc,site (3+i) (by omega)];interval_cases i <;> rfl
  · apply parent_value_layout
    intro i hi;rw [Nat.add_assoc,site (9+i) (by omega)];interval_cases i <;> rfl
  · apply parent_value_layout
    intro i hi;rw [Nat.add_assoc,site (26+i) (by omega)];interval_cases i <;> rfl
  · apply parent_value_layout
    intro i hi;rw [Nat.add_assoc,site (43+i) (by omega)];interval_cases i <;> rfl
  · rw [site 60 (by decide)];rfl
  · apply parent_value_layout
    intro i hi;rw [Nat.add_assoc,site (61+i) (by omega)];interval_cases i <;> rfl

end ExactPatternStream.ImplementationProof
end

/- Stage.CallerRegisterBank -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

@[simp] theorem copyBank_length (src dst n : ℕ) : (copyBank src dst n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [copyBank,ih]

end ExactPatternStream.MachineProof
end

/- Stage.FirstCountHeaderInstall -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM HashProof

theorem first_count_length (entry : ℕ) : (firstCountCode entry).length=145 := by
  simp only [firstCountCode,List.length_append,List.length_map,copyBank_length]
  rfl

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.SeedFirstCursor -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof SeedRow

theorem first_cursor_prefix_length (bank cache paused : ℕ) :
    (firstCursorPrefix bank cache paused).length=235 := by
  have init : firstPatternBootCode.length=52 := rfl
  have call : (hashPrimeCallCode 54 172 171 bank cache).length=55 := rfl
  have calcLen : (parameterCode (109+18) cache).length=80 := rfl
  have storeLen : (storeParameterOps cache).length=2 := rfl
  simp only [firstCursorPrefix,List.length_append,init,List.length_cons,List.length_nil,call,parameterCacheCode,
    List.length_map,copyBank_length,calcLen,storeLen,emptyCursorOps]

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstAdaptivePromotion -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof OnlineReport SeedRow PackedRAM MeasureTheory

private theorem lemma92FirstAdaptivePromotion_first_adaptive_lock_length (finish : ℕ) : (firstAdaptiveLockPrefix finish).length=288 := by
  simp only [firstAdaptiveLockPrefix,seededCountPrefix,List.length_append,first_cursor_prefix_length,
    show firstPatternPacketCode.length=20 from rfl,show (patternPhaseCode 259 finish).length=4 from rfl,
    show (countingRoundCode 259 288 finish).length=29 from rfl]

private theorem lemma92FirstAdaptivePromotion_first_adaptive_row_length (finish : ℕ) : (firstAdaptiveRowPrefix finish).length=389 := by
  rw [firstAdaptiveRowPrefix,List.length_append,lemma92FirstAdaptivePromotion_first_adaptive_lock_length]
  rfl

theorem first_adaptive_continuation_length (finish : ℕ) :
    (firstAdaptiveProgram finish []).length = 511 := by
  have row (entry : ℕ) : (countedRowCode entry 174 192 195).length=122 := by
    simp only [countedRowCode,List.length_append,List.length_map,copyBank_length,List.length_take]
    rfl
  rw [firstAdaptiveProgram,List.length_append,List.length_append,lemma92FirstAdaptivePromotion_first_adaptive_row_length,row]
  rfl

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstRecordCode -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

theorem first_record_code_length : (firstRecordCode 511).length=387 := by
  have rootLen : (firstRootSetupCode 511).length=236 := by
    simp only [firstRootSetupCode,List.length_append,first_count_length]
    rfl
  have writerLen : (initializeTrainedCode (511+254)).length=133 := by
    simp only [initializeTrainedCode,List.length_append,List.length_map,List.length_take,
      show trainLockedCode.length=58 from rfl]
    rfl
  simp only [firstRecordCode,List.length_append,rootLen,firstRecordSave,List.length_map,
    copyBank_length,writerLen]

theorem first_public_record_snoc (finish : ℕ) (post : Program) :
    firstPublicRecordProgram finish post=firstPublicRecordProgram finish []++post := by
  simp only [firstPublicRecordProgram,firstAdaptiveProgram,List.append_nil,List.append_assoc]

theorem first_public_record_length (finish : ℕ) : (firstPublicRecordProgram finish []).length=898 := by
  have eqn : firstPublicRecordProgram finish []=firstAdaptiveProgram finish []++firstRecordCode 511 := by
    simp only [firstPublicRecordProgram,firstAdaptiveProgram,List.append_nil,List.append_assoc]
  rw [eqn,List.length_append,first_adaptive_continuation_length,first_record_code_length]

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstDigestProgram -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

set_option maxRecDepth 8192 in
theorem first_digest_layout (pre post : Program) :
    FirstDigestAt (pre++firstDigestCode pre.length++post) pre.length := by
  let e:=pre.length
  let load:=firstHashLoad.map Assignment.instr
  let test:=hashReturnSelectCode (e+15) (e+26) (e+48)
  let args:=firstDigestShortArgs.map Assignment.instr
  let short:=firstShortGroupOps.map Assignment.instr
  let jump : Program:=[.jmp (e+2186)]
  let long:=scannedLearnedCode (e+48)
  have p1 : (pre++load).length=e+15 := by rw [List.length_append];rfl
  have p2 : (pre++load++test).length=e+26 := by rw [List.length_append,p1];rfl
  have p3 : (pre++load++test++args).length=e+31 := by rw [List.length_append,p2];rfl
  have p4 : (pre++load++test++args++short).length=e+47 := by rw [List.length_append,p3];rfl
  have p5 : (pre++load++test++args++short++jump).length=e+48 := by rw [List.length_append,p4];rfl
  constructor
  · intro i hi
    simpa only [firstDigestCode,e,load,test,args,short,jump,long,List.append_assoc,List.getElem?_map] using
      inline_append pre load (test++args++short++jump++long++post) i hi
  · intro i hi
    have v:=inline_append (pre++load) test (args++short++jump++long++post) i hi
    rw [p1] at v
    simpa only [firstDigestCode,e,load,test,args,short,jump,long,List.append_assoc] using v
  · intro i hi
    have v:=inline_append (pre++load++test) args (short++jump++long++post) i hi
    rw [p2] at v
    simpa only [firstDigestCode,e,load,test,args,short,jump,long,List.append_assoc,List.getElem?_map] using v
  · intro i hi
    have v:=inline_append (pre++load++test++args) short (jump++long++post) i hi
    rw [p3] at v
    simpa only [firstDigestCode,e,load,test,args,short,jump,long,List.append_assoc,List.getElem?_map] using v
  · have v:=inline_append (pre++load++test++args++short) jump (long++post) 0 (by simp [jump])
    rw [p4,Nat.add_zero] at v
    simpa only [firstDigestCode,e,load,test,args,short,jump,long,List.append_assoc,List.getElem?_cons_zero] using v
  · have v:=scanned_learned_append (pre++load++test++args++short++jump) post
    rw [p5] at v
    simpa only [firstDigestCode,e,load,test,args,short,jump,long,List.append_assoc] using v

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstPublicDigest -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1800000 in
theorem first_public_digest_layout (finish : ℕ) (post : Program) :
    let Q:=firstPublicDigestProgram finish post
    FirstDigestAt Q 994 ∧ ∀ i,Q[3180+i]?=post[i]? := by
  intro Q
  let p:=firstPublicRecordProgram finish []
  let pre:=p++firstReadbackCode 898
  have lenP : p.length=898 := first_public_record_length finish
  have lenR : (firstReadbackCode 898).length=96 := by
    simp only [firstReadbackCode,List.length_append,List.length_map,List.length_take];rfl
  have len : pre.length=994 := by rw [show pre=p++firstReadbackCode 898 from rfl,List.length_append,lenP,lenR]
  have expand : Q=pre++firstDigestCode 994++post := by
    change firstPublicRecordProgram finish _=_
    rw [first_public_record_snoc]
    simp only [pre,p,List.append_assoc]
  have s:=first_digest_layout pre post
  rw [len] at s
  refine ⟨expand ▸ s,?_⟩
  intro i
  have longSize : (scannedLearnedCode 1042).length=2138 := by decide
  have size : (firstDigestCode 994).length=2186 := by
    simp only [firstDigestCode,List.length_append,List.length_map,show 994+48=1042 from rfl,longSize]
    rfl
  have codeSize : (pre++firstDigestCode 994).length=3180 := by rw [List.length_append,len,size]
  rw [expand,List.getElem?_append_right (by rw [codeSize];omega),codeSize,Nat.add_sub_cancel_left]

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainedScannedParent -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

theorem scanned_parent_append (pre post : Program) :
    ScannedParentAt (pre++scannedParentCode pre.length++post) pre.length := by
  let A:=keepScanProbe.map Assignment.instr
  let S:=scannedLearnedCode (pre.length+4)
  let R:=restoreScanProbe.map Assignment.instr
  let F:=trainedFullParentCode (pre.length+2147)
  have al : A.length=4:=rfl
  have sl : S.length=2138:=rfl
  have rl : R.length=5:=rfl
  have fl : F.length=134:=rfl
  constructor
  · intro j hj
    have eq:=inline_append pre A (S++R++F++post) j (al.symm ▸ hj)
    simpa only [scannedParentCode,A,S,R,F,List.append_assoc,List.getElem?_map] using eq
  · have eq:=scanned_learned_append (pre++A) (R++F++post)
    rw [List.length_append,al] at eq
    simpa only [scannedParentCode,A,S,R,F,List.append_assoc] using eq
  · intro j hj
    have eq:=inline_append (pre++A++S) R (F++post) j (rl.symm ▸ hj)
    rw [List.length_append,List.length_append,al,sl] at eq
    simpa only [scannedParentCode,A,S,R,F,List.append_assoc,List.getElem?_map] using eq
  · intro j hj
    have eq:=inline_append (pre++A++S++R) F post j (fl.symm ▸ hj)
    rw [List.length_append,List.length_append,List.length_append,al,sl,rl] at eq
    simpa only [scannedParentCode,A,S,R,F,List.append_assoc] using eq

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainRecordAllocation -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open DynBrooks MachineProof PackedRAM HashProof

private theorem lemma92TrainRecordAllocation_alloc_prefix_length (pre : Program) : (lemma92TrainRecordAllocation_allocPrefix pre).length=pre.length+55 := by
  simp only [lemma92TrainRecordAllocation_allocPrefix,lemma92TrainRecordAllocation_allocSave,lemma92TrainRecordAllocation_allocArgs,List.length_append,List.length_map,copyBank_length]
  rfl

private theorem lemma92TrainRecordAllocation_header_end_len (pre : Program) : (appendHeaderFromCount pre []).length=pre.length+63 := by
  simp only [appendHeaderFromCount, List.length_append,List.length_nil,List.length_map]
  rfl

private theorem lemma92TrainRecordAllocation_header_concat (pre post : Program) :
    appendHeaderFromCount pre post=appendHeaderFromCount pre []++post := by
  simp only [appendHeaderFromCount,List.append_nil]

theorem alloc_append (pre post : Program) :
    allocateTrainedProgram pre post=allocateTrainedProgram pre []++post := by
  simp only [allocateTrainedProgram,lemma92TrainRecordAllocation_header_concat (lemma92TrainRecordAllocation_allocPrefix pre) (lemma92TrainRecordAllocation_allocRestore++post),
    lemma92TrainRecordAllocation_header_concat (lemma92TrainRecordAllocation_allocPrefix pre) lemma92TrainRecordAllocation_allocRestore,List.append_nil,List.append_assoc]

theorem alloc_end_pc (pre : Program) : (allocateTrainedProgram pre []).length=pre.length+166 := by
  rw [allocateTrainedProgram,lemma92TrainRecordAllocation_header_concat,List.length_append,lemma92TrainRecordAllocation_header_end_len,lemma92TrainRecordAllocation_alloc_prefix_length]
  simp only [List.append_nil,lemma92TrainRecordAllocation_allocRestore,List.length_map,copyBank_length]

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.PromotionInstallFrame -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow

theorem promotion_capture_length (pre : Program) : (promotionCapturePrefix pre).length=pre.length+10 := by
  rw [promotionCapturePrefix,List.length_append];rfl

theorem promotion_installed_length (pre : Program) : (promotionInstalledPrefix pre).length=pre.length+309 := by
  rw [promotionInstalledPrefix,List.length_append,alloc_end_pc,promotion_capture_length]
  rfl

theorem promotion_scanner_length (pre : Program) : (promotionScannerPrefix pre).length=pre.length+330 := by
  rw [promotionScannerPrefix,List.length_append,promotion_installed_length];rfl

private theorem lemma92PromotionInstallFrame_allocation_starts (pre post : Program) : ∃ tail,allocateTrainedProgram pre post=pre++tail := by
  let front:=pre++(copyBank 0 80 48).map Assignment.instr++allocateHeaderArgs.map Assignment.instr
  change ∃ tail,appendHeaderFromCount front ((copyBank 80 0 48).map Assignment.instr++post)=pre++tail
  simp only [appendHeaderFromCount,front,List.append_assoc]
  exact ⟨_,rfl⟩

theorem promote_packed_layout (pre post : Program) :
    let Q:=promotePackedProgram pre post
    let capPre:=promotionCapturePrefix pre
    let init:=allocateTrainedProgram capPre []
    let front:=promotionScannerPrefix pre
    let rest:=enterPromotionScanOps.map Assignment.instr++scannedParentCode front.length++post
    (∀ a<10,Q[pre.length+a]?=capturePromotionOps[a]?.map Assignment.instr) ∧
    Q=allocateTrainedProgram capPre (initializeTrainedCode init.length++rest) ∧
    (∀ a<21,Q[(promotionInstalledPrefix pre).length+a]?=enterPromotionScanOps[a]?.map Assignment.instr) ∧
    ScannedParentAt Q front.length := by
  intro Q capPre init front rest
  have eq : Q=allocateTrainedProgram capPre (initializeTrainedCode init.length++rest):=by
    rw [alloc_append]
    simp only [Q,promotePackedProgram,promotionScannerPrefix,promotionInstalledPrefix,rest,front,capPre,init,
      List.append_assoc]
  refine ⟨?_,eq,?_,scanned_parent_append front post⟩
  · intro a ha
    have begins : ∃ tail,Q=pre++capturePromotionOps.map Assignment.instr++tail:=by
      obtain ⟨tail,h⟩ :=lemma92PromotionInstallFrame_allocation_starts capPre (initializeTrainedCode init.length++rest)
      exact ⟨tail,eq.trans h⟩
    obtain ⟨tail,h⟩:=begins
    rw [h]
    simpa only [List.getElem?_map] using inline_append pre (capturePromotionOps.map Assignment.instr) tail a (by exact ha)
  · intro a ha
    have site:=inline_append (promotionInstalledPrefix pre) (enterPromotionScanOps.map Assignment.instr)
      (scannedParentCode front.length++post) a (by exact ha)
    simpa only [Q,front,promotePackedProgram,promotionScannerPrefix,List.append_assoc,List.getElem?_map] using site

end ExactPatternStream.ImplementationProof
end

/- Stage.PromotionSampleSite -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

theorem promotion_sample_lengths (pre : Program) :
    (promotionSampleEntry pre).length=pre.length+4 ∧ (promotionSampleReturn pre).length=pre.length+126 ∧
      (promotionSampleExit pre).length=pre.length+150 := by
  have four : (promotionSampleEntry pre).length=pre.length+4:=by rw [promotionSampleEntry,List.length_append];rfl
  have sampler (e : ℕ) : (countedRowCode e 174 192 195).length=122:=by
    simp only [countedRowCode,List.length_append,List.length_map,copyBank_length,List.length_take]
    rfl
  have ret : (promotionSampleReturn pre).length=pre.length+126:=by rw [promotionSampleReturn,List.length_append,four,sampler]
  refine ⟨four,ret,?_⟩
  rw [promotionSampleExit,List.length_append,ret];rfl

theorem promote_packed_starts (pre post : Program) : ∃ tail,promotePackedProgram pre post=pre++tail := by
  obtain ⟨_,code,_,_⟩:=promote_packed_layout pre post
  rw [code]
  let front:=promotionCapturePrefix pre++(copyBank 0 80 48).map Assignment.instr++allocateHeaderArgs.map Assignment.instr
  change ∃ tail,appendHeaderFromCount front _=pre++tail
  simp only [appendHeaderFromCount,front,promotionCapturePrefix,List.append_assoc]
  exact ⟨_,rfl⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.PromotionTrainingAdvance -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

set_option maxRecDepth 6800
set_option maxHeartbeats 1600000

theorem sampled_training_sites (pre post : Program) :
    let Q:=sampledTrainingProgram pre post
    let A:=savedPromotionPrefix pre
    A.length=pre.length+7 ∧ (∀ r<7,Q[pre.length+r]?=savePromotionTop[r]?.map Assignment.instr) ∧
    (∀ r<20,Q[A.length+2761+r]?=advancePromotionTop[r]?.map Assignment.instr) := by
  intro Q A
  have len : A.length=pre.length+7:=by rw [show A=savedPromotionPrefix pre from rfl,savedPromotionPrefix,List.length_append];rfl
  have start : ∃ tail,Q=pre++savePromotionTop.map Assignment.instr++tail:=by
    obtain ⟨tail,h⟩:=promote_packed_starts (promotionSampleExit A) (advancePromotionTop.map Assignment.instr++post)
    simp only [promotionSampleExit,promotionSampleReturn,promotionSampleEntry,A,savedPromotionPrefix,List.append_assoc] at h
    refine ⟨savePromotionCursorOps.map Assignment.instr++countedRowCode (promotionSampleEntry A).length 174 192 195++
      promotionCopyCursorOps.map Assignment.instr++tail,?_⟩
    simpa only [Q,sampledTrainingProgram,sampledPromotionProgram,promotionSampleExit,promotionSampleReturn,
      promotionSampleEntry,A,savedPromotionPrefix,List.append_assoc] using h
  obtain ⟨more,first⟩:=start
  let front:=sampledPromotionProgram A []
  have full : Q=front++advancePromotionTop.map Assignment.instr++post:=by
    simp only [Q,sampledTrainingProgram,A,front,sampledPromotionProgram,promotePackedProgram,List.append_nil,List.append_assoc]
  have endPos : front.length=A.length+2761:=by
    let E:=promotionSampleExit A
    have packLen (e : ℕ) : (scannedParentCode e).length=2281:=rfl
    simp only [front,sampledPromotionProgram,promotePackedProgram,List.length_append,List.length_nil,Nat.add_zero,packLen,
      promotion_scanner_length,(promotion_sample_lengths A).2.2]
  refine ⟨len,?_,?_⟩
  · intro r hr
    rw [first]
    simpa only [List.getElem?_map] using inline_append pre (savePromotionTop.map Assignment.instr) more r hr
  · intro r hr
    rw [←endPos,full]
    simpa only [List.getElem?_map] using inline_append front (advancePromotionTop.map Assignment.instr) post r hr

attribute [local irreducible] DynBrooks.run
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstPublicParent -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2300000 in
theorem first_public_parent_layout (finish : ℕ) (post : Program) :
    let Q:=firstPublicParentProgram finish post
    FirstCounterSite Q 3180 ∧ ∀ i,Q[3284+i]?=post[i]? := by
  intro Q
  let e:=3180
  have get : ∀ i,Q[e+i]?=(firstParentCode e++post)[i]? :=
    (first_public_digest_layout finish (firstParentCode 3180++post)).2
  have len : (firstParentCode e).length=104 := rfl
  have inside (i : ℕ) (hi : i<104) : Q[e+i]?=(firstParentCode e)[i]? :=
    (get i).trans (List.getElem?_append_left (len.symm ▸ hi))
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro i hi;rw [inside i (by omega)];interval_cases i <;> rfl
  · apply parent_loop_layout
    intro i hi
    rw [show 3180+9+i=e+(9+i) by dsimp [e];omega,inside (9+i) (by omega)]
    have take : 9+i<9+(parentLoopCode (e+9)).length := by change 9+i<9+78;omega
    unfold firstParentCode
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by change 9≤9+i;omega),
      show 9+i-(parentStartOps.map Assignment.instr).length=i by change 9+i-9=i;omega,
      List.getElem?_append_left (by change i<78;exact hi)]
  · intro i hi;rw [show 3180+87+i=e+(87+i) by dsimp [e];omega,inside (87+i) (by omega)]
    interval_cases i <;> rfl
  · intro i hi;rw [show 3180+98+i=e+(98+i) by dsimp [e];omega,inside (98+i) (by omega)]
    interval_cases i <;> rfl
  · intro i
    rw [show 3284+i=e+(104+i) by dsimp [e];omega,get,
      List.getElem?_append_right (by rw [len];omega),len,Nat.add_sub_cancel_left]

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof
end

/- Stage.FirstPublicAdvance -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

theorem first_public_advance_layout (finish nextPattern trained : ℕ) (post : Program) :
    let Q:=firstPublicAdvanceProgram finish nextPattern trained post
    (∀ i<22,Q[3284+i]?=firstTrainingReset[i]?.map Assignment.instr) ∧
    (∀ i<4,Q[3306+i]?=(patternPhaseCode nextPattern trained)[i]?) ∧ ∀ i,Q[3310+i]?=post[i]? := by
  intro Q
  let body:=firstTrainingReset.map Assignment.instr
  let branch:=patternPhaseCode nextPattern trained
  have get : ∀ i,Q[3284+i]?=(body++branch++post)[i]? := (first_public_parent_layout finish _).2
  have bsize : body.length=22 := rfl
  have bsz : (body++branch).length=26 := by rw [List.length_append,bsize];rfl
  constructor
  · intro i hi
    rw [get,List.append_assoc,List.getElem?_append_left (bsize.symm ▸ hi),List.getElem?_map]
  constructor
  · intro i hi
    rw [show 3306+i=3284+(22+i) by omega,get,List.getElem?_append_left (bsz.symm ▸ (by omega : 22+i<26)),
      List.getElem?_append_right (by rw [bsize];omega),bsize,Nat.add_sub_cancel_left]
  · intro i
    rw [show 3310+i=3284+(26+i) by omega,get,List.getElem?_append_right (by rw [bsz];omega),
      bsz,Nat.add_sub_cancel_left]

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassLayout -/
section
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof

theorem lock_allocator_placed (pre post : Program) :
    LockAllocatorAt (pre++lockAllocatorCode pre.length++post) pre.length := by
  let e:=pre.length
  let Q:=pre++lockAllocatorCode e++post
  have get (i : ℕ) (hi : i<51) : Q[e+i]?=(lockAllocatorCode e)[i]? :=
    inline_append pre _ post i (by exact hi)
  change LockAllocatorAt Q e
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [get i (by omega)]
    interval_cases i <;> rfl
  · intro i hi
    change i<6 at hi
    rw [Nat.add_assoc,get _ (by omega)]
    interval_cases i <;> rfl
  · intro i hi
    rw [show e+2+6+i=e+(8+i) by omega,get _ (by omega)]
    interval_cases i <;> rfl
  · intro i hi
    change i<4 at hi
    rw [show e+2+15+i=e+(17+i) by omega,get _ (by omega)]
    interval_cases i <;> rfl
  · intro i hi
    rw [Nat.add_assoc,get _ (by omega)]
    interval_cases i <;> rfl

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassProgram -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow MeasureTheory

theorem pattern_promotion_sites (pre post : Program) (stay : ℕ) :
    let Q:=patternPromotionProgram pre post stay
    let e:=pre.length
    (∀ i< trainingDoneOps.length,Q[e+i]?=trainingDoneOps[i]?.map Assignment.instr) ∧
    (∀ i<3,Q[e+trainingDoneOps.length+i]?=(trainingLockCode stay (e+19))[i]?) ∧
    LockAllocatorAt Q (e+19) ∧ (lockSamplerPrefix pre stay).length=e+70 := by
  intro Q e
  let S:=lockSamplerPrefix pre stay
  let A:=savedPromotionPrefix S
  let H:=promotionSampleExit A
  obtain ⟨suffix,eqn⟩:=promote_packed_starts H (advancePromotionTop.map Assignment.instr++post)
  change Q=H++suffix at eqn
  have ext : ∃ more,Q=S++more:=by
    rw [eqn];simp only [H,A,promotionSampleExit,promotionSampleReturn,promotionSampleEntry,savedPromotionPrefix,List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨more,ext⟩:=ext
  let F:=lockCallbackPrefix pre stay
  have flen : F.length=e+19:=by
    simp only [F,lockCallbackPrefix,List.length_append,List.length_map];rfl
  have slen : S.length=e+70:=by
    rw [show S=F++lockAllocatorCode (e+19) from rfl,List.length_append,flen];rfl
  have inc : Q=F++lockAllocatorCode (e+19)++more:=ext
  have one := lock_allocator_placed F more
  rw [flen,←inc] at one
  refine ⟨?_,?_,one,slen⟩
  · intro i hi
    rw [inc]
    simpa only [F,lockCallbackPrefix,e,List.append_assoc,List.getElem?_map] using
      (inline_append pre (trainingDoneOps.map Assignment.instr)
        (trainingLockCode stay (e+19)++lockAllocatorCode (e+19)++more) i (by simpa only [List.length_map] using hi))
  · intro i hi
    rw [inc]
    have h:=inline_append (pre++trainingDoneOps.map Assignment.instr) (trainingLockCode stay (e+19))
      (lockAllocatorCode (e+19)++more) i (by exact hi)
    simpa only [F,lockCallbackPrefix,e,List.append_assoc,List.length_append,List.length_map] using h

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassBootstrap -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SeedRow

set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

theorem pattern_bootstrap_length (e : ℕ) : (patternBootstrapCode e).length=199 := by
  simp only [patternBootstrapCode,List.length_append,List.length_map,copyBank_length,parameterLogCode,parameterLogsCode,List.length_take]
  rfl

end ExactPatternStream.ImplementationProof
end

/- Stage.AlternateLoopProgram -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

set_option maxRecDepth 32000
set_option maxHeartbeats 2000000

theorem first_public_advance_append (noChange nextPattern trained : ℕ) (a b : Program) :
    firstPublicAdvanceProgram noChange nextPattern trained (a++b) =
      firstPublicAdvanceProgram noChange nextPattern trained a ++ b := by
  simp only [firstPublicAdvanceProgram,firstPublicParentProgram,firstPublicDigestProgram,firstPublicReadbackProgram,
    firstPublicRecordProgram,firstAdaptiveProgram,List.append_assoc]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem first_public_advance_length (noChange nextPattern trained : ℕ) (a : Program) :
    (firstPublicAdvanceProgram noChange nextPattern trained a).length=3310+a.length := by
  simp only [firstPublicAdvanceProgram,firstPublicParentProgram,firstPublicDigestProgram,firstPublicReadbackProgram]
  rw [first_public_record_snoc,List.length_append,first_public_record_length]
  have readback : (firstReadbackCode 898).length=96 := by
    simp only [firstReadbackCode,List.length_append,List.length_map,List.length_take];rfl
  have long : (scannedLearnedCode 1042).length=2138 := by decide
  have digest : (firstDigestCode 994).length=2186 := by
    simp only [firstDigestCode,List.length_append,List.length_map,show 994+48=1042 from rfl,long]
    rfl
  have parent : (firstParentCode 3180).length=104 := rfl
  have reset : (firstTrainingReset.map Assignment.instr).length=22 := rfl
  have branch : (patternPhaseCode nextPattern trained).length=4 := rfl
  simp only [List.length_append,readback,digest,parent,reset,branch]
  omega

theorem sampled_training_suffix (pre post : Program) (i : ℕ) :
    (sampledTrainingProgram pre post)[pre.length+2788+i]?=post[i]? := by
  let A:=savedPromotionPrefix pre
  let front:=sampledPromotionProgram A []
  have endPos : front.length=A.length+2761:=by
    have scan (e : ℕ) : (scannedParentCode e).length=2281:=rfl
    simp only [front,sampledPromotionProgram,promotePackedProgram,List.length_append,List.length_nil,Nat.add_zero,scan,
      promotion_scanner_length,(promotion_sample_lengths A).2.2]
  have full : sampledTrainingProgram pre post=(front++advancePromotionTop.map Assignment.instr)++post:=by
    simp only [sampledTrainingProgram,A,front,sampledPromotionProgram,promotePackedProgram,List.append_nil,List.append_assoc]
  have len : (front++advancePromotionTop.map Assignment.instr).length=pre.length+2788:=by
    rw [List.length_append,endPos,show A.length=pre.length+7 from (sampled_training_sites pre post).1]
    rfl
  rw [full,List.getElem?_append_right (by rw [len];omega),len,Nat.add_sub_cancel_left]

set_option maxRecDepth 32000
set_option maxHeartbeats 2000000

end ExactPatternStream.ImplementationProof
end

/- Stage.PublicPatternCodeSites -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory
set_option maxRecDepth 32000
set_option maxHeartbeats 2000000

theorem public_pattern_loop_layout (noChange : ℕ) (sweep cacheInit text : Program) (rawExit : Option ℕ := none) :
    let callback:=3312+sweep.length
    let dispatch:=callback+2858
    let setup:=dispatch+4
    let trained:=setup+cacheInit.length+1
    let Q:=publicPatternLoop noChange sweep cacheInit text rawExit
    (∃ tail,Q=firstPublicAdvanceProgram noChange setup (rawExit.getD trained) (trainingInputCode++sweep++tail)) ∧
    (∀ i < 2,Q[3310+i]?=trainingInputCode[i]?) ∧
    (∀ i < sweep.length,Q[3312+i]?=sweep[i]?) ∧
    (∀ i< trainingDoneOps.length,Q[callback+i]?=trainingDoneOps[i]?.map Assignment.instr) ∧
    (∀ i<3,Q[callback+trainingDoneOps.length+i]?=(trainingLockCode dispatch (callback+19))[i]?) ∧
    LockAllocatorAt Q (callback+19) ∧
    (∀ i<4,Q[dispatch+i]?=(patternPhaseCode 3310 trained)[i]?) ∧
    (∀ i< cacheInit.length,Q[setup+i]?=cacheInit[i]?) ∧
    Q[setup+cacheInit.length]?=some (.jmp 3310) ∧
    ∀ i,Q[trained+i]?=text[i]? := by
  intro callback dispatch setup trained Q
  let pre:=firstPublicAdvanceProgram noChange setup (rawExit.getD trained) (trainingInputCode++sweep)
  let phase:=patternPhaseCode 3310 trained
  let post:=phase++cacheInit++[Instr.jmp 3310]++text
  let S:=lockSamplerPrefix pre dispatch
  let A:=savedPromotionPrefix S
  let H:=promotionSampleExit A
  obtain ⟨tail,h⟩:=promote_packed_starts H (advancePromotionTop.map Assignment.instr++post)
  change Q=H++tail at h
  have ext : ∃ suffix,Q=pre++suffix:=by
    rw [h]
    simp only [H,A,S,promotionSampleExit,promotionSampleReturn,promotionSampleEntry,savedPromotionPrefix,
      lockSamplerPrefix,lockCallbackPrefix,List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨suffix,ext⟩:=ext
  have boot : Q=firstPublicAdvanceProgram noChange setup (rawExit.getD trained) (trainingInputCode++sweep++suffix):=
    ext.trans (first_public_advance_append ..).symm
  have head (i : ℕ) : Q[3310+i]?=(trainingInputCode++sweep++suffix)[i]? := by
    rw [boot];exact (first_public_advance_layout ..).2.2 i
  have size : pre.length=callback := by
    rw [show pre=firstPublicAdvanceProgram noChange setup (rawExit.getD trained) _ from rfl,first_public_advance_length,List.length_append]
    change 3310+(2+sweep.length)=3312+sweep.length
    omega
  obtain ⟨done,lock,allocator,entry⟩:=pattern_promotion_sites pre post dispatch
  have get (i : ℕ) : Q[dispatch+i]?=post[i]? := by
    have eq:=sampled_training_suffix S post i
    change S.length=pre.length+70 at entry
    change Q[S.length+2788+i]?=post[i]? at eq
    have idx : dispatch=S.length+2788:=by dsimp only [dispatch];rw [entry,size]
    exact (congrArg (fun a=> Q[a+i]?) idx).trans eq
  have plen : phase.length=4 := rfl
  have inSize : trainingInputCode.length=2 := rfl
  change (∀ i< trainingDoneOps.length,Q[pre.length+i]?=trainingDoneOps[i]?.map Assignment.instr) at done
  change (∀ i<3,Q[pre.length+trainingDoneOps.length+i]?=(trainingLockCode dispatch (pre.length+19))[i]?) at lock
  change LockAllocatorAt Q (pre.length+19) at allocator
  rw [size] at done lock allocator
  refine ⟨⟨suffix,boot⟩,?_,?_,done,lock,allocator,?_,?_,?_,?_⟩
  · intro i hi
    rw [head,List.append_assoc,List.getElem?_append_left (inSize.symm ▸ hi)]
  · intro i hi
    rw [show 3312+i=3310+(2+i) by omega,head,List.append_assoc,List.getElem?_append_right (by rw [inSize];omega),
      inSize,Nat.add_sub_cancel_left,List.getElem?_append_left hi]
  · intro i hi
    rw [get]
    simp only [post,List.append_assoc,List.getElem?_append_left (plen.symm ▸ hi)]
    rfl
  · intro i hi
    rw [show setup+i=dispatch+(4+i) by dsimp [setup];omega,get]
    simp only [post,List.append_assoc,List.getElem?_append_right (by rw [plen];omega : phase.length≤4+i),
      plen,Nat.add_sub_cancel_left,List.getElem?_append_left hi]
  · rw [show setup+cacheInit.length=dispatch+(4+cacheInit.length) by dsimp [setup];omega,get]
    simp only [post,List.append_assoc,List.getElem?_append_right (by rw [plen];omega : phase.length≤4+cacheInit.length),
      plen,Nat.add_sub_cancel_left,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  · intro i
    rw [show trained+i=dispatch+(4+(cacheInit.length+(1+i))) by dsimp [trained,setup];omega,get]
    simp only [post,List.append_assoc,List.getElem?_append_right (by rw [plen];omega : phase.length≤4+(cacheInit.length+(1+i))),
      plen,Nat.add_sub_cancel_left,List.getElem?_append_right (Nat.le_add_right cacheInit.length (1+i))]
    rw [show 1+i=i+1 by omega]
    rfl

end ExactPatternStream.ImplementationProof
end

/- Stage.PublicPatternLoopLayout -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory
attribute [local irreducible] publicPatternLoop DynBrooks.run
set_option maxRecDepth 5000
set_option maxHeartbeats 700000

theorem public_trained_bootstrap_sites (noChange : ℕ) (sweep text : Program) (rawExit : Option ℕ := none) :
    let setup:=(3312+sweep.length)+2858+4
    let Q:=publicTrainedLoop noChange sweep text rawExit
    (∀ i<199,Q[setup+i]?=(patternBootstrapCode setup)[i]?) ∧
      Q[setup+199]?=some (.jmp 3310) ∧ Q[3310]?=some (.read 18) ∧
      ∀ i,Q[(setup+200)+i]?=text[i]? := by
  intro setup Q
  have h:=public_pattern_loop_layout noChange sweep (patternBootstrapCode setup) text rawExit
  rcases h with ⟨_,reader,_,_,_,_,_,init,back,tail⟩
  have len:=pattern_bootstrap_length setup
  change Q[setup+(patternBootstrapCode setup).length]?=some (.jmp 3310) at back
  change (∀ i,Q[setup+(patternBootstrapCode setup).length+1+i]?=text[i]?) at tail
  refine ⟨fun i hi=> init i (len.symm ▸ hi),?_,reader 0 (by decide),?_⟩
  · exact (congrArg (fun n=> Q[setup+n]?) len.symm).trans back
  · have target : setup+(patternBootstrapCode setup).length+1=setup+200:=by rw [len]
    intro i
    exact (congrArg (fun n=> Q[n+i]?) target.symm).trans (tail i)

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassBootstrapSites -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SeedRow
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

private theorem lemma92PatternPassBootstrapSites_CodeAt.parts {Q xs ys : Program} {e : ℕ} (hit : lemma92PatternPassBootstrapSites_CodeAt Q e (xs++ys)) :
    lemma92PatternPassBootstrapSites_CodeAt Q e xs ∧ lemma92PatternPassBootstrapSites_CodeAt Q (e+xs.length) ys := by
  constructor
  · intro i hi
    rw [hit i (by simp;omega),List.getElem?_append_left hi]
  · intro i hi
    rw [Nat.add_assoc,hit _ (by simp;omega),List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

private theorem lemma92PatternPassBootstrapSites_at_ops {Q : Program} {e : ℕ} {xs : List Assignment}
    (h : lemma92PatternPassBootstrapSites_CodeAt Q e (xs.map Assignment.instr)) :
    ∀ i< xs.length,Q[e+i]?=xs[i]?.map Assignment.instr := by
  intro i hi
  rw [h i (by simpa using hi),List.getElem?_map]

private theorem lemma92PatternPassBootstrapSites_at_branch {Q code : Program} {e len : ℕ}
    (h : lemma92PatternPassBootstrapSites_CodeAt Q e ((code.take len).map (offsetInstr e))) (fit : len≤ code.length) :
    AtBoundary Q code e len := by
  intro i hi
  rw [h i (by simp [Nat.min_eq_left fit,hi]),List.getElem?_map,List.getElem?_take_of_lt hi]

private theorem lemma92PatternPassBootstrapSites_at_boot_log {Q : Program} {e : ℕ} {ops : List Assignment} {dst : ℕ}
    (h : lemma92PatternPassBootstrapSites_CodeAt Q e (parameterLogCode e ops dst)) : ParameterLogAt Q e ops dst := by
  unfold parameterLogCode at h
  rw [List.append_assoc] at h
  obtain ⟨prep,tail⟩:=h.parts
  simp only [List.length_map] at tail
  obtain ⟨log,store⟩:=tail.parts
  refine ⟨lemma92PatternPassBootstrapSites_at_ops prep,lemma92PatternPassBootstrapSites_at_branch log (by decide),?_⟩
  exact store 0 (by simp)

private theorem lemma92PatternPassBootstrapSites_at_boot_params {Q : Program} {e : ℕ}
    (h : lemma92PatternPassBootstrapSites_CodeAt Q e (parameterLogsCode e)) : ParameterLogsAt Q e := by
  unfold parameterLogsCode at h
  simp only [List.append_assoc] at h
  obtain ⟨one,tail₁⟩:=h.parts
  change lemma92PatternPassBootstrapSites_CodeAt Q (e+11) _ at tail₁
  obtain ⟨two,tail₂⟩:=tail₁.parts
  change lemma92PatternPassBootstrapSites_CodeAt Q (e+25) _ at tail₂
  obtain ⟨three,tail₃⟩:=tail₂.parts
  change lemma92PatternPassBootstrapSites_CodeAt Q (e+37) _ at tail₃
  obtain ⟨four,width⟩:=tail₃.parts
  change lemma92PatternPassBootstrapSites_CodeAt Q (e+50) _ at width
  exact ⟨lemma92PatternPassBootstrapSites_at_boot_log one,lemma92PatternPassBootstrapSites_at_boot_log two,lemma92PatternPassBootstrapSites_at_boot_log three,lemma92PatternPassBootstrapSites_at_boot_log four,lemma92PatternPassBootstrapSites_at_branch width (by decide)⟩

theorem pattern_bootstrap_at_of_inline {Q : Program} {e : ℕ}
    (get : ∀ i<199,Q[e+i]?=(patternBootstrapCode e)[i]?) : PatternBootstrapAt Q e := by
  have full : lemma92PatternPassBootstrapSites_CodeAt Q e (patternBootstrapCode e):=fun i hi=> get i ((pattern_bootstrap_length e) ▸ hi)
  unfold patternBootstrapCode at full
  simp only [List.append_assoc] at full
  obtain ⟨s,t1⟩:=full.parts
  have step0 : (copyBank 0 350 18).length=18 := by simp
  simp only [List.length_map,step0,Nat.add_assoc] at t1
  obtain ⟨st,t2⟩:=t1.parts
  have step1 : bootstrapStartOps.length=3 := by rfl
  simp only [List.length_map,step1,Nat.add_assoc] at t2
  obtain ⟨params,t3⟩:=t2.parts
  have step2 : (parameterLogsCode (e+21)).length=57 := by simp only [parameterLogsCode,parameterLogCode,List.length_append,List.length_map,List.length_take];rfl
  simp only [List.length_map,step2,Nat.add_assoc] at t3
  obtain ⟨arg,t4⟩:=t3.parts
  have step3 : bootstrapParamOps.length=14 := by rfl
  simp only [List.length_map,step3,Nat.add_assoc] at t4
  obtain ⟨sum,t5⟩:=t4.parts
  have step4 : (parameterLogCode (e+92) parameterSumOps 12).length=11 := by rfl
  simp only [List.length_map,step4,Nat.add_assoc] at t5
  obtain ⟨area,t6⟩:=t5.parts
  have step5 : bootstrapBaseOps.length=16 := by rfl
  simp only [List.length_map,step5,Nat.add_assoc] at t6
  obtain ⟨len,t7⟩:=t6.parts
  have step6 : (parameterLogCode (e+119) bootstrapTextLength 12).length=11 := by rfl
  simp only [List.length_map,step6,Nat.add_assoc] at t7
  obtain ⟨exp,t8⟩:=t7.parts
  have step7 : (parameterLogCode (e+130) bootstrapExponent 12).length=11 := by rfl
  simp only [List.length_map,step7,Nat.add_assoc] at t8
  obtain ⟨slot,t9⟩:=t8.parts
  have step8 : bootstrapSlotOps.length=3 := by rfl
  simp only [List.length_map,step8,Nat.add_assoc] at t9
  obtain ⟨count,t10⟩:=t9.parts
  have step9 : (parameterLogCode (e+144) bootstrapCount 12).length=12 := by rfl
  simp only [List.length_map,step9,Nat.add_assoc] at t10
  obtain ⟨root,t11⟩:=t10.parts
  have step10 : bootstrapRootOps.length=25 := by rfl
  simp only [List.length_map,step10,Nat.add_assoc] at t11
  exact ⟨lemma92PatternPassBootstrapSites_at_ops s,lemma92PatternPassBootstrapSites_at_ops st,lemma92PatternPassBootstrapSites_at_boot_params params,lemma92PatternPassBootstrapSites_at_ops arg,lemma92PatternPassBootstrapSites_at_boot_log sum,lemma92PatternPassBootstrapSites_at_ops area,
    lemma92PatternPassBootstrapSites_at_boot_log len,lemma92PatternPassBootstrapSites_at_boot_log exp,lemma92PatternPassBootstrapSites_at_ops slot,lemma92PatternPassBootstrapSites_at_boot_log count,lemma92PatternPassBootstrapSites_at_ops root,lemma92PatternPassBootstrapSites_at_ops t11⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.AlternateCompleteProgram -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
attribute [local irreducible] publicPatternLoop

theorem public_trained_length (branch : ℕ) (sweep text : Program) (rawExit : Option ℕ) :
    (publicTrainedLoop branch sweep text rawExit).length=noChangeAddress sweep text := by
  let Q:=publicTrainedLoop branch sweep text rawExit
  let setup:=3312+sweep.length+2858+4
  obtain ⟨_,jmp,_,tail⟩:=public_trained_bootstrap_sites branch sweep text rawExit
  change Q[setup+199]?=some _ at jmp
  change ∀ i,Q[(setup+200)+i]?=text[i]? at tail
  have drop : Q.drop (setup+200)=text:=List.ext_getElem? (fun i=> by rw [List.getElem?_drop];exact tail i)
  have le : setup+199< Q.length:=of_getElem?_eq_some (c:=Q) (i:=setup+199) jmp
  have size:=congrArg List.length drop
  rw [List.length_drop] at size
  change Q.length=(setup+200)+text.length
  omega

theorem completed_program_layout (sweep text : Program) :
    let nc:=noChangeAddress sweep text
    let raw:=rawFinalAddress sweep text
    let footer:=rawFinalFooter sweep text
    let base:=publicTrainedLoop nc sweep text (some raw)
    let pre:=homogeneousReporterPrefix sweep text
    let Q:=completePatternProgram sweep text
    let extension:=text++noChangeReporterOps.map Assignment.instr++rootTextCode pre.length++footer
    Q=publicTrainedLoop nc sweep extension (some raw) ∧
      (∃ tail,Q=seededCountingProgram 174 192 195 288 nc tail) ∧
      (∀ i< noChangeReporterOps.length,Q[nc+i]?=noChangeReporterOps[i]?.map Assignment.instr) ∧
      pre.length=nc+noChangeReporterOps.length ∧ Q[pre.length]?=some (.read 28) ∧
      (∀ i<199,Q[raw+i]?=(patternBootstrapCode raw)[i]?) ∧ Q[raw+199]?=some (.jmp ((3312+sweep.length)+2858+4+200)) := by
  intro nc raw footer base pre Q extension
  have append (a b : Program) : publicTrainedLoop nc sweep (a++b) (some raw)=publicTrainedLoop nc sweep a (some raw)++b := by
    simp only [publicTrainedLoop,publicPatternLoop,patternPromotionProgram,sampledTrainingProgram,sampledPromotionProgram,
      promotePackedProgram,List.append_assoc]
  have linked : Q=publicTrainedLoop nc sweep extension (some raw):=by
    change ((base++_)++_)++_=publicTrainedLoop nc sweep (((text++_)++_)++_) (some raw)
    rw [append,append,append]
  let setup:=3312+sweep.length+2858+4
  obtain ⟨tail,expand⟩:=(public_pattern_loop_layout nc sweep (patternBootstrapCode setup) extension (some raw)).1
  change publicTrainedLoop nc sweep extension (some raw)=firstPublicAdvanceProgram nc setup raw _ at expand
  have counted : ∃ more,Q=seededCountingProgram 174 192 195 288 nc more:=by
    rw [linked,expand]
    simp only [firstPublicAdvanceProgram,firstPublicParentProgram,firstPublicDigestProgram,firstPublicReadbackProgram,
      firstPublicRecordProgram,firstAdaptiveProgram,firstAdaptiveRowPrefix,firstAdaptiveLockPrefix,seededCountingProgram,
      List.append_assoc]
    exact ⟨_,rfl⟩
  have blen : base.length=nc:=public_trained_length nc sweep text (some raw)
  have plen : pre.length=nc+noChangeReporterOps.length:=by
    change (base++noChangeReporterOps.map Assignment.instr).length=_
    rw [List.length_append,blen,List.length_map]
  let front:=pre++rootTextCode pre.length
  have ends : front.length=raw:=by
    change (pre++rootTextCode pre.length).length=rawFinalAddress sweep text
    rw [List.length_append,plen];rfl
  have full : Q=front++(patternBootstrapCode raw)++[.jmp (setup+200)]:=(List.append_assoc ..).symm
  refine ⟨linked,counted,?_,plen,?_,?_,?_⟩
  · intro i hi
    have h:=inline_append base (noChangeReporterOps.map Assignment.instr) (rootTextCode pre.length++footer) i
      (by simpa only [List.length_map] using hi)
    have split : Q=base++(noChangeReporterOps.map Assignment.instr++(rootTextCode pre.length++footer)):=by
      change ((base++_)++_)++_=_
      simp only [List.append_assoc]
      rfl
    rw [split,←blen]
    simpa only [List.append_assoc,List.getElem?_map] using h
  · change ((pre++rootTextCode pre.length)++footer)[pre.length]?=some (.read 28)
    rw [List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  · intro i hi
    rw [full,←ends]
    exact inline_append front (patternBootstrapCode front.length) _ i ((pattern_bootstrap_length _).symm ▸ hi)
  · change Q[raw+199]?=some (.jmp (setup+200))
    rw [full,List.getElem?_append_right (by rw [List.length_append,ends,pattern_bootstrap_length]),List.length_append,
      ends,pattern_bootstrap_length,Nat.sub_self]
    rfl

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPassCursor -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM CounterProof

theorem text_row_placement (pre post : Program) :
    TextRowAt (pre++readTextRowCode pre.length++post) pre.length := by
  let a:=readTextRowStart.map Assignment.instr
  let b:=scanCountCode.map (offsetInstr (pre.length+8))
  let c:=resetLayoutOps.map Assignment.instr
  let d:=readTextRowReturn.map Assignment.instr
  have s₁ : (pre++a).length=pre.length+8 := by rw [List.length_append]; rfl
  have s₂ : (pre++a++b).length=pre.length+37 := by rw [List.length_append,s₁]; rfl
  have s₃ : (pre++a++b++c).length=pre.length+60 := by rw [List.length_append,s₂]; rfl
  constructor
  · intro j hj
    simpa only [a,b,c,d,readTextRowCode,List.append_assoc,List.getElem?_map] using
      inline_append pre a (b++c++d++post) j hj
  · intro j hj
    have h:=inline_append (pre++a) b (c++d++post) j (by exact hj)
    rw [s₁] at h
    simpa only [a,b,c,d,readTextRowCode,List.append_assoc,List.getElem?_map] using h
  · intro j hj
    have h:=inline_append (pre++a++b) c (d++post) j hj
    rw [s₂] at h
    simpa only [a,b,c,d,readTextRowCode,List.append_assoc,List.getElem?_map] using h
  · intro j hj
    have h:=inline_append (pre++a++b++c) d post j hj
    rw [s₃] at h
    simpa only [a,b,c,d,readTextRowCode,List.append_assoc,List.getElem?_map] using h

end ExactPatternStream.MachineProof
end

/- Stage.TextPassForward -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM

theorem text_forward_placement (pre post : Program) (row : ℕ→Program) :
    TextForwardAt (pre++textForwardCode pre.length row++post) pre.length row := by
  let base:=pre.length
  let a:=textForwardGate base (textForwardStop base row)
  let b:=readTextRowCode (base+5)
  let c:=row (base+82)
  let d:=textForwardNext.map Assignment.instr
  let e : Program := [.jmp base]
  have p₁ : (pre++a).length=base+5:=by rw [List.length_append];rfl
  have p₂ : (pre++a++b).length=base+82:=by rw [List.length_append,p₁];rfl
  have p₃ : (pre++a++b++c).length=base+82+c.length:=by rw [List.length_append,p₂]
  have p₄ : (pre++a++b++c++d).length=base+82+c.length+8:=by rw [List.length_append,p₃];rfl
  constructor
  · intro j hj
    simpa only [a,b,c,d,e,base,textForwardCode,List.append_assoc] using inline_append pre a (b++c++d++e++post) j hj
  · have h:=text_row_placement (pre++a) (c++d++e++post)
    rw [p₁] at h
    simpa only [a,b,c,d,e,base,textForwardCode,List.append_assoc] using h
  · intro j hj
    have h:=inline_append (pre++a++b) c (d++e++post) j hj
    rw [p₂] at h
    simpa only [a,b,c,d,e,base,textForwardCode,List.append_assoc] using h
  · intro j hj
    have h:=inline_append (pre++a++b++c) d (e++post) j hj
    rw [p₃] at h
    simpa only [a,b,c,d,e,base,textForwardCode,List.append_assoc,List.getElem?_map] using h
  · have h:=inline_append (pre++a++b++c++d) e post 0 (by rw [show e.length=1 from rfl];decide)
    rw [p₄,Nat.add_zero] at h
    simpa only [a,b,c,d,e,base,textForwardCode,List.append_assoc,List.getElem?_cons_zero] using h

end ExactPatternStream.MachineProof
end

/- Stage.TextPassEntry -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM CounterProof SoundProof OnlineReport

theorem text_forward_stop_length (entry : ℕ) (row : ℕ→Program) :
    textForwardStop entry row=entry+(textForwardCode entry row).length := by
  have gate (stop : ℕ) : (textForwardGate entry stop).length=5 := rfl
  have scan : (readTextRowCode (entry+5)).length=77 := rfl
  simp only [textForwardStop,textForwardCode,List.length_append,List.length_map,gate,scan,
    show textForwardNext.length=8 by rfl,List.length_cons,List.length_nil]
  omega

theorem counted_text_placement (pre post : Program) (row : ℕ→Program) :
    CountedTextAt (pre++countedTextBody pre.length row++post) pre.length row := by
  let a:=saveTextReporter.map Assignment.instr
  let b:=textCursorStart.map Assignment.instr
  let c:=textForwardCode (pre.length+25) row
  let d:=textCopyCarry.map Assignment.instr
  let e:=restoreTextReporter.map Assignment.instr
  have p₁ : (pre++a).length=pre.length+17:=by rw [List.length_append];rfl
  have p₂ : (pre++a++b).length=pre.length+25:=by rw [List.length_append,p₁];rfl
  have p₃ : (pre++a++b++c).length=textForwardStop (pre.length+25) row:=by rw [List.length_append,p₂,text_forward_stop_length]
  have p₄ : (pre++a++b++c++d).length=textForwardStop (pre.length+25) row+2:=by rw [List.length_append,p₃];rfl
  constructor
  · intro j hj
    simpa only [countedTextBody,a,b,c,d,e,List.append_assoc,List.getElem?_map] using
      inline_append pre a (b++c++d++e++post) j (by simpa only [a,List.length_map] using hj)
  · intro j hj
    have H:=inline_append (pre++a) b (c++d++e++post) j (by simpa only [b,List.length_map] using hj)
    rw [p₁] at H
    simpa only [countedTextBody,a,b,c,d,e,List.append_assoc,List.getElem?_map] using H
  · have H:=text_forward_placement (pre++a++b) (d++e++post) row
    rw [p₂] at H
    simpa only [countedTextBody,a,b,c,d,e,List.append_assoc] using H
  · intro j hj
    have H:=inline_append (pre++a++b++c) d (e++post) j (by simpa only [d,List.length_map] using hj)
    rw [p₃] at H
    simpa only [countedTextBody,a,b,c,d,e,List.append_assoc,List.getElem?_map] using H
  · intro j hj
    have H:=inline_append (pre++a++b++c++d) e post j (by simpa only [e,List.length_map] using hj)
    rw [p₄] at H
    simpa only [countedTextBody,a,b,c,d,e,List.append_assoc,List.getElem?_map] using H

end ExactPatternStream.MachineProof
end

/- Stage.TextLaneStackControl -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks PackedRAM CounterProof ImplementationProof

theorem reset_stack_layout (pre post : Program) :
    ResetStackAt (pre++resetTextStackCode pre.length++post) pre.length := by
  let e:=pre.length
  let Q:=pre++resetTextStackCode e++post
  let test:=textResetTest.map Assignment.instr
  let br : Program := [.bltz 56 (e+192)]
  let body:=resetAtHeaderCode (e+3)
  let advance:=textResetNext.map Assignment.instr
  let last:=advance++[Instr.jmp e]
  have packed (k : ℕ) (hk : k<192) :
      Q[e+k]?=(test++(br++(body++last)))[k]? := inline_append pre _ post k hk
  have lt : test.length=2:=rfl
  have lb : br.length=1:=rfl
  have lrow : body.length=180:=rfl
  have la : advance.length=8:=rfl
  have rest (k : ℕ) (hk : k<190) : Q[e+2+k]?=(br++(body++last))[k]? := by
    rw [Nat.add_assoc,packed _ (by omega),List.getElem?_append_right (by rw [lt];omega),lt,Nat.add_sub_cancel_left]
  have fromRow (k : ℕ) (hk : k<189) : Q[e+3+k]?=(body++last)[k]? := by
    rw [show e+3+k=e+2+(1+k) by omega,rest _ (by omega),List.getElem?_append_right (by rw [lb];omega),lb,Nat.add_sub_cancel_left]
  have exit (k : ℕ) (hk : k<9) : Q[e+183+k]?=last[k]? := by
    rw [show e+183+k=e+3+(180+k) by omega,fromRow _ (by omega),
      List.getElem?_append_right (by rw [lrow];omega),lrow,Nat.add_sub_cancel_left]
  constructor
  · intro k hk;rw [packed _ (by omega),List.getElem?_append_left (lt.symm ▸ hk)];exact List.getElem?_map
  · exact rest 0 (by decide)
  · intro k hk;rw [fromRow k (by omega),List.getElem?_append_left (lrow.symm ▸ hk)]
  · intro k hk;rw [exit k (by omega)];dsimp only [last]
    rw [List.getElem?_append_left (la.symm ▸ hk)];exact List.getElem?_map
  · exact exit 8 (by decide)

end ExactPatternStream.MachineProof
end

/- Stage.TextPhaseLayout -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM SeedRow

private theorem lemma92TextPhaseLayout_InCode.parts {Q xs ys : Program} {e : ℕ} (h : lemma92TextPhaseLayout_InCode Q e (xs++ys)) :
    lemma92TextPhaseLayout_InCode Q e xs ∧ lemma92TextPhaseLayout_InCode Q (e+xs.length) ys := by
  refine ⟨fun k hk=>?_,fun k hk=>?_⟩
  · rw [h k (by simp;omega),List.getElem?_append_left hk]
  · rw [Nat.add_assoc,h _ (by simp;omega),List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
private theorem lemma92TextPhaseLayout_InCode.ops {Q : Program} {ops : List Assignment} {e : ℕ} (h : lemma92TextPhaseLayout_InCode Q e (ops.map Assignment.instr)) :
    ∀ k< ops.length,Q[e+k]?=ops[k]?.map Assignment.instr := by
  intro k hk;rw [h k (by simpa using hk),List.getElem?_map]

theorem text_phase_at_of_inline {Q : Program} {e read : ℕ} (h : ∀ k<(textPhaseCode e read).length,
    Q[e+k]?=(textPhaseCode e read)[k]?) : TextPhaseAt Q e read := by
  have code : lemma92TextPhaseLayout_InCode Q e (textPhaseCode e read):=h
  obtain ⟨prep,tail⟩:=code.parts
  change lemma92TextPhaseLayout_InCode Q (e+96) _ at tail
  obtain ⟨loop,tail₂⟩:=tail.parts
  rw [show (resetTextStackCode (e+96)).length=192 from rfl,show e+96+192=e+288 by omega] at tail₂
  obtain ⟨restore,tail₃⟩:=tail₂.parts
  simp only [List.length_map,copyBank_length,show e+288+33=e+321 by omega] at tail₃
  obtain ⟨terminal,jump⟩:=tail₃.parts
  obtain ⟨save,rest⟩:=prep.parts
  simp only [List.length_map,copyBank_length] at rest
  obtain ⟨root,t₂⟩:=rest.parts
  change lemma92TextPhaseLayout_InCode Q (e+33+13) _ at t₂
  rw [show e+33+13=e+46 by omega] at t₂
  obtain ⟨count,t₃⟩:=t₂.parts
  change lemma92TextPhaseLayout_InCode Q (e+46+17) _ at t₃
  rw [show e+46+17=e+63 by omega] at t₃
  obtain ⟨constants,reset⟩:=t₃.parts
  change lemma92TextPhaseLayout_InCode Q (e+63+23) _ at reset
  rw [show e+63+23=e+86 by omega] at reset
  refine ⟨save.ops,?_,count.ops,constants.ops,reset.ops,?_,restore.ops,terminal.ops,?_⟩
  · constructor
    · intro k hk
      change k<3 at hk
      rw [root k (by change k<13;omega)];interval_cases k <;> rfl
    · intro k hk
      rw [Nat.add_assoc,root _ (by change 3+k<13;omega)];interval_cases k <;> rfl
    · exact root 12 (by change 12<13;decide)
  · have l:=reset_stack_layout (List.replicate (e+96) (.jmp 0)) []
    simp only [List.length_replicate,List.append_nil] at l
    let p:=List.replicate (e+96) (Instr.jmp 0)
    have atLoop (k : ℕ) (hk : k<192) : Q[(e+96)+k]?=(p++resetTextStackCode (e+96))[(e+96)+k]? := by
      rw [loop k hk,List.getElem?_append_right (by simp [p])];simp [p]
    exact ⟨fun k hk=>(atLoop k (by omega)).trans (l.test k hk),atLoop 2 (by decide) |>.trans l.branch,
      fun k hk=> by rw [Nat.add_assoc,atLoop (3+k) (by omega),←Nat.add_assoc];exact l.row k hk,
      fun k hk=> by rw [Nat.add_assoc,atLoop (183+k) (by omega),←Nat.add_assoc];exact l.advance k hk,
      (atLoop 191 (by decide)).trans l.back⟩
  · simpa only [List.length_map,Nat.add_zero,List.getElem?_cons_zero] using jump 0 (by simp)

end ExactPatternStream.ImplementationProof
end

/- Stage.AlternateCountedProgram -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

theorem counted_pattern_program_layout (sweep : Program) (row : ℕ→Program) :
    let text:=learnedTerminalProgram sweep row
    let nc:=noChangeAddress sweep text
    let raw:=rawFinalAddress sweep text
    let phase:=learnedPhaseAddress sweep
    let read:=learnedReadAddress sweep
    let Q:=countedPatternProgram sweep row
    TextPhaseAt Q phase read ∧ Q[read]?=some (.read 28) ∧
      PatternBootstrapAt Q raw ∧ Q[raw+199]?=some (.jmp phase) ∧
      ∃ pre post,pre.length=read ∧ Q=countedTextProgram pre post row := by
  intro text nc raw phase read Q
  let rawExit:=some raw
  let start:=publicTrainedLoop nc sweep [] rawExit
  let stage:=textPhaseCode phase read
  let pre:=start++stage
  let hom:=homogeneousReporterPrefix sweep text
  let trailer:=noChangeReporterOps.map Assignment.instr++(rootTextCode hom.length++rawFinalFooter sweep text)
  let entry:=read+textLeafInputCode.length
  let body:=countedTextBody entry row
  let finish:=entry+body.length
  have first : start.length=phase:=by
    have h:=public_trained_length nc sweep [] rawExit
    simpa only [start,noChangeAddress,phase,learnedPhaseAddress,List.length_nil,Nat.add_zero] using h
  have size : stage.length=321+trainedTerminalOps.length+1:=by
    change 96+(192+(33+(trainedTerminalOps.map Assignment.instr++[Instr.jmp read]).length))=_
    simp;omega
  have atRead : pre.length=read:=by rw [show pre=start++stage from rfl,List.length_append,first,size];rfl
  have flat : publicTrainedLoop nc sweep text rawExit=start++text:=by
    simp only [publicTrainedLoop,publicPatternLoop,patternPromotionProgram,sampledTrainingProgram,sampledPromotionProgram,
      promotePackedProgram,start,List.append_assoc,List.append_nil]
  have link : Q=start++(text++trailer):=by
    change ((publicTrainedLoop nc sweep text rawExit++_)++_)++_=_
    rw [flat]
    simp only [trailer,List.append_assoc]
    rfl
  have sites:=completed_program_layout sweep text
  have rawSites:=sites.2.2.2.2.2
  have textInline (i : ℕ) (hi : i< stage.length) : Q[phase+i]?=stage[i]? := by
    rw [link,←first,List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,
      List.getElem?_append_left (by
        change i<(stage++_).length
        rw [List.length_append];omega)]
    change (stage++_)[i]?=stage[i]?
    rw [List.getElem?_append_left hi]
  have get : Q[read]?=some (.read 28):=by
    change Q[phase+(321+trainedTerminalOps.length+1)]?=_
    rw [←size,link,←first,List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]
    change ((stage++(_++_))++trailer)[stage.length]?=_
    rw [List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  have concrete : Q=countedTextProgram pre trailer row:=by
    rw [link]
    simp only [countedTextProgram,List.length_append,atRead]
    simp only [pre,stage,text,learnedTerminalProgram,phase,read,entry,body,finish,List.append_assoc]
  exact ⟨text_phase_at_of_inline textInline,get,pattern_bootstrap_at_of_inline rawSites.1,rawSites.2,pre,trailer,atRead,concrete⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassReceiver -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM OnlineReport

theorem pattern_receiver_at {e phase : ℕ} {Q : Program}
    (hit : ∀ i<21,Q[e+i]?=(patternReceiverCode e phase)[i]?) : PatternReceiverAt Q e phase := by
  refine ⟨hit 0 (by decide),hit 1 (by decide),?_,hit 6 (by decide),?_,hit 19 (by decide),hit 20 (by decide)⟩
  · intro i hi
    change i<4 at hi
    rw [Nat.add_assoc,hit _ (by omega)]
    interval_cases i <;> rfl
  · intro i hi
    change i<12 at hi
    rw [show e+6+1+i=e+(7+i) by omega,hit _ (by omega)]
    interval_cases i <;> rfl

set_option maxHeartbeats 1100000
set_option maxRecDepth 5000

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassScanProgram -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport

theorem forward_code_size (e : ℕ) (row : ℕ→Program) :
    e+(textForwardCode e row).length=textForwardStop e row:=by
  simp only [textForwardCode,List.length_append,List.length_map]
  change e+(5+77+(row (e+82)).length+8+1)=_
  unfold textForwardStop
  omega

theorem pattern_sweep_callback (e : ℕ) (row : ℕ→Program) :
    e+(patternSweepProgram e row).length=patternScanReceiver e row+21:=by
  simp only [patternSweepProgram,List.length_append,List.length_map]
  have size : ∀ a b,(patternReceiverCode a b).length=21:=fun _ _=> rfl
  simp only [size,patternScanEntry,patternScanReceiver]
  rw [←forward_code_size]
  omega

theorem pattern_sweep_at (pre post : Program) (row : ℕ→Program) :
    PatternSweepAt (pre++patternSweepProgram pre.length row++post) pre.length row:=by
  let e:=pre.length
  let a:=patternScanSave.map Assignment.instr
  let b:=patternScanSetup.map Assignment.instr
  let f:=textForwardCode (patternScanEntry e) row
  let r:=patternScanRestore.map Assignment.instr
  let v:=patternReceiverCode (patternScanReceiver e row) (patternScanReceiver e row+21+2858)
  have ea : (pre++a).length=e+patternScanSave.length:=by simp [a,e]
  have eb : (pre++a++b).length=patternScanEntry e:=by simp [patternScanEntry,e,a,b,Nat.add_assoc]
  have ef : (pre++a++b++f).length=textForwardStop (patternScanEntry e) row:=by rw [List.length_append,eb];exact forward_code_size ..
  have er : (pre++a++b++f++r).length=patternScanReceiver e row:=by simp only [List.length_append,ef,List.length_map,r,patternScanReceiver]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi
    simpa only [e,a,b,f,r,v,patternSweepProgram,List.append_assoc,List.getElem?_map] using
      inline_append pre a (b++f++r++v++post) i (by simpa only [a,List.length_map] using hi)
  · intro i hi
    have hit:=inline_append (pre++a) b (f++r++v++post) i (by simpa only [b,List.length_map] using hi)
    rw [ea] at hit
    simpa only [e,a,b,f,r,v,patternSweepProgram,List.append_assoc,List.getElem?_map] using hit
  · have hit:=text_forward_placement (pre++a++b) (r++v++post) row
    rw [eb] at hit
    simpa only [e,a,b,f,r,v,patternSweepProgram,List.append_assoc] using hit
  · intro i hi
    have hit:=inline_append (pre++a++b++f) r (v++post) i (by simpa only [r,List.length_map] using hi)
    rw [ef] at hit
    simpa only [e,a,b,f,r,v,patternSweepProgram,List.append_assoc,List.getElem?_map] using hit
  · apply pattern_receiver_at
    intro i hi
    have hit:=inline_append (pre++a++b++f++r) v post i (by exact hi)
    rw [er] at hit
    simpa only [e,a,b,f,r,v,patternSweepProgram,List.append_assoc] using hit

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassScanPlacement -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

theorem pattern_sweep_at_of_inline {Q : Program} {e : ℕ} (row : ℕ→Program)
    (hit : ∀ i<(patternSweepProgram e row).length,Q[e+i]?=(patternSweepProgram e row)[i]?) :
    PatternSweepAt Q e row:=by
  let code:=patternSweepProgram e row
  have pos : 0< code.length:=by
    have eq:=pattern_sweep_callback e row
    have fw:=forward_code_size (patternScanEntry e) row
    dsimp only [patternScanReceiver,patternScanEntry] at eq fw
    change e+code.length=_ at eq
    omega
  have zero:=hit 0 pos
  change Q[e+0]?=code[0]? at zero
  rw [Nat.add_zero,List.getElem?_eq_getElem pos] at zero
  have inQ : e≤ Q.length:=Nat.le_of_lt (List.getElem?_eq_some_iff.mp zero).1
  have seg : (Q.drop e).take code.length=code:=by
    apply List.ext_getElem?
    intro i
    by_cases yes : i< code.length
    · rw [List.getElem?_take_of_lt yes,List.getElem?_drop]
      exact hit i yes
    · rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
  let pre:=Q.take e
  let post:=(Q.drop e).drop code.length
  have pLen : pre.length=e:=by simp [pre,Nat.min_eq_left inQ]
  have defn : (pre++code)++post=Q:=by
    rw [List.append_assoc,←seg,List.take_append_drop,List.take_append_drop]
  have placed:=pattern_sweep_at pre post row
  rw [pLen] at placed
  change PatternSweepAt (pre++code++post) e row at placed
  rwa [defn] at placed

end ExactPatternStream.ImplementationProof
end

/- Stage.AlternatePatternStep -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000
attribute [local irreducible] DynBrooks.run

theorem counted_pattern_word_sites (row textRow : ℕ→Program) :
    PatternWordSites (countedPatternProgram (patternSweepProgram 3312 row) textRow) row := by
  let sweep:=patternSweepProgram 3312 row
  let text:=learnedTerminalProgram sweep textRow
  let nc:=noChangeAddress sweep text
  let raw:=rawFinalAddress sweep text
  let pre:=homogeneousReporterPrefix sweep text
  let ext:=text++noChangeReporterOps.map Assignment.instr++rootTextCode pre.length++rawFinalFooter sweep text
  let callback:=3312+sweep.length
  let setup:=callback+2858+4
  let Q:=countedPatternProgram sweep textRow
  have linked : Q=publicPatternLoop nc sweep (patternBootstrapCode setup) ext (some raw):=
    (completed_program_layout sweep text).1
  have layout:=public_pattern_loop_layout nc sweep (patternBootstrapCode setup) ext (some raw)
  rw [←linked] at layout
  obtain ⟨_,read,scan,done,route,_⟩:=layout
  have addr : 3312+sweep.length=patternScanReceiver 3312 row+21:=pattern_sweep_callback 3312 row
  rw [addr] at done route
  exact ⟨read,pattern_sweep_at_of_inline row scan,done,route⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.LongPersistentChild -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof DynBrooks MachineProof SoundProof PackedRAM CompletenessProof HashProof GroupReader
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000

theorem long_child_counter_length (save entry : ℕ) : (longChildCounterCode save entry).length=763 := by
  have p : (childProjectionCode (entry+48)).length=480 := rfl
  have dec : (counterDispatchCode (entry+576)).length=15 := rfl
  have push : (stackChildCode (entry+591) (entry+715) 10 11).length=124 := rfl
  have cp (s d : ℕ) : (childBankCopy s d).length=48 := by simp [childBankCopy]
  simp only [longChildCounterCode,protectedChildCode,List.length_append,p,dec,push,cp]

attribute [local irreducible] DynBrooks.run

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassVirgin -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof PackedRAM GroupReader

theorem pattern_root_site {Q : Program} {e fresh ready : ℕ}
    (hit : ∀ j<45,Q[e+j]?=(patternRootGuard fresh ready)[j]?) : PatternRootAt Q e fresh ready:=by
  refine ⟨?_,?_,?_,hit 31 (by decide),?_,hit 42 (by decide),hit 43 (by decide),hit 44 (by decide)⟩
  all_goals intro j hj
  · rw [hit _ (by omega)];interval_cases j <;> rfl
  · rw [Nat.add_assoc,hit _ (by omega)];interval_cases j <;> rfl
  · rw [Nat.add_assoc,hit _ (by omega)];interval_cases j <;> rfl
  · rw [Nat.add_assoc,hit _ (by omega)];interval_cases j <;> rfl

set_option maxRecDepth 5500
set_option maxHeartbeats 850000

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassNormalizeFrame -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof PackedRAM GroupReader

theorem pattern_protect_at {Q : Program} {e : ℕ} {core : Program}
    (place : ∀ j<(patternProtect core).length,Q[e+j]?=(patternProtect core)[j]?) :
    PatternProtectAt Q e core:=by
  have sz : (patternProtect core).length=48+core.length+48:=by simp [patternProtect,Nat.add_assoc]
  let a:=(copyBank 0 408 48).map Assignment.instr
  let b:=(copyBank 408 0 48).map Assignment.instr
  have aL : a.length=48:=by simp [a]
  have abL : (a++core).length=48+core.length:=by simp [a]
  constructor
  · intro j hj
    have get:=place j (sz ▸ (by omega))
    change _=(a++core++b)[j]? at get
    rw [List.append_assoc,List.getElem?_append_left (by omega)] at get
    simpa only [a,List.getElem?_map] using get
  · intro j hj
    have get:=place (48+j) (sz ▸ (by omega))
    change _=(a++core++b)[48+j]? at get
    rw [List.append_assoc,List.getElem?_append_right (by omega),aL,Nat.add_sub_cancel_left,List.getElem?_append_left hj] at get
    simpa only [Nat.add_assoc] using get
  · intro j hj
    have get:=place (48+core.length+j) (sz ▸ (by omega))
    change _=(a++core++b)[48+core.length+j]? at get
    rw [List.getElem?_append_right (by omega),abL,Nat.add_sub_cancel_left] at get
    simpa only [b,List.getElem?_map,Nat.add_assoc] using get

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassNormalizeLong -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof CounterProof PackedRAM GroupReader

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

theorem normalize_long_size (e : ℕ) : (normalizeLongCode e).length=442:=by
  simp only [normalizeLongCode,patternProtect,protectedRestartCode,List.length_append,List.length_map,copyBank_length]
  rfl

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassNormalizedProgram -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof PackedRAM

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

theorem NormalizedCodeAt.parts {Q a b : Program} {e : ℕ} (h : NormalizedCodeAt Q e (a++b)) :
    NormalizedCodeAt Q e a ∧ NormalizedCodeAt Q (e+a.length) b:=by
  constructor
  · intro i hi;rw [h i (by simp;omega),List.getElem?_append_left hi]
  · intro i hi;rw [Nat.add_assoc,h (a.length+i) (by simp;omega),List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

theorem pattern_normalized_sites {Q : Program} (e : ℕ) (shortBody longBody : ℕ→Program)
    (hit : NormalizedCodeAt Q e (patternNormalizedRow shortBody longBody e)) :
    PatternNormalizedAt Q e shortBody longBody:=by
  unfold patternNormalizedRow at hit
  simp only [List.append_assoc] at hit
  obtain ⟨mode,rest⟩:=hit.parts
  change NormalizedCodeAt Q (e+8) _ at rest
  obtain ⟨st,rest⟩:=rest.parts
  change NormalizedCodeAt Q (e+53) _ at rest
  obtain ⟨si,rest⟩:=rest.parts
  change NormalizedCodeAt Q (normalizedShortEntry e) _ at rest
  obtain ⟨sc,rest⟩:=rest.parts
  obtain ⟨sj,rest⟩:=rest.parts
  change NormalizedCodeAt Q (normalizedLongGate e shortBody) _ at rest
  obtain ⟨lt,rest⟩:=rest.parts
  change NormalizedCodeAt Q (normalizedLongGate e shortBody+45) _ at rest
  obtain ⟨li,lc⟩:=rest.parts
  have endL : normalizedLongGate e shortBody+45+(normalizeLongCode (normalizedLongGate e shortBody+45)).length=normalizedLongEntry e shortBody:=by
    rw [normalize_long_size];rfl
  rw [endL] at lc
  exact ⟨mode,pattern_root_site st,pattern_protect_at si,sc,(by simpa using sj 0 (by simp)),pattern_root_site lt,li,lc⟩

theorem normalized_row_size (e : ℕ) (shortBody longBody : ℕ→Program) :
    e+(patternNormalizedRow shortBody longBody e).length=normalizedRowExit e shortBody longBody:=by
  simp only [patternNormalizedRow,List.length_append,normalize_long_size]
  change e+(8+45+172+(shortBody (normalizedShortEntry e)).length+1+45+442+
    (longBody (normalizedLongEntry e shortBody)).length)=_
  unfold normalizedRowExit normalizedLongEntry normalizedLongGate normalizedShortEntry
  omega

end ExactPatternStream.ImplementationProof
end

/- Stage.SweepPassShortGroup -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof DynBrooks MachineProof SoundProof PackedRAM CompletenessProof HashProof GroupReader
set_option maxRecDepth 15000
set_option maxHeartbeats 900000

theorem sweep_short_absorb_length (entry : ℕ) : (sweepShortAbsorb entry).length=375 := rfl

end ExactPatternStream.ImplementationProof
end

/- Stage.SweepPassShortCode -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof CounterProof HashProof

set_option maxRecDepth 16000
@[simp] theorem sweep_dispatch_length (p c m : ℕ) : (sweepDispatchCode p c m).length=340:=rfl
@[simp] theorem sweep_short_close_length (entry : ℕ) : (sweepShortCloseCode entry).length=714:=by
  simp only [sweepShortCloseCode,List.length_append,List.length_map,copyBank_length,show readShortBank.length=30 from rfl,
    show ∀ x,(shortRecordCallCode x).length=144 from fun _=> rfl,show ∀ x,(guardedPaddingCode x).length=140 from fun _=> rfl,
    show hashGuardedAlphaCode.length=157 from rfl,show ∀ e r,(trainedGroupReturnCode e r 44).length=90 from fun _ _=> rfl,
    show (sweepRestartCode 408).length=115 from rfl];rfl
@[simp] theorem sweep_marker_prefix_length (entry : ℕ) (body : Program) :
    (sweepMarkerPrefix entry body).length=15+body.length:=by
  simp only [sweepMarkerPrefix,List.length_append,List.length_map,show sweepMarkerOps.length=13 from rfl,List.length_cons,List.length_nil];omega
@[simp] theorem sweep_short_evaluator_length (entry ret : ℕ) : (sweepShortEvaluator entry ret).length=2199:=by
  simp only [sweepShortEvaluator,List.length_append,sweep_dispatch_length,sweep_short_absorb_length,
    sweep_short_close_length,sweep_marker_prefix_length,show ∀ r,(sweepShortPartialReturn r).length=3 from fun _=> rfl,
    show ∀ r,(sweepShortParentReturn r).length=2 from fun _=> rfl]

end ExactPatternStream.ImplementationProof
end

/- Stage.LongGroupAbsorb -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof GroupReader
set_option maxRecDepth 8000
set_option maxHeartbeats 1300000
attribute [local irreducible] DynBrooks.run

theorem long_group_absorb_length (save entry : ℕ) : (longGroupAbsorb save entry).length=966:=by
  simp only [longGroupAbsorb,LongChildBody,List.length_append,long_child_counter_length,List.length_map,copyBank_length,
    show alphaRecordCallCode.length=162 from rfl]

end ExactPatternStream.ImplementationProof
end

/- Stage.LongChildProtectedFinish -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM ImplementationProof SoundProof

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

theorem long_hash_finish_length (entry : ℕ) : (longChildHashFinishCode entry).length=807 := by
  have l : (scannedCallbackCode entry).length=66:=rfl
  have m : resumeLabelCode.length=34:=rfl
  have r : (projectionHashReturnCode (entry+100)).length=707:=rfl
  simp only [longChildHashFinishCode,List.length_append,l,m,r]

end ExactPatternStream.HashProof
end

/- Stage.LongEvaluatorCode -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

set_option maxRecDepth 20000
theorem long_group_return_length (save entry : ℕ) : (longGroupReturn save entry).length=2320:=by
  have d : (HashProof.longDigestCall save (entry+966)).length=896:=by
    simp only [HashProof.longDigestCall,List.length_append,HashProof.long_hash_finish_length,List.length_map,copyBank_length,HashProof.childBankCopy]
  simp only [longGroupReturn,longCloseCode,longRearmCode,List.length_append,long_group_absorb_length,
    d,show (longPublishCode (entry+966+896) save).length=196 from rfl,List.length_singleton,
    show ((stashLongParent save).map Assignment.instr).length=2 from rfl,List.length_map,copyBank_length,
    show (HashProof.scannedFreshGroupCode (entry+2059+43)).length=214 from rfl,show (returnLongParent save).length=4 from rfl]

theorem sweep_long_evaluator_length (entry ret : ℕ) : (sweepLongEvaluator entry ret).length=5578:=by
  simp only [sweepLongEvaluator,List.length_append,long_group_absorb_length,long_group_return_length,
    show (sweepDispatchCode (entry+340) (entry+3256) (entry+1309)).length=340 from rfl,
    show (sweepShortPartialReturn ret).length=3 from rfl,show (sweepShortParentReturn ret).length=2 from rfl,
    sweepMarkerPrefix,List.length_map,show sweepMarkerOps.length=13 from rfl,List.length_singleton]
end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassPhysicalRow -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof HashProof PackedRAM
set_option maxRecDepth 15000
set_option maxHeartbeats 2000000

theorem normalized_physical_exit (entry : ℕ) :
    normalizedRowExit entry physicalShortRow physicalLongRow=entry+8490:=by
  simp only [normalizedRowExit,normalizedLongEntry,normalizedLongGate,normalizedShortEntry,
    physicalShortRow,physicalLongRow,sweep_short_evaluator_length,sweep_long_evaluator_length]

@[simp] theorem normalized_physical_core_size (entry : ℕ) : (normalizedPhysicalCore entry).length=8490:=by
  have h:=normalized_row_size entry physicalShortRow physicalLongRow
  rw [normalized_physical_exit] at h
  exact Nat.add_left_cancel h

theorem normalized_physical_row_sites {Q : Program} {entry : ℕ}
    (h : NormalizedCodeAt Q entry (normalizedPhysicalRow entry)) :
    PatternNormalizedAt Q entry physicalShortRow physicalLongRow ∧
      NormalizedCodeAt Q (entry+8490) (textAccumulateCode (entry+8490)):=by
  obtain ⟨core,acc⟩:= NormalizedCodeAt.parts (b:=textAccumulateCode (entry+8490)) h
  exact ⟨pattern_normalized_sites _ _ _ core,by simpa only [normalized_physical_core_size] using acc⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.CountedPhysicalSites -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof SeedRow OnlineReport
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem physical_pattern_and_text_sites :
    NormalizedCodeAt countedPhysicalProgram physicalPatternEntry (normalizedPhysicalRow physicalPatternEntry) ∧
    NormalizedCodeAt countedPhysicalProgram physicalTextEntry (normalizedPhysicalRow physicalTextEntry) := by
  refine ⟨(counted_pattern_word_sites normalizedPhysicalRow normalizedPhysicalRow).sweep.scan.body,?_⟩
  obtain ⟨_,_,_,_,pre,post,entry,whereQ⟩:=counted_pattern_program_layout physicalPatternSweep normalizedPhysicalRow
  let row:=normalizedPhysicalRow
  let core:=(pre++textLeafInputCode).length
  let left:=pre++textLeafInputCode++countedTextBody core row
  have place : CountedTextAt (countedTextProgram pre post row) core row:=by
    simpa only [countedTextProgram,core,left,List.append_assoc] using
      counted_text_placement (pre++textLeafInputCode)
        (packetFinishCode left.length++(reporterEmitCode (packetEnd left.length) pre.length++post)) row
  have loc : core+25+82=physicalTextEntry:=by simp only [core,physicalTextEntry,List.length_append,entry]
  change countedPhysicalProgram=countedTextProgram pre post row at whereQ
  rw [←whereQ] at place
  exact loc ▸ place.loop.body

theorem physical_row_call_sites :
    (PatternNormalizedAt countedPhysicalProgram physicalPatternEntry physicalShortRow physicalLongRow ∧
      NormalizedCodeAt countedPhysicalProgram (physicalPatternEntry+8490) (textAccumulateCode (physicalPatternEntry+8490))) ∧
    (PatternNormalizedAt countedPhysicalProgram physicalTextEntry physicalShortRow physicalLongRow ∧
      NormalizedCodeAt countedPhysicalProgram (physicalTextEntry+8490) (textAccumulateCode (physicalTextEntry+8490))) :=
  ⟨normalized_physical_row_sites physical_pattern_and_text_sites.1,normalized_physical_row_sites physical_pattern_and_text_sites.2⟩

end ExactPatternStream.ImplementationProof
end

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof SeedRow OnlineReport

theorem solution :
    (PatternNormalizedAt countedPhysicalProgram physicalPatternEntry physicalShortRow physicalLongRow ∧
      NormalizedCodeAt countedPhysicalProgram (physicalPatternEntry+8490) (textAccumulateCode (physicalPatternEntry+8490))) ∧
    (PatternNormalizedAt countedPhysicalProgram physicalTextEntry physicalShortRow physicalLongRow ∧
      NormalizedCodeAt countedPhysicalProgram (physicalTextEntry+8490) (textAccumulateCode (physicalTextEntry+8490))) :=
  @ExactPatternStream.ImplementationProof.physical_row_call_sites
