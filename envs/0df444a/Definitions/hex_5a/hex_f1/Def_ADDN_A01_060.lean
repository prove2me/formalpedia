-- Prove2me | Definitions.hex_5a.hex_f1.Def_ADDN_A01_060
-- name    : ADDN_A01_060
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:23:51.677745+00:00
-- url     : https://prove2.me/theorems/5af14cd2-7082-5e6b-ab3e-d0f6e7dcf106
-- title:
--   ADDN library part A01_060
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.NetworkVistaRoundLoop`, `Counting.NetworkVistaRunReceivers`, `Counting.NetworkVistaArcRead`, `Counting.NetworkVistaBundleEmit`, `Counting.NetworkVistaBundleFinish` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_P02_03`, `Definitions.Def_ADDN_P03_01`, `Definitions.Def_ADDN_Q01_03`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_ca.hex_be.Def_ADDN_P02_03
import Definitions.hex_3f.hex_37.Def_ADDN_P03_01
import Definitions.hex_f1.hex_41.Def_ADDN_Q01_03

section
namespace Counting.StackMachine.NetworkVista
open Routine
set_option backward.isDefEq.respectTransparency false
def receiverFrame {registers : Nat} (roles : Fin 4 ↪ Fin (registers+2))
    (base : Store registers) (counter index output : List Bool) : Store registers :=
  Function.update (Function.update (Function.update (Function.update base (roles 0) counter)
    (roles 1) index) (roles 2) output) (roles 3) []
def receiverBody (extra : Nat) (roles : Fin 4 ↪ Fin (extra+2)) (receiver : Routine extra) : Routine extra :=
  sequence receiver (sequence
    (ofProgram (ListPrograms.reverseProgram extra (roles 3) (roles 2)))
    (pushBit (roles 1) true))
def receiverLoop (extra : Nat) (roles : Fin 4 ↪ Fin (extra+2)) (receiver : Routine extra) : Routine extra :=
  forEach (roles 0) (receiverBody extra roles receiver)
theorem receiverBody_executes (extra : Nat) (roles : Fin 4 ↪ Fin (extra+2))
    (receiver : Routine extra) (base : Store extra) (counter index output : List Bool)
    (vista : Executable.Vista) (time : Nat)
    (run : Executes receiver (receiverFrame roles base counter index output) time
      (Function.update (receiverFrame roles base counter index output) (roles 3) (Encoding.vista.encode vista))) :
    Executes (receiverBody extra roles receiver) (receiverFrame roles base counter index output)
      (time+2*(Encoding.vista.encode vista).length+4)
      (receiverFrame roles base counter (true::index) ((Encoding.vista.encode vista).reverse++output)) := by
  let middle := Function.update (receiverFrame roles base counter index output) (roles 3) (Encoding.vista.encode vista)
  have reverse := reverse_executes extra (roles 3) (roles 2) (by intro eq;have := roles.injective eq;contradiction) middle
  rw [show middle (roles 3)=Encoding.vista.encode vista by simp [middle],
    show middle (roles 2)=output by simp [middle,receiverFrame,roles.injective.eq_iff]] at reverse
  let reversed := Function.update (Function.update middle (roles 3) [])
    (roles 2) ((Encoding.vista.encode vista).reverse++output)
  have push := pushBit_executes (roles 1) true reversed
  have final : Function.update reversed (roles 1) (true::reversed (roles 1))=
      receiverFrame roles base counter (true::index) ((Encoding.vista.encode vista).reverse++output) := by
    funext r
    by_cases r0:r=roles 0 <;> by_cases r1:r=roles 1 <;> by_cases r2:r=roles 2 <;> by_cases r3:r=roles 3 <;>
      simp_all [reversed,middle,receiverFrame,roles.injective.eq_iff]
  rw [final] at push
  have joined := run.sequence (reverse.sequence push)
  convert joined using 1 <;> first | rfl | omega
theorem receiverLoop_executes (extra : Nat) (roles : Fin 4 ↪ Fin (extra+2))
    (receiver : Routine extra) (base : Store extra) (views : List Executable.Vista)
    (counter index output : List Bool) (count : counter.length=views.length) (bound : Nat)
    (each : ∀ (done : Nat) (vista : Executable.Vista), views[done]?=some vista →
      ∀ (remaining emitted : List Bool),
        ∃ time ≤ bound, Executes receiver
          (receiverFrame roles base remaining (List.replicate done true++index) emitted) time
          (Function.update (receiverFrame roles base remaining (List.replicate done true++index) emitted)
            (roles 3) (Encoding.vista.encode vista)))
    (lengthBound : ∀vista∈views,(Encoding.vista.encode vista).length≤ bound) :
    ∃ time ≤ views.length*(3*bound+6)+1,
      Executes (receiverLoop extra roles receiver) (receiverFrame roles base counter index output) time
        (receiverFrame roles base [] (List.replicate views.length true++index)
          ((Encoding.sequence Encoding.vista views).reverse++output)) := by
  induction views generalizing counter index output with
  | nil =>
    have empty : counter=[] := List.length_eq_zero_iff.mp count
    obtain ⟨run,halt⟩ := repeat_empty (roles 0) (receiverBody extra roles receiver)
      (receiverFrame roles base counter index output) (by simp [receiverFrame,roles.injective.eq_iff,empty])
    refine ⟨1,by simp,⟨1,receiverFrame roles base counter index output⟩,run,halt,?_⟩
    simp [empty,Encoding.sequence]
  | cons vista views ih =>
    cases counter with
    | nil => simp at count
    | cons bit remaining =>
      obtain ⟨t0,b0,body⟩ := each 0 vista (by simp) remaining output
      simp only [List.replicate_zero,List.nil_append] at body
      have first := receiverBody_executes extra roles receiver base remaining index output vista t0 body
      obtain ⟨finish0,run0,halt0,store0⟩ := first
      have nextEach : ∀ (done : Nat) (value : Executable.Vista), views[done]?=some value →
          ∀ (rest emitted : List Bool), ∃ time ≤ bound, Executes receiver
          (receiverFrame roles base rest (List.replicate done true++true::index) emitted) time
          (Function.update (receiverFrame roles base rest (List.replicate done true++true::index) emitted)
            (roles 3) (Encoding.vista.encode value)) := by
        intro done value lookup rest emitted
        simpa only [List.replicate_succ',List.append_assoc,List.singleton_append] using
          each (done+1) value (by simpa using lookup) rest emitted
      obtain ⟨t1,b1,finish1,run1,halt1,store1⟩ := ih remaining (true::index)
        ((Encoding.vista.encode vista).reverse++output) (by simpa using count) nextEach
        (fun value member=>lengthBound value (List.mem_cons_of_mem vista member))
      have atCounter : receiverFrame roles base (bit::remaining) index output (roles 0)=bit::remaining := by
        simp [receiverFrame,roles.injective.eq_iff]
      have consumed : Function.update (receiverFrame roles base (bit::remaining) index output) (roles 0) remaining=
          receiverFrame roles base remaining index output := by
        funext r
        by_cases r0:r=roles 0 <;> by_cases r1:r=roles 1 <;>
          by_cases r2:r=roles 2 <;> by_cases r3:r=roles 3 <;>
          simp [receiverFrame,r0,r1,r2,r3,roles.injective.eq_iff]
      have firstRun := repeat_iteration (roles 0) (receiverBody extra roles receiver)
        (receiverFrame roles base (bit::remaining) index output) bit remaining atCounter
        (t0+2*(Encoding.vista.encode vista).length+4) finish0 (by simpa only [consumed] using run0) halt0
      have firstRun' : Machine.run (step (receiverLoop extra roles receiver).program)
          (t0+2*(Encoding.vista.encode vista).length+4+2)
          ⟨0,receiverFrame roles base (bit::remaining) index output⟩=some ⟨0,finish0.store⟩ := firstRun
      refine ⟨t0+2*(Encoding.vista.encode vista).length+4+2+t1,?_,finish1,?_,halt1,?_⟩
      · have sized := lengthBound vista List.mem_cons_self
        simp only [List.length_cons];nlinarith
      · rw [Machine.run_add,firstRun',Option.bind_some,store0]
        exact run1
      · simpa only [List.length_cons,List.replicate_succ',List.append_assoc,List.singleton_append,
          Encoding.sequence,List.reverse_append] using store1
end Counting.StackMachine.NetworkVista
end
section
namespace Counting.StackMachine.NetworkVista
open Routine
set_option backward.isDefEq.respectTransparency false
theorem receiverLoop_bounded_executes (extra : Nat) (roles : Fin 4 ↪ Fin (extra+2))
    (receiver : Routine extra) (base : Store extra) (views : List Executable.Vista)
    (counter index output : List Bool) (count : counter.length=views.length) (bound capacity : Nat)
    (counterBound : counter.length ≤ capacity)
    (totalBound : (Encoding.sequence Encoding.vista views).length+output.length ≤ capacity)
    (each : ∀ (done : Nat) (vista : Executable.Vista),views[done]?=some vista →
      ∀ (remaining emitted : List Bool),remaining.length ≤ capacity → emitted.length ≤ capacity →
        ∃ time  ≤  bound,Executes receiver
          (receiverFrame roles base remaining (List.replicate done true++index) emitted) time
          (Function.update (receiverFrame roles base remaining (List.replicate done true++index) emitted)
            (roles 3) (Encoding.vista.encode vista)))
    (lengthBound : ∀ vista∈views,(Encoding.vista.encode vista).length ≤ bound) :
    ∃ time  ≤  views.length*(3*bound+6)+1,
      Executes (receiverLoop extra roles receiver) (receiverFrame roles base counter index output) time
        (receiverFrame roles base [] (List.replicate views.length true++index)
          ((Encoding.sequence Encoding.vista views).reverse++output)) := by
  induction views generalizing counter index output with
  | nil =>
    have empty : counter=[] := List.length_eq_zero_iff.mp count
    obtain ⟨run,halt⟩ := repeat_empty (roles 0) (receiverBody extra roles receiver)
      (receiverFrame roles base counter index output) (by simp [receiverFrame,roles.injective.eq_iff,empty])
    refine ⟨1,by simp,⟨1,receiverFrame roles base counter index output⟩,run,halt,?_⟩
    simp [empty,Encoding.sequence]
  | cons vista views ih =>
    cases counter with
    | nil => simp at count
    | cons bit remaining =>
      have restBound : remaining.length ≤ capacity := by simp only [List.length_cons] at counterBound;omega
      have outBound : output.length ≤ capacity := by omega
      obtain ⟨t0,b0,body⟩ := each 0 vista (by simp) remaining output restBound outBound
      simp only [List.replicate_zero,List.nil_append] at body
      have first := receiverBody_executes extra roles receiver base remaining index output vista t0 body
      obtain ⟨finish0,run0,halt0,store0⟩ := first
      have nextEach : ∀ (done : Nat) (value : Executable.Vista),views[done]?=some value →
          ∀ (rest emitted : List Bool),rest.length ≤ capacity → emitted.length ≤ capacity →
            ∃ time  ≤  bound,Executes receiver
              (receiverFrame roles base rest (List.replicate done true++true::index) emitted) time
              (Function.update (receiverFrame roles base rest (List.replicate done true++true::index) emitted)
                (roles 3) (Encoding.vista.encode value)) := by
        intro done value lookup rest emitted br be
        simpa only [List.replicate_succ',List.append_assoc,List.singleton_append] using
          each (done+1) value (by simpa using lookup) rest emitted br be
      have tailBound : (Encoding.sequence Encoding.vista views).length+
          ((Encoding.vista.encode vista).reverse++output).length ≤ capacity := by
        simp only [Encoding.sequence,List.length_append] at totalBound
        simp only [List.length_append,List.length_reverse]
        omega
      obtain ⟨t1,b1,finish1,run1,halt1,store1⟩ := ih remaining (true::index)
        ((Encoding.vista.encode vista).reverse++output) (by simpa using count) restBound tailBound nextEach
        (fun value member=>lengthBound value (List.mem_cons_of_mem vista member))
      have atCounter : receiverFrame roles base (bit::remaining) index output (roles 0)=bit::remaining := by
        simp [receiverFrame,roles.injective.eq_iff]
      have consumed : Function.update (receiverFrame roles base (bit::remaining) index output) (roles 0) remaining=
          receiverFrame roles base remaining index output := by
        funext r
        by_cases r0:r=roles 0 <;> by_cases r1:r=roles 1 <;>
          by_cases r2:r=roles 2 <;> by_cases r3:r=roles 3 <;>
          simp [receiverFrame,r0,r1,r2,r3,roles.injective.eq_iff]
      have firstRun := repeat_iteration (roles 0) (receiverBody extra roles receiver)
        (receiverFrame roles base (bit::remaining) index output) bit remaining atCounter
        (t0+2*(Encoding.vista.encode vista).length+4) finish0 (by simpa only [consumed] using run0) halt0
      have firstRun' : Machine.run (step (receiverLoop extra roles receiver).program)
          (t0+2*(Encoding.vista.encode vista).length+4+2)
          ⟨0,receiverFrame roles base (bit::remaining) index output⟩=some ⟨0,finish0.store⟩ := firstRun
      refine ⟨t0+2*(Encoding.vista.encode vista).length+4+2+t1,?_,finish1,?_,halt1,?_⟩
      · have sized := lengthBound vista List.mem_cons_self
        simp only [List.length_cons];nlinarith
      · rw [Machine.run_add,firstRun',Option.bind_some,store0]
        exact run1
      · simpa only [List.length_cons,List.replicate_succ',List.append_assoc,List.singleton_append,
          Encoding.sequence,List.reverse_append] using store1
end Counting.StackMachine.NetworkVista
end
section
namespace Counting.StackMachine.NetworkVista
open Routine
set_option backward.isDefEq.respectTransparency false
def arcReaderRoles : Fin 8 ↪ Fin 16 := ⟨![1,7,5,6,8,9,10,11],by decide⟩
def readArc : Routine 14 := sequence (ofProgram (ListPrograms.copyProgram 13 2 7 12))
  (sequence (pushBit 7 true)
    (sequence (FieldAccess.preservingRead 8 arcReaderRoles)
      (sequence (clear 7) (clear 6))))
theorem readArc_executes (store:Store 14) (row:Array Nat) (index:Fin row.size)
    (source:store 1=(Encoding.array Encoding.natural).encode row)
    (position:(store 2).length=index.val)
    (empty:∀r:Fin 16,r∈({5,6,7,8,9,10,11,12}:Finset (Fin 16)) → store r=[]) :
    ∃time ≤ 10*(store 1).length+14*(store 2).length+40,
      Executes readArc store time (Function.update store 5 row[index.val].bits) := by
  have copying:=copy_executes 13 (2:Fin 16) 7 12 (by decide) (by decide) (by decide) store (empty 12 (by decide))
  rw [empty 7 (by decide),List.append_nil] at copying
  let copied:=Function.update store 7 (store 2)
  have pushing:=pushBit_executes (7:Fin 16) true copied
  let indexed:=Function.update copied 7 (true::store 2)
  have pushed:Function.update copied 7 (true::copied 7)=indexed:=by simp [indexed,copied]
  rw [pushed] at pushing
  obtain ⟨readTime,readBound,reading⟩:=FieldAccess.preservingRead_executes 8 arcReaderRoles indexed
    (by simp [arcReaderRoles,indexed,copied,empty 8 (by decide)])
    (by simp [arcReaderRoles,indexed,copied,empty 9 (by decide)])
    (by simp [arcReaderRoles,indexed,copied,empty 10 (by decide)])
    (by simp [arcReaderRoles,indexed,copied,empty 11 (by decide)])
  have selected:FieldAccess.selectPayload (indexed (arcReaderRoles 0))
      (indexed (arcReaderRoles 1)).length=some row[index.val].bits:=by
    change FieldAccess.selectPayload (indexed 1) (indexed 7).length=_
    rw [show indexed 1=store 1 by simp [indexed,copied],
      show indexed 7=true::store 2 by simp [indexed],List.length_cons,position,source]
    change FieldAccess.selectPayload ((Encoding.list Encoding.natural).encode row.toList) (index.val+1)=_
    rw [FieldAccess.selectPayload_naturalList]
    simp [index.isLt]
  rw [selected,Option.getD_some,Option.isSome_some,
    show indexed (arcReaderRoles 2)=[] by simp [arcReaderRoles,indexed,copied,empty 5 (by decide)],
    show indexed (arcReaderRoles 3)=[] by simp [arcReaderRoles,indexed,copied,empty 6 (by decide)],List.append_nil] at reading
  let readStore:=Function.update (Function.update indexed 5 row[index.val].bits) 6 [true]
  have reading':Executes (FieldAccess.preservingRead 8 arcReaderRoles) indexed readTime readStore:=reading
  have clearIndex:=clear_executes (7:Fin 16) readStore
  rw [show readStore 7=true::store 2 by simp [readStore,indexed]] at clearIndex
  have clearFlag:=clear_executes (6:Fin 16) (Function.update readStore 7 [])
  rw [show Function.update readStore 7 [] 6=[true] by simp [readStore]] at clearFlag
  have final:Function.update (Function.update readStore 7 []) 6 []=Function.update store 5 row[index.val].bits:=by
    funext r
    by_cases n5:r=5 <;> by_cases n6:r=6 <;> by_cases n7:r=7 <;>
      simp [readStore,indexed,copied,n5,n6,n7,empty 6 (by decide),empty 7 (by decide)]
  rw [final] at clearFlag
  have rowSame:indexed (arcReaderRoles 0)=store 1:=by simp [arcReaderRoles,indexed,copied]
  have indexSame:indexed (arcReaderRoles 1)=true::store 2:=by simp [arcReaderRoles,indexed]
  rw [rowSame,indexSame,List.length_cons] at readBound
  refine ⟨_,?_,copying.sequence (pushing.sequence (reading'.sequence (clearIndex.sequence clearFlag)))⟩
  simp only [List.length_cons,List.length_nil]
  omega
end Counting.StackMachine.NetworkVista
end
section
namespace Counting.StackMachine.NetworkVista
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def emitBundle : Routine 14 := sequence (ofProgram (ListPrograms.copyProgram 13 0 8 9))
  (sequence (ofProgram (ListPrograms.reverseProgram 14 8 3))
    (sequence (frameRoutine 13 5 8 9)
      (sequence (ofProgram (ListPrograms.reverseProgram 14 8 3)) (pushBit 4 true))))
def emitBundleStore (store:Store 14) : Store 14 :=
  Function.update (Function.update (Function.update store 5 [])
    3 ((store 0++Encoding.frame (store 5)).reverse++store 3)) 4 (true::store 4)
theorem emitBundle_executes (store:Store 14) (e8:store 8=[]) (e9:store 9=[]) :
    Executes emitBundle store (7*(store 0).length+9*(store 5).length+15) (emitBundleStore store) := by
  have copying:=copy_executes 13 (0:Fin 16) 8 9 (by decide) (by decide) (by decide) store e9
  rw [e8,List.append_nil] at copying
  let copied:=Function.update store 8 (store 0)
  have reversing:=reverse_executes 14 (8:Fin 16) 3 (by decide) copied
  rw [show copied 8=store 0 by simp [copied],show copied 3=store 3 by simp [copied]] at reversing
  let emittedView:=Function.update (Function.update copied 8 []) 3 ((store 0).reverse++store 3)
  have framing:=frame_executes 13 (5:Fin 16) 8 9 (by decide) (by decide) (by decide) emittedView (by simp [emittedView,copied,e9])
  rw [show emittedView 5=store 5 by simp [emittedView,copied]] at framing
  let framed:=frameResult 13 5 8 9 emittedView
  have finishReverse:=reverse_executes 14 (8:Fin 16) 3 (by decide) framed
  rw [show framed 8=Encoding.frame (store 5) by simp [framed,frameResult,emittedView,copied],
    show framed 3=(store 0).reverse++store 3 by simp [framed,frameResult,emittedView,copied]] at finishReverse
  let reversed:=Function.update (Function.update framed 8 []) 3
    ((Encoding.frame (store 5)).reverse++((store 0).reverse++store 3))
  have counting:=pushBit_executes (4:Fin 16) true reversed
  have final:Function.update reversed 4 (true::reversed 4)=emitBundleStore store:=by
    funext r
    fin_cases r <;> simp [reversed,framed,frameResult,emittedView,copied,emitBundleStore,e8,e9,List.reverse_append,List.append_assoc]
  rw [final] at counting
  have run:=copying.sequence (reversing.sequence (framing.sequence (finishReverse.sequence counting)))
  convert run using 1 <;> first | rfl | (simp only [Encoding.frame_length];omega)
theorem emitBundle_typed (store:Store 14) (e8:store 8=[]) (e9:store 9=[])
    (vista:Executable.Vista) (count:Nat)
    (view:store 0=Encoding.vista.encode vista) (amount:store 5=count.bits) :
    Executes emitBundle store (7*(Encoding.vista.encode vista).length+9*count.size+15)
      (Function.update (Function.update (Function.update store 5 [])
        3 (((Encoding.product Encoding.vista Encoding.natural).encode (vista,count)).reverse++store 3))
        4 (true::store 4)) := by
  simpa only [emitBundleStore,view,amount,Encoding.bits_length,Encoding.product,Encoding.natural]
    using emitBundle_executes store e8 e9
end Counting.StackMachine.NetworkVista
end
section
namespace Counting.StackMachine.NetworkVista
open Routine
set_option backward.isDefEq.respectTransparency false
def bundleHeaderRoles : PowerWorkspace 35 := ⟨![25,27,28,29,30],by decide⟩
def finishBundles : Routine 38 := sequence (ofProgram (ListPrograms.reverseProgram 38 24 27))
  (sequence (emitNatural 35 bundleHeaderRoles) (clear 25))
theorem finishBundles_executes (store:Store 38) (messages:List (Executable.Vista×Nat))
    (stream:store 24=(Encoding.sequence (Encoding.product Encoding.vista Encoding.natural) messages).reverse)
    (count:store 25=List.replicate messages.length true)
    (empty:∀r:Fin 40,r∈({27,28,29,30}:Finset (Fin 40)) → store r=[]) :
    ∃time ≤ 30*((store 24).length+(store 25).length+1)^2,
      Executes finishBundles store time
        (Function.update (Function.update (Function.update store 24 []) 25 [])
          27 ((Encoding.list (Encoding.product Encoding.vista Encoding.natural)).encode messages)) := by
  let code:=Encoding.sequence (Encoding.product Encoding.vista Encoding.natural) messages
  have reversing:=reverse_executes 38 (24:Fin 40) 27 (by decide) store
  rw [stream,empty 27 (by decide),List.append_nil,List.reverse_reverse,List.length_reverse] at reversing
  let reversed:=Function.update (Function.update store 24 []) 27 code
  obtain ⟨headerTime,headerBound,framing⟩:=emitNatural_executes 35 bundleHeaderRoles reversed
    (by simp [bundleHeaderRoles,reversed,empty 28 (by decide)])
    (by simp [bundleHeaderRoles,reversed,empty 29 (by decide)])
    (by simp [bundleHeaderRoles,reversed,empty 30 (by decide)])
  have countAt:(reversed (bundleHeaderRoles 0)).length=messages.length:=by simp [bundleHeaderRoles,reversed,count]
  have outputAt:reversed (bundleHeaderRoles 1)=code:=by simp [bundleHeaderRoles,reversed]
  rw [countAt,outputAt] at framing
  rw [countAt] at headerBound
  let framed:=Function.update reversed 27 ((Encoding.list (Encoding.product Encoding.vista Encoding.natural)).encode messages)
  have framing':Executes (emitNatural 35 bundleHeaderRoles) reversed headerTime framed:=framing
  have clearing:=clear_executes (25:Fin 40) framed
  rw [show framed 25=List.replicate messages.length true by simp [framed,reversed,count],List.length_replicate] at clearing
  have final:Function.update framed 25 []=
      Function.update (Function.update (Function.update store 24 []) 25 [])
        27 ((Encoding.list (Encoding.product Encoding.vista Encoding.natural)).encode messages):=by
    simp only [framed,reversed,Function.update_idem]
    exact Function.update_comm (by decide : (27:Fin 40)≠25) _ _ _
  rw [final] at clearing
  refine ⟨_,?_,reversing.sequence (framing'.sequence clearing)⟩
  rw [stream,count,List.length_reverse,List.length_replicate]
  change 2*code.length+1+1+(headerTime+1+(messages.length+1))≤30*(code.length+messages.length+1)^2
  nlinarith only [headerBound,Nat.zero_le code.length,Nat.zero_le messages.length]
end Counting.StackMachine.NetworkVista
end


