-- Prove2me | Definitions.hex_fa.hex_53.Def_ADDN_A05_007
-- name    : ADDN_A05_007
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:39:46.271398+00:00
-- url     : https://prove2.me/theorems/fa533b6c-963f-5d5a-b784-f0c5ed1035d9
-- title:
--   ADDN library part A05_007
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackAnchorMatrixOutput`, `Counting.StackAnchorMatrixStep`, `Counting.StackAnchorMatrixLoop`, `Counting.StackAnchorLeaderLoop`, `Counting.StackAnchorLeaderRow`, `Counting.StackAnchorMatrixLeaderPrepare`, `Counting.StackAnchorMatrixFinish`, `Counting.AnchorMatrixOrder` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A04_006`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_9c.hex_a7.Def_ADDN_A04_006

section
namespace Counting.StackMachine.AnchorMatrix
set_option maxHeartbeats 2000000
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
abbrev emitInput : Routine 48 := sequence (clear 34) (sequence (clear 40) (sequence (clear 41)
  (sequence (clear 45) (sequence (clear 49) (sequence (frameRoutine 47 42 38 39)
    (sequence (move 47 38 22 39) (move 47 22 1 39)))))))
def outputFile (output : List Bool) : Store 48 := fun r=>if r=1 then output else []
theorem emitInput_executes (matrix width anchor table previous count leaders : List Bool) :
    Executes emitInput
      (Function.update (bank (AnchorRow.file [] [] anchor matrix [] [] [] [] [])
        table previous [] count [] [] [] leaders) 42 width)
      (anchor.length+table.length+previous.length+count.length+leaders.length+
        17*width.length+6*(Encoding.frame width++matrix).length+30)
      (outputFile (Encoding.frame width++matrix)) := by
  let file (anchor table previous count leaders width matrix output framed : List Bool) : Store 48 :=
    fun r=>if r=34 then anchor else if r=40 then table else if r=41 then previous
      else if r=45 then count else if r=49 then leaders else if r=42 then width
      else if r=22 then matrix else if r=1 then output else if r=38 then framed else []
  let initial := file anchor table previous count leaders width matrix [] []
  have initialEq : initial=Function.update (bank (AnchorRow.file [] [] anchor matrix [] [] [] [] [])
      table previous [] count [] [] [] leaders) 42 width := by
    funext r;fin_cases r <;> simp [initial,file,bank,AnchorRow.file]
  rw [←initialEq]
  have a := clear_executes (34:Fin 50) initial
  let s1 := file [] table previous count leaders width matrix [] []
  have as' : Function.update initial 34 []=s1 := by funext r;fin_cases r <;> simp [initial,s1,file]
  rw [as'] at a
  change Executes _ initial (anchor.length+1) s1 at a
  have b := clear_executes (40:Fin 50) s1
  let s2 := file [] [] previous count leaders width matrix [] []
  have bs : Function.update s1 40 []=s2 := by funext r;fin_cases r <;> simp [s1,s2,file]
  rw [bs] at b
  change Executes _ s1 (table.length+1) s2 at b
  have c := clear_executes (41:Fin 50) s2
  let s3 := file [] [] [] count leaders width matrix [] []
  have cs : Function.update s2 41 []=s3 := by funext r;fin_cases r <;> simp [s2,s3,file]
  rw [cs] at c
  change Executes _ s2 (previous.length+1) s3 at c
  have d := clear_executes (45:Fin 50) s3
  let s4 := file [] [] [] [] leaders width matrix [] []
  have ds : Function.update s3 45 []=s4 := by funext r;fin_cases r <;> simp [s3,s4,file]
  rw [ds] at d
  change Executes _ s3 (count.length+1) s4 at d
  have e := clear_executes (49:Fin 50) s4
  let s5 := file [] [] [] [] [] width matrix [] []
  have es : Function.update s4 49 []=s5 := by funext r;fin_cases r <;> simp [s4,s5,file]
  rw [es] at e
  change Executes _ s4 (leaders.length+1) s5 at e
  have f := frame_executes_updates 47 (42:Fin 50) 38 39 (by decide) (by decide) (by decide) s5 rfl
  let s6 := file [] [] [] [] [] [] matrix [] (Encoding.frame width)
  have fs : Function.update (Function.update s5 42 []) 38 (Encoding.frame (s5 42)++s5 38)=s6 := by
    funext r;fin_cases r <;> simp [s5,s6,file]
  rw [fs] at f
  change Executes _ s5 (5*width.length+4) s6 at f
  have g := move_executes 47 (38:Fin 50) 22 39 (by decide) (by decide) (by decide) s6 rfl
  let s7 := file [] [] [] [] [] [] (Encoding.frame width++matrix) [] []
  have gs : Function.update (Function.update s6 22 (s6 38++s6 22)) 38 []=s7 := by
    funext r;fin_cases r <;> simp [s6,s7,file]
  rw [gs] at g
  change Executes _ s6 (6*(Encoding.frame width).length+4) s7 at g
  have h := move_executes 47 (22:Fin 50) 1 39 (by decide) (by decide) (by decide) s7 rfl
  have hs : Function.update (Function.update s7 1 (s7 22++s7 1)) 22 []=outputFile (Encoding.frame width++matrix) := by
    funext r;fin_cases r <;> simp [s7,file,outputFile]
  rw [hs] at h
  change Executes _ s7 (6*(Encoding.frame width++matrix).length+4) _ at h
  have composed := a.sequence (b.sequence (c.sequence (d.sequence (e.sequence (f.sequence (g.sequence h))))))
  convert composed using 1
  rw [Encoding.frame_length]
  omega
end Counting.StackMachine.AnchorMatrix
end
section
namespace Counting.StackMachine.AnchorMatrix
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
abbrev advanceIndex : Routine 48 := DagValidation.incrementRoutine 47 38 21 39
abbrev item : Routine 48 := sequence (relocate AnchorRow.calculate rowRoles)
  (sequence (clear 22) (sequence dispatch advanceIndex))
def stepBudget (nodes : List Executable.Node) (node : Executable.Node) (query anchor previous : Nat)
    (tail suffix : List Bool) : Nat :=
  100000*((Encoding.node.encode node++tail).length+query.size+1)^3+
    (AnchorRow.word node query).length+7*node.level.size+6*previous.size+
    flowBudget nodes query anchor tail suffix+4*query.size+31
theorem item_executes (nodes : List Executable.Node) (node : Executable.Node) (query anchor previous : Nat)
    (tail suffix matrix rows outer leaders : List Bool) :
    ∃ time ≤ stepBudget nodes node query anchor previous tail suffix,
      Executes item
        (bank (AnchorRow.file (Encoding.node.encode node++tail) query.bits anchor.bits [] [] [] [] [] [])
          (Encoding.sequence Encoding.node nodes++suffix) previous.bits [] (List.replicate nodes.length true) matrix rows outer leaders)
        time
        (bank (AnchorRow.file tail (query+1).bits anchor.bits [] [] [] [] [] [])
          (Encoding.sequence Encoding.node nodes++suffix) previous.bits [] (List.replicate nodes.length true)
          (if node.level=previous then
            (Encoding.frame (Encoding.rationalRow.encode (AnchorCoefficient.flowRow nodes anchor query))).reverse++matrix else matrix)
          (if node.level=previous then true::rows else rows) outer leaders) := by
  let table := Encoding.sequence Encoding.node nodes++suffix
  let count := List.replicate nodes.length true
  obtain ⟨readTime,readBound,readRun⟩ := AnchorRow.calculate_executes node query tail anchor.bits [] [] []
  have a := lift_executes AnchorRow.calculate _ _ readTime table previous.bits [] count matrix rows outer leaders readRun
  let read := bank (AnchorRow.file tail query.bits anchor.bits (AnchorRow.word node query) node.level.bits [] [] [] [])
    table previous.bits [] count matrix rows outer leaders
  let clean := bank (AnchorRow.file tail query.bits anchor.bits [] node.level.bits [] [] [] [])
    table previous.bits [] count matrix rows outer leaders
  have b := clear_executes (22:Fin 50) read
  have bs : Function.update read 22 []=clean := by
    funext r;fin_cases r <;> simp [read,clean,bank,AnchorRow.file]
  rw [bs] at b
  change Executes _ read ((AnchorRow.word node query).length+1) clean at b
  obtain ⟨dispatchTime,dispatchBound,c⟩ := dispatch_executes nodes query anchor node.level previous tail suffix matrix rows outer leaders
  let nextMatrix := if node.level=previous then
    (Encoding.frame (Encoding.rationalRow.encode (AnchorCoefficient.flowRow nodes anchor query))).reverse++matrix else matrix
  let nextCount := if node.level=previous then true::rows else rows
  let selectedStore := bank (AnchorRow.file tail query.bits anchor.bits [] [] [] [] [] [])
    table previous.bits [] count nextMatrix nextCount outer leaders
  obtain ⟨incrementTime,incrementBound,d⟩ := DagValidation.increment_natural 47 (38:Fin 50) 21 39
    (by decide) (by decide) (by decide) selectedStore rfl rfl query rfl
  have ds : Function.update selectedStore 21 (query+1).bits=
      bank (AnchorRow.file tail (query+1).bits anchor.bits [] [] [] [] [] [])
        table previous.bits [] count nextMatrix nextCount outer leaders := by
    funext r;fin_cases r <;> simp [selectedStore,bank,AnchorRow.file]
  rw [ds] at d
  have composed := a.sequence (b.sequence (c.sequence d))
  refine ⟨readTime+1+((AnchorRow.word node query).length+1+1+(dispatchTime+1+incrementTime)),?_,composed⟩
  unfold stepBudget
  omega
end Counting.StackMachine.AnchorMatrix
end
section
namespace Counting.StackMachine.AnchorMatrix
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
abbrev loop : Routine 48 := forEach 48 item
def generatedRows (nodes : List Executable.Node) (anchor previous : Nat) :
    Nat → List Executable.Node → List (List Rat)
  | _,[] => []
  | start,node::rest =>
      if node.level=previous then AnchorCoefficient.flowRow nodes anchor start::generatedRows nodes anchor previous (start+1) rest
      else generatedRows nodes anchor previous (start+1) rest
def loopBudget (nodes : List Executable.Node) (anchor previous : Nat) (suffix : List Bool) :
    Nat → List Executable.Node → Nat
  | _,[] => 1
  | start,node::rest => stepBudget nodes node start anchor previous
      (Encoding.sequence Encoding.node rest++suffix) suffix+2+loopBudget nodes anchor previous suffix (start+1) rest
theorem loop_executes (nodes remaining : List Executable.Node) (start anchor previous : Nat)
    (suffix matrix rows leaders : List Bool) :
    ∃ time ≤ loopBudget nodes anchor previous suffix start remaining,
      Executes loop
        (bank (AnchorRow.file (Encoding.sequence Encoding.node remaining++suffix) start.bits anchor.bits [] [] [] [] [] [])
          (Encoding.sequence Encoding.node nodes++suffix) previous.bits [] (List.replicate nodes.length true)
          matrix rows (List.replicate remaining.length true) leaders) time
        (bank (AnchorRow.file suffix (start+remaining.length).bits anchor.bits [] [] [] [] [] [])
          (Encoding.sequence Encoding.node nodes++suffix) previous.bits [] (List.replicate nodes.length true)
          ((Encoding.sequence (Encoding.framed Encoding.rationalRow) (generatedRows nodes anchor previous start remaining)).reverse++matrix)
          (List.replicate (generatedRows nodes anchor previous start remaining).length true++rows) [] leaders) := by
  induction remaining generalizing start matrix rows with
  | nil =>
    obtain ⟨ran,halted⟩ := repeat_empty (48:Fin 50) item
      (bank (AnchorRow.file suffix start.bits anchor.bits [] [] [] [] [] [])
        (Encoding.sequence Encoding.node nodes++suffix) previous.bits [] (List.replicate nodes.length true) matrix rows [] leaders) rfl
    refine ⟨1,by rfl,⟨1,_⟩,?_,halted,?_⟩
    · simpa only [Encoding.sequence,List.nil_append,List.length_nil,List.replicate_zero] using ran
    · simp [generatedRows,Encoding.sequence]
  | cons node rest ih =>
    let tail := Encoding.sequence Encoding.node rest++suffix
    let count := List.replicate rest.length true
    let initial := bank (AnchorRow.file (Encoding.node.encode node++tail) start.bits anchor.bits [] [] [] [] [] [])
      (Encoding.sequence Encoding.node nodes++suffix) previous.bits [] (List.replicate nodes.length true)
      matrix rows (true::count) leaders
    have popped : Function.update initial 48 count=
        bank (AnchorRow.file (Encoding.node.encode node++tail) start.bits anchor.bits [] [] [] [] [] [])
          (Encoding.sequence Encoding.node nodes++suffix) previous.bits [] (List.replicate nodes.length true)
          matrix rows count leaders := by
      funext r;fin_cases r <;> simp [initial,bank,AnchorRow.file]
    let nextMatrix := if node.level=previous then
      (Encoding.frame (Encoding.rationalRow.encode (AnchorCoefficient.flowRow nodes anchor start))).reverse++matrix else matrix
    let nextCount := if node.level=previous then true::rows else rows
    obtain ⟨bodyTime,bodyBound,bodyFinish,bodyRun,bodyHalt,bodyStore⟩ :=
      item_executes nodes node start anchor previous tail suffix matrix rows count leaders
    obtain ⟨tailTime,tailBound,tailFinish,tailRun,tailHalt,tailStore⟩ :=
      ih (start+1) nextMatrix nextCount
    have firstRun := repeat_iteration (48:Fin 50) item initial true count rfl bodyTime bodyFinish
      (by rw [popped];exact bodyRun) bodyHalt
    refine ⟨bodyTime+2+tailTime,by change _ ≤ stepBudget _ _ _ _ _ _ _+2+_;dsimp only [tail] at bodyBound;omega,tailFinish,?_,tailHalt,?_⟩
    · simp only [Encoding.sequence,List.append_assoc,List.length_cons,List.replicate_succ]
      change Machine.run (step loop.program) (bodyTime+2+tailTime) ⟨0,initial⟩=some tailFinish
      rw [Machine.run_add,firstRun,Option.bind_some,bodyStore]
      exact tailRun
    · rw [tailStore]
      have index : start+1+rest.length=start+(node::rest).length := by simp only [List.length_cons];omega
      rw [index]
      by_cases equal : node.level=previous
      · simp [generatedRows,equal,Encoding.sequence,Encoding.framed,nextMatrix,nextCount,
          List.reverse_append,List.append_assoc,List.replicate_succ,AnchorRow.unary_append_cons]
      · simp [generatedRows,equal,nextMatrix,nextCount]
end Counting.StackMachine.AnchorMatrix
end
section
namespace Counting.StackMachine.AnchorLeaderRow
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
abbrev loop : Routine 38 := forEach 37 item
theorem unary_append_cons (n : Nat) (suffix : List Bool) :
    List.replicate n true++true::suffix=true::(List.replicate n true++suffix) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ,List.cons_append] using congrArg (List.cons true) ih
def values (nodes : List Executable.Node) (_query anchor : Nat) : List Rat :=
  (AnchorCoefficient.selectedNodes nodes anchor).map AnchorLeader.value
theorem loop_executes (nodes : List Executable.Node) (query anchor : Nat)
    (suffix reversed width : List Bool) (limit : Nat)
    (inputBound : (Encoding.sequence Encoding.node nodes++suffix).length ≤ limit) :
    ∃ time ≤ nodes.length*(200000*(limit+query.size+anchor.size+1)^3+2)+1,
      Executes loop
        (file (Encoding.sequence Encoding.node nodes++suffix) query.bits anchor.bits [] [] reversed width
          (List.replicate nodes.length true) []) time
        (file suffix query.bits anchor.bits [] []
          ((Encoding.sequence (Encoding.framed Encoding.rational) (values nodes query anchor)).reverse++reversed)
          (List.replicate (values nodes query anchor).length true++width) [] []) := by
  induction nodes generalizing reversed width with
  | nil =>
    obtain ⟨ran,halted⟩ := repeat_empty (37:Fin 40) item
      (file suffix query.bits anchor.bits [] [] reversed width [] []) rfl
    refine ⟨1,by simp,⟨1,_⟩,ran,halted,?_⟩
    simp [values,AnchorCoefficient.selectedNodes,Encoding.sequence]
  | cons node nodes ih =>
    let source := Encoding.sequence Encoding.node nodes++suffix
    let counter := List.replicate nodes.length true
    let start := file (Encoding.node.encode node++source) query.bits anchor.bits [] [] reversed width (true::counter) []
    let nextRev := nextReversed node query anchor reversed
    let nextCount := nextWidth node anchor width
    have popped : Function.update start 37 counter=
        file (Encoding.node.encode node++source) query.bits anchor.bits [] [] reversed width counter [] := by
      funext r;fin_cases r <;> simp [start,file,AnchorRow.file]
    obtain ⟨bodyTime,bodyBound,bodyFinish,bodyRun,bodyHalt,bodyStore⟩ :=
      item_executes node query anchor source reversed width counter
    have nextInput : (Encoding.sequence Encoding.node nodes++suffix).length ≤ limit := by
      simp only [Encoding.sequence,List.length_append] at inputBound ⊢
      omega
    obtain ⟨tailTime,tailBound,tailFinish,tailRun,tailHalt,tailStore⟩ := ih nextRev nextCount nextInput
    have firstRun := repeat_iteration (37:Fin 40) item start true counter rfl bodyTime bodyFinish
      (by rw [popped];exact bodyRun) bodyHalt
    refine ⟨bodyTime+2+tailTime,?_,tailFinish,?_,tailHalt,?_⟩
    · have bodyLimit : bodyTime ≤ 200000*(limit+query.size+anchor.size+1)^3 := by
        apply bodyBound.trans
        gcongr
        simpa only [Encoding.sequence,List.append_assoc,source] using inputBound
      simp only [List.length_cons]
      nlinarith
    · simp only [Encoding.sequence,List.append_assoc,List.length_cons,List.replicate_succ]
      change Machine.run (step loop.program) (bodyTime+2+tailTime) ⟨0,start⟩=some tailFinish
      rw [Machine.run_add,firstRun,Option.bind_some,bodyStore]
      exact tailRun
    · rw [tailStore]
      by_cases equal : node.level=anchor
      · simp [values,AnchorCoefficient.selectedNodes,equal,Encoding.sequence,Encoding.framed,
          nextRev,nextCount,nextReversed,nextWidth,word,List.reverse_append,List.append_assoc,
          List.replicate_succ,unary_append_cons]
      · simp [values,AnchorCoefficient.selectedNodes,equal,
          nextRev,nextCount,nextReversed,nextWidth]
end Counting.StackMachine.AnchorLeaderRow
end
section
namespace Counting.StackMachine.AnchorLeaderRow
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
abbrev appendLeaders : Routine 38 := sequence (RationalArithmetic.castNatural 37 21 22 39) AnchorRow.emit
abbrev row : Routine 38 := sequence loop (sequence appendLeaders AnchorRow.finish)
theorem appendLeaders_executes (input anchor reversed width counter : List Bool) (leaders : Nat) :
    ∃ time ≤ 23*leaders.size+69,
      Executes appendLeaders (file input leaders.bits anchor [] [] reversed width counter []) time
        (file input [] anchor [] []
          ((Encoding.frame (Encoding.rational.encode (leaders:Rat))).reverse++reversed) (true::width) counter []) := by
  let before := file input leaders.bits anchor [] [] reversed width counter []
  have a := RationalArithmetic.castNatural_executes 37 (21:Fin 40) 22 39 (by decide) (by decide) (by decide) before rfl
  let prepared := file input [] anchor (Encoding.rational.encode (leaders:Rat)) [] reversed width counter []
  have as' : Function.update (Function.update before 21 []) 22
      (Encoding.rational.encode (Encoding.value (before 21):Rat)++before 22)=prepared := by
    funext r;fin_cases r <;> simp [before,prepared,AnchorRow.file,Encoding.value_bits]
  rw [as'] at a
  change Executes _ before (Normalize.formatCost leaders.bits+9) prepared at a
  have b := AnchorRow.emit_executes prepared rfl rfl
  have bs : Function.update (Function.update (Function.update prepared 22 []) 35
      ((Encoding.frame (prepared 22)).reverse++prepared 35)) 36 (true::prepared 36)=
      file input [] anchor [] []
        ((Encoding.frame (Encoding.rational.encode (leaders:Rat))).reverse++reversed) (true::width) counter [] := by
    funext r;fin_cases r <;> simp [prepared,file,AnchorRow.file]
  rw [bs] at b
  change Executes _ prepared (9*(Encoding.rational.encode (leaders:Rat)).length+10) _ at b
  have composed := a.sequence b
  refine ⟨_,?_,composed⟩
  have cost := RationalArithmetic.castNatural_cost leaders.bits
  have length : (Encoding.rational.encode (leaders:Rat)).length=2*leaders.size+5 := by
    rw [RationalArithmetic.rational_nat_encode]
    simp only [List.length_cons,List.length_append,Encoding.natural_length]
    rfl
  rw [length,Encoding.bits_length] at *
  omega
def rowBudget (nodes : List Executable.Node) (leaders anchor limit : Nat) : Nat :=
  nodes.length*(200000*(limit+leaders.size+anchor.size+1)^3+2)+1+1+
    (23*leaders.size+69+1+(4*((values nodes leaders anchor).length+1)*((values nodes leaders anchor).length+2)+
      17*((values nodes leaders anchor).length+1)+
      2*(Encoding.sequence (Encoding.framed Encoding.rational) (values nodes leaders anchor++[(leaders:Rat)])).length+20))
theorem row_executes (nodes : List Executable.Node) (leaders anchor : Nat) (suffix : List Bool)
    (limit : Nat) (inputBound : (Encoding.sequence Encoding.node nodes++suffix).length ≤ limit) :
    ∃ time ≤ rowBudget nodes leaders anchor limit,
      Executes row
        (file (Encoding.sequence Encoding.node nodes++suffix) leaders.bits anchor.bits [] [] [] []
          (List.replicate nodes.length true) []) time
        (file suffix [] anchor.bits
          (Encoding.rationalRow.encode (AnchorCoefficient.leaderRow nodes anchor leaders)) [] [] [] [] []) := by
  obtain ⟨loopTime,loopBound,loopRun⟩ := loop_executes nodes leaders anchor suffix [] [] limit inputBound
  simp only [List.append_nil] at loopRun
  let coefficients := values nodes leaders anchor
  let stream := Encoding.sequence (Encoding.framed Encoding.rational) (coefficients++[(leaders:Rat)])
  obtain ⟨appendTime,appendBound,appendRun⟩ := appendLeaders_executes suffix anchor.bits
    (Encoding.sequence (Encoding.framed Encoding.rational) coefficients).reverse
    (List.replicate coefficients.length true) [] leaders
  let finished := file suffix [] anchor.bits [] [] stream.reverse
    (List.replicate (coefficients.length+1) true) [] []
  have appendStore : file suffix [] anchor.bits [] []
      ((Encoding.frame (Encoding.rational.encode (leaders:Rat))).reverse++
        (Encoding.sequence (Encoding.framed Encoding.rational) coefficients).reverse)
      (true::List.replicate coefficients.length true) [] []=finished := by
    have append : Encoding.sequence (Encoding.framed Encoding.rational) (coefficients++[(leaders:Rat)])=
        Encoding.sequence (Encoding.framed Encoding.rational) coefficients++Encoding.frame (Encoding.rational.encode (leaders:Rat)) := by
      induction coefficients with
      | nil => simp [Encoding.sequence,Encoding.framed]
      | cons value values ih => simp only [List.cons_append,Encoding.sequence,ih,List.append_assoc]
    simp only [finished,stream,append,List.reverse_append,List.replicate_succ]
  rw [appendStore] at appendRun
  obtain ⟨finishTime,finishBound,finishRun⟩ := AnchorRow.finish_executes finished stream rfl rfl rfl rfl
  have finishStore : Function.update (Function.update (Function.update finished 36 []) 35 []) 22
      (Encoding.natural.encode (finished 36).length++stream)=
      file suffix [] anchor.bits
        (Encoding.rationalRow.encode (AnchorCoefficient.leaderRow nodes anchor leaders)) [] [] [] [] [] := by
    have width : (finished 36).length=coefficients.length+1 := by simp [finished,AnchorRow.file]
    rw [width]
    have code : Encoding.natural.encode (coefficients.length+1)++stream=
        Encoding.rationalRow.encode (AnchorCoefficient.leaderRow nodes anchor leaders) := by
      simp [Encoding.rationalRow,Encoding.list,AnchorCoefficient.leaderRow,coefficients,values,stream]
      rfl
    rw [code]
    funext r;fin_cases r <;> simp [finished,file,AnchorRow.file]
  rw [finishStore] at finishRun
  have composed := loopRun.sequence (appendRun.sequence finishRun)
  refine ⟨loopTime+1+(appendTime+1+finishTime),?_,composed⟩
  change finishTime ≤ 4*(List.replicate (coefficients.length+1) true).length*
    ((List.replicate (coefficients.length+1) true).length+1)+
    17*(List.replicate (coefficients.length+1) true).length+2*stream.length+20 at finishBound
  simp only [List.length_replicate] at finishBound
  dsimp only [rowBudget]
  dsimp only [coefficients,stream] at finishBound
  have assoc : (values nodes leaders anchor).length+1+1=(values nodes leaders anchor).length+2 := by omega
  rw [assoc] at finishBound
  omega
end Counting.StackMachine.AnchorLeaderRow
end
section
namespace Counting.StackMachine.AnchorMatrix
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
abbrev leaderPrepare : Routine 48 := sequence (clear 0) (sequence (clear 21)
  (sequence (ofProgram (ListPrograms.copyProgram 47 40 0 39))
    (sequence (ofProgram (ListPrograms.copyProgram 47 49 21 39))
      (sequence (ofProgram (ListPrograms.copyProgram 47 45 37 39))
        (sequence (relocate AnchorLeaderRow.row rowRoles) (clear 0))))))
theorem leaderPrepare_executes (nodes : List Executable.Node) (anchor leaders : Nat)
    (tail query suffix previous matrix rows : List Bool) :
    ∃ time ≤ AnchorLeaderRow.rowBudget nodes leaders anchor (Encoding.sequence Encoding.node nodes++suffix).length+
        tail.length+query.length+5*(Encoding.sequence Encoding.node nodes++suffix).length+5*leaders.size+5*nodes.length+
        suffix.length+15,
      Executes leaderPrepare
        (bank (AnchorRow.file tail query anchor.bits [] [] [] [] [] [])
          (Encoding.sequence Encoding.node nodes++suffix) previous [] (List.replicate nodes.length true) matrix rows [] leaders.bits)
        time
        (bank (AnchorRow.file [] [] anchor.bits
            (Encoding.rationalRow.encode (AnchorCoefficient.leaderRow nodes anchor leaders)) [] [] [] [] [])
          (Encoding.sequence Encoding.node nodes++suffix) previous [] (List.replicate nodes.length true)
          matrix rows [] leaders.bits) := by
  let table := Encoding.sequence Encoding.node nodes++suffix
  let count := List.replicate nodes.length true
  let inner (input query output counter : List Bool) := AnchorRow.file input query anchor.bits output [] [] [] counter []
  let start := bank (inner tail query [] []) table previous [] count matrix rows [] leaders.bits
  let cleared := bank (inner [] query [] []) table previous [] count matrix rows [] leaders.bits
  have a := clear_executes (0:Fin 50) start
  have as' : Function.update start 0 []=cleared := by funext r;fin_cases r <;> simp [start,cleared,inner,bank,AnchorRow.file]
  rw [as'] at a
  change Executes _ start (tail.length+1) cleared at a
  let ready := bank (inner [] [] [] []) table previous [] count matrix rows [] leaders.bits
  have b := clear_executes (21:Fin 50) cleared
  have bs : Function.update cleared 21 []=ready := by funext r;fin_cases r <;> simp [cleared,ready,inner,bank,AnchorRow.file]
  rw [bs] at b
  change Executes _ cleared (query.length+1) ready at b
  let copied := bank (inner table [] [] []) table previous [] count matrix rows [] leaders.bits
  have c := copy_executes 47 (40:Fin 50) 0 39 (by decide) (by decide) (by decide) ready rfl
  have cs : Function.update ready 0 (ready 40++ready 0)=copied := by
    funext r;fin_cases r <;> simp [ready,copied,inner,bank,AnchorRow.file]
  rw [cs] at c
  change Executes _ ready (5*table.length+2) copied at c
  let parameterized := bank (inner table leaders.bits [] []) table previous [] count matrix rows [] leaders.bits
  have d := copy_executes 47 (49:Fin 50) 21 39 (by decide) (by decide) (by decide) copied rfl
  have ds : Function.update copied 21 (copied 49++copied 21)=parameterized := by
    funext r;fin_cases r <;> simp [copied,parameterized,inner,bank,AnchorRow.file]
  rw [ds] at d
  change Executes _ copied (5*leaders.bits.length+2) parameterized at d
  rw [Encoding.bits_length] at d
  let counted := bank (inner table leaders.bits [] count) table previous [] count matrix rows [] leaders.bits
  have e := copy_executes 47 (45:Fin 50) 37 39 (by decide) (by decide) (by decide) parameterized rfl
  have es : Function.update parameterized 37 (parameterized 45++parameterized 37)=counted := by
    funext r;fin_cases r <;> simp [parameterized,counted,inner,bank,AnchorRow.file]
  rw [es] at e
  change Executes _ parameterized (5*count.length+2) counted at e
  simp only [count,List.length_replicate] at e
  obtain ⟨rowTime,rowBound,rowRun⟩ := AnchorLeaderRow.row_executes nodes leaders anchor suffix table.length (by rfl)
  let result := Encoding.rationalRow.encode (AnchorCoefficient.leaderRow nodes anchor leaders)
  let built := bank (inner suffix [] result []) table previous [] count matrix rows [] leaders.bits
  have f : Executes (relocate AnchorLeaderRow.row rowRoles) counted rowTime built :=
    lift_executes AnchorLeaderRow.row _ _ rowTime table previous [] count matrix rows [] leaders.bits rowRun
  have g := clear_executes (0:Fin 50) built
  let erased := bank (inner [] [] result []) table previous [] count matrix rows [] leaders.bits
  have gs : Function.update built 0 []=erased := by
    funext r;fin_cases r <;> simp [built,erased,inner,bank,AnchorRow.file]
  rw [gs] at g
  change Executes _ built (suffix.length+1) erased at g
  have composed := a.sequence (b.sequence (c.sequence (d.sequence (e.sequence (f.sequence g)))))
  refine ⟨_,?_,composed⟩
  dsimp only [table] at rowBound ⊢
  omega
end Counting.StackMachine.AnchorMatrix
end
section
namespace Counting.StackMachine.AnchorMatrix
open Routine
set_option backward.isDefEq.respectTransparency false
def finishRoles : Fin 40 ↪ Fin 50 :=
  ⟨fun r=>if r=35 then 46 else if r=36 then 47 else ⟨r.val,by have:=r.isLt;omega⟩,by decide⟩
abbrev finish : Routine 48 := relocate AnchorRow.finish finishRoles
theorem finish_executes (store : Store 48) (rows : List (List Rat))
    (outputEmpty : store 22=[]) (binaryEmpty : store 38=[]) (scratchEmpty : store 39=[])
    (reversed : store 46=(Encoding.sequence (Encoding.framed Encoding.rationalRow) rows).reverse)
    (count : (store 47).length=rows.length) :
    ∃ time ≤ 4*rows.length*(rows.length+1)+17*rows.length+
        2*(Encoding.sequence (Encoding.framed Encoding.rationalRow) rows).length+20,
      Executes finish store time
        (Function.update (Function.update (Function.update store 47 []) 46 []) 22
          (Encoding.rationalMatrix.encode rows)) := by
  let localStore := store ∘ finishRoles
  obtain ⟨time,bounded,ran⟩ := AnchorRow.finish_executes localStore
    (Encoding.sequence (Encoding.framed Encoding.rationalRow) rows)
    outputEmpty binaryEmpty scratchEmpty reversed
  let after := Function.update (Function.update (Function.update store 47 []) 46 []) 22
    (Encoding.rationalMatrix.encode rows)
  have lifted : Executes finish store time after := by
    apply relocate_executes_frame AnchorRow.finish finishRoles store after localStore _ time rfl _ _ ran
    · intro r
      fin_cases r <;> simp [after,localStore,finishRoles,Function.comp_def,count,Encoding.rationalMatrix,Encoding.list]
    · intro r outside
      have r22 := outside 22
      have r46 := outside 35
      have r47 := outside 36
      change (22:Fin 50) ≠ r at r22
      change (46:Fin 50) ≠ r at r46
      change (47:Fin 50) ≠ r at r47
      simp [after,r22.symm,r46.symm,r47.symm]
  refine ⟨time,?_,lifted⟩
  change time ≤ 4*(store 47).length*((store 47).length+1)+17*(store 47).length+
    2*(Encoding.sequence (Encoding.framed Encoding.rationalRow) rows).length+20 at bounded
  simpa only [count] using bounded
end Counting.StackMachine.AnchorMatrix
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AnchorMatrix
theorem generatedRows_range (vista : Executable.Vista) (anchor previous start : Nat)
    (remaining : List Executable.Node)
    (matched : ∀ i (inside : i<remaining.length),remaining[i]=vista.node (start+i)) :
    generatedRows vista.nodes.toList anchor previous start remaining=
      ((List.range' start remaining.length).filter (fun i=>(vista.node i).level==previous)).map
        (AnchorCoefficient.flowRow vista.nodes.toList anchor) := by
  induction remaining generalizing start with
  | nil => simp [generatedRows]
  | cons node rest ih =>
    have first : node=vista.node start := by
      have result := matched 0 (by simp)
      change node=vista.node (start+0) at result
      simpa only [Nat.add_zero] using result
    have tails : ∀ i (inside : i<rest.length),rest[i]=vista.node ((start+1)+i) := by
      intro i inside
      have equality := matched (i+1) (by simp only [List.length_cons];omega)
      simpa only [List.getElem_cons_succ,show start+(i+1)=start+1+i by omega] using equality
    rw [generatedRows,ih (start+1) tails,List.length_cons,List.range'_succ]
    by_cases equal : node.level=previous
    · simp [←first,equal]
    · simp [←first,equal]
theorem generatedRows_all (vista : Executable.Vista) (anchor previous : Nat) :
    generatedRows vista.nodes.toList anchor previous 0 vista.nodes.toList=
      (Executable.levelNodes vista previous).map (AnchorCoefficient.flowRow vista.nodes.toList anchor) := by
  have result := generatedRows_range vista anchor previous 0 vista.nodes.toList (by
    intro i inside
    simp only [Array.length_toList] at inside
    simp [Executable.Vista.node,Array.getElem?_eq_getElem inside])
  simpa only [Array.length_toList,←List.range_eq_range',Executable.levelNodes] using result
end Counting.StackMachine.AnchorMatrix
end


