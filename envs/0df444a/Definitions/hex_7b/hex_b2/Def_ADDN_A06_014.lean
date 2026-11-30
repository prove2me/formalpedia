-- Prove2me | Definitions.hex_7b.hex_b2.Def_ADDN_A06_014
-- name    : ADDN_A06_014
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:40:02.046037+00:00
-- url     : https://prove2.me/theorems/7bb23cfe-8587-5f2b-98fb-db0e30bc67c9
-- title:
--   ADDN library part A06_014
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackGaussianPivotOutput`, `Counting.StackGaussianCheckStep`, `Counting.StackGaussianCheckLoop`, `Counting.StackGaussianCheckInput`, `Counting.StackGaussianCheckComplete`, `Counting.StackAuditBalanceNext`, `Counting.StackAuditBalanceRound`, `Counting.StackAuditBalanceRounds`, `Counting.StackAuditBalancePrepared`, `Counting.StackAuditBalanceFinish`, `Counting.StackAuditBalanceComplete`, `Counting.StackAuditBalanceBounds`, `Counting.StackAuditBalancePolynomial`, `Counting.StackAuditPostSolverBank`, `Counting.StackDagNodeMapBounds` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A05_008`, `Definitions.Def_ADDN_A05_016`, `Definitions.Def_ADDN_A05_026`, `Definitions.Def_ADDN_Q01_02`, `Definitions.Def_ADDN_Q01_03`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_4c.hex_79.Def_ADDN_A05_008
import Definitions.hex_af.hex_0f.Def_ADDN_A05_016
import Definitions.hex_4f.hex_b1.Def_ADDN_A05_026
import Definitions.hex_21.hex_c2.Def_ADDN_Q01_02
import Definitions.hex_f1.hex_41.Def_ADDN_Q01_03

section
namespace Counting.StackMachine.GaussianPivot
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
abbrev binaryResult : Routine 29 := ofProgram (Unary.toBinaryProgram 28 1 3 4)
abbrev frameResult : Routine 29 := frameRoutine 28 3 1 4
abbrev formatNone : Routine 29 := sequence (clear 1) frameResult
abbrev formatSome : Routine 29 := sequence binaryResult frameResult
abbrev formatResult : Routine 29 := branchRead 30 formatNone formatSome
def done (matrix output : List Bool) (column : Nat) (exhausted : Bool) : Fin 31 → List Bool :=
  file matrix output (List.replicate (column+1) true) [] [] [] [] [] [] [exhausted]
theorem frameResult_executes (matrix : List Bool) (value column : Nat) (exhausted : Bool) :
    Executes frameResult
      (file matrix [] (List.replicate (column+1) true) value.bits [] [] [] [] [] [exhausted])
      (5*value.bits.length+4) (done matrix (Encoding.natural.encode value) column exhausted) := by
  have ran := frame_executes_updates 28 (3 : Fin 31) 1 4 (by decide) (by decide) (by decide)
    (file matrix [] (List.replicate (column+1) true) value.bits [] [] [] [] [] [exhausted]) rfl
  convert ran using 1
  · rfl
  funext r;fin_cases r <;> simp [done,file,Encoding.natural]
theorem formatResult_executes (matrix : List Bool) (index column : Nat) (exhausted : Bool) :
    ∃ time ≤ 20*(index+2)^2,
      Executes formatResult (state matrix index column [] exhausted) time
        (done matrix (Encoding.optionalNatural.encode (if exhausted then none else some index)) column exhausted) := by
  cases exhausted
  · obtain ⟨binaryTime,binaryBound,binary⟩ := toBinary_executes 28 (1 : Fin 31) 3 4
      (by decide) (by decide) (by decide) (state matrix index column [] false) 0 rfl rfl
    have binaryResult : Function.update (Function.update (state matrix index column [] false) 1 []) 3
        (0+(state matrix index column [] false 1).length).bits=
        file matrix [] (List.replicate (column+1) true) (index+1).bits [] [] [] [] [] [false] := by
      funext r;fin_cases r <;> simp [state,file]
    rw [binaryResult] at binary
    have framed := frameResult_executes matrix (index+1) column false
    have combined := binary.sequence framed
    have branch := branchRead_executes (30 : Fin 31) formatNone formatSome false [] _ _ _ rfl combined
    refine ⟨binaryTime+1+(5*(index+1).bits.length+4)+3,?_,?_⟩
    · have bits : (index+1).bits.length ≤ index+1 := by rw [Encoding.bits_length];exact Nat.size_le.mpr Nat.lt_two_pow_self
      simp [state,file] at binaryBound
      nlinarith
    · simpa only [Bool.false_eq_true,if_false,Encoding.optionalNatural,Encoding.transport,Option.map_some,Option.getD_some] using branch
  · have cleared := clear_executes (1 : Fin 31) (state matrix index column [] true)
    have clearedResult : Function.update (state matrix index column [] true) 1 []=
        file matrix [] (List.replicate (column+1) true) (0 : Nat).bits [] [] [] [] [] [true] := by
      funext r;fin_cases r <;> simp [state,file]
    rw [clearedResult] at cleared
    have timeEq : (state matrix index column [] true 1).length+1=index+2 := by simp [state,file]
    rw [timeEq] at cleared
    have framed := frameResult_executes matrix 0 column true
    have combined := cleared.sequence framed
    have branch := branchRead_executes (30 : Fin 31) formatNone formatSome true [] _ _ _ rfl combined
    refine ⟨index+2+1+4+3,?_,?_⟩
    · nlinarith
    · simpa [Encoding.optionalNatural,Encoding.transport] using branch
end Counting.StackMachine.GaussianPivot
end
section
namespace Counting.StackMachine.GaussianCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
def file (left right value rows vector count status flag : List Bool) : Fin 43 → List Bool :=
  fun r => if h : r.val<36 then RowAdd.file left right value [] [] [] [] [] [] [] [] ⟨r.val,h⟩
    else if r=36 then rows else if r=37 then vector else if r=38 then count
    else if r=39 then status else if r=41 then flag else []
def dotRoles : Fin 36 ↪ Fin 43 := ⟨fun r => ⟨r.val,by omega⟩,
  by intro a b same;exact Fin.ext (congrArg (fun r:Fin 43=>r.val) same)⟩
def testRoles : Fin 20 ↪ Fin 43 :=
  ⟨![2,41,40,42,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],by decide⟩
abbrev readRow : Routine 41 := ofProgram (unframeProgram 40 36 0 40)
abbrev copyVector : Routine 41 := ofProgram (ListPrograms.copyProgram 40 37 1 40)
abbrev dot : Routine 41 := relocate RowDot.dotRoutine dotRoles
abbrev testZero : Routine 41 := relocate
  (PositiveNaturalsCall.invoke (RationalArithmetic.Predicates.routine .zero)) testRoles
abbrev combine : Routine 41 := BooleanFold.single .conjunction 41 39
abbrev body : Routine 41 := sequence readRow (sequence copyVector
  (sequence dot (sequence testZero (sequence combine (clear 2)))))
theorem readRow_executes (row suffix vector count status : List Bool) :
    Executes readRow (file [] [] [] (Encoding.frame row++suffix) vector count status [])
      (5*row.length+2) (file row [] [] suffix vector count status []) := by
  let initial := file [] [] [] (Encoding.frame row++suffix) vector count status []
  have ran := unframe_canonical_executes 40 (36:Fin 43) 0 40 (by decide) (by decide) (by decide)
    initial row suffix rfl rfl
  have stored : Function.update (Function.update initial 36 suffix) 0 (row++[])=
      file row [] [] suffix vector count status [] := by
    funext r;fin_cases r <;> simp [initial,file,RowAdd.file]
  change Executes _ initial (5*row.length+2)
    (Function.update (Function.update initial 36 suffix) 0 (row++[])) at ran
  rw [stored] at ran
  exact ran
theorem copyVector_executes (row suffix vector count status : List Bool) :
    Executes copyVector (file row [] [] suffix vector count status [])
      (5*vector.length+2) (file row vector [] suffix vector count status []) := by
  let initial := file row [] [] suffix vector count status []
  have ran := copy_executes 40 (37:Fin 43) 1 40 (by decide) (by decide) (by decide) initial rfl
  have stored : Function.update initial 1 (vector++[])=file row vector [] suffix vector count status [] := by
    funext r;fin_cases r <;> simp [initial,file,RowAdd.file]
  change Executes _ initial (5*vector.length+2) (Function.update initial 1 (vector++[])) at ran
  rw [stored] at ran
  exact ran
theorem dot_executes (left right : List Rat) (same : left.length=right.length)
    (rows count status : List Bool) :
    ∃ time ≤ 10000000000000*((Encoding.rationalRow.encode left).length+
        (Encoding.rationalRow.encode right).length+1)^4,
      Executes dot (file (Encoding.rationalRow.encode left) (Encoding.rationalRow.encode right) [] rows
        (Encoding.rationalRow.encode right) count status []) time
        (file [] [] (Encoding.rational.encode ((List.zipWith (·*·) left right).sum)) rows
          (Encoding.rationalRow.encode right) count status []) := by
  let pairs := left.zip right
  have first : pairs.map Prod.fst=left := List.map_fst_zip (by omega)
  have second : pairs.map Prod.snd=right := List.map_snd_zip (by omega)
  obtain ⟨time,bounded,ran⟩ := RowDot.dot_executes_polynomial pairs [] []
  rw [first,second] at bounded ran
  simp only [List.length_nil,Nat.add_zero,List.append_nil] at bounded ran
  have product : pairs.map (fun pair => pair.1*pair.2)=List.zipWith (·*·) left right := by
    exact List.map_zip_eq_zipWith
  rw [product] at ran
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame RowDot.dotRoutine dotRoles _ _ _ _ time _ _ _ ran
  · funext r;fin_cases r <;> simp [file,dotRoles]
  · intro r;fin_cases r <;> simp [file,dotRoles]
  · intro r outside
    fin_cases r
    all_goals first | exact False.elim (outside 0 rfl) | exact False.elim (outside 1 rfl) | exact False.elim (outside 2 rfl) | simp [file,RowAdd.file]
theorem testZero_executes (value : Rat) (rows vector count status : List Bool) :
    ∃ time ≤ 2000*((Encoding.rational.encode value).length+1),
      Executes testZero (file [] [] (Encoding.rational.encode value) rows vector count status []) time
        (file [] [] (Encoding.rational.encode value) rows vector count status [decide (value=0)]) := by
  obtain ⟨time,bounded,ran⟩ := PositiveNaturalsCall.invoke_executes
    (RationalArithmetic.Predicates.routine .zero) _ _
    (RationalArithmetic.Predicates.predicate_computes .zero) (Encoding.rational.encode value)
  change Executes _ _ time (PositiveNaturalsCall.file (Encoding.rational.encode value)
    [RationalArithmetic.Predicates.predicate .zero (Encoding.rational.encode value)] [] []) at ran
  rw [RationalArithmetic.Predicates.zero_correct] at ran
  refine ⟨time,bounded.trans (by simp only [Complexity.polynomial,pow_one];omega),?_⟩
  apply relocate_executes_frame _ testRoles _ _ _ _ time _ _ _ ran
  · funext r;fin_cases r <;> simp [file,RowAdd.file,testRoles,PositiveNaturalsCall.file]
  · intro r;fin_cases r <;> simp [file,RowAdd.file,testRoles,PositiveNaturalsCall.file]
  · intro r outside
    fin_cases r
    all_goals first | exact False.elim (outside 1 rfl) | simp [file,RowAdd.file]
theorem combine_executes (value rows vector count : List Bool) (accepted valid : Bool) :
    Executes combine (file [] [] value rows vector count [accepted] [valid]) 3
      (file [] [] value rows vector count [accepted && valid] []) := by
  have ran := BooleanFold.single_executes .conjunction (41:Fin 43) 39 (by decide)
    (file [] [] value rows vector count [accepted] [valid]) valid accepted [] [] rfl rfl
  have stored : BooleanFold.updated 41 39 (file [] [] value rows vector count [accepted] [valid]) []
      (BooleanFold.operation .conjunction accepted valid) []=
      file [] [] value rows vector count [accepted && valid] [] := by
    funext r;fin_cases r <;> simp [file,RowAdd.file,BooleanFold.updated,BooleanFold.operation]
  rw [stored] at ran
  exact ran
theorem clearValue_executes (value rows vector count status : List Bool) :
    Executes (clear (registers:=41) 2) (file [] [] value rows vector count status [])
      (value.length+1) (file [] [] [] rows vector count status []) := by
  have ran := clear_executes (registers:=41) 2 (file [] [] value rows vector count status [])
  have stored : Function.update (file [] [] value rows vector count status []) 2 []=
      file [] [] [] rows vector count status [] := by
    funext r;fin_cases r <;> simp [file,RowAdd.file]
  change Executes _ _ (value.length+1) _ at ran
  rw [stored] at ran
  exact ran
theorem body_executes (row vector : List Rat) (same : row.length=vector.length)
    (suffix count : List Bool) (accepted : Bool) :
    ∃ time ≤ 100000000000000*((Encoding.rationalRow.encode row).length+
        (Encoding.rationalRow.encode vector).length+1)^4,
      Executes body (file [] [] [] (Encoding.frame (Encoding.rationalRow.encode row)++suffix)
        (Encoding.rationalRow.encode vector) count [accepted] []) time
        (file [] [] [] suffix (Encoding.rationalRow.encode vector) count
          [accepted && decide ((List.zipWith (·*·) row vector).sum=0)] []) := by
  have a := readRow_executes (Encoding.rationalRow.encode row) suffix (Encoding.rationalRow.encode vector) count [accepted]
  have b := copyVector_executes (Encoding.rationalRow.encode row) suffix (Encoding.rationalRow.encode vector) count [accepted]
  obtain ⟨dotTime,dotBound,c⟩ := dot_executes row vector same suffix count [accepted]
  let value := (List.zipWith (·*·) row vector).sum
  obtain ⟨testTime,testBound,d⟩ := testZero_executes value suffix (Encoding.rationalRow.encode vector) count [accepted]
  have e := combine_executes (Encoding.rational.encode value) suffix (Encoding.rationalRow.encode vector) count accepted (decide (value=0))
  have f := clearValue_executes (Encoding.rational.encode value) suffix (Encoding.rationalRow.encode vector) count [accepted && decide (value=0)]
  have valueBound := RowDot.result_length_le_rows (row.zip vector)
  rw [List.map_fst_zip (by omega),List.map_snd_zip (by omega)] at valueBound
  have product : (row.zip vector).map (fun pair => pair.1*pair.2)=List.zipWith (·*·) row vector := by
    exact List.map_zip_eq_zipWith
  rw [product] at valueBound
  have linear := Nat.le_self_pow (by decide : 4≠0)
    ((Encoding.rationalRow.encode row).length+(Encoding.rationalRow.encode vector).length+1)
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence (d.sequence (e.sequence f))))⟩
  dsimp only [value] at *
  omega
end Counting.StackMachine.GaussianCheck
end
section
namespace Counting.StackMachine.GaussianCheck
open Routine GaussianEquationCheck
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
abbrev loop : Routine 41 := forEach 38 body
def rowBudget (size vectorSize : Nat) : Nat := 100000000000000*(size+vectorSize+1)^4
theorem loop_executes (rows : List (List Rat)) (solution : List Rat) (size : Nat)
    (same : ∀ row∈rows,row.length=solution.length)
    (bounded : ∀ row∈rows,(Encoding.rationalRow.encode row).length≤ size)
    (suffix : List Bool) (accepted : Bool) :
    ∃ time ≤ rows.length*(rowBudget size (Encoding.rationalRow.encode solution).length+2)+1,
      Executes loop (file [] [] [] (Encoding.sequence (Encoding.framed Encoding.rationalRow) rows++suffix)
        (Encoding.rationalRow.encode solution) (List.replicate rows.length true) [accepted] []) time
        (file [] [] [] suffix (Encoding.rationalRow.encode solution) []
          [accepted && accepts rows solution] []) := by
  induction rows generalizing accepted with
  | nil =>
    have ran := repeat_empty (38:Fin 43) body
      (file [] [] [] suffix (Encoding.rationalRow.encode solution) [] [accepted] []) rfl
    exact ⟨1,by simp,⟨⟨1,_⟩,ran.1,ran.2,by simp [accepts]⟩⟩
  | cons row rows ih =>
    let tail := Encoding.sequence (Encoding.framed Encoding.rationalRow) rows++suffix
    let counter := List.replicate rows.length true
    let initial := file [] [] [] (Encoding.frame (Encoding.rationalRow.encode row)++tail)
      (Encoding.rationalRow.encode solution) (true::counter) [accepted] []
    have popped : Function.update initial 38 counter=
        file [] [] [] (Encoding.frame (Encoding.rationalRow.encode row)++tail)
          (Encoding.rationalRow.encode solution) counter [accepted] [] := by
      funext r;fin_cases r <;> simp [initial,file]
    obtain ⟨bodyTime,bodyBound,bodyFinish,bodyRun,bodyHalt,bodyStore⟩ :=
      body_executes row solution (same row (by simp)) tail counter accepted
    have firstRun := repeat_iteration (38:Fin 43) body initial true counter rfl bodyTime bodyFinish
      (by rw [popped];exact bodyRun) bodyHalt
    obtain ⟨tailTime,tailBound,tailFinish,tailRun,tailHalt,tailStore⟩ :=
      ih (by intro value member;exact same value (List.mem_cons_of_mem row member))
        (by intro value member;exact bounded value (List.mem_cons_of_mem row member))
        (accepted && decide ((List.zipWith (·*·) row solution).sum=0))
    have bodyBudget : bodyTime≤ rowBudget size (Encoding.rationalRow.encode solution).length := by
      apply bodyBound.trans
      unfold rowBudget
      gcongr
      exact bounded row (by simp)
    refine ⟨bodyTime+2+tailTime,?_,⟨tailFinish,?_,?_ ,?_⟩⟩
    · simp only [List.length_cons]
      nlinarith
    · have combined := Machine.run_add (step loop.program) (bodyTime+2) tailTime ⟨0,initial⟩
      rw [firstRun,Option.bind_some,bodyStore,tailRun] at combined
      simpa only [initial,counter,tail,Encoding.sequence,Encoding.framed,List.append_assoc,
        List.length_cons,List.replicate_succ] using combined
    · exact tailHalt
    · rw [tailStore]
      simp only [accepts,List.all_cons,Bool.and_assoc,GaussianNormalMatrix.dot]
end Counting.StackMachine.GaussianCheck
end
section
namespace Counting.StackMachine.GaussianCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
def inputCodec : Encoding.Codec (List Rat×List (List Rat)) :=
  Encoding.product (Encoding.framed Encoding.rationalRow) Encoding.rationalMatrix
def headerRoles : FullListWorkspace 26 :=
  ⟨![36,39,3,4,38,5,6,7,8,9,10,11,12,13,14,15,16],by decide⟩
abbrev parseInput : Routine 41 := sequence (move 40 0 36 40)
  (ofProgram (unframeProgram 40 36 37 40))
abbrev readHeader : Routine 41 := sequence (pushBit 39 true) (readListHeader 26 headerRoles)
abbrev prepare : Routine 41 := sequence parseInput readHeader
theorem parseInput_executes (rows : List (List Rat)) (solution : List Rat) :
    Executes parseInput (file (inputCodec.encode (solution,rows)) [] [] [] [] [] [] [])
      (6*(inputCodec.encode (solution,rows)).length+5*(Encoding.rationalRow.encode solution).length+7)
      (file [] [] [] (Encoding.rationalMatrix.encode rows) (Encoding.rationalRow.encode solution) [] [] []) := by
  let initial := file (inputCodec.encode (solution,rows)) [] [] [] [] [] [] []
  let moved := file [] [] [] (inputCodec.encode (solution,rows)) [] [] [] []
  have a := move_executes 40 (0:Fin 43) 36 40 (by decide) (by decide) (by decide) initial rfl
  have movedStore : Function.update (Function.update initial 36 (initial 0++initial 36)) 0 []=moved := by
    funext r;fin_cases r <;> simp [initial,moved,file,RowAdd.file]
  rw [movedStore] at a
  change Executes _ initial (6*(inputCodec.encode (solution,rows)).length+4) moved at a
  have b := unframe_canonical_executes 40 (36:Fin 43) 37 40 (by decide) (by decide) (by decide) moved
    (Encoding.rationalRow.encode solution) (Encoding.rationalMatrix.encode rows) rfl rfl
  have stored : Function.update (Function.update moved 36 (Encoding.rationalMatrix.encode rows)) 37
      (Encoding.rationalRow.encode solution++[])=
      file [] [] [] (Encoding.rationalMatrix.encode rows) (Encoding.rationalRow.encode solution) [] [] [] := by
    funext r;fin_cases r <;> simp [moved,file,RowAdd.file]
  change Executes _ moved (5*(Encoding.rationalRow.encode solution).length+2)
    (Function.update (Function.update moved 36 (Encoding.rationalMatrix.encode rows)) 37
      (Encoding.rationalRow.encode solution++[])) at b
  rw [stored] at b
  convert a.sequence b using 1
  omega
theorem readHeader_executes (rows : List (List Rat)) (solution : List Rat) :
    ∃ time ≤ 1820*((Encoding.rationalMatrix.encode rows).length+1)^3+2,
      Executes readHeader
        (file [] [] [] (Encoding.rationalMatrix.encode rows) (Encoding.rationalRow.encode solution) [] [] []) time
        (file [] [] [] (Encoding.sequence (Encoding.framed Encoding.rationalRow) rows)
          (Encoding.rationalRow.encode solution) (List.replicate rows.length true) [true] []) := by
  let initial := file [] [] [] (Encoding.rationalMatrix.encode rows) (Encoding.rationalRow.encode solution) [] [] []
  let seeded := file [] [] [] (Encoding.rationalMatrix.encode rows) (Encoding.rationalRow.encode solution) [] [true] []
  have a := pushBit_executes (39:Fin 43) true initial
  have pushed : Function.update initial 39 (true::initial 39)=seeded := by
    funext r;fin_cases r <;> simp [initial,seeded,file,RowAdd.file]
  rw [pushed] at a
  have empty (i:Fin 17) (member:i∈({2,3,4,5,8,11,12,13,14,15,16}:Finset (Fin 17))) :
      seeded (headerRoles i)=[] := by fin_cases i <;> simp_all [seeded,headerRoles,file,RowAdd.file]
  obtain ⟨headerTime,headerBound,b⟩ := readListHeader_canonical 26 headerRoles seeded true [] rfl empty
    (Encoding.framed Encoding.rationalRow) (by intro row;simp [Encoding.framed_length]) rows []
      (by simp [seeded,headerRoles,file,Encoding.rationalMatrix])
  have stored : Function.update (Function.update seeded (headerRoles 0)
      (Encoding.sequence (Encoding.framed Encoding.rationalRow) rows++[])) (headerRoles 4)
        (List.replicate rows.length true)=
      file [] [] [] (Encoding.sequence (Encoding.framed Encoding.rationalRow) rows)
        (Encoding.rationalRow.encode solution) (List.replicate rows.length true) [true] [] := by
    funext r;fin_cases r <;> simp [seeded,headerRoles,file,RowAdd.file]
  rw [stored] at b
  exact ⟨_,by change headerTime≤ 1820*((Encoding.rationalMatrix.encode rows).length+1)^3 at headerBound;omega,
    a.sequence b⟩
theorem prepare_executes (rows : List (List Rat)) (solution : List Rat) :
    ∃ time ≤ 1900*((inputCodec.encode (solution,rows)).length+1)^3,
      Executes prepare (file (inputCodec.encode (solution,rows)) [] [] [] [] [] [] []) time
        (file [] [] [] (Encoding.sequence (Encoding.framed Encoding.rationalRow) rows)
          (Encoding.rationalRow.encode solution) (List.replicate rows.length true) [true] []) := by
  have a := parseInput_executes rows solution
  obtain ⟨headerTime,headerBound,b⟩ := readHeader_executes rows solution
  have length : (inputCodec.encode (solution,rows)).length=
      2*(Encoding.rationalRow.encode solution).length+1+(Encoding.rationalMatrix.encode rows).length := by
    change (Encoding.frame (Encoding.rationalRow.encode solution)++Encoding.rationalMatrix.encode rows).length=_
    simp [Encoding.frame_length]
  have power := Nat.pow_le_pow_left
    (show (Encoding.rationalMatrix.encode rows).length+1≤ (inputCodec.encode (solution,rows)).length+1 by omega) 3
  have linear := Nat.le_self_pow (by decide:3≠0) ((inputCodec.encode (solution,rows)).length+1)
  exact ⟨_,by omega,a.sequence b⟩
end Counting.StackMachine.GaussianCheck
end
section
namespace Counting.StackMachine.GaussianCheck
open Routine GaussianEquationCheck
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
abbrev finish : Routine 41 := sequence (clear 37) (move 40 39 1 40)
abbrev complete : Routine 41 := sequence prepare (sequence loop finish)
theorem finish_executes (vector : List Bool) (accepted : Bool) :
    Executes finish (file [] [] [] [] vector [] [accepted] []) (vector.length+12)
      (file [] [accepted] [] [] [] [] [] []) := by
  have a := clear_executes (registers:=41) 37 (file [] [] [] [] vector [] [accepted] [])
  have cleared : Function.update (file [] [] [] [] vector [] [accepted] []) 37 []=
      file [] [] [] [] [] [] [accepted] [] := by
    funext r;fin_cases r <;> simp [file,RowAdd.file]
  change Executes _ _ (vector.length+1) _ at a
  rw [cleared] at a
  have b := move_executes 40 (39:Fin 43) 1 40 (by decide) (by decide) (by decide)
    (file [] [] [] [] [] [] [accepted] []) rfl
  have delivered : Function.update (Function.update (file [] [] [] [] [] [] [accepted] []) 1 ([accepted]++[])) 39 []=
      file [] [accepted] [] [] [] [] [] [] := by
    funext r;fin_cases r <;> simp [file,RowAdd.file]
  change Executes _ _ 10
    (Function.update (Function.update (file [] [] [] [] [] [] [accepted] []) 1 ([accepted]++[])) 39 []) at b
  rw [delivered] at b
  convert a.sequence b using 1
theorem complete_executes (rows : List (List Rat)) (solution : List Rat)
    (same : ∀ row∈rows,row.length=solution.length) :
    ∃ time ≤ 1000000000000000*((inputCodec.encode (solution,rows)).length+1)^5,
      Executes complete (file (inputCodec.encode (solution,rows)) [] [] [] [] [] [] []) time
        (file [] [accepts rows solution] [] [] [] [] [] []) := by
  obtain ⟨prepareTime,prepareBound,a⟩ := prepare_executes rows solution
  obtain ⟨loopTime,loopBound,b⟩ := loop_executes rows solution
    (Encoding.rationalMatrix.encode rows).length same
    (fun row member=>Encoding.framedList_member_length_le Encoding.rationalRow rows row member) [] true
  simp only [List.append_nil,Bool.true_and] at b
  have c := finish_executes (Encoding.rationalRow.encode solution) (accepts rows solution)
  refine ⟨_,?_,a.sequence (b.sequence c)⟩
  let size := (inputCodec.encode (solution,rows)).length
  have length : size=2*(Encoding.rationalRow.encode solution).length+1+
      (Encoding.rationalMatrix.encode rows).length := by
    change (Encoding.frame (Encoding.rationalRow.encode solution)++Encoding.rationalMatrix.encode rows).length=_
    simp [Encoding.frame_length]
  have count := Encoding.framedList_count_le Encoding.rationalRow rows
  change rows.length≤ (Encoding.rationalMatrix.encode rows).length at count
  have bodyPower := Nat.pow_le_pow_left
    (show (Encoding.rationalMatrix.encode rows).length+(Encoding.rationalRow.encode solution).length+1≤ size+1 by omega) 4
  have charged := Nat.mul_le_mul_left rows.length (Nat.mul_le_mul_left 100000000000000 bodyPower)
  have countPower := Nat.mul_le_mul_right (100000000000000*(size+1)^4)
    (show rows.length≤ size+1 by omega)
  have loopLimit : loopTime≤ 100000000000000*(size+1)^5+2*(size+1)+1 := by
    dsimp only [rowBudget] at loopBound
    have sameProduct : (size+1)*(100000000000000*(size+1)^4)=100000000000000*(size+1)^5 := by ring
    rw [sameProduct] at countPower
    nlinarith
  have cube : (size+1)^3≤ (size+1)^5 := Nat.pow_le_pow_right (by omega) (by omega)
  have linear := Nat.le_self_pow (by decide:5≠0) (size+1)
  change prepareTime≤ 1900*(size+1)^3 at prepareBound
  change _≤ 1000000000000000*(size+1)^5
  omega
theorem complete_halts (rows : List (List Rat)) (solution : List Rat)
    (same : ∀ row∈rows,row.length=solution.length) :
    ∃ time output,
      time≤ 1000000000000000*((inputCodec.encode (solution,rows)).length+1)^5 ∧
      HaltsAt complete.program (inputCodec.encode (solution,rows)) time output ∧
      output.store 1=[accepts rows solution] := by
  obtain ⟨time,bounded,output,ran,halted,stored⟩ := complete_executes rows solution same
  refine ⟨time,output,bounded,⟨?_,halted⟩,?_⟩
  · have initialStore : initial complete.program (inputCodec.encode (solution,rows))=
        ⟨0,file (inputCodec.encode (solution,rows)) [] [] [] [] [] [] []⟩ := by
      apply congrArg (Config.mk _)
      funext r;fin_cases r <;> simp [file,RowAdd.file]
    rw [initialStore]
    exact ran
  · rw [stored]
    rfl
end Counting.StackMachine.GaussianCheck
end
section
namespace Counting.StackMachine.AuditBalance
open Routine RealizabilityCheck
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
abbrev prepareLevel : Routine 48 := ofProgram (ListPrograms.copyProgram 47 49 46 47)
theorem prepareLevel_executes (source weights target status : List Bool) (saved : Fin 8 → List Bool)
    (count : Nat) (nodeCount : saved 7=List.replicate count true) (e4 : saved 4=[]) (e5 : saved 5=[]) :
    Executes prepareLevel (bankFile source weights target [] status saved) (5*count+2)
      (bankFile source weights target [] status (Function.update saved 4 (List.replicate count true))) := by
  let store := bankFile source weights target [] status saved
  have a := copy_executes 47 (49:Fin 50) 46 47 (by decide) (by decide) (by decide) store
    (by simp [store,bankFile,e5])
  have sourceAt : store 49=List.replicate count true := by simp [store,bankFile,nodeCount]
  have targetAt : store 46=[] := by simp [store,bankFile,e4]
  rw [sourceAt,targetAt,List.append_nil,List.length_replicate] at a
  have result : Function.update store 46 (List.replicate count true)=
      bankFile source weights target [] status (Function.update saved 4 (List.replicate count true)) :=
    bankFile_saved_update _ _ _ _ _ saved 4 _
  rw [result] at a
  exact a
abbrev finishLevel : Routine 48 := sequence (clear 43)
  (sequence (DagValidation.incrementRoutine 47 4 44 47) (DagValidation.incrementRoutine 47 4 22 47))
theorem finishLevel_executes (source weights status : List Bool) (saved : Fin 8 → List Bool)
    (round count : Nat) (index : saved 1=List.replicate count true) (level : saved 2=round.bits)
    (scratch : saved 5=[]) :
    ∃ time ≤ count+4*round.size+4*(round+1).size+17,
      Executes finishLevel (bankFile source weights (round+1).bits [] status saved) time
        (bankFile source weights (round+2).bits [] status
          (Function.update (Function.update saved 1 []) 2 (round+1).bits)) := by
  let store := bankFile source weights (round+1).bits [] status saved
  have a := clear_executes (43:Fin 50) store
  have sourceAt : store 43=List.replicate count true := by simp [store,bankFile,index]
  rw [sourceAt,List.length_replicate] at a
  let cleared := Function.update store 43 []
  obtain ⟨firstTime,firstBound,b⟩ := DagValidation.increment_natural 47 (4:Fin 50) 44 47
    (by decide) (by decide) (by decide) cleared
    (by simp [cleared,store,bankFile,massFile])
    (by simp [cleared,store,bankFile,scratch]) round
    (by simp [cleared,store,bankFile,level])
  let raised := Function.update cleared 44 (round+1).bits
  obtain ⟨secondTime,secondBound,c⟩ := DagValidation.increment_natural 47 (4:Fin 50) 22 47
    (by decide) (by decide) (by decide) raised
    (by simp [raised,cleared,store,bankFile,massFile])
    (by simp [raised,cleared,store,bankFile,scratch]) (round+1)
    (by simp [raised,cleared,store,bankFile,massFile])
  have result : Function.update raised 22 (round+1+1).bits=
      bankFile source weights (round+2).bits [] status
        (Function.update (Function.update saved 1 []) 2 (round+1).bits) := by
    funext r
    fin_cases r <;> simp [raised,cleared,store,bankFile,massFile,Nat.add_assoc]
  rw [result] at c
  exact ⟨_,by omega,a.sequence (b.sequence c)⟩
end Counting.StackMachine.AuditBalance
end
section
namespace Counting.StackMachine.AuditBalance
open Routine RealizabilityCheck
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
abbrev roundItem : Routine 48 := sequence prepareLevel (sequence levelLoop finishLevel)
def roundBudget (vista : Executable.Vista) (weights : Array Nat) (round : Nat) : Nat :=
  levelBudget vista weights round vista.nodes.size+6*vista.nodes.size+4*round.size+4*(round+1).size+21
theorem roundItem_executes (vista : Executable.Vista) (weights : Array Nat)
    (valid : vista.valid=true) (length : weights.size=vista.nodes.size)
    (round : Nat) (accepted : Bool) (tail : List Bool) (saved : Fin 8 → List Bool)
    (table : saved 0=Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom)
    (indexEmpty : saved 1=[]) (query : saved 2=round.bits) (flag : saved 3=[])
    (counterEmpty : saved 4=[]) (scratch : saved 5=[]) (nodeCount : saved 7=List.replicate vista.nodes.size true) :
    ∃ time ≤ roundBudget vista weights round,
      Executes roundItem
        (bankFile (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
          (round+1).bits [] (accepted::tail) saved) time
        (bankFile (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
          (round+2).bits [] ((accepted && Executable.auditBalanceLevel vista weights round)::tail)
          (Function.update saved 2 (round+1).bits)) := by
  let source := Encoding.vista.encode vista
  let encoded := (Encoding.array Encoding.natural).encode weights
  have a := prepareLevel_executes source encoded (round+1).bits (accepted::tail) saved vista.nodes.size
    nodeCount counterEmpty scratch
  let prepared := Function.update saved 4 (List.replicate vista.nodes.size true)
  obtain ⟨bodyTime,bodyBound,b⟩ := levelLoop_all vista weights valid length round accepted tail prepared
    (by simp [prepared,table]) (by simp [prepared,indexEmpty]) (by simp [prepared,query])
    (by simp [prepared,flag]) (by simp [prepared])
  let completed := Function.update (Function.update prepared 1 (List.replicate vista.nodes.size true)) 4 []
  obtain ⟨finishTime,finishBound,c⟩ := finishLevel_executes source encoded
    ((accepted && Executable.auditBalanceLevel vista weights round)::tail) completed round vista.nodes.size
    (by simp [completed]) (by simp [completed,prepared,query]) (by simp [completed,prepared,scratch])
  have result : Function.update (Function.update completed 1 []) 2 (round+1).bits=
      Function.update saved 2 (round+1).bits := by
    funext i
    fin_cases i <;> simp [completed,prepared,indexEmpty,counterEmpty]
  rw [result] at c
  refine ⟨_,?_,a.sequence (b.sequence c)⟩
  dsimp only [roundBudget]
  omega
end Counting.StackMachine.AuditBalance
end
section
namespace Counting.StackMachine.AuditBalance
open Routine RealizabilityCheck
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
abbrev roundsLoop : Routine 48 := forEach 48 roundItem
def roundsBudget (vista : Executable.Vista) (weights : Array Nat) : Nat → Nat → Nat
  | _,0 => 1
  | start,count+1 => roundBudget vista weights start+2+roundsBudget vista weights (start+1) count
def roundsSaved (saved : Fin 8 → List Bool) (start count : Nat) : Fin 8 → List Bool :=
  Function.update (Function.update saved 2 (start+count).bits) 6 []
theorem roundsLoop_executes (vista : Executable.Vista) (weights : Array Nat)
    (valid : vista.valid=true) (length : weights.size=vista.nodes.size)
    (start count : Nat) (accepted : Bool) (tail : List Bool) (saved : Fin 8 → List Bool)
    (table : saved 0=Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom)
    (indexEmpty : saved 1=[]) (query : saved 2=start.bits) (flag : saved 3=[])
    (counterEmpty : saved 4=[]) (scratch : saved 5=[])
    (counter : saved 6=List.replicate count true) (nodeCount : saved 7=List.replicate vista.nodes.size true) :
    ∃ time ≤ roundsBudget vista weights start count,
      Executes roundsLoop
        (bankFile (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
          (start+1).bits [] (accepted::tail) saved) time
        (bankFile (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
          (start+count+1).bits []
          ((accepted && Executable.auditBalanceRounds vista weights start count)::tail)
          (roundsSaved saved start count)) := by
  induction count generalizing start accepted saved with
  | zero =>
    let store := bankFile (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
      (start+1).bits [] (accepted::tail) saved
    have empty : store 48=[] := by simp [store,bankFile,counter]
    obtain ⟨ran,halted⟩ := repeat_empty (48:Fin 50) roundItem store empty
    have restored : roundsSaved saved start 0=saved := by
      funext i
      by_cases two : i=2 <;> by_cases six : i=6 <;>
        simp [roundsSaved,two,six,query,counter]
    refine ⟨1,by simp [roundsBudget],⟨1,store⟩,ran,halted,?_⟩
    simp only [Executable.auditBalanceRounds_zero,Bool.and_true,restored,Nat.add_zero]
    rfl
  | succ count ih =>
    let store := bankFile (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
      (start+1).bits [] (accepted::tail) saved
    let consumed := Function.update saved 6 (List.replicate count true)
    have popped : Function.update store 48 (List.replicate count true)=
        bankFile (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
          (start+1).bits [] (accepted::tail) consumed :=
      bankFile_saved_update _ _ _ _ _ saved 6 _
    obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalt,bodyStore⟩ :=
      roundItem_executes vista weights valid length start accepted tail consumed
        (by simp [consumed,table]) (by simp [consumed,indexEmpty])
        (by simp [consumed,query]) (by simp [consumed,flag])
        (by simp [consumed,counterEmpty]) (by simp [consumed,scratch])
        (by simp [consumed,nodeCount])
    let next := Function.update consumed 2 (start+1).bits
    obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalt,tailStore⟩ :=
      ih (start+1) (accepted && Executable.auditBalanceLevel vista weights start) next
        (by simp [next,consumed,table]) (by simp [next,consumed,indexEmpty])
        (by simp [next]) (by simp [next,consumed,flag])
        (by simp [next,consumed,counterEmpty]) (by simp [next,consumed,scratch])
        (by simp [next,consumed]) (by simp [next,consumed,nodeCount])
    have firstRun := repeat_iteration (48:Fin 50) roundItem store true (List.replicate count true)
      (by simp [store,bankFile,counter,List.replicate_succ]) bodyTime finishBody
      (by rw [popped];exact bodyRun) bodyHalt
    have savedEq : roundsSaved next (start+1) count=roundsSaved saved start (count+1) := by
      funext i
      by_cases two : i=2 <;> by_cases six : i=6 <;>
        simp [roundsSaved,next,consumed,two,six,Nat.add_comm,Nat.add_left_comm]
    have finalStore :
        bankFile (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
          (start+1+count+1).bits []
          (((accepted && Executable.auditBalanceLevel vista weights start) &&
            Executable.auditBalanceRounds vista weights (start+1) count)::tail)
          (roundsSaved next (start+1) count)=
        bankFile (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
          (start+(count+1)+1).bits []
          ((accepted && Executable.auditBalanceRounds vista weights start (count+1))::tail)
          (roundsSaved saved start (count+1)) := by
      rw [savedEq]
      simp only [Executable.auditBalanceRounds_succ,Bool.and_assoc]
      congr 2
      omega
    refine ⟨bodyTime+2+tailTime,?_,finishTail,?_,tailHalt,tailStore.trans finalStore⟩
    · simpa only [roundsBudget] using Nat.add_le_add (Nat.add_le_add_right bodyBound 2) tailBound
    · rw [Machine.run_add,firstRun,Option.bind_some,bodyStore]
      exact tailRun
end Counting.StackMachine.AuditBalance
end
section
namespace Counting.StackMachine.AuditBalance
open Routine RealizabilityCheck
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def balanceSaved (anchor : Nat) (vista : Executable.Vista) : Fin 8 → List Bool :=
  ![Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom,
    [],[],[],[],[],List.replicate (anchor-1) true,List.replicate vista.nodes.size true]
def balanceReadyFile (anchor : Nat) (vista : Executable.Vista) (weights : Array Nat) : Store 48 :=
  bankFile (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
    (1:Nat).bits [] [true] (balanceSaved anchor vista)
def balanceDoneFile (anchor : Nat) (vista : Executable.Vista) (weights : Array Nat) : Store 48 :=
  bankFile (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
    (anchor-1+1).bits [] [Executable.auditBalance vista weights anchor]
    (roundsSaved (balanceSaved anchor vista) 0 (anchor-1))
theorem prepareBalanceRounds_setup (anchor : Nat) (vista : Executable.Vista) (weights : Array Nat)
    (fits : anchor ≤ vista.nodes.size) :
    ∃ time ≤ 1200*(vista.nodes.size+anchor.size+1)^3,
      Executes prepareBalanceRounds (balanceSetupFile anchor vista weights) time
        (balanceReadyFile anchor vista weights) := by
  obtain ⟨time,bounded,run⟩:=prepareBalanceRounds_executes (balanceSetupFile anchor vista weights) anchor vista.nodes.size
    (by simp [balanceSetupFile,balanceInputFile]) (by simp [balanceSetupFile])
    (by intro i member;fin_cases i <;> simp_all [balanceSetupFile,balanceInputFile])
  rw [Nat.min_eq_left fits] at run
  have result : Function.update (Function.update (Function.update (balanceSetupFile anchor vista weights) 36 []) 48
        (List.replicate (anchor-1) true)) 22 [true]=balanceReadyFile anchor vista weights := by
    funext r
    fin_cases r <;> simp [balanceSetupFile,balanceInputFile,balanceReadyFile,bankFile,massFile,balanceSaved]
  rw [result] at run
  exact ⟨time,bounded,run⟩
theorem balancePrepared_executes (anchor : Nat) (vista : Executable.Vista) (weights : Array Nat)
    (valid : vista.valid=true) (length : weights.size=vista.nodes.size) :
    ∃ time ≤ roundsBudget vista weights 0 (anchor-1),
      Executes roundsLoop (balanceReadyFile anchor vista weights) time
        (balanceDoneFile anchor vista weights) := by
  obtain ⟨time,bounded,run⟩:=roundsLoop_executes vista weights valid length 0 (anchor-1) true []
    (balanceSaved anchor vista) rfl rfl rfl rfl rfl rfl rfl rfl
  refine ⟨time,bounded,?_⟩
  simpa only [balanceReadyFile,balanceDoneFile,Nat.zero_add,Bool.true_and,
    Executable.auditBalanceRounds_anchor] using run
end Counting.StackMachine.AuditBalance
end
section
namespace Counting.StackMachine.AuditBalance
open Routine RealizabilityCheck
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def balanceCleanup : List (Fin 50) := [22,34,35,42,44,49]
abbrev finishBalance : Routine 48 := clearRegisters balanceCleanup
def balanceCleanupBudget (anchor : Nat) (vista : Executable.Vista) (weights : Array Nat) : Nat :=
  6*((Encoding.vista.encode vista).length+((Encoding.array Encoding.natural).encode weights).length+
    (Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom).length+
    vista.nodes.size+(anchor-1).size+(anchor-1+1).size+2)
theorem finishBalance_executes (anchor : Nat) (vista : Executable.Vista) (weights : Array Nat) :
    ∃ time ≤ balanceCleanupBudget anchor vista weights,
      Executes finishBalance (balanceDoneFile anchor vista weights) time
        (outputStore 48 [Executable.auditBalance vista weights anchor]) := by
  let store:=balanceDoneFile anchor vista weights
  let limit:=(Encoding.vista.encode vista).length+((Encoding.array Encoding.natural).encode weights).length+
    (Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom).length+
    vista.nodes.size+(anchor-1).size+(anchor-1+1).size
  have bounded (i : Fin 50) (member : i∈balanceCleanup) : (store i).length ≤ limit := by
    simp only [balanceCleanup,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [store,balanceDoneFile,roundsSaved,balanceSaved,bankFile,massFile,limit,Encoding.bits_length] <;> omega
  obtain ⟨time,bounded,run⟩:=DagValidation.clear_selected_executes balanceCleanup store limit bounded
  have cleared : clearedStore balanceCleanup store=outputStore 48 [Executable.auditBalance vista weights anchor] := by
    funext i
    fin_cases i <;> simp [clearedStore,balanceCleanup,store,balanceDoneFile,roundsSaved,
      balanceSaved,bankFile,massFile,outputStore]
  rw [cleared] at run
  exact ⟨time,bounded,run⟩
end Counting.StackMachine.AuditBalance
end
section
namespace Counting.StackMachine.AuditBalance
open Routine
set_option backward.isDefEq.respectTransparency false
abbrev completeBalance : Routine 48 := sequence prepareBalanceInput
  (sequence prepareBalanceRounds (sequence roundsLoop finishBalance))
def balanceBudget (anchor : Nat) (vista : Executable.Vista) (weights : Array Nat) : Nat :=
  3000*((balanceInputWord anchor vista weights).length+1)^3+
    1200*(vista.nodes.size+anchor.size+1)^3+roundsBudget vista weights 0 (anchor-1)+
    balanceCleanupBudget anchor vista weights+3
theorem completeBalance_executes (anchor : Nat) (vista : Executable.Vista) (weights : Array Nat)
    (fits : anchor ≤ vista.nodes.size) (valid : vista.valid=true) (length : weights.size=vista.nodes.size) :
    ∃ time ≤ balanceBudget anchor vista weights,
      Executes completeBalance (inputStore 48 (balanceInputWord anchor vista weights)) time
        (outputStore 48 [Executable.auditBalance vista weights anchor]) := by
  obtain ⟨inputTime,inputBound,a⟩:=prepareBalanceInput_executes anchor vista weights
  obtain ⟨roundTime,roundBound,b⟩:=prepareBalanceRounds_setup anchor vista weights fits
  obtain ⟨bodyTime,bodyBound,c⟩:=balancePrepared_executes anchor vista weights valid length
  obtain ⟨finishTime,finishBound,d⟩:=finishBalance_executes anchor vista weights
  have initial : balanceInputFile (balanceInputWord anchor vista weights) [] [] []=
      inputStore 48 (balanceInputWord anchor vista weights) := by
    funext r
    fin_cases r <;> simp [balanceInputFile,inputStore]
  rw [initial] at a
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence d))⟩
  dsimp only [balanceBudget]
  omega
end Counting.StackMachine.AuditBalance
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AuditBalance
set_option maxHeartbeats 1600000
def balanceScale (vista : Executable.Vista) (weights : Array Nat) : Nat :=
  (Encoding.vista.encode vista).length+((Encoding.array Encoding.natural).encode weights).length+
    vista.nodes.size+2
def roundCoefficient : Nat := 2000000000000000
theorem roundBudget_uniform (vista : Executable.Vista) (weights : Array Nat) (round : Nat)
    (inside : round ≤ vista.nodes.size) :
    roundBudget vista weights round ≤ roundCoefficient*(balanceScale vista weights)^16 := by
  let S:=balanceScale vista weights
  have positive : 1 ≤ S := by dsimp only [S,balanceScale];omega
  have nodes : vista.nodes.size ≤ S := by dsimp only [S,balanceScale];omega
  have first : round.size ≤ round := Nat.size_le.mpr Nat.lt_two_pow_self
  have second : (round+1).size ≤ round+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have base : (Encoding.vista.encode vista).length+((Encoding.array Encoding.natural).encode weights).length+
      round.size+(round+1).size+vista.nodes.size+2 ≤ 3*S := by
    dsimp only [S,balanceScale]
    omega
  have power:=Nat.mul_le_mul_left 100020100 (Nat.pow_le_pow_left base 15)
  have scaled : 100020100*((Encoding.vista.encode vista).length+
      ((Encoding.array Encoding.natural).encode weights).length+round.size+(round+1).size+vista.nodes.size+2)^15
      ≤ 1435179113030700*S^15 := by
    calc
      _ ≤ 100020100*(3*S)^15 := power
      _ = _ := by ring
  have multiplied := Nat.mul_le_mul nodes (Nat.add_le_add_right scaled 2)
  have level : levelBudget vista weights round vista.nodes.size ≤
      1435179113030700*S^16+2*S+1 := by
    calc
      _ ≤ S*(1435179113030700*S^15+2)+1 := Nat.add_le_add_right multiplied 1
      _ = _ := by ring
  have linear : S ≤ S^16 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^16 := Nat.one_le_pow _ _ positive
  change roundBudget vista weights round ≤ roundCoefficient*S^16
  dsimp only [roundBudget,roundCoefficient]
  omega
theorem roundsBudget_uniform (vista : Executable.Vista) (weights : Array Nat) (start count : Nat)
    (inside : start+count ≤ vista.nodes.size) :
    roundsBudget vista weights start count ≤
      count*(roundCoefficient*(balanceScale vista weights)^16+2)+1 := by
  induction count generalizing start with
  | zero => simp [roundsBudget]
  | succ count ih =>
    have body:=roundBudget_uniform vista weights start (by omega)
    have rest:=ih (start+1) (by omega)
    rw [roundsBudget]
    simp only [Nat.add_mul,Nat.one_mul]
    omega
theorem roundsBudget_polynomial (anchor : Nat) (vista : Executable.Vista) (weights : Array Nat)
    (fits : anchor ≤ vista.nodes.size) :
    roundsBudget vista weights 0 (anchor-1) ≤
      10000000000000000000000000*((balanceInputWord anchor vista weights).length+1)^17 := by
  let L:=(balanceInputWord anchor vista weights).length+1
  let S:=balanceScale vista weights
  have positive : 1 ≤ L := by dsimp only [L];omega
  have inputSize : (balanceInputWord anchor vista weights).length=
      2*anchor.size+1+(2*(Encoding.vista.encode vista).length+1)+
        ((Encoding.array Encoding.natural).encode weights).length := by
    simp only [balanceInputWord,AuditPropagation.propagationInputWord,
      AuditPropagation.propagationInputCodec,Encoding.product,Encoding.framed,
      List.length_append,Encoding.natural_length,Encoding.frame_length]
    omega
  have nodes:=Encoding.vista_nodes_le_length vista
  have count : anchor-1 ≤ L := by dsimp only [L];omega
  have scale : S ≤ 3*L := by dsimp only [S,balanceScale,L];omega
  have budget:=roundsBudget_uniform vista weights 0 (anchor-1) (by omega)
  have body:=Nat.mul_le_mul_left roundCoefficient (Nat.pow_le_pow_left scale 16)
  have product:=Nat.mul_le_mul count (Nat.add_le_add_right body 2)
  have combined : roundsBudget vista weights 0 (anchor-1) ≤
      86093442000000000000000*L^17+2*L+1 := by
    calc
      _ ≤ (anchor-1)*(roundCoefficient*S^16+2)+1 := budget
      _ ≤ L*(roundCoefficient*(3*L)^16+2)+1 := Nat.add_le_add_right product 1
      _ = _ := by norm_num only [roundCoefficient];ring
  have linear : L ≤ L^17 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ L^17 := Nat.one_le_pow _ _ positive
  change _ ≤ 10000000000000000000000000*L^17
  omega
end Counting.StackMachine.AuditBalance
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AuditBalance
open Routine
set_option maxHeartbeats 1600000
def balanceCoefficient : Nat := 100000000000000000000000000
theorem balanceBudget_polynomial (anchor : Nat) (vista : Executable.Vista) (weights : Array Nat)
    (fits : anchor ≤ vista.nodes.size) :
    balanceBudget anchor vista weights ≤
      balanceCoefficient*((balanceInputWord anchor vista weights).length+1)^17 := by
  let S:=(balanceInputWord anchor vista weights).length+1
  let table:=Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom
  have positive : 1 ≤ S := by dsimp only [S];omega
  have inputSize : (balanceInputWord anchor vista weights).length=
      2*anchor.size+1+(2*(Encoding.vista.encode vista).length+1)+
        ((Encoding.array Encoding.natural).encode weights).length := by
    simp only [balanceInputWord,AuditPropagation.propagationInputWord,
      AuditPropagation.propagationInputCodec,Encoding.product,Encoding.framed,
      List.length_append,Encoding.natural_length,Encoding.frame_length]
    omega
  have codeBound : (Encoding.vista.encode vista).length ≤ S := by dsimp only [S];omega
  have weightsBound : ((Encoding.array Encoding.natural).encode weights).length ≤ S := by dsimp only [S];omega
  have nodes : vista.nodes.size ≤ S := (Encoding.vista_nodes_le_length vista).trans codeBound
  have anchorBits : anchor.size ≤ S := by dsimp only [S];omega
  have tableBound : table.length ≤ S := by
    have split : (Encoding.vista.encode vista).length=
        (Encoding.natural.encode vista.nodes.size).length+table.length := by
      simp only [table,Encoding.vista,Encoding.transport,Encoding.product,Encoding.list,
        List.length_append,Array.length_toList]
      omega
    omega
  have oldBits : (anchor-1).size ≤ anchor :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (Nat.sub_le _ _)
  have newBits : (anchor-1+1).size ≤ anchor+1 :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have cleanup : balanceCleanupBudget anchor vista weights ≤ 60*S := by
    dsimp only [balanceCleanupBudget]
    change 6*((Encoding.vista.encode vista).length+((Encoding.array Encoding.natural).encode weights).length+
      table.length+vista.nodes.size+(anchor-1).size+(anchor-1+1).size+2) ≤ 60*S
    omega
  have rounds : 1200*(vista.nodes.size+anchor.size+1)^3 ≤ 32400*S^3 := by
    have raised:=Nat.pow_le_pow_left (by omega : vista.nodes.size+anchor.size+1 ≤ 3*S) 3
    nlinarith only [raised]
  have loop:=roundsBudget_polynomial anchor vista weights fits
  change roundsBudget vista weights 0 (anchor-1) ≤ 10000000000000000000000000*S^17 at loop
  have cube : S^3 ≤ S^17 := Nat.pow_le_pow_right positive (by decide)
  have linear : S ≤ S^17 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^17 := Nat.one_le_pow _ _ positive
  change balanceBudget anchor vista weights ≤ balanceCoefficient*S^17
  dsimp only [balanceBudget]
  change 3000*S^3+1200*(vista.nodes.size+anchor.size+1)^3+roundsBudget vista weights 0 (anchor-1)+
    balanceCleanupBudget anchor vista weights+3 ≤ 100000000000000000000000000*S^17
  omega
theorem completeBalance_polynomial (anchor : Nat) (vista : Executable.Vista) (weights : Array Nat)
    (fits : anchor ≤ vista.nodes.size) (valid : vista.valid=true) (length : weights.size=vista.nodes.size) :
    ∃ time ≤ balanceCoefficient*((balanceInputWord anchor vista weights).length+1)^17,
      Executes completeBalance (inputStore 48 (balanceInputWord anchor vista weights)) time
        (outputStore 48 [Executable.auditBalance vista weights anchor]) := by
  obtain ⟨time,bounded,run⟩:=completeBalance_executes anchor vista weights fits valid length
  exact ⟨time,bounded.trans (balanceBudget_polynomial anchor vista weights fits),run⟩
theorem completeBalance_halts (anchor : Nat) (vista : Executable.Vista) (weights : Array Nat)
    (fits : anchor ≤ vista.nodes.size) (valid : vista.valid=true) (length : weights.size=vista.nodes.size) :
    ∃ time last,time ≤ balanceCoefficient*((balanceInputWord anchor vista weights).length+1)^17 ∧
      HaltsAt completeBalance.program (balanceInputWord anchor vista weights) time last ∧
      last.store 1=[Executable.auditBalance vista weights anchor] := by
  obtain ⟨time,bounded,last,run,halted,stored⟩:=completeBalance_polynomial anchor vista weights fits valid length
  exact ⟨time,last,bounded,⟨run,halted⟩,by rw [stored];rfl⟩
end Counting.StackMachine.AuditBalance
end
section
namespace Counting.StackMachine.AuditPostSolver
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def file (input output : List Bool) (saved : Fin 6 → List Bool) : Store 54 :=
  fun r=>if r=0 then input else if r=1 then output
    else if h:r.val<50 then [] else saved ⟨r.val-50,by omega⟩
def roles (extra : Nat) (fits : extra≤48) : Fin (extra+2) ↪ Fin 56 :=
  ⟨fun r=>⟨r.val,by omega⟩,by intro a b equal;exact Fin.ext (congrArg (fun r:Fin 56=>r.val) equal)⟩
theorem lift_executes {extra : Nat} (routine : Routine extra) (fits : extra≤48)
    (input output : List Bool) (saved : Fin 6 → List Bool) (time : Nat)
    (run : Executes routine (inputStore extra input) time (outputStore extra output)) :
    Executes (relocate routine (roles extra fits)) (file input [] saved) time (file [] output saved) := by
  apply relocate_executes_frame routine (roles extra fits) _ _ _ _ time _ _ _ run
  · funext r
    have inside : (roles extra fits r).val<50 := by change r.val<50;omega
    have zero : roles extra fits r=0 ↔ r=0 := by
      have fixed : roles extra fits 0=0 := by apply Fin.ext;simp [roles]
      constructor
      · intro equal;exact (roles extra fits).injective (equal.trans fixed.symm)
      · rintro rfl;exact fixed
    have one : roles extra fits r=1 ↔ r=1 := by
      have fixed : roles extra fits 1=1 := by apply Fin.ext;simp [roles]
      constructor
      · intro equal;exact (roles extra fits).injective (equal.trans fixed.symm)
      · rintro rfl;exact fixed
    simp [file,inputStore,zero,one,inside]
  · intro r
    have inside : (roles extra fits r).val<50 := by change r.val<50;omega
    have zero : roles extra fits r=0 ↔ r=0 := by
      have fixed : roles extra fits 0=0 := by apply Fin.ext;simp [roles]
      constructor
      · intro equal;exact (roles extra fits).injective (equal.trans fixed.symm)
      · rintro rfl;exact fixed
    have one : roles extra fits r=1 ↔ r=1 := by
      have fixed : roles extra fits 1=1 := by apply Fin.ext;simp [roles]
      constructor
      · intro equal;exact (roles extra fits).injective (equal.trans fixed.symm)
      · rintro rfl;exact fixed
    simp [file,outputStore,zero,one,inside]
    intro zero one
    have equal := congrArg Fin.val (zero.symm.trans one)
    simp only [Fin.val_zero,Fin.val_one] at equal
    omega
  · intro r outside
    have r0 : r≠0 := by
      intro equal
      subst r
      exact outside 0 rfl
    have r1 : r≠1 := by
      intro equal
      subst r
      exact outside 1 rfl
    simp [file,r0,r1]
abbrev candidateCall : Routine 54 := relocate AuditCandidate.complete (roles 34 (by decide))
abbrev propagationCall : Routine 54 := relocate AuditPropagation.completePropagation (roles 42 (by decide))
abbrev balanceCall : Routine 54 := relocate AuditBalance.completeBalance (roles 48 (by decide))
theorem candidateCall_executes (values : Option (Array Rat)) (candidate : Nat) (saved : Fin 6 → List Bool) :
    ∃ time ≤ 500000*((AuditCandidate.inputWord values candidate).length+1)^3,
      Executes candidateCall (file (AuditCandidate.inputWord values candidate) [] saved) time
        (file [] (AuditCandidate.outputWord values candidate) saved) := by
  obtain ⟨time,bounded,run⟩:=AuditCandidate.complete_executes values candidate
  exact ⟨time,bounded,lift_executes _ _ _ _ _ _ run⟩
theorem propagationCall_executes (anchor : Nat) (vista : Executable.Vista) (values : Array Nat)
    (fits : anchor≤ vista.nodes.size) (saved : Fin 6 → List Bool) :
    ∃ time ≤ AuditPropagation.propagationCoefficient*((AuditPropagation.propagationInputWord anchor vista values).length+1)^32,
      Executes propagationCall (file (AuditPropagation.propagationInputWord anchor vista values) [] saved) time
        (file [] (AuditPropagation.propagationOutputWord anchor vista values) saved) := by
  obtain ⟨time,bounded,run⟩:=AuditPropagation.completePropagation_polynomial anchor vista values fits
  exact ⟨time,bounded,lift_executes _ _ _ _ _ _ run⟩
theorem balanceCall_executes (anchor : Nat) (vista : Executable.Vista) (values : Array Nat)
    (fits : anchor≤ vista.nodes.size) (valid : vista.valid=true) (length : values.size=vista.nodes.size)
    (saved : Fin 6 → List Bool) :
    ∃ time ≤ AuditBalance.balanceCoefficient*((AuditBalance.balanceInputWord anchor vista values).length+1)^17,
      Executes balanceCall (file (AuditBalance.balanceInputWord anchor vista values) [] saved) time
        (file [] [Executable.auditBalance vista values anchor] saved) := by
  obtain ⟨time,bounded,run⟩:=AuditBalance.completeBalance_polynomial anchor vista values fits valid length
  exact ⟨time,bounded,lift_executes _ _ _ _ _ _ run⟩
end Counting.StackMachine.AuditPostSolver
end
section
namespace Counting.StackMachine.DagUpdate.NodeMap
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
theorem node_fields_length (node : Executable.Node) :
    node.level.bits.length+(parentNumber node).bits.length+node.degree.bits.length+
      ((Encoding.list edgeCodec).encode node.incoming).length ≤ (Encoding.node.encode node).length := by
  simp only [Encoding.node,Encoding.transport,Encoding.nodeFields,Encoding.product,
    Encoding.optionalNatural,Encoding.boolean,parentNumber,edgeCodec,List.length_append,
    Encoding.natural_length,Encoding.bits_length,List.length_cons,List.length_nil]
  omega
theorem referenceMapBudget_polynomial (mapping : Array Nat) (node : Executable.Node)
    (suffix : List Bool) :
    referenceMapBudget mapping node suffix ≤
      30000000000*((Encoding.node.encode node).length+suffix.length+
        ((Encoding.array Encoding.natural).encode mapping).length+1)^7 := by
  let A := (Encoding.node.encode node).length
  let M := ((Encoding.array Encoding.natural).encode mapping).length
  let K := A+suffix.length+M+1
  let target := Executable.referenceMap mapping node
  have fields := node_fields_length node
  have targetFields := node_fields_length target
  have positive : 1 ≤ K := by omega
  have labelBound : node.level.bits.length+(parentNumber node).bits.length+node.degree.bits.length ≤ K := by
    change _ ≤ A at fields
    omega
  have parentBound : M+(parentNumber node).size+1 ≤ K := by
    rw [←Encoding.bits_length]
    change _ ≤ A at fields
    omega
  have incomingBound : ((Encoding.list edgeCodec).encode node.incoming).length+suffix.length+M+2 ≤ 2*K := by
    change _ ≤ A at fields
    omega
  have outputBound : (Encoding.node.encode target).length ≤ 5*K^2 := by
    have output := Executable.referenceMap_encoded_polynomial mapping node
    have base : A+M+1 ≤ K := by omega
    exact output.trans (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left base 2))
  have targetLabelBound : target.level.bits.length+(parentNumber target).bits.length+target.degree.bits.length ≤ 5*K^2 := by
    omega
  have targetIncomingBound : ((Encoding.list edgeCodec).encode target.incoming).length ≤ 5*K^2 := by
    omega
  have oldParentBound : (parentNumber node).bits.length ≤ K := by omega
  have p3 := Nat.pow_le_pow_left parentBound 3
  have p7 := Nat.pow_le_pow_left incomingBound 7
  have one : 1 ≤ K^7 := one_le_pow₀ positive
  have k1 : K ≤ K^7 := by simpa only [pow_one] using (pow_le_pow_right₀ positive (show 1 ≤ 7 by decide))
  have k2 : K^2 ≤ K^7 := pow_le_pow_right₀ positive (by decide)
  have k3 : K^3 ≤ K^7 := pow_le_pow_right₀ positive (by decide)
  change referenceMapBudget mapping node suffix ≤ 30000000000*K^7
  dsimp only [referenceMapBudget]
  change 5*(node.level.bits.length+(parentNumber node).bits.length+node.degree.bits.length)+11+
    2100*(M+(parentNumber node).size+1)^3+
    (200000000*(((Encoding.list edgeCodec).encode node.incoming).length+suffix.length+M+2)^7+2)+
    (9*(target.level.bits.length+(parentNumber target).bits.length+target.degree.bits.length)+
      2*((Encoding.list edgeCodec).encode target.incoming).length+
      2*(Encoding.node.encode target).length+(parentNumber node).bits.length+35)+3 ≤ _
  rw [mul_pow] at p7
  norm_num only [Nat.reducePow] at p7
  nlinarith only [labelBound,p3,p7,targetLabelBound,targetIncomingBound,outputBound,
    oldParentBound,one,k1,k2,k3]
theorem referenceMap_executes_polynomial (store : Store 62) (mapping : Array Nat)
    (node : Executable.Node) (suffix : List Bool)
    (input : store 0=Encoding.node.encode node++suffix)
    (mapInput : store 1=(Encoding.array Encoding.natural).encode mapping)
    (empty : ∀ r : Fin 64,2 ≤ r.val → r.val ≤ 48 → store r=[]) :
    ∃ time ≤ 30000000000*((store 0).length+(store 1).length+1)^7,
      Executes referenceMap store time
        (Function.update (Function.update store 0 suffix) 3
          (Encoding.node.encode (Executable.referenceMap mapping node))) := by
  obtain ⟨time,bound,ran⟩ := referenceMap_executes store mapping node suffix input mapInput empty
  refine ⟨time,?_,ran⟩
  rw [input,mapInput,List.length_append]
  exact bound.trans (referenceMapBudget_polynomial mapping node suffix)
end Counting.StackMachine.DagUpdate.NodeMap
end


