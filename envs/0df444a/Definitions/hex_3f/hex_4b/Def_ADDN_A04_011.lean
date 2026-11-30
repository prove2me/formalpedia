-- Prove2me | Definitions.hex_3f.hex_4b.Def_ADDN_A04_011
-- name    : ADDN_A04_011
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:25:23.017698+00:00
-- url     : https://prove2.me/theorems/3f4bd4c7-5ce8-5e67-ac2f-2c7362a78b41
-- title:
--   ADDN library part A04_011
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackGaussianCoefficient`, `Counting.StackGaussianEntry`, `Counting.StackGaussianPivotStep`, `Counting.StackGaussianPivotLoop`, `Counting.StackMatrixScale`, `Counting.StackPositiveNaturalsStep`, `Counting.StackPositiveNaturalsLoop`, `Counting.StackPositiveNaturalsFinish`, `Counting.StackPositiveNaturals`, `Counting.MachinePositiveNaturals`, `Counting.StackAuditPositive`, `Counting.StackAuditCandidateBank`, `Counting.StackAuditCandidateCheck`, `Counting.StackAuditCandidate`, `Counting.StackAuditPropagationComplete`, `Counting.StackAuditPropagationPreparedBounds`, `Counting.AuditPropagationInputBounds`, `Counting.StackAuditPropagationPolynomial`, `Counting.StackRealizabilityDemandItem`, `Counting.StackRealizabilityDemandNodeSpec`, `Counting.StackRealizabilityDemandLoop`, `Counting.StackRealizabilityDemandPrefix`, `Counting.StackRealizabilityMassBounds`, `Counting.StackRealizabilityReachItem` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A03_003`, `Definitions.Def_ADDN_A03_018`, `Definitions.Def_ADDN_A03_022`, `Definitions.Def_ADDN_A03_024`, `Definitions.Def_ADDN_Q01_03`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_da.hex_47.Def_ADDN_A03_003
import Definitions.hex_ed.hex_df.Def_ADDN_A03_018
import Definitions.hex_26.hex_8b.Def_ADDN_A03_022
import Definitions.hex_03.hex_aa.Def_ADDN_A03_024
import Definitions.hex_f1.hex_41.Def_ADDN_Q01_03

section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.GaussianCoefficient
open Routine
def file (row index payload present zero : List Bool) : Fin 26 → List Bool :=
  ![row,index,payload,present,zero,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
def readRoles : Fin 8 ↪ Fin 26 := ⟨![0,1,2,3,5,6,7,8],by decide⟩
def zeroRoles : Fin 20 ↪ Fin 26 := ⟨![2,4,5,6,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],by decide⟩
abbrev readCoefficient : Routine 24 := FieldAccess.preservingRead 18 readRoles
abbrev testZero : Routine 24 := relocate
  (PositiveNaturalsCall.invoke (RationalArithmetic.Predicates.routine .zero)) zeroRoles
abbrev inspect : Routine 24 := sequence readCoefficient testZero
theorem readCoefficient_executes (row : List Rat) (index : Nat) (value : Rat)
    (selected : row[index]?=some value) :
    ∃ time ≤ 10*(Encoding.rationalRow.encode row).length+8*(index+1)+14,
      Executes readCoefficient (file (Encoding.rationalRow.encode row) (List.replicate (index+1) true) [] [] []) time
        (file (Encoding.rationalRow.encode row) (List.replicate (index+1) true) (Encoding.rational.encode value) [true] []) := by
  let store := file (Encoding.rationalRow.encode row) (List.replicate (index+1) true) [] [] []
  obtain ⟨time,bounded,ran⟩ := FieldAccess.preservingRead_executes 18 readRoles store rfl rfl rfl rfl
  have selection : FieldAccess.selectPayload (Encoding.rationalRow.encode row) (index+1)=some (Encoding.rational.encode value) := by
    rw [Encoding.rationalRow,FieldAccess.selectPayload_framedList Encoding.rational row index,selected]
    rfl
  have result : Function.update (Function.update store (readRoles 2)
      ((FieldAccess.selectPayload (store (readRoles 0)) (store (readRoles 1)).length).getD []++store (readRoles 2)))
      (readRoles 3) ((FieldAccess.selectPayload (store (readRoles 0)) (store (readRoles 1)).length).isSome::store (readRoles 3)) =
      file (Encoding.rationalRow.encode row) (List.replicate (index+1) true) (Encoding.rational.encode value) [true] [] := by
    funext r; fin_cases r <;> simp [store,file,readRoles,selection]
  rw [result] at ran
  refine ⟨time,?_,ran⟩
  simpa [store,file,readRoles] using bounded
theorem testZero_executes (row index : List Bool) (value : Rat) :
    ∃ time ≤ 2000*((Encoding.rational.encode value).length+1),
      Executes testZero (file row index (Encoding.rational.encode value) [true] []) time
        (file row index (Encoding.rational.encode value) [true] [decide (value=0)]) := by
  obtain ⟨time,bounded,ran⟩ := PositiveNaturalsCall.invoke_executes
    (RationalArithmetic.Predicates.routine .zero) _ _
    (RationalArithmetic.Predicates.predicate_computes .zero) (Encoding.rational.encode value)
  change Executes _ _ time (PositiveNaturalsCall.file (Encoding.rational.encode value)
    [RationalArithmetic.Predicates.predicate .zero (Encoding.rational.encode value)] [] []) at ran
  rw [RationalArithmetic.Predicates.zero_correct] at ran
  refine ⟨time,?_,?_⟩
  · simp only [Complexity.polynomial,pow_one] at bounded
    omega
  · apply relocate_executes_frame
      (PositiveNaturalsCall.invoke (RationalArithmetic.Predicates.routine .zero)) zeroRoles _ _ _ _ time _ _ _ ran
    · funext r; fin_cases r <;> simp [file,PositiveNaturalsCall.file,zeroRoles]
    · intro r; fin_cases r <;> simp [file,PositiveNaturalsCall.file,zeroRoles]
    · intro r outside
      fin_cases r
      · simp [file]
      · simp [file]
      · simp [file]
      · simp [file]
      · exact False.elim (outside 1 rfl)
      all_goals simp [file]
theorem inspect_executes (row : List Rat) (index : Nat) (value : Rat)
    (selected : row[index]?=some value) :
    ∃ time ≤ 3000*((Encoding.rationalRow.encode row).length+index+2),
      Executes inspect (file (Encoding.rationalRow.encode row) (List.replicate (index+1) true) [] [] []) time
        (file (Encoding.rationalRow.encode row) (List.replicate (index+1) true)
          (Encoding.rational.encode value) [true] [decide (value=0)]) := by
  obtain ⟨readTime,readBound,readRun⟩ := readCoefficient_executes row index value selected
  obtain ⟨testTime,testBound,testRun⟩ := testZero_executes (Encoding.rationalRow.encode row) (List.replicate (index+1) true) value
  have size := RowScale.member_row_length_le row value (List.mem_of_getElem? selected)
  exact ⟨_,by omega,readRun.sequence testRun⟩
end Counting.StackMachine.GaussianCoefficient
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.GaussianEntry
open Routine FieldAccess
def file (matrix rowIndex columnIndex row coefficient rowPresent coefficientPresent zero : List Bool) : Fin 29 → List Bool :=
  ![matrix,rowIndex,columnIndex,row,coefficient,rowPresent,coefficientPresent,zero,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
def rowRoles : Fin 8 ↪ Fin 29 := ⟨![0,1,3,5,8,9,10,11],by decide⟩
def coefficientRoles : Fin 26 ↪ Fin 29 := ⟨![3,2,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28],by decide⟩
abbrev readRow : Routine 27 := preservingRead 21 rowRoles
abbrev inspectRow : Routine 27 := relocate GaussianCoefficient.inspect coefficientRoles
abbrev inspect : Routine 27 := sequence readRow inspectRow
theorem readRow_executes (rows : List (List Rat)) (row : Fin rows.length) (columnIndex : List Bool) :
    ∃ time ≤ 10*(Encoding.rationalMatrix.encode rows).length+8*(row.val+1)+14,
      Executes readRow (file (Encoding.rationalMatrix.encode rows) (List.replicate (row.val+1) true) columnIndex [] [] [] [] []) time
        (file (Encoding.rationalMatrix.encode rows) (List.replicate (row.val+1) true) columnIndex
          (Encoding.rationalRow.encode rows[row.val]) [] [true] [] []) := by
  obtain ⟨time,bounded,ran⟩ := preservingRead_framedList_executes Encoding.rationalRow 21 rowRoles
    (file (Encoding.rationalMatrix.encode rows) (List.replicate (row.val+1) true) columnIndex [] [] [] [] [])
    rows row.val rfl rfl rfl rfl rfl rfl
  refine ⟨time,bounded,?_⟩
  convert ran using 1
  funext r; fin_cases r <;> simp [file,rowRoles,row.isLt]
theorem inspectRow_executes (matrix rowIndex : List Bool) (row : List Rat) (column : Nat) (value : Rat)
    (selected : row[column]?=some value) :
    ∃ time ≤ 3000*((Encoding.rationalRow.encode row).length+column+2),
      Executes inspectRow (file matrix rowIndex (List.replicate (column+1) true)
        (Encoding.rationalRow.encode row) [] [true] [] []) time
        (file matrix rowIndex (List.replicate (column+1) true)
          (Encoding.rationalRow.encode row) (Encoding.rational.encode value) [true] [true] [decide (value=0)]) := by
  obtain ⟨time,bounded,ran⟩ := GaussianCoefficient.inspect_executes row column value selected
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame GaussianCoefficient.inspect coefficientRoles _ _ _ _ time _ _ _ ran
  · funext r; fin_cases r <;> simp [file,GaussianCoefficient.file,coefficientRoles]
  · intro r; fin_cases r <;> simp [file,GaussianCoefficient.file,coefficientRoles]
  · intro r outside
    fin_cases r
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · exact False.elim (outside 2 rfl)
    · simp [file]
    · exact False.elim (outside 3 rfl)
    · exact False.elim (outside 4 rfl)
    all_goals simp [file]
theorem inspect_executes (rows : List (List Rat)) (row : Fin rows.length)
    (column : Nat) (value : Rat) (selected : rows[row.val][column]?=some value) :
    ∃ time ≤ 4000*((Encoding.rationalMatrix.encode rows).length+row.val+column+3),
      Executes inspect (file (Encoding.rationalMatrix.encode rows) (List.replicate (row.val+1) true)
        (List.replicate (column+1) true) [] [] [] [] []) time
        (file (Encoding.rationalMatrix.encode rows) (List.replicate (row.val+1) true)
          (List.replicate (column+1) true) (Encoding.rationalRow.encode rows[row.val])
          (Encoding.rational.encode value) [true] [true] [decide (value=0)]) := by
  obtain ⟨readTime,readBound,readRun⟩ := readRow_executes rows row (List.replicate (column+1) true)
  obtain ⟨inspectTime,inspectBound,inspected⟩ := inspectRow_executes (Encoding.rationalMatrix.encode rows)
    (List.replicate (row.val+1) true) rows[row.val] column value selected
  have size := Encoding.framedList_member_length_le Encoding.rationalRow rows rows[row.val] (List.getElem_mem row.isLt)
  change (Encoding.rationalRow.encode rows[row.val]).length ≤ (Encoding.rationalMatrix.encode rows).length at size
  exact ⟨_,by omega,readRun.sequence inspected⟩
end Counting.StackMachine.GaussianEntry
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.GaussianPivot
open Routine
def file (matrix rowIndex columnIndex row coefficient rowPresent coefficientPresent zero counter active : List Bool) : Fin 31 → List Bool :=
  ![matrix,rowIndex,columnIndex,row,coefficient,rowPresent,coefficientPresent,zero,
    [],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],counter,active]
def state (matrix : List Bool) (row column : Nat) (counter : List Bool) (active : Bool) : Fin 31 → List Bool :=
  file matrix (List.replicate (row+1) true) (List.replicate (column+1) true)
    [] [] [] [] [] counter [active]
def entryRoles : Fin 29 ↪ Fin 31 := ⟨fun r => ⟨r.val,by omega⟩,by intro a b equal; exact Fin.ext (congrArg (fun r : Fin 31 => r.val) equal)⟩
abbrev inspect : Routine 29 := relocate GaussianEntry.inspect entryRoles
abbrev clean : Routine 29 := clearRegisters [3,4,5,6,7]
abbrev stop : Routine 29 := sequence (clear 30) (pushBit 30 false)
abbrev afterZero : Routine 29 := sequence clean (pushBit 1 true)
abbrev afterNonzero : Routine 29 := sequence clean stop
abbrev activeStep : Routine 29 := sequence inspect (branchRead 7 afterZero afterNonzero)
abbrev body : Routine 29 := branchRead 30 activeStep (skip 29)
theorem inspect_executes (rows : List (List Rat)) (row : Fin rows.length)
    (column : Nat) (value : Rat) (selected : rows[row.val][column]?=some value)
    (counter : List Bool) :
    ∃ time ≤ 4000*((Encoding.rationalMatrix.encode rows).length+row.val+column+3),
      Executes inspect (state (Encoding.rationalMatrix.encode rows) row.val column counter true) time
        (file (Encoding.rationalMatrix.encode rows) (List.replicate (row.val+1) true)
          (List.replicate (column+1) true) (Encoding.rationalRow.encode rows[row.val])
          (Encoding.rational.encode value) [true] [true] [decide (value=0)] counter [true]) := by
  obtain ⟨time,bounded,ran⟩ := GaussianEntry.inspect_executes rows row column value selected
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame GaussianEntry.inspect entryRoles _ _ _ _ time _ _ _ ran
  · funext r; fin_cases r <;> simp [state,file,GaussianEntry.file,entryRoles]
  · intro r; fin_cases r <;> simp [file,GaussianEntry.file,entryRoles]
  · intro r outside
    have lower : 29≤ r.val := by
      by_contra bounded
      have small : r.val<29 := by omega
      exact outside ⟨r.val,small⟩ (Fin.ext rfl)
    fin_cases r <;> simp_all [state,file]
theorem clean_executes (matrix rowIndex columnIndex row coefficient counter : List Bool)
    (zero active : Bool) (bound : Nat)
    (hm : matrix.length≤ bound) (hi : rowIndex.length≤ bound) (hj : columnIndex.length≤ bound)
    (hr : row.length≤ bound) (hc : coefficient.length≤ bound) (ht : counter.length≤ bound)
    (positive : 1≤ bound) :
    ∃ time ≤ 5*(bound+2),
      Executes clean (file matrix rowIndex columnIndex row coefficient [true] [true] [zero] counter [active]) time
        (file matrix rowIndex columnIndex [] [] [] [] [] counter [active]) := by
  obtain ⟨time,bounded,ran⟩ := clearRegisters_executes ([3,4,5,6,7] : List (Fin 31))
    (file matrix rowIndex columnIndex row coefficient [true] [true] [zero] counter [active]) bound
    (by intro r; fin_cases r <;> simp [file] <;> assumption)
  refine ⟨time,by simpa using bounded,?_⟩
  convert ran using 1
  funext r; fin_cases r <;> simp [clearedStore,file]
theorem stop_executes (matrix : List Bool) (row column : Nat) (counter : List Bool) :
    Executes stop (state matrix row column counter true) 4 (state matrix row column counter false) := by
  have ran := (clear_executes (30 : Fin 31) (state matrix row column counter true)).sequence
    (pushBit_executes 30 false (Function.update (state matrix row column counter true) 30 []))
  convert ran using 1
  · rfl
  · funext r; fin_cases r <;> simp [state,file]
theorem activeStep_executes (rows : List (List Rat)) (row : Fin rows.length)
    (column : Nat) (value : Rat) (selected : rows[row.val][column]?=some value)
    (counter : List Bool) :
    ∃ time ≤ 5000*((Encoding.rationalMatrix.encode rows).length+row.val+column+counter.length+6),
      Executes activeStep (state (Encoding.rationalMatrix.encode rows) row.val column counter true) time
        (if value=0 then state (Encoding.rationalMatrix.encode rows) (row.val+1) column counter true
         else state (Encoding.rationalMatrix.encode rows) row.val column counter false) := by
  let matrix := Encoding.rationalMatrix.encode rows
  let bound := matrix.length+row.val+column+counter.length+2
  obtain ⟨inspectTime,inspectBound,inspected⟩ := inspect_executes rows row column value selected counter
  have rowSize := Encoding.framedList_member_length_le Encoding.rationalRow rows rows[row.val] (List.getElem_mem row.isLt)
  change (Encoding.rationalRow.encode rows[row.val]).length≤ matrix.length at rowSize
  have coefficientSize := RowScale.member_row_length_le rows[row.val] value (List.mem_of_getElem? selected)
  obtain ⟨cleanTime,cleanBound,cleaned⟩ := clean_executes matrix
    (List.replicate (row.val+1) true) (List.replicate (column+1) true)
    (Encoding.rationalRow.encode rows[row.val]) (Encoding.rational.encode value) counter (decide (value=0)) true bound
    (by dsimp [bound];omega) (by simp [bound];omega) (by simp [bound];omega)
    (by dsimp [bound];omega) (by dsimp [bound];omega) (by dsimp [bound];omega) (by dsimp [bound];omega)
  let before := file matrix (List.replicate (row.val+1) true) (List.replicate (column+1) true)
    (Encoding.rationalRow.encode rows[row.val]) (Encoding.rational.encode value) [true] [true]
    [decide (value=0)] counter [true]
  by_cases isZero : value=0
  · have pushed := pushBit_executes (1 : Fin 31) true (state matrix row.val column counter true)
    have result : Function.update (state matrix row.val column counter true) 1
        (true::state matrix row.val column counter true 1)=state matrix (row.val+1) column counter true := by
      funext r; fin_cases r <;> simp [state,file,List.replicate_succ]
    rw [result] at pushed
    have next := cleaned.sequence pushed
    have chosen : Executes (if decide (value=0) then afterZero else afterNonzero)
        before (cleanTime+1+1) (state matrix (row.val+1) column counter true) := by
      simpa [before,isZero] using next
    have branch := branchRead_executes (7 : Fin 31) afterZero afterNonzero (decide (value=0)) []
      before _ _ rfl chosen
    refine ⟨inspectTime+1+(cleanTime+1+1+3),?_,?_⟩
    · dsimp [bound,matrix] at cleanBound
      omega
    · simpa only [if_pos isZero] using inspected.sequence branch
  · have next := cleaned.sequence (stop_executes matrix row.val column counter)
    have chosen : Executes (if decide (value=0) then afterZero else afterNonzero)
        before (cleanTime+1+4) (state matrix row.val column counter false) := by
      simpa [before,isZero] using next
    have branch := branchRead_executes (7 : Fin 31) afterZero afterNonzero (decide (value=0)) []
      before _ _ rfl chosen
    refine ⟨inspectTime+1+(cleanTime+1+4+3),?_,?_⟩
    · dsimp [bound,matrix] at cleanBound
      omega
    · simpa only [if_neg isZero] using inspected.sequence branch
theorem body_inactive (matrix : List Bool) (row column : Nat) (counter : List Bool) :
    Executes body (state matrix row column counter false) 3 (state matrix row column counter false) := by
  exact branchRead_executes 30 activeStep (skip 29) false [] _ _ 0 rfl (skip_executes _)
theorem body_active (rows : List (List Rat)) (row : Fin rows.length)
    (column : Nat) (value : Rat) (selected : rows[row.val][column]?=some value)
    (counter : List Bool) :
    ∃ time ≤ 5000*((Encoding.rationalMatrix.encode rows).length+row.val+column+counter.length+7),
      Executes body (state (Encoding.rationalMatrix.encode rows) row.val column counter true) time
        (if value=0 then state (Encoding.rationalMatrix.encode rows) (row.val+1) column counter true
         else state (Encoding.rationalMatrix.encode rows) row.val column counter false) := by
  obtain ⟨time,bounded,ran⟩ := activeStep_executes rows row column value selected counter
  exact ⟨time+3,by omega,branchRead_executes 30 activeStep (skip 29) true [] _ _ time rfl ran⟩
end Counting.StackMachine.GaussianPivot
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.GaussianPivot
open Routine
def search (value : Nat → Rat) : Nat → Nat → Nat × Bool
  | 0,row => (row,true)
  | count+1,row => if value row=0 then search value count (row+1) else (row,false)
abbrev loop : Routine 29 := forEach 29 body
theorem loop_inactive (matrix : List Bool) (row column count : Nat) :
    Executes loop (state matrix row column (List.replicate count true) false)
      (5*count+1) (state matrix row column [] false) := by
  induction count with
  | zero =>
    have ran := repeat_empty 29 body (state matrix row column [] false) rfl
    exact ⟨⟨1,_⟩,ran.1,ran.2,rfl⟩
  | succ count ih =>
    let start := state matrix row column (true::List.replicate count true) false
    have updated : Function.update start 29 (List.replicate count true)=
        state matrix row column (List.replicate count true) false := by
      funext r;fin_cases r <;> simp [start,state,file]
    obtain ⟨finishBody,bodyRun,bodyHalt,bodyStore⟩ := body_inactive matrix row column (List.replicate count true)
    have first := repeat_iteration 29 body start true (List.replicate count true) rfl 3 finishBody
      (by rw [updated];exact bodyRun) bodyHalt
    obtain ⟨finishTail,tailRun,tailHalt,tailStore⟩ := ih
    refine ⟨finishTail,?_,tailHalt,tailStore⟩
    have combined := Machine.run_add (step loop.program) 5 (5*count+1) ⟨0,start⟩
    rw [first,Option.bind_some,bodyStore,tailRun] at combined
    simpa only [start,List.replicate_succ,show 5+ (5*count+1)=5*(count+1)+1 by omega] using combined
theorem loop_executes (rows : List (List Rat)) (column : Nat) (value : Nat → Rat)
    (entries : ∀ row : Fin rows.length, rows[row.val][column]?=some (value row.val))
    (count start : Nat) (inside : start+count≤ rows.length) :
    ∃ time ≤ count*(5000*((Encoding.rationalMatrix.encode rows).length+rows.length+column+count+7)+2)+1,
      Executes loop (state (Encoding.rationalMatrix.encode rows) start column (List.replicate count true) true) time
        (state (Encoding.rationalMatrix.encode rows) (search value count start).1 column [] (search value count start).2) := by
  induction count generalizing start with
  | zero =>
    have ran := repeat_empty 29 body (state (Encoding.rationalMatrix.encode rows) start column [] true) rfl
    exact ⟨1,by simp,⟨⟨1,_⟩,ran.1,ran.2,rfl⟩⟩
  | succ count ih =>
    let row : Fin rows.length := ⟨start,by omega⟩
    let matrix := Encoding.rationalMatrix.encode rows
    let initial := state matrix start column (true::List.replicate count true) true
    have updated : Function.update initial 29 (List.replicate count true)=
        state matrix start column (List.replicate count true) true := by
      funext r; fin_cases r <;> simp [initial,state,file]
    obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalt,bodyStore⟩ := body_active rows row column (value start)
      (entries row) (List.replicate count true)
    have first := repeat_iteration 29 body initial true (List.replicate count true) rfl bodyTime finishBody
      (by rw [updated];exact bodyRun) bodyHalt
    change Machine.run (step loop.program) (bodyTime+2) ⟨0,initial⟩=some ⟨0,finishBody.store⟩ at first
    simp only [List.length_replicate] at bodyBound
    change bodyTime≤5000*(matrix.length+start+column+count+7) at bodyBound
    by_cases zero : value start=0
    · simp only [show row.val=start from rfl,if_pos zero] at bodyStore
      obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalt,tailStore⟩ := ih (start+1) (by omega)
      refine ⟨bodyTime+2+tailTime,?_,⟨finishTail,?_,tailHalt,?_⟩⟩
      · dsimp [matrix] at bodyBound
        nlinarith
      · have combined := Machine.run_add (step loop.program) (bodyTime+2) tailTime ⟨0,initial⟩
        rw [first,Option.bind_some,bodyStore,tailRun] at combined
        simpa only [initial,List.replicate_succ] using combined
      · simpa only [search,if_pos zero] using tailStore
    · simp only [show row.val=start from rfl,if_neg zero] at bodyStore
      obtain ⟨finishTail,tailRun,tailHalt,tailStore⟩ := loop_inactive matrix start column count
      refine ⟨bodyTime+2+(5*count+1),?_,⟨finishTail,?_,tailHalt,?_⟩⟩
      · dsimp [matrix] at bodyBound
        nlinarith
      · have combined := Machine.run_add (step loop.program) (bodyTime+2) (5*count+1) ⟨0,initial⟩
        rw [first,Option.bind_some,bodyStore,tailRun] at combined
        simpa only [initial,List.replicate_succ] using combined
      · simpa only [search,if_neg zero] using tailStore
end Counting.StackMachine.GaussianPivot
end
section
namespace Counting.StackMachine.MatrixScale
open Routine FieldAccess
set_option backward.isDefEq.respectTransparency false
def file (factor matrix index input output flag : List Bool) : Fin 35 → List Bool :=
  fun r => if small : r.val<32 then
    RowScale.file factor input output [] [] [] [] [] [] ⟨r.val,small⟩
  else if r=32 then matrix else if r=33 then index else flag
def rowRoles : Fin 32 ↪ Fin 35 := ⟨fun r => r.castLE (by decide),by
  intro a b equal
  exact Fin.ext (congrArg (fun r : Fin 35 => r.val) equal)⟩
def readRoles : Fin 8 ↪ Fin 35 := ⟨![32,33,1,34,3,4,5,6],by decide⟩
def writeRoles : Fin 6 ↪ Fin 35 := ⟨![32,33,2,3,4,5],by decide⟩
abbrev readRow : Routine 33 := preservingRead 27 readRoles
abbrev scaleRow : Routine 33 := relocate RowScale.scaleRoutine rowRoles
abbrev writeRow : Routine 33 := writePayload 29 writeRoles
abbrev scaleRoutine : Routine 33 := sequence readRow
  (sequence scaleRow (sequence writeRow (clear 34)))
theorem readRow_executes (factor : List Bool) (rows : List (List Rat)) (index : Fin rows.length) :
    ∃ time ≤ 10*(Encoding.rationalMatrix.encode rows).length+8*(index.val+1)+14,
      Executes readRow
        (file factor (Encoding.rationalMatrix.encode rows) (List.replicate (index.val+1) true) [] [] []) time
        (file factor (Encoding.rationalMatrix.encode rows) (List.replicate (index.val+1) true)
          (Encoding.rationalRow.encode rows[index.val]) [] [true]) := by
  obtain ⟨time,bounded,ran⟩ := preservingRead_framedList_executes Encoding.rationalRow 27 readRoles
    (file factor (Encoding.rationalMatrix.encode rows) (List.replicate (index.val+1) true) [] [] [])
    rows index.val rfl rfl rfl rfl rfl rfl
  refine ⟨time,bounded,?_⟩
  convert ran using 1
  funext r; fin_cases r <;> simp [file,readRoles,RowScale.file,index.isLt]
theorem scaleRow_executes (factor : Rat) (row : List Rat) (matrix index flag : List Bool) :
    ∃ time ≤ 300000000*((Encoding.rational.encode factor).length+(Encoding.rationalRow.encode row).length+1)^4,
      Executes scaleRow (file (Encoding.rational.encode factor) matrix index (Encoding.rationalRow.encode row) [] flag)
        time (file (Encoding.rational.encode factor) matrix index [] (Encoding.rationalRow.encode (row.map (factor*·))) flag) := by
  obtain ⟨time,bounded,ran⟩ := RowScale.scale_executes_polynomial factor row []
  simp only [List.append_nil,List.length_nil,Nat.add_zero] at bounded ran
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame RowScale.scaleRoutine rowRoles _ _ _ _ time _ _ _ ran
  · funext r
    simp [file,rowRoles,r.isLt]
  · intro r
    simp [file,rowRoles,r.isLt]
  · intro r outside
    have large : ¬r.val<32 := by
      intro small
      exact outside ⟨r.val,small⟩ (by apply Fin.ext;rfl)
    simp only [file,dif_neg large]
theorem writeRow_executes (factor : List Bool) (rows : List (List Rat))
    (index : Fin rows.length) (replacement : List Rat) :
    ∃ time ≤ 5*(Encoding.rationalMatrix.encode rows).length+3*(index.val+1)+
        17*(Encoding.rationalRow.encode replacement).length+21,
      Executes writeRow
        (file factor (Encoding.rationalMatrix.encode rows) (List.replicate (index.val+1) true)
          [] (Encoding.rationalRow.encode replacement) [true]) time
        (file factor (Encoding.rationalMatrix.encode (rows.set index.val replacement)) [] [] [] [true]) := by
  obtain ⟨time,bounded,ran⟩ := writePayload_framedList_executes Encoding.rationalRow 29 writeRoles
    (file factor (Encoding.rationalMatrix.encode rows) (List.replicate (index.val+1) true)
      [] (Encoding.rationalRow.encode replacement) [true])
    rows index.val replacement index.isLt rfl rfl rfl rfl rfl rfl
  refine ⟨time,bounded,?_⟩
  convert ran using 1
  funext r; fin_cases r <;> simp [file,writeRoles,RowScale.file,Encoding.rationalMatrix]
theorem scale_executes (factor : Rat) (rows : List (List Rat)) (index : Fin rows.length) :
    ∃ time ≤ 15*(Encoding.rationalMatrix.encode rows).length+11*(index.val+1)+
      300000000*((Encoding.rational.encode factor).length+(Encoding.rationalRow.encode rows[index.val]).length+1)^4+
      17*(Encoding.rationalRow.encode (rows[index.val].map (factor*·))).length+40,
      Executes scaleRoutine
        (file (Encoding.rational.encode factor) (Encoding.rationalMatrix.encode rows)
          (List.replicate (index.val+1) true) [] [] []) time
        (file (Encoding.rational.encode factor)
          (Encoding.rationalMatrix.encode (rows.set index.val (rows[index.val].map (factor*·)))) [] [] [] []) := by
  obtain ⟨a,ha,ra⟩ := readRow_executes (Encoding.rational.encode factor) rows index
  obtain ⟨b,hb,rb⟩ := scaleRow_executes factor rows[index.val] (Encoding.rationalMatrix.encode rows)
    (List.replicate (index.val+1) true) [true]
  obtain ⟨c,hc,rc⟩ := writeRow_executes (Encoding.rational.encode factor) rows index (rows[index.val].map (factor*·))
  have cleaned := clear_executes (registers := 33) 34
    (file (Encoding.rational.encode factor)
      (Encoding.rationalMatrix.encode (rows.set index.val (rows[index.val].map (factor*·)))) [] [] [] [true])
  change Executes _ _ 2 _ at cleaned
  have cleared : Function.update
      (file (Encoding.rational.encode factor)
        (Encoding.rationalMatrix.encode (rows.set index.val (rows[index.val].map (factor*·)))) [] [] [] [true]) 34 [] =
      file (Encoding.rational.encode factor)
        (Encoding.rationalMatrix.encode (rows.set index.val (rows[index.val].map (factor*·)))) [] [] [] [] := by
    funext r;fin_cases r <;> simp [file,RowScale.file]
  rw [cleared] at cleaned
  exact ⟨_,by omega,ra.sequence (rb.sequence (rc.sequence cleaned))⟩
end Counting.StackMachine.MatrixScale
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.PositiveNaturals
open Routine
def callRoles : Fin 20 ↪ Fin 32 := ⟨![4,5,7,24,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23],by decide⟩
abbrev callItem (scalar : Routine 14) : Routine 30 := relocate (PositiveNaturalsCall.invoke scalar) callRoles
abbrev testItem : Routine 30 := callItem RationalArithmetic.Predicates.positiveIntegralRoutine
abbrev extractItem : Routine 30 := callItem RationalArithmetic.numeratorToNatRoutine
abbrev combineStatus : Routine 30 := BooleanFold.single .conjunction 5 28
abbrev emitItem : Routine 30 := sequence (clear 4) (ofProgram (ListPrograms.reverseProgram 30 5 2))
abbrev body : Routine 30 := sequence RowScale.readItem
  (sequence testItem (sequence combineStatus (sequence extractItem emitItem)))
theorem callItem_executes (scalar : Routine 14) (function : List Bool → List Bool)
    (bound : Nat → Nat) (computes : ComputesIn scalar.program function bound)
    (input reversed counter item header status : List Bool) :
    ∃ time ≤ 30*(bound item.length+item.length+3),
      Executes (callItem scalar) (RowScale.file [] input reversed counter item [] header status []) time
        (RowScale.file [] input reversed counter item (function item) header status []) := by
  obtain ⟨time,bounded,ran⟩ := PositiveNaturalsCall.invoke_executes scalar function bound computes item
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame (PositiveNaturalsCall.invoke scalar) callRoles _ _ _ _ time _ _ _ ran
  · funext r; fin_cases r <;> simp [RowScale.file,PositiveNaturalsCall.file,callRoles]
  · intro r; fin_cases r <;> simp [RowScale.file,PositiveNaturalsCall.file,callRoles]
  · intro r outside
    fin_cases r
    · simp [RowScale.file]
    · simp [RowScale.file]
    · simp [RowScale.file]
    · simp [RowScale.file]
    · simp [RowScale.file]
    · exact False.elim (outside 1 rfl)
    all_goals simp [RowScale.file]
theorem testItem_executes (value : Rat) (input reversed counter header status : List Bool) :
    ∃ time ≤ 2000*((Encoding.rational.encode value).length+1),
      Executes testItem (RowScale.file [] input reversed counter (Encoding.rational.encode value) [] header status []) time
        (RowScale.file [] input reversed counter (Encoding.rational.encode value) [Counting.PositiveNaturals.guard value] header status []) := by
  obtain ⟨time,bounded,ran⟩ := callItem_executes RationalArithmetic.Predicates.positiveIntegralRoutine
    _ _ RationalArithmetic.Predicates.positiveIntegral_computes input reversed counter
    (Encoding.rational.encode value) header status
  change Executes testItem _ time
    (RowScale.file [] input reversed counter (Encoding.rational.encode value)
      [RationalArithmetic.Predicates.positiveIntegralPredicate (Encoding.rational.encode value)] header status []) at ran
  rw [Counting.PositiveNaturals.guard_scalar] at ran
  refine ⟨time,bounded.trans ?_,ran⟩
  simp only [Complexity.polynomial,pow_one]
  omega
theorem extractItem_executes (value : Rat) (input reversed counter header status : List Bool) :
    ∃ time ≤ 2000*((Encoding.rational.encode value).length+1),
      Executes extractItem (RowScale.file [] input reversed counter (Encoding.rational.encode value) [] header status []) time
        (RowScale.file [] input reversed counter (Encoding.rational.encode value)
          (Encoding.natural.encode value.num.toNat) header status []) := by
  obtain ⟨time,bounded,ran⟩ := callItem_executes RationalArithmetic.numeratorToNatRoutine
    _ _ RationalArithmetic.numeratorToNat_computes input reversed counter (Encoding.rational.encode value) header status
  change Executes extractItem _ time (RowScale.file [] input reversed counter (Encoding.rational.encode value)
    (Encoding.natural.encode (RationalArithmetic.numeratorNatural (Encoding.rational.encode value))) header status []) at ran
  rw [RationalArithmetic.numeratorNatural_rational] at ran
  refine ⟨time,bounded.trans ?_,ran⟩
  simp only [Complexity.polynomial,pow_one]
  omega
theorem combineStatus_executes (input reversed counter item header : List Bool) (accepted guard : Bool) :
    Executes combineStatus (RowScale.file [] input reversed counter item [guard] header [accepted] []) 3
      (RowScale.file [] input reversed counter item [] header [accepted && guard] []) := by
  have ran := BooleanFold.single_executes .conjunction (5:Fin 32) 28 (by decide)
    (RowScale.file [] input reversed counter item [guard] header [accepted] []) guard accepted [] [] rfl rfl
  have result : BooleanFold.updated 5 28 (RowScale.file [] input reversed counter item [guard] header [accepted] []) []
      (BooleanFold.operation .conjunction accepted guard) [] =
      RowScale.file [] input reversed counter item [] header [accepted && guard] [] := by
    funext r; fin_cases r <;> simp [BooleanFold.updated,RowScale.file,BooleanFold.operation]
  rw [result] at ran
  exact ran
theorem emitItem_executes (input reversed counter item header status result : List Bool) :
    Executes emitItem (RowScale.file [] input reversed counter item result header status [])
      (item.length+2*result.length+3)
      (RowScale.file [] input (result.reverse++reversed) counter [] [] header status []) := by
  have cleared := clear_executes (registers := 30) 4 (RowScale.file [] input reversed counter item result header status [])
  have clearStore : Function.update (RowScale.file [] input reversed counter item result header status []) 4 [] =
      RowScale.file [] input reversed counter [] result header status [] := by
    funext r; fin_cases r <;> simp [RowScale.file]
  change Executes (clear 4) _ (item.length+1)
    (Function.update (RowScale.file [] input reversed counter item result header status []) 4 []) at cleared
  rw [clearStore] at cleared
  have reversedRun := reverse_executes 30 5 2 (by decide) (RowScale.file [] input reversed counter [] result header status [])
  have reverseStore : Function.update (Function.update (RowScale.file [] input reversed counter [] result header status []) 5 [])
      2 (result.reverse++reversed) = RowScale.file [] input (result.reverse++reversed) counter [] [] header status [] := by
    funext r; fin_cases r <;> simp [RowScale.file]
  change Executes _ _ (2*result.length+1)
    (Function.update (Function.update (RowScale.file [] input reversed counter [] result header status []) 5 [])
      2 (result.reverse++reversed)) at reversedRun
  rw [reverseStore] at reversedRun
  convert cleared.sequence reversedRun using 1
  omega
theorem body_executes (value : Rat) (suffix reversed counter header : List Bool) (accepted : Bool) :
    ∃ time ≤ 5000*((Encoding.rational.encode value).length+1),
      Executes body
        (RowScale.file [] (Encoding.frame (Encoding.rational.encode value)++suffix) reversed counter [] [] header [accepted] []) time
        (RowScale.file [] suffix ((Encoding.natural.encode value.num.toNat).reverse++reversed) counter [] [] header
          [accepted && Counting.PositiveNaturals.guard value] []) := by
  have parsed := RowScale.readItem_executes [] (Encoding.rational.encode value) suffix reversed counter header [accepted]
  obtain ⟨testTime,testBound,testRun⟩ := testItem_executes value suffix reversed counter header [accepted]
  have combined := combineStatus_executes suffix reversed counter (Encoding.rational.encode value) header accepted (Counting.PositiveNaturals.guard value)
  obtain ⟨extractTime,extractBound,extractRun⟩ := extractItem_executes value suffix reversed counter header
    [accepted && Counting.PositiveNaturals.guard value]
  have emitted := emitItem_executes suffix reversed counter (Encoding.rational.encode value) header
    [accepted && Counting.PositiveNaturals.guard value] (Encoding.natural.encode value.num.toNat)
  refine ⟨_,?_,parsed.sequence (testRun.sequence (combined.sequence (extractRun.sequence emitted)))⟩
  have outputLength := Counting.PositiveNaturals.numerator_length value
  omega
end Counting.StackMachine.PositiveNaturals
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.PositiveNaturals
open Routine
abbrev loop : Routine 30 := forEach 3 body
theorem loop_executes (row : List Rat) (suffix reversed header : List Bool) (accepted : Bool)
    (limit : Nat) (bounded : ∀ value∈row,(Encoding.rational.encode value).length≤ limit) :
    ∃ time ≤ row.length*(5000*(limit+1)+2)+1,
      Executes loop
        (RowScale.file [] (Encoding.sequence (Encoding.framed Encoding.rational) row++suffix)
          reversed (List.replicate row.length true) [] [] header [accepted] []) time
        (RowScale.file [] suffix
          ((Encoding.sequence Encoding.natural (row.map (fun value => value.num.toNat))).reverse++reversed)
          [] [] [] header [accepted && row.all Counting.PositiveNaturals.guard] []) := by
  induction row generalizing reversed accepted with
  | nil =>
      have ran := repeat_empty 3 body (RowScale.file [] suffix reversed [] [] [] header [accepted] []) rfl
      refine ⟨1,by simp,⟨⟨1,_⟩,ran.1,ran.2,?_⟩⟩
      simp [Encoding.sequence]
  | cons value rest ih =>
      let input := Encoding.frame (Encoding.rational.encode value)++
        (Encoding.sequence (Encoding.framed Encoding.rational) rest++suffix)
      let count := List.replicate rest.length true
      let nextReversed := (Encoding.natural.encode value.num.toNat).reverse++reversed
      let nextAccepted := accepted && Counting.PositiveNaturals.guard value
      let start := RowScale.file [] input reversed (true::count) [] [] header [accepted] []
      have counterUpdate : Function.update start 3 count = RowScale.file [] input reversed count [] [] header [accepted] [] := by
        funext r; fin_cases r <;> simp [start,RowScale.file]
      obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalt,bodyStore⟩ := body_executes value
        (Encoding.sequence (Encoding.framed Encoding.rational) rest++suffix) reversed count header accepted
      have firstRun := repeat_iteration 3 body start true count rfl bodyTime finishBody
        (by rw [counterUpdate]; exact bodyRun) bodyHalt
      change Machine.run (step loop.program) (bodyTime+2) ⟨0,start⟩=some ⟨0,finishBody.store⟩ at firstRun
      obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalt,tailStore⟩ := ih nextReversed nextAccepted
        (by intro x member; exact bounded x (List.mem_cons_of_mem value member))
      have currentBound := bounded value (List.mem_cons_self)
      refine ⟨bodyTime+2+tailTime,?_,⟨finishTail,?_,tailHalt,?_⟩⟩
      · simp only [List.length_cons]
        nlinarith
      · have combined := Machine.run_add (step loop.program) (bodyTime+2) tailTime ⟨0,start⟩
        rw [firstRun,Option.bind_some,bodyStore,tailRun] at combined
        simpa only [start,input,count,Encoding.sequence,Encoding.framed,List.length_cons,
          List.replicate_succ,List.append_assoc] using combined
      · rw [tailStore]
        simp only [List.map_cons,Encoding.sequence,List.reverse_append,List.append_assoc,
          List.all_cons,Bool.and_assoc,nextAccepted,nextReversed]
end Counting.StackMachine.PositiveNaturals
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.PositiveNaturals
open Routine
abbrev assemble : Routine 30 := sequence (ofProgram (ListPrograms.reverseProgram 30 2 5))
  (sequence (move 29 6 5 7) (move 29 5 2 7))
abbrev reject : Routine 30 := sequence (clear 2) (pushBit 2 false)
abbrev selectResult : Routine 30 := EncodingPrograms.branchRoutine 28 (pushBit 2 true) reject
abbrev finish : Routine 30 := sequence assemble selectResult
def encodedResult (accepted : Bool) (data : List Bool) : List Bool := if accepted then true::data else [false]
theorem assemble_executes (suffix coefficients header status : List Bool) :
    Executes assemble (RowScale.file [] suffix coefficients.reverse [] [] [] header status [])
      (8*coefficients.length+12*header.length+11)
      (RowScale.file [] suffix (header++coefficients) [] [] [] [] status []) := by
  have reversed := reverse_executes 30 2 5 (by decide) (RowScale.file [] suffix coefficients.reverse [] [] [] header status [])
  have reversedStore : Function.update (Function.update (RowScale.file [] suffix coefficients.reverse [] [] [] header status []) 2 [])
      5 (coefficients.reverse.reverse++[]) = RowScale.file [] suffix [] [] [] coefficients header status [] := by
    funext r; fin_cases r <;> simp [RowScale.file]
  change Executes _ _ (2*coefficients.reverse.length+1)
    (Function.update (Function.update (RowScale.file [] suffix coefficients.reverse [] [] [] header status []) 2 [])
      5 (coefficients.reverse.reverse++[])) at reversed
  rw [List.length_reverse,reversedStore] at reversed
  have prepended := move_executes 29 6 5 7 (by decide) (by decide) (by decide)
    (RowScale.file [] suffix [] [] [] coefficients header status []) rfl
  have prependedStore : Function.update (Function.update (RowScale.file [] suffix [] [] [] coefficients header status []) 5
      (header++coefficients)) 6 [] = RowScale.file [] suffix [] [] [] (header++coefficients) [] status [] := by
    funext r; fin_cases r <;> simp [RowScale.file]
  change Executes _ _ (6*header.length+4)
    (Function.update (Function.update (RowScale.file [] suffix [] [] [] coefficients header status []) 5 (header++coefficients)) 6 []) at prepended
  rw [prependedStore] at prepended
  have moved := move_executes 29 5 2 7 (by decide) (by decide) (by decide)
    (RowScale.file [] suffix [] [] [] (header++coefficients) [] status []) rfl
  have movedStore : Function.update (Function.update (RowScale.file [] suffix [] [] [] (header++coefficients) [] status []) 2
      ((header++coefficients)++[])) 5 [] = RowScale.file [] suffix (header++coefficients) [] [] [] [] status [] := by
    funext r; fin_cases r <;> simp [RowScale.file]
  change Executes _ _ (6*(header++coefficients).length+4)
    (Function.update (Function.update (RowScale.file [] suffix [] [] [] (header++coefficients) [] status []) 2
      ((header++coefficients)++[])) 5 []) at moved
  rw [movedStore] at moved
  convert reversed.sequence (prepended.sequence moved) using 1
  simp only [List.length_append]
  omega
theorem selectResult_executes (suffix data : List Bool) (accepted : Bool) :
    Executes selectResult (RowScale.file [] suffix data [] [] [] [] [accepted] [])
      (1+(if accepted then 1 else data.length+3))
      (RowScale.file [] suffix (encodedResult accepted data) [] [] [] [] [] []) := by
  have reset : Function.update (RowScale.file [] suffix data [] [] [] [] [accepted] []) 28 [] =
      RowScale.file [] suffix data [] [] [] [] [] [] := by
    funext r; fin_cases r <;> simp [RowScale.file]
  apply Signed.branch_bit 28 (pushBit 2 true) reject _ _ accepted _ rfl
  rw [reset]
  cases accepted
  · have cleared := clear_executes (registers := 30) 2 (RowScale.file [] suffix data [] [] [] [] [] [])
    have clearStore : Function.update (RowScale.file [] suffix data [] [] [] [] [] []) 2 [] =
        RowScale.file [] suffix [] [] [] [] [] [] [] := by
      funext r; fin_cases r <;> simp [RowScale.file]
    change Executes (clear 2) _ (data.length+1)
      (Function.update (RowScale.file [] suffix data [] [] [] [] [] []) 2 []) at cleared
    rw [clearStore] at cleared
    have pushed := pushBit_executes (registers := 30) 2 false (RowScale.file [] suffix [] [] [] [] [] [] [])
    have pushStore : Function.update (RowScale.file [] suffix [] [] [] [] [] [] []) 2 [false] =
        RowScale.file [] suffix [false] [] [] [] [] [] [] := by
      funext r; fin_cases r <;> simp [RowScale.file]
    change Executes (pushBit 2 false) _ 1
      (Function.update (RowScale.file [] suffix [] [] [] [] [] [] []) 2 [false]) at pushed
    rw [pushStore] at pushed
    simpa [encodedResult,reject,Nat.add_assoc] using cleared.sequence pushed
  · have pushed := pushBit_executes (registers := 30) 2 true (RowScale.file [] suffix data [] [] [] [] [] [])
    have pushStore : Function.update (RowScale.file [] suffix data [] [] [] [] [] []) 2 (true::data) =
        RowScale.file [] suffix (true::data) [] [] [] [] [] [] := by
      funext r; fin_cases r <;> simp [RowScale.file]
    change Executes (pushBit 2 true) _ 1
      (Function.update (RowScale.file [] suffix data [] [] [] [] [] []) 2 (true::data)) at pushed
    rw [pushStore] at pushed
    exact pushed
theorem finish_executes (suffix coefficients header : List Bool) (accepted : Bool) :
    ∃ time ≤ 9*coefficients.length+13*header.length+16,
      Executes finish (RowScale.file [] suffix coefficients.reverse [] [] [] header [accepted] []) time
        (RowScale.file [] suffix (encodedResult accepted (header++coefficients)) [] [] [] [] [] []) := by
  have assembled := assemble_executes suffix coefficients header [accepted]
  have selected := selectResult_executes suffix (header++coefficients) accepted
  refine ⟨_,?_,assembled.sequence selected⟩
  simp only [List.length_append]
  cases accepted <;> simp <;> omega
end Counting.StackMachine.PositiveNaturals
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.PositiveNaturals
open Routine
abbrev conversion : Routine 30 := sequence RowScale.readHeader (sequence loop finish)
theorem conversion_executes (row : List Rat) (suffix : List Bool)
    (limit : Nat) (bounded : ∀ value∈row,(Encoding.rational.encode value).length≤ limit) :
    ∃ time ≤ 1800*((Encoding.rationalRow.encode row++suffix).length+1)^3+
        row.length*(5000*(limit+1)+2)+
        9*(Encoding.sequence Encoding.natural (row.map (fun value => value.num.toNat))).length+
        13*(Encoding.natural.encode row.length).length+19,
      Executes conversion (RowScale.file [] (Encoding.rationalRow.encode row++suffix) [] [] [] [] [] [] []) time
        (RowScale.file [] suffix (Counting.PositiveNaturals.output row) [] [] [] [] [] []) := by
  obtain ⟨headerTime,headerBound,headerRun⟩ := RowScale.readHeader_executes [] row suffix
  obtain ⟨loopTime,loopBound,loopRun⟩ := loop_executes row suffix [] (Encoding.natural.encode row.length) true limit bounded
  simp only [List.append_nil,Bool.true_and] at loopRun
  obtain ⟨finishTime,finishBound,finished⟩ := finish_executes suffix
    (Encoding.sequence Encoding.natural (row.map (fun value => value.num.toNat)))
    (Encoding.natural.encode row.length) (row.all Counting.PositiveNaturals.guard)
  have outputEq : encodedResult (row.all Counting.PositiveNaturals.guard)
      (Encoding.natural.encode row.length++Encoding.sequence Encoding.natural (row.map (fun value => value.num.toNat))) =
      Counting.PositiveNaturals.output row := by
    rw [Counting.PositiveNaturals.output_eq]
    simp only [encodedResult,Encoding.list,List.length_map]
  rw [outputEq] at finished
  exact ⟨_,by omega,headerRun.sequence (loopRun.sequence finished)⟩
theorem output_length_le (row : List Rat) :
    (Counting.PositiveNaturals.output row).length ≤ (Encoding.rationalRow.encode row).length+1 := by
  have fields := Counting.PositiveNaturals.output_sequence_length row
  rw [Counting.PositiveNaturals.output_eq]
  split
  · simp only [List.length_cons,Encoding.list,List.length_map,List.length_append]
    change _ ≤ (Encoding.natural.encode row.length++Encoding.sequence (Encoding.framed Encoding.rational) row).length+1
    rw [List.length_append]
    omega
  · simp
theorem conversion_executes_polynomial (row : List Rat) (suffix : List Bool) :
    ∃ time ≤ 9000*((Encoding.rationalRow.encode row).length+suffix.length+1)^3,
      Executes conversion (RowScale.file [] (Encoding.rationalRow.encode row++suffix) [] [] [] [] [] [] []) time
        (RowScale.file [] suffix (Counting.PositiveNaturals.output row) [] [] [] [] [] []) := by
  let size := (Encoding.rationalRow.encode row).length+suffix.length
  obtain ⟨time,bounded,ran⟩ := conversion_executes row suffix (Encoding.rationalRow.encode row).length
    (RowScale.member_row_length_le row)
  refine ⟨time,?_,ran⟩
  have outputBound := Counting.PositiveNaturals.output_sequence_length row
  have count := RowScale.fields_count_le row
  have rowLength : (Encoding.rationalRow.encode row).length=(Encoding.natural.encode row.length).length+
      (Encoding.sequence (Encoding.framed Encoding.rational) row).length := List.length_append
  have countBound : row.length ≤ size+1 := by omega
  have factorBound : 5000*((Encoding.rationalRow.encode row).length+1)+2 ≤ 5002*(size+1) := by omega
  have loopBound := Nat.mul_le_mul countBound factorBound
  have square : (size+1)^2 ≤ (size+1)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have linear : size+1 ≤ (size+1)^3 := Nat.le_self_pow (by decide) _
  have positive : 1≤(size+1)^3 := Nat.one_le_pow' 3 size
  simp only [List.length_append] at bounded
  change time ≤ 1800*(size+1)^3+row.length*(5000*((Encoding.rationalRow.encode row).length+1)+2)+
    9*(Encoding.sequence Encoding.natural (row.map (fun value => value.num.toNat))).length+
    13*(Encoding.natural.encode row.length).length+19 at bounded
  have outputSize : (Encoding.sequence Encoding.natural (row.map (fun value => value.num.toNat))).length ≤ size := by omega
  have headerSize : (Encoding.natural.encode row.length).length ≤ size := by omega
  change time ≤ 9000*(size+1)^3
  nlinarith
abbrev complete : Routine 30 := sequence (move 29 0 1 7) (sequence conversion (move 29 2 1 7))
theorem complete_halts (row : List Rat) :
    ∃ steps output, steps ≤ 10000*((Encoding.rationalRow.encode row).length+1)^3 ∧
      HaltsAt complete.program (Encoding.rationalRow.encode row) steps output ∧
      output.store 1=Counting.PositiveNaturals.output row := by
  let input := Encoding.rationalRow.encode row
  let result := Counting.PositiveNaturals.output row
  have movedInput := move_executes 29 0 1 7 (by decide) (by decide) (by decide)
    (RowScale.file input [] [] [] [] [] [] [] []) rfl
  have inputStore : Function.update (Function.update (RowScale.file input [] [] [] [] [] [] [] []) 1 (input++[])) 0 [] =
      RowScale.file [] input [] [] [] [] [] [] [] := by
    funext r; fin_cases r <;> simp [RowScale.file]
  change Executes _ _ (6*input.length+4)
    (Function.update (Function.update (RowScale.file input [] [] [] [] [] [] [] []) 1 (input++[])) 0 []) at movedInput
  rw [inputStore] at movedInput
  obtain ⟨conversionTime,conversionBound,converted⟩ := conversion_executes_polynomial row []
  simp only [List.append_nil,List.length_nil,Nat.add_zero] at conversionBound converted
  have movedOutput := move_executes 29 2 1 7 (by decide) (by decide) (by decide)
    (RowScale.file [] [] result [] [] [] [] [] []) rfl
  have outputStore : Function.update (Function.update (RowScale.file [] [] result [] [] [] [] [] []) 1 (result++[])) 2 [] =
      RowScale.file [] result [] [] [] [] [] [] [] := by
    funext r; fin_cases r <;> simp [RowScale.file]
  change Executes _ _ (6*result.length+4)
    (Function.update (Function.update (RowScale.file [] [] result [] [] [] [] [] []) 1 (result++[])) 2 []) at movedOutput
  rw [outputStore] at movedOutput
  obtain ⟨finish,ran,halted,stored⟩ := movedInput.sequence (converted.sequence movedOutput)
  refine ⟨6*input.length+4+1+(conversionTime+1+(6*result.length+4)),finish,?_,⟨?_,halted⟩,?_⟩
  · have resultBound := output_length_le row
    have linear : input.length+1 ≤ (input.length+1)^3 := Nat.le_self_pow (by decide) _
    change result.length ≤ input.length+1 at resultBound
    change conversionTime ≤ 9000*(input.length+1)^3 at conversionBound
    change _ ≤ 10000*(input.length+1)^3
    omega
  · have start : initial complete.program input=⟨0,RowScale.file input [] [] [] [] [] [] [] []⟩ := by
      apply congrArg (Config.mk _); funext r; fin_cases r <;> rfl
    rw [start]
    exact ran
  · rw [stored]
    rfl
end Counting.StackMachine.PositiveNaturals
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.PositiveNaturals
theorem output_executable (row : List Rat) : output row =
    (Encoding.optional (Encoding.array Encoding.natural)).encode (Executable.positiveNaturals? row.toArray) := by
  rw [result_executable]
  unfold output
  cases result row <;> simp [Encoding.optional,Encoding.array,Encoding.transport]
end Counting.PositiveNaturals
namespace Counting.Machine
open StackMachine.PositiveNaturals
def positiveNaturalsProgram : Program := StackMachine.Compiler.compile complete.program
theorem positiveNaturals_clean (row : List Rat) :
    ∃ time output,
      time ≤ (20*10035^2)*((Encoding.rationalRow.encode row).length+1)^6 ∧
      HaltsAt positiveNaturalsProgram (Encoding.rationalRow.encode row) time output ∧
      output.tape.denotes=Turing.Tape.mk₁
        (((Encoding.optional (Encoding.array Encoding.natural)).encode
          (Executable.positiveNaturals? row.toArray)).map bitSymbol) := by
  obtain ⟨steps,last,bounded,halted,stored⟩ := complete_halts row
  obtain ⟨time,output,timeBound,executed,tape⟩ := StackMachine.Compiler.compile_halts halted
  refine ⟨time,output,timeBound.trans ?_,executed,?_⟩
  · let size := (Encoding.rationalRow.encode row).length
    change 20*(size+30+steps+4)^2 ≤ (20*10035^2)*(size+1)^6
    have linear : size+1 ≤ (size+1)^3 := Nat.le_self_pow (by decide) _
    have positive := Nat.one_le_pow' 3 size
    have base : size+30+steps+4 ≤ 10035*(size+1)^3 := by
      change steps ≤ 10000*(size+1)^3 at bounded
      omega
    calc
      _ ≤ 20*(10035*(size+1)^3)^2 := Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left base 2)
      _ = _ := by ring
  · rw [stored,Counting.PositiveNaturals.output_executable] at tape
    exact tape
theorem positiveNaturals_array_clean (vector : Array Rat) :
    ∃ time output,
      time ≤ (20*10035^2)*((Encoding.rationalRow.encode vector.toList).length+1)^6 ∧
      HaltsAt positiveNaturalsProgram (Encoding.rationalRow.encode vector.toList) time output ∧
      output.tape.denotes=Turing.Tape.mk₁
        (((Encoding.optional (Encoding.array Encoding.natural)).encode
          (Executable.positiveNaturals? vector)).map bitSymbol) := by
  simpa using positiveNaturals_clean vector.toList
end Counting.Machine
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AuditPositive
open Routine EncodingPrograms
def inputWord (values : Option (Array Rat)) : List Bool :=
  (Encoding.optional Encoding.rationalRow).encode (values.map Array.toList)
def result (values : Option (Array Rat)) : Option (Array Nat) :=
  values.bind Executable.positiveNaturals?
def outputWord (values : Option (Array Rat)) : List Bool :=
  (Encoding.optional (Encoding.array Encoding.natural)).encode (result values)
abbrev routine : Routine 30 :=
  branchRoutine 0 (isolate PositiveNaturals.complete) (pushBit 1 false)
private theorem popped (tag : Bool) (word : List Bool) :
    Function.update (inputStore 30 (tag::word)) 0 word=inputStore 30 word := by
  funext r
  by_cases equal : r=0
  · subst r;simp [inputStore]
  · simp [inputStore,equal]
theorem routine_executes (values : Option (Array Rat)) :
    ∃ time ≤ 400000*((inputWord values).length+1)^3,
      Executes routine (inputStore 30 (inputWord values)) time
        (outputStore 30 (outputWord values)) := by
  cases values with
  | none =>
    have a := pushBit_executes (1:Fin 32) false (inputStore 30 [])
    have updated : Function.update (inputStore 30 []) 1 (false::inputStore 30 [] 1)=
        outputStore 30 [false] := by
      funext r
      by_cases equal : r=1
      · subst r;simp [inputStore,outputStore]
      · simp [inputStore,outputStore,equal]
    rw [updated] at a
    have b := branch_executes_false (0:Fin 32) (isolate PositiveNaturals.complete) (pushBit 1 false)
      (inputStore 30 [false]) (outputStore 30 [false]) [] 1 rfl (by rw [popped];exact a)
    exact ⟨2,by simp [inputWord,Encoding.optional],b⟩
  | some values =>
    let word := Encoding.rationalRow.encode values.toList
    obtain ⟨time,bounded,ran⟩ := isolate_halts PositiveNaturals.complete word
      (Counting.PositiveNaturals.output values.toList) (10000*(word.length+1)^3)
      (PositiveNaturals.complete_halts values.toList)
    rw [Counting.PositiveNaturals.output_executable] at ran
    simp only [Array.toArray_toList] at ran
    have b := branch_executes_true (0:Fin 32) (isolate PositiveNaturals.complete) (pushBit 1 false)
      (inputStore 30 (true::word)) _ word time rfl (by rw [popped];exact ran)
    refine ⟨1+time,?_,b⟩
    have linear : word.length+1≤(word.length+1)^3 := Nat.le_self_pow (by decide) _
    have positive : 1≤(word.length+1)^3 := Nat.one_le_pow' 3 word.length
    have larger : (word.length+1)^3≤(word.length+2)^3 := Nat.pow_le_pow_left (by omega) 3
    change time≤33*(10000*(word.length+1)^3+word.length+3) at bounded
    change 1+time≤400000*((true::word).length+1)^3
    change 1+time≤400000*(word.length+2)^3
    omega
theorem routine_halts (values : Option (Array Rat)) :
    ∃ time last,time≤400000*((inputWord values).length+1)^3 ∧
      HaltsAt routine.program (inputWord values) time last ∧
      last.store 1=outputWord values := by
  obtain ⟨time,bounded,last,ran,halted,stored⟩ := routine_executes values
  exact ⟨time,last,bounded,⟨ran,halted⟩,by rw [stored];rfl⟩
theorem output_length (values : Option (Array Rat)) :
    (outputWord values).length≤(inputWord values).length+1 := by
  cases values with
  | none => simp [outputWord,result,inputWord,Encoding.optional]
  | some values =>
    have bound := PositiveNaturals.output_length_le values.toList
    rw [Counting.PositiveNaturals.output_executable] at bound
    simpa [inputWord,outputWord,result,Encoding.optional] using bound.trans
      (show (Encoding.rationalRow.encode values.toList).length+1≤
        (Encoding.rationalRow.encode values.toList).length+2 by omega)
theorem failed_conversion_rejects (vista : Executable.Vista) (candidate last anchor : Nat)
    (values : Option (Array Rat)) (failure : result values=none) :
    Executable.auditSuffix? vista candidate last anchor values=none := by
  cases values with
  | none => rfl
  | some values =>
    change Executable.positiveNaturals? values=none at failure
    simp [Executable.auditSuffix?,failure]
end Counting.StackMachine.AuditPositive
end
section
namespace Counting.StackMachine.AuditCandidate
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def file (input output candidate values : List Bool) : Store 34 :=
  fun r=>if r=0 then input else if r=1 then output else if r=32 then candidate else if r=33 then values else []
def positiveRoles : Fin 32 ↪ Fin 36 :=
  ⟨fun r=>⟨r.val,by omega⟩,by intro a b equal;exact Fin.ext (congrArg (fun r:Fin 36=>r.val) equal)⟩
def sumRoles : Fin 24 ↪ Fin 36 :=
  ⟨fun r=>if r=21 then 32 else if r=22 then 33 else ⟨r.val,by omega⟩,by decide⟩
abbrev convertPositive : Routine 34 := relocate AuditPositive.routine positiveRoles
abbrev checkSum : Routine 34 := relocate AuditSum.check sumRoles
theorem convertPositive_executes (values : Option (Array Rat)) (candidate : List Bool) :
    ∃ time≤400000*((AuditPositive.inputWord values).length+1)^3,
      Executes convertPositive (file (AuditPositive.inputWord values) [] candidate []) time
        (file [] (AuditPositive.outputWord values) candidate []) := by
  obtain ⟨time,bounded,ran⟩ := AuditPositive.routine_executes values
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame AuditPositive.routine positiveRoles _ _ _ _ time _ _ _ ran
  · funext r;fin_cases r <;> simp [positiveRoles,file,inputStore]
  · intro r;fin_cases r <;> simp [positiveRoles,file,outputStore]
  · intro r outside
    have r0 : r≠0 := by intro eq;subst r;exact outside 0 rfl
    have r1 : r≠1 := by intro eq;subst r;exact outside 1 rfl
    simp [file,r0,r1]
theorem checkSum_executes (natural : Array Nat) (candidate : Nat) :
    ∃ time≤3000*(((Encoding.array Encoding.natural).encode natural).length+candidate.size+1)^3,
      Executes checkSum (file [] [] candidate.bits ((Encoding.array Encoding.natural).encode natural)) time
        (file [] [AuditSum.accepts natural.toList candidate] candidate.bits
          ((Encoding.array Encoding.natural).encode natural)) := by
  obtain ⟨time,bounded,ran⟩ := AuditSum.check_executes natural.toList candidate
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame AuditSum.check sumRoles _ _ _ _ time _ _ _ ran
  · funext r;fin_cases r <;> simp [sumRoles,file,AuditSum.file,Encoding.array,Encoding.transport]
  · intro r;fin_cases r <;> simp [sumRoles,file,AuditSum.file,Encoding.array,Encoding.transport]
  · intro r outside
    have r1 : r≠1 := by intro eq;subst r;exact outside 1 rfl
    simp [file,r1]
end Counting.StackMachine.AuditCandidate
end
section
namespace Counting.StackMachine.AuditCandidate
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
abbrev keepValues : Routine 34 := sequence (move 33 33 1 35) (pushBit 1 true)
abbrev rejectValues : Routine 34 := sequence (clear 33) (pushBit 1 false)
abbrev returnValues : Routine 34 := branchRoutine 1 keepValues rejectValues
abbrev checkValues : Routine 34 := sequence (move 33 1 33 35) (sequence checkSum returnValues)
private theorem keep_executes (candidate word : List Bool) :
    Executes keepValues (file [] [] candidate word) (6*word.length+6)
      (file [] (true::word) candidate []) := by
  have a := move_executes 33 (33:Fin 36) 1 35 (by decide) (by decide) (by decide) (file [] [] candidate word) rfl
  have as' : Function.update (Function.update (file [] [] candidate word) 1 (word++[])) 33 []=
      file [] word candidate [] := by funext r;fin_cases r <;> simp [file]
  change Executes _ _ (6*word.length+4)
    (Function.update (Function.update (file [] [] candidate word) 1 (word++[])) 33 []) at a
  rw [as'] at a
  have b := pushBit_executes (1:Fin 36) true (file [] word candidate [])
  have bs : Function.update (file [] word candidate []) 1 (true::word)=file [] (true::word) candidate [] := by
    funext r;fin_cases r <;> simp [file]
  change Executes _ _ 1 (Function.update (file [] word candidate []) 1 (true::word)) at b
  rw [bs] at b
  exact a.sequence b
private theorem reject_executes (candidate word : List Bool) :
    Executes rejectValues (file [] [] candidate word) (word.length+3) (file [] [false] candidate []) := by
  have a := clear_executes (33:Fin 36) (file [] [] candidate word)
  have as' : Function.update (file [] [] candidate word) 33 []=file [] [] candidate [] := by
    funext r;fin_cases r <;> simp [file]
  change Executes _ _ (word.length+1) _ at a
  rw [as'] at a
  have b := pushBit_executes (1:Fin 36) false (file [] [] candidate [])
  have bs : Function.update (file [] [] candidate []) 1 [false]=file [] [false] candidate [] := by
    funext r;fin_cases r <;> simp [file]
  change Executes _ _ 1 (Function.update (file [] [] candidate []) 1 [false]) at b
  rw [bs] at b
  exact a.sequence b
theorem returnValues_executes (candidate word : List Bool) (accepted : Bool) :
    ∃ time ≤ 6*word.length+7,
      Executes returnValues (file [] [accepted] candidate word) time
        (file [] (if accepted then true::word else [false]) candidate []) := by
  have popped : Function.update (file [] [accepted] candidate word) 1 []=file [] [] candidate word := by
    funext r;fin_cases r <;> simp [file]
  cases accepted
  · have ran := branch_executes_false (1:Fin 36) keepValues rejectValues
      (file [] [false] candidate word) _ [] (word.length+3) rfl
      (by rw [popped];exact reject_executes candidate word)
    exact ⟨_,by omega,ran⟩
  · have ran := branch_executes_true (1:Fin 36) keepValues rejectValues
      (file [] [true] candidate word) _ [] (6*word.length+6) rfl
      (by rw [popped];exact keep_executes candidate word)
    exact ⟨_,by omega,ran⟩
theorem checkValues_executes (natural : Array Nat) (candidate : Nat) :
    ∃ time ≤ 4000*(((Encoding.array Encoding.natural).encode natural).length+candidate.size+1)^3,
      Executes checkValues (file [] ((Encoding.array Encoding.natural).encode natural) candidate.bits []) time
        (file [] ((Encoding.optional (Encoding.array Encoding.natural)).encode
          (if AuditSum.accepts natural.toList candidate then some natural else none)) candidate.bits []) := by
  let word := (Encoding.array Encoding.natural).encode natural
  have a := move_executes 33 (1:Fin 36) 33 35 (by decide) (by decide) (by decide)
    (file [] word candidate.bits []) rfl
  have as' : Function.update (Function.update (file [] word candidate.bits []) 33 (word++[])) 1 []=
      file [] [] candidate.bits word := by funext r;fin_cases r <;> simp [file]
  change Executes _ _ (6*word.length+4)
    (Function.update (Function.update (file [] word candidate.bits []) 33 (word++[])) 1 []) at a
  rw [as'] at a
  obtain ⟨checkTime,checkBound,b⟩ := checkSum_executes natural candidate
  obtain ⟨returnTime,returnBound,c⟩ := returnValues_executes candidate.bits word (AuditSum.accepts natural.toList candidate)
  have output : (if AuditSum.accepts natural.toList candidate then true::word else [false])=
      (Encoding.optional (Encoding.array Encoding.natural)).encode
        (if AuditSum.accepts natural.toList candidate then some natural else none) := by
    split <;> rfl
  rw [output] at c
  refine ⟨_,?_,a.sequence (b.sequence c)⟩
  let size := word.length+candidate.size+1
  have linear : size ≤ size^3 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ size^3 := Nat.one_le_pow _ _ (by dsimp only [size];omega)
  have wordSize : word.length ≤ size := by dsimp only [size];omega
  change checkTime ≤ 3000*size^3 at checkBound
  change _ ≤ 4000*size^3
  omega
end Counting.StackMachine.AuditCandidate
end
section
namespace Counting.StackMachine.AuditCandidate
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def inputWord (values : Option (Array Rat)) (candidate : Nat) : List Bool :=
  Encoding.natural.encode candidate++AuditPositive.inputWord values
def result (values : Option (Array Rat)) (candidate : Nat) : Option (Array Nat) := do
  let natural←AuditPositive.result values
  if natural.toList.sum==candidate then some natural else none
def outputWord (values : Option (Array Rat)) (candidate : Nat) : List Bool :=
  (Encoding.optional (Encoding.array Encoding.natural)).encode (result values candidate)
def checkedResult (natural : Option (Array Nat)) (candidate : Nat) : Option (Array Nat) := do
  let values←natural
  if AuditSum.accepts values.toList candidate then some values else none
abbrev handle : Routine 34 := branchRoutine 1 checkValues (pushBit 1 false)
abbrev complete : Routine 34 := sequence (ofProgram (unframeProgram 33 0 32 35))
  (sequence convertPositive (sequence handle (clear 32)))
private theorem checked_conversion (values : Option (Array Rat)) (candidate : Nat) :
    checkedResult (AuditPositive.result values) candidate=result values candidate := by
  cases values with
  | none => rfl
  | some values =>
    cases converted : Executable.positiveNaturals? values with
    | none => simp [checkedResult,AuditPositive.result,result,converted]
    | some natural =>
      simp only [checkedResult,AuditPositive.result,result,bind,Option.bind_some,converted]
      rw [AuditSum.accepts_after_conversion values natural converted]
      rfl
theorem handle_executes (natural : Option (Array Nat)) (candidate : Nat) :
    ∃ time ≤ 4001*(((Encoding.optional (Encoding.array Encoding.natural)).encode natural).length+candidate.size+1)^3,
      Executes handle (file [] ((Encoding.optional (Encoding.array Encoding.natural)).encode natural) candidate.bits []) time
        (file [] ((Encoding.optional (Encoding.array Encoding.natural)).encode (checkedResult natural candidate)) candidate.bits []) := by
  cases natural with
  | none =>
    have body := pushBit_executes (1:Fin 36) false (file [] [] candidate.bits [])
    have final : Function.update (file [] [] candidate.bits []) 1 [false]=file [] [false] candidate.bits [] := by
      funext r;fin_cases r <;> simp [file]
    change Executes _ _ 1 (Function.update (file [] [] candidate.bits []) 1 [false]) at body
    rw [final] at body
    have popped : Function.update (file [] [false] candidate.bits []) 1 []=file [] [] candidate.bits [] := by
      funext r;fin_cases r <;> simp [file]
    have ran := branch_executes_false (1:Fin 36) checkValues (pushBit 1 false)
      (file [] [false] candidate.bits []) _ [] 1 rfl (by rw [popped];exact body)
    refine ⟨2,?_,ran⟩
    change 2 ≤ 4001*([false].length+candidate.size+1)^3
    have one : 1 ≤ ([false].length+candidate.size+1)^3 := Nat.one_le_pow _ _ (by simp)
    omega
  | some natural =>
    let word := (Encoding.array Encoding.natural).encode natural
    obtain ⟨time,bounded,body⟩ := checkValues_executes natural candidate
    have popped : Function.update (file [] (true::word) candidate.bits []) 1 word=file [] word candidate.bits [] := by
      funext r;fin_cases r <;> simp [file]
    have ran := branch_executes_true (1:Fin 36) checkValues (pushBit 1 false)
      (file [] (true::word) candidate.bits []) _ word time rfl (by rw [popped];exact body)
    refine ⟨1+time,?_,ran⟩
    let size := (true::word).length+candidate.size+1
    have raised : (word.length+candidate.size+1)^3 ≤ size^3 :=
      Nat.pow_le_pow_left (by dsimp only [size];simp only [List.length_cons];omega) 3
    have one : 1 ≤ size^3 := Nat.one_le_pow _ _ (by dsimp only [size];omega)
    change time ≤ 4000*(word.length+candidate.size+1)^3 at bounded
    change 1+time ≤ 4001*size^3
    omega
theorem complete_executes (values : Option (Array Rat)) (candidate : Nat) :
    ∃ time ≤ 500000*((inputWord values candidate).length+1)^3,
      Executes complete (inputStore 34 (inputWord values candidate)) time
        (outputStore 34 (outputWord values candidate)) := by
  let raw := AuditPositive.inputWord values
  let converted := AuditPositive.outputWord values
  let start := file (inputWord values candidate) [] [] []
  have a := unframe_canonical_executes 33 (0:Fin 36) 32 35 (by decide) (by decide) (by decide)
    start candidate.bits raw rfl rfl
  have as' : Function.update (Function.update start 0 raw) 32 (candidate.bits++start 32)=
      file raw [] candidate.bits [] := by funext r;fin_cases r <;> simp [start,file]
  rw [as'] at a
  obtain ⟨convertTime,convertBound,b⟩ := convertPositive_executes values candidate.bits
  obtain ⟨handleTime,handleBound,c⟩ := handle_executes (AuditPositive.result values) candidate
  rw [checked_conversion] at c
  have d := clear_executes (32:Fin 36) (file [] (outputWord values candidate) candidate.bits [])
  have ds : Function.update (file [] (outputWord values candidate) candidate.bits []) 32 []=
      outputStore 34 (outputWord values candidate) := by
    funext r;fin_cases r <;> simp [file,outputStore]
  change Executes _ _ (candidate.bits.length+1) _ at d
  rw [ds] at d
  have combined := a.sequence (b.sequence (c.sequence d))
  have first : start=inputStore 34 (inputWord values candidate) := by
    funext r;fin_cases r <;> simp [start,file,inputStore]
  rw [first] at combined
  refine ⟨_,?_,combined⟩
  have length : (inputWord values candidate).length=2*candidate.size+1+raw.length := by
    simp only [inputWord,List.length_append,Encoding.natural_length,raw]
  have convertedLength := AuditPositive.output_length values
  change converted.length ≤ raw.length+1 at convertedLength
  let size := (inputWord values candidate).length+1
  have rawBase : raw.length+1 ≤ size := by dsimp only [size];omega
  have handleBase : converted.length+candidate.size+1 ≤ size := by dsimp only [size];omega
  have convertLimit := convertBound.trans (Nat.mul_le_mul_left 400000 (Nat.pow_le_pow_left rawBase 3))
  have handleLimit := handleBound.trans (Nat.mul_le_mul_left 4001 (Nat.pow_le_pow_left handleBase 3))
  have linear : size ≤ size^3 := Nat.le_self_pow (by decide) _
  have candidateSize : candidate.size ≤ size := by dsimp only [size];omega
  have one : 1 ≤ size^3 := Nat.one_le_pow _ _ (by dsimp only [size];omega)
  simp only [Encoding.bits_length]
  change _ ≤ 500000*size^3
  omega
theorem complete_halts (values : Option (Array Rat)) (candidate : Nat) :
    ∃ time last,time ≤ 500000*((inputWord values candidate).length+1)^3 ∧
      HaltsAt complete.program (inputWord values candidate) time last ∧
      last.store 1=outputWord values candidate := by
  obtain ⟨time,bounded,last,ran,halted,stored⟩ := complete_executes values candidate
  exact ⟨time,last,bounded,⟨ran,halted⟩,by rw [stored];rfl⟩
theorem failed_candidate_rejects (vista : Executable.Vista) (candidate last anchor : Nat)
    (values : Option (Array Rat)) (failure : result values candidate=none) :
    Executable.auditSuffix? vista candidate last anchor values=none := by
  cases values with
  | none => rfl
  | some values =>
    cases converted : Executable.positiveNaturals? values with
    | none => simp [Executable.auditSuffix?,converted]
    | some natural =>
      have different : natural.sum≠candidate := by
        simpa [result,AuditPositive.result,converted] using failure
      simp [Executable.auditSuffix?,converted,different]
end Counting.StackMachine.AuditCandidate
end
section
namespace Counting.StackMachine.AuditPropagation
open Routine
set_option backward.isDefEq.respectTransparency false
abbrev completePropagation : Routine 42 := sequence preparePropagationInput
  (sequence preparePropagationRounds (sequence propagatePrepared finishPropagation))
def propagationBudget (anchor : Nat) (vista : Executable.Vista) (values : Array Nat) : Nat :=
  5000*((propagationInputWord anchor vista values).length+1)^3+
    1000*(vista.nodes.size+anchor.size+1)^3+preparedBudget anchor vista values+
    10*((Encoding.vista.encode vista).length+
      (Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom).length+
      2*vista.nodes.size+anchor.size+(propagationOutputWord anchor vista values).length+4)+3
theorem completePropagation_executes (anchor : Nat) (vista : Executable.Vista) (values : Array Nat)
    (fits : anchor ≤ vista.nodes.size) :
    ∃ time ≤ propagationBudget anchor vista values,
      Executes completePropagation (inputStore 42 (propagationInputWord anchor vista values)) time
        (outputStore 42 (propagationOutputWord anchor vista values)) := by
  obtain ⟨inputTime,inputBound,a⟩ := preparePropagationInput_executes anchor vista values
  obtain ⟨roundTime,roundBound,b⟩ := preparePropagationRounds_setup anchor vista values fits
  obtain ⟨bodyTime,bodyBound,c⟩ := propagatePrepared_executes anchor vista values fits
  obtain ⟨finishTime,finishBound,d⟩ := finishPropagation_executes anchor vista values
  have initialFile : propagationInputFile (propagationInputWord anchor vista values) [] [] [] []=
      inputStore 42 (propagationInputWord anchor vista values) := by
    funext i
    fin_cases i <;> simp [propagationInputFile,inputStore]
  rw [initialFile] at a
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence d))⟩
  dsimp only [propagationBudget]
  omega
end Counting.StackMachine.AuditPropagation
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AuditPropagation
theorem preparedBudget_polynomial (anchor : Nat) (vista : Executable.Vista) (values : Array Nat)
    (fits : anchor ≤ vista.nodes.size) :
    preparedBudget anchor vista values ≤
      100000000000000000000000000000000000000000000000000*
        ((propagationInputWord anchor vista values).length+1)^32 := by
  let L:=(propagationInputWord anchor vista values).length
  let S:=L+1
  let table:=(Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom).length
  let code:=(Encoding.vista.encode vista).length
  let zeros:=((Encoding.array Encoding.natural).encode (Array.replicate vista.nodes.size 0)).length
  let stream:=(Encoding.sequence Encoding.natural values.toList).length
  let assignedLength:=((Encoding.array Encoding.natural).encode (assigned vista anchor values)).length
  let width:=5*(assignedLength+1)^3
  have positive : 1 ≤ S := by dsimp only [S];omega
  have inputLength : L=2*anchor.size+1+(2*code+1)+
      (2*values.size.size+1)+stream := by
    simp only [L,propagationInputWord,propagationInputCodec,Encoding.product,Encoding.framed,
      List.length_append,Encoding.natural_length,Encoding.frame_length,Encoding.array,
      Encoding.transport,Encoding.list,Array.length_toList,code,stream]
    omega
  have codeBound : code ≤ S := by dsimp only [S];omega
  have streamBound : stream ≤ S := by dsimp only [S];omega
  have nodeBound : vista.nodes.size ≤ S := (Encoding.vista_nodes_le_length vista).trans codeBound
  have anchorBound : anchor ≤ S := fits.trans nodeBound
  have bitsBound : anchor.size ≤ S := (Nat.size_le.mpr Nat.lt_two_pow_self).trans anchorBound
  have tableBound : table ≤ S := by
    have split : code=(Encoding.natural.encode vista.nodes.size).length+table := by
      simp only [code,table,Encoding.vista,Encoding.transport,Encoding.product,
        Encoding.list,List.length_append,Array.length_toList]
      omega
    omega
  have zeroLength : zeros=2*vista.nodes.size.size+1+vista.nodes.size := by
    simp only [zeros,zero_array_word,List.length_append,Encoding.natural_length,List.length_replicate]
  have countBits : vista.nodes.size.size ≤ vista.nodes.size := Nat.size_le.mpr Nat.lt_two_pow_self
  have zeroBound : zeros ≤ 4*S := by omega
  have assignedBound : assignedLength ≤ 5*S := by
    have assignedSize:=assigned_encoded_length vista anchor values
    change assignedLength ≤ zeros+stream at assignedSize
    omega
  have widthBound : width ≤ 1080*S^3 := by
    have powered:=Nat.pow_le_pow_left (by omega : assignedLength+1 ≤ 6*S) 3
    dsimp only [width]
    nlinarith only [powered]
  have oneCube : 1 ≤ S^3 := Nat.one_le_pow _ _ positive
  have nextWidth : width+1 ≤ 1081*S^3 := by omega
  have square:=Nat.pow_le_pow_left nextWidth 2
  have s6 : S ≤ S^6 := Nat.le_self_pow (by decide) _
  have one6 : 1 ≤ S^6 := Nat.one_le_pow _ _ positive
  have inner : table+code+8*(width+1)^2+3*vista.nodes.size+3 ≤ 10000000*S^6 := by
    have exactSquare : (1081*S^3)^2=1168561*S^6 := by ring
    rw [exactSquare] at square
    nlinarith only [square,tableBound,codeBound,nodeBound,s6,one6]
  have powered:=Nat.pow_le_pow_left inner 5
  have initial : table+zeros+stream+anchor.size+vista.nodes.size+1 ≤ 9*S := by omega
  have initialPower:=Nat.pow_le_pow_left initial 4
  have anchorPart:=Nat.mul_le_mul nodeBound
    (Nat.add_le_add_right (Nat.mul_le_mul_left 9000 initialPower) 2)
  have innerPart:=Nat.mul_le_mul nodeBound
    (Nat.add_le_add_right (Nat.mul_le_mul_left 30000 powered) 2)
  have uniform : downUniform vista table width ≤
      S*(30000*(10000000*S^6)^5+2)+1+80*(S+1) := by
    unfold downUniform
    change vista.nodes.size*(30000*(table+code+8*(width+1)^2+3*vista.nodes.size+3)^5+2)+1+
      80*(vista.nodes.size+1) ≤ _
    omega
  have downPart:=Nat.mul_le_mul anchorBound (Nat.add_le_add_right uniform 2)
  have result : preparedBudget anchor vista values ≤
      S*(9000*(9*S)^4+2)+1+6*S+S+6*S+6*S+16+
        S*(S*(30000*(10000000*S^6)^5+2)+1+80*(S+1)+2)+1+2 := by
    unfold preparedBudget
    change vista.nodes.size*(9000*(table+zeros+stream+anchor.size+vista.nodes.size+1)^4+2)+1+
      6*vista.nodes.size+stream+6*anchor.size+6*anchor+16+
      (anchor*(downUniform vista table width+2)+1)+2 ≤ _
    omega
  have p5 : S^5 ≤ S^32 := Nat.pow_le_pow_right positive (by decide)
  have p2 : S^2 ≤ S^32 := Nat.pow_le_pow_right positive (by decide)
  have p1 : S ≤ S^32 := Nat.le_self_pow (by decide) _
  have p0 : 1 ≤ S^32 := Nat.one_le_pow _ _ positive
  change preparedBudget anchor vista values ≤ 100000000000000000000000000000000000000000000000000*S^32
  nlinarith only [result,p5,p2,p1,p0]
end Counting.StackMachine.AuditPropagation
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AuditPropagation
theorem propagationInput_length (anchor : Nat) (vista : Executable.Vista) (values : Array Nat) :
    (propagationInputWord anchor vista values).length=
      2*anchor.size+1+(2*(Encoding.vista.encode vista).length+1)+
      (2*values.size.size+1)+(Encoding.sequence Encoding.natural values.toList).length := by
  simp only [propagationInputWord,propagationInputCodec,Encoding.product,Encoding.framed,
    List.length_append,Encoding.natural_length,Encoding.frame_length,Encoding.array,
    Encoding.transport,Encoding.list,Array.length_toList]
  omega
theorem assigned_input_encoded_length (anchor : Nat) (vista : Executable.Vista) (values : Array Nat) :
    ((Encoding.array Encoding.natural).encode (assigned vista anchor values)).length ≤
      5*((propagationInputWord anchor vista values).length+1) := by
  have inputSize:=propagationInput_length anchor vista values
  have count:=Encoding.vista_nodes_le_length vista
  have bits : vista.nodes.size.size ≤ vista.nodes.size := Nat.size_le.mpr Nat.lt_two_pow_self
  have assignedSize:=assigned_encoded_length vista anchor values
  have zeroLength : ((Encoding.array Encoding.natural).encode (Array.replicate vista.nodes.size 0)).length=
      2*vista.nodes.size.size+1+vista.nodes.size := by
    simp only [zero_array_word,List.length_append,Encoding.natural_length,List.length_replicate]
  rw [zeroLength] at assignedSize
  omega
theorem propagateWeights_input_encoded_length (anchor : Nat) (vista : Executable.Vista) (values : Array Nat)
    (fits : anchor ≤ vista.nodes.size) :
    ((Encoding.array Encoding.natural).encode (Executable.propagateWeights vista anchor values)).length ≤
      1080*((propagationInputWord anchor vista values).length+1)^3 := by
  have assignedSize:=assigned_input_encoded_length anchor vista values
  have result:=Executable.propagateDown_encoded_polynomial vista (assigned vista anchor values) anchor
    (by simp [assigned,Executable.assignEntries_size]) fits
  rw [Executable.propagateWeights_eq_fold]
  change ((Encoding.array Encoding.natural).encode
    (Executable.propagateDown vista anchor (assigned vista anchor values))).length ≤ _
  have raised:=Nat.pow_le_pow_left (by omega :
    ((Encoding.array Encoding.natural).encode (assigned vista anchor values)).length+1 ≤
      6*((propagationInputWord anchor vista values).length+1)) 3
  nlinarith only [result,raised]
end Counting.StackMachine.AuditPropagation
end
section
namespace Counting.StackMachine.AuditPropagation
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
def propagationCoefficient : Nat := 1000000000000000000000000000000000000000000000000000
theorem propagationBudget_polynomial (anchor : Nat) (vista : Executable.Vista) (values : Array Nat)
    (fits : anchor ≤ vista.nodes.size) :
    propagationBudget anchor vista values ≤
      propagationCoefficient*((propagationInputWord anchor vista values).length+1)^32 := by
  let S := (propagationInputWord anchor vista values).length+1
  let table := Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom
  have positive : 1 ≤ S := by dsimp only [S];omega
  have inputLength := propagationInput_length anchor vista values
  have codeBound : (Encoding.vista.encode vista).length ≤ S := by dsimp only [S];omega
  have nodeBound : vista.nodes.size ≤ S := (Encoding.vista_nodes_le_length vista).trans codeBound
  have bitsBound : anchor.size ≤ S := by dsimp only [S];omega
  have tableBound : table.length ≤ S := by
    have split : (Encoding.vista.encode vista).length=
        (Encoding.natural.encode vista.nodes.size).length+table.length := by
      simp only [table,Encoding.vista,Encoding.transport,Encoding.product,Encoding.list,
        List.length_append,Array.length_toList]
      omega
    omega
  have cube : S ≤ S^3 := Nat.le_self_pow (by decide) _
  have oneCube : 1 ≤ S^3 := Nat.one_le_pow _ _ positive
  have rounds : 1000*(vista.nodes.size+anchor.size+1)^3 ≤ 27000*S^3 := by
    have power := Nat.pow_le_pow_left (by omega : vista.nodes.size+anchor.size+1 ≤ 3*S) 3
    nlinarith only [power]
  have outputBound := propagateWeights_input_encoded_length anchor vista values fits
  change (propagationOutputWord anchor vista values).length ≤ 1080*S^3 at outputBound
  have cleanup : 10*((Encoding.vista.encode vista).length+table.length+2*vista.nodes.size+
      anchor.size+(propagationOutputWord anchor vista values).length+4) ≤ 10890*S^3 := by omega
  have prepared := preparedBudget_polynomial anchor vista values fits
  change preparedBudget anchor vista values ≤
    100000000000000000000000000000000000000000000000000*S^32 at prepared
  have raised : S^3 ≤ S^32 := Nat.pow_le_pow_right positive (by decide)
  have one32 : 1 ≤ S^32 := Nat.one_le_pow _ _ positive
  change propagationBudget anchor vista values ≤ propagationCoefficient*S^32
  dsimp only [propagationBudget]
  change 5000*S^3+1000*(vista.nodes.size+anchor.size+1)^3+preparedBudget anchor vista values+
    10*((Encoding.vista.encode vista).length+table.length+2*vista.nodes.size+
      anchor.size+(propagationOutputWord anchor vista values).length+4)+3 ≤ propagationCoefficient*S^32
  change _ ≤ 1000000000000000000000000000000000000000000000000000*S^32
  omega
theorem completePropagation_polynomial (anchor : Nat) (vista : Executable.Vista) (values : Array Nat)
    (fits : anchor ≤ vista.nodes.size) :
    ∃ time ≤ propagationCoefficient*((propagationInputWord anchor vista values).length+1)^32,
      Routine.Executes completePropagation (inputStore 42 (propagationInputWord anchor vista values)) time
        (outputStore 42 (propagationOutputWord anchor vista values)) := by
  obtain ⟨time,bounded,executed⟩ := completePropagation_executes anchor vista values fits
  exact ⟨time,bounded.trans (propagationBudget_polynomial anchor vista values fits),executed⟩
theorem completePropagation_halts (anchor : Nat) (vista : Executable.Vista) (values : Array Nat)
    (fits : anchor ≤ vista.nodes.size) :
    ∃ time last,time ≤ propagationCoefficient*((propagationInputWord anchor vista values).length+1)^32 ∧
      HaltsAt completePropagation.program (propagationInputWord anchor vista values) time last ∧
      last.store 1=propagationOutputWord anchor vista values := by
  obtain ⟨time,bounded,last,ran,halted,stored⟩ := completePropagation_polynomial anchor vista values fits
  exact ⟨time,last,bounded,⟨ran,halted⟩,by rw [stored];rfl⟩
end Counting.StackMachine.AuditPropagation
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def demandMetadata : List (Fin 32):=[0,3,24]
def demandItem : Routine 30:=sequence demandHeader
  (sequence (ofProgram (unframeProgram 29 20 24 4))
    (sequence (ofProgram (FieldAccess.skipProgram 30 19))
      (sequence (clear 2) (sequence demandEdgePrefix
        (sequence (clearRegisters demandMetadata) (pushBit 18 true))))))
def demandItemStore (store : Store 30) (node : Executable.Node) (target old total value : Nat)
    (suffix : List Bool) : Store 30:=
  Function.update (Function.update (Function.update store 20 suffix)
    26 (total+demandEdges node.level target old value node.incoming).bits) 18 (true::store 18)
theorem node_demand_fields_size (node : Executable.Node) :
    ((Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode node.incoming).length+
      node.level.size+(DagValidation.parentCode node).size ≤ (Encoding.node.encode node).length:=by
  rw [Encoding.node_length,Encoding.list_length]
  simp only [Encoding.product,List.length_append,Encoding.natural_length]
  unfold Encoding.nodeBits DagValidation.parentCode
  omega
theorem demandItem_executes (store : Store 30) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 32,r.val<17 → r≠1 → store r=[])
    (e19 : store 19=[]) (e24 : store 24=[]) (e27 : store 27=[]) (e28 : store 28=[]) (e29 : store 29=[])
    (e30 : store 30=[]) (e31 : store 31=[])
    (nodes : List Executable.Node) (index : Fin nodes.length)
    (nodeSuffix : List Bool) (nodeInput : store 17=Encoding.sequence Encoding.node nodes++nodeSuffix)
    (counter : (store 18).length=index.val)
    (target old total value : Nat) (level : store 22=target.bits) (source : store 25=old.bits)
    (accumulator : store 26=total.bits)
    (suffix : List Bool) (input : store 20=Encoding.natural.encode value++suffix) :
    ∃ time ≤ 720000*((store 17).length+(store 20).length+total.size+target.size+old.size+1)^7,
      Executes demandItem store time (demandItemStore store nodes[index] target old total value suffix):=by
  obtain ⟨headerTime,headerBound,headerRun⟩:=demandHeader_executes store accepted tail status work e19
    nodes index nodeSuffix nodeInput counter
  let node:=nodes[index]
  let parsed:=demandHeaderStore store node
  have parsing:=unframe_canonical_executes 29 20 24 4 (by decide) (by decide) (by decide)
    parsed value.bits suffix (by simp [parsed,demandHeaderStore,input,Encoding.natural])
    (by simp [parsed,demandHeaderStore,work])
  have outputEmpty : parsed 24=[]:=by simp [parsed,demandHeaderStore,e24]
  rw [outputEmpty,List.append_nil] at parsing
  let ready:=Function.update (Function.update parsed 20 suffix) 24 value.bits
  let incoming:=(Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode node.incoming
  have skipping:=FieldAccess.skip_executes 30 19 ready
  have skipInput : ready 19=Encoding.frame node.degree.bits++incoming:=by
    simp [ready,parsed,demandHeaderStore,DagValidation.nodeSuffix,incoming,Encoding.natural]
  rw [skipInput,FieldAccess.skipRest_frame,FieldAccess.skipCost_frame] at skipping
  let skipped:=Function.update ready 19 incoming
  have clearingParent:=clear_executes (2:Fin 32) skipped
  have parentValue : skipped 2=(DagValidation.parentCode node).bits:=by
    simp [skipped,ready,parsed,demandHeaderStore]
  rw [parentValue] at clearingParent
  let prepared:=Function.update skipped 2 []
  have preparedWork (r : Fin 32) (lo : 4 ≤ r.val) (hi : r.val<17) : prepared r=[]:=by
    have n0 : r≠0:=by intro same;subst r;norm_num at lo
    have n1 : r≠1:=by intro same;subst r;norm_num at lo
    have n2 : r≠2:=by intro same;subst r;norm_num at lo
    have n3 : r≠3:=by intro same;subst r;norm_num at lo
    have n19 : r≠19:=by intro same;subst r;norm_num at hi
    have n20 : r≠20:=by intro same;subst r;norm_num at hi
    have n24 : r≠24:=by intro same;subst r;norm_num at hi
    simp [prepared,skipped,ready,parsed,demandHeaderStore,n0,n2,n3,n19,n20,n24,work r hi n1]
  obtain ⟨edgeTime,edgeBound,edgeRun⟩:=demandEdgePrefix_executes prepared accepted tail
    (by simp [prepared,skipped,ready,parsed,demandHeaderStore,status]) node.level target old value total
    (by simp [prepared,skipped,ready,parsed,demandHeaderStore])
    (by simp [prepared,skipped,ready,parsed,demandHeaderStore,level])
    (by simp [prepared,skipped,ready,parsed,demandHeaderStore,source])
    (by simp [prepared,skipped,ready])
    (by simp [prepared,skipped,ready,parsed,demandHeaderStore,accumulator]) preparedWork
    (by simp [prepared]) (by simp [prepared,skipped,ready,parsed,demandHeaderStore,e27])
    (by simp [prepared,skipped,ready,parsed,demandHeaderStore,e28])
    (by simp [prepared,skipped,ready,parsed,demandHeaderStore,e29])
    (by simp [prepared,skipped,ready,parsed,demandHeaderStore,e30])
    (by simp [prepared,skipped,ready,parsed,demandHeaderStore,e31]) node.incoming []
    (by simp [prepared,skipped,incoming])
  let summed:=demandEdgePrefixStore prepared node.level target old value total node.incoming []
  have metadata:=node_demand_fields_size node
  have degreeSize:=DagValidation.nodeSuffix_length_le node
  have degreeBound : node.degree.size ≤ (Encoding.node.encode node).length:=by
    change (Encoding.natural.encode node.degree++incoming).length ≤ _ at degreeSize
    simp only [List.length_append,Encoding.natural_length] at degreeSize
    omega
  have codePositive : 0<(Encoding.node.encode node).length:=by
    rw [Encoding.node_length];unfold Encoding.nodeBits;omega
  have cleanupBound (r : Fin 32) (member : r∈demandMetadata) :
      (summed r).length ≤ (Encoding.node.encode node).length+value.size:=by
    simp only [demandMetadata,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl
    · change node.level.bits.length ≤ _;rw [Encoding.bits_length];omega
    · change [node.leader].length ≤ _;simp only [List.length_cons,List.length_nil];omega
    · change value.bits.length ≤ _;rw [Encoding.bits_length];omega
  obtain ⟨clearTime,clearBound,clearing⟩:=DagValidation.clear_selected_executes demandMetadata summed
    ((Encoding.node.encode node).length+value.size) cleanupBound
  let cleaned:=clearedStore demandMetadata summed
  have pushing:=pushBit_executes (18:Fin 32) true cleaned
  have indexValue : cleaned 18=store 18:=by
    simp [cleaned,clearedStore,demandMetadata,summed,demandEdgePrefixStore,prepared,skipped,ready,parsed,demandHeaderStore]
  rw [indexValue] at pushing
  have final : Function.update cleaned 18 (true::store 18)=demandItemStore store node target old total value suffix:=by
    funext r
    fin_cases r <;> simp [cleaned,clearedStore,demandMetadata,summed,demandEdgePrefixStore,prepared,skipped,
      ready,parsed,demandHeaderStore,demandItemStore,work,e19,e24]
  rw [final] at pushing
  have entryLength:=DagValidation.node_sequence_member_le nodes node (List.getElem_mem index.isLt)
  have nodeLength : (Encoding.node.encode node).length ≤ (store 17).length:=by rw [nodeInput,List.length_append];omega
  have valueLength : value.size ≤ (store 20).length:=by rw [input,List.length_append,Encoding.natural_length];omega
  let S:=(store 17).length+(store 20).length+total.size+target.size+old.size+1
  have headerLimit : headerTime ≤ 7000*S^4:=by
    apply headerBound.trans
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [S];omega) 4)
  have edgeLimit : edgeTime ≤ 700000*S^7:=by
    apply edgeBound.trans
    apply Nat.mul_le_mul_left _
    apply Nat.pow_le_pow_left
    change incoming.length+node.level.size+target.size+old.size+value.size+total.size+1 ≤ S
    dsimp only [S,incoming];omega
  have positive : 1 ≤ S:=by dsimp only [S];omega
  have fourth : S^4 ≤ S^7:=Nat.pow_le_pow_right positive (by decide)
  have linear : S ≤ S^7:=Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^7:=Nat.one_le_pow _ _ positive
  change clearTime ≤ 3*((Encoding.node.encode node).length+value.size+2) at clearBound
  refine ⟨_,?_,headerRun.sequence (parsing.sequence (skipping.sequence
    (clearingParent.sequence (edgeRun.sequence (clearing.sequence pushing)))))⟩
  simp only [Encoding.bits_length]
  change _ ≤ 720000*S^7
  dsimp only [S] at headerLimit edgeLimit fourth linear one ⊢
  omega
end Counting.StackMachine.RealizabilityCheck
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RealizabilityCheck
def demandRangeSum (nodes : List Executable.Node) (target old : Nat) : Nat → List Nat → Nat
  | _,[]=>0
  | start,value::values=>demandEdges (nodes[start]?.getD default).level target old value
      (nodes[start]?.getD default).incoming+demandRangeSum nodes target old (start+1) values
theorem demandNode_total_size (node : Executable.Node) (target old total value : Nat)
    (sorted : Executable.countsSorted node.incoming=true) :
    (total+demandEdges node.level target old value node.incoming).size ≤
      total.size+value.size+(Encoding.node.encode node).length+1:=by
  rw [demandEdges_node node target old value sorted]
  have sum:=nat_add_size_le total (value*Executable.countFrom node old)
  have product:=NaturalCall.product_bits_length value.bits (Executable.countFrom node old).bits
  simp only [Encoding.value_bits,Encoding.bits_length] at product
  have count:=Encoding.redBits_le_node node old
  rw [←Encoding.node_length] at count
  by_cases selected : node.level=target
  · rw [if_pos selected];omega
  · rw [if_neg selected,Nat.add_zero];omega
theorem demandRangeSum_eq_map_range (nodes : List Executable.Node) (target old start : Nat)
    (values : List Nat) : demandRangeSum nodes target old start values=
      ((List.range values.length).map (fun offset=>
        demandEdges (nodes[start+offset]?.getD default).level target old (values[offset]?.getD 0)
          (nodes[start+offset]?.getD default).incoming)).sum:=by
  induction values generalizing start with
  | nil=>simp [demandRangeSum]
  | cons value values ih=>
    rw [demandRangeSum,ih]
    simp only [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,List.sum_cons,
      Nat.add_zero,List.getElem?_cons_zero,Option.getD_some]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro offset _
    simp only [Function.comp_apply,List.getElem?_cons_succ]
    rw [show start+1+offset=start+(offset+1) by omega]
theorem demandRangeSum_vista (vista : Executable.Vista) (weights : Array Nat) (r old : Nat)
    (length : weights.size=vista.nodes.size)
    (sorted : ∀ i,i<vista.nodes.size → Executable.countsSorted (vista.node i).incoming=true) :
    demandRangeSum vista.nodes.toList (r+1) old 0 weights.toList=
      RealizabilityVerifier.demand vista weights r old:=by
  rw [demandRangeSum_eq_map_range,RealizabilityVerifier.demand_scan]
  simp only [Array.length_toList,length,Nat.zero_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro index member
  have nodeInside : index<vista.nodes.size:=List.mem_range.mp member
  have weightInside : index<weights.size:=by omega
  have nodeList : index<vista.nodes.toList.length:=by simpa only [Array.length_toList] using nodeInside
  have weightList : index<weights.toList.length:=by simpa only [Array.length_toList] using weightInside
  simp only [List.getElem?_eq_getElem nodeList,List.getElem?_eq_getElem weightList,
    Option.getD_some,Array.getElem_toList]
  have nodeAt : vista.node index=vista.nodes[index]:=by
    simp only [Executable.Vista.node,Array.getElem?_eq_getElem nodeInside,Option.getD_some]
  rw [demandEdges_node _ _ _ _ (by simpa only [nodeAt] using sorted index nodeInside)]
  simp only [nodeAt,RealizabilityVerifier.weight,Array.getElem?_eq_getElem weightInside,Option.getD_some]
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
attribute [local irreducible] demandItem
def demandLoopStore (store : Store 30) (nodes : List Executable.Node) (target old start total : Nat)
    (values : List Nat) (suffix : List Bool) : Store 30:=
  Function.update (Function.update (Function.update (Function.update store 23 []) 20 suffix)
    26 (total+demandRangeSum nodes target old start values).bits)
      18 (List.replicate values.length true++store 18)
theorem demandLoop_executes (store : Store 30) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 32,r.val<17 → r≠1 → store r=[])
    (e19 : store 19=[]) (e24 : store 24=[]) (e27 : store 27=[]) (e28 : store 28=[]) (e29 : store 29=[]) (e30 : store 30=[]) (e31 : store 31=[])
    (nodes : List Executable.Node) (sorted : ∀ node∈nodes, Executable.countsSorted node.incoming=true) (start : Nat) (values : List Nat) (inside : start+values.length ≤ nodes.length)
    (nodeSuffix : List Bool) (nodeInput : store 17=Encoding.sequence Encoding.node nodes++nodeSuffix)
    (indexCounter : (store 18).length=start)
    (target old total : Nat) (level : store 22=target.bits) (parent : store 25=old.bits)
    (accumulator : store 26=total.bits)
    (suffix : List Bool) (input : store 20=Encoding.sequence Encoding.natural values++suffix)
    (bits : List Bool) (counter : store 23=bits) (countEq : bits.length=values.length) :
    ∃ time ≤ values.length*(720000*((store 17).length+(store 20).length+total.size+
        target.size+old.size+1+values.length*(store 17).length)^7+2)+1,
      Executes (forEach 23 demandItem) store time (demandLoopStore store nodes target old start total values suffix):=by
  induction values generalizing store start total bits with
  | nil=>
    have emptyBits : bits=[]:=List.length_eq_zero_iff.mp countEq
    have empty : store 23=[]:=counter.trans emptyBits
    have source : store 20=suffix:=by simpa only [Encoding.sequence,List.nil_append] using input
    obtain ⟨ran,halted⟩:=repeat_empty (23:Fin 32) demandItem store empty
    have final : demandLoopStore store nodes target old start total [] suffix=store:=by
      funext r
      by_cases r18 : r=18 <;> by_cases r20 : r=20 <;> by_cases r26 : r=26 <;>
        by_cases r23 : r=23 <;>
        simp [demandLoopStore,demandRangeSum,r18,r20,r26,r23,empty,source,accumulator]
    exact ⟨1,by simp,⟨1,store⟩,ran,halted,final.symm⟩
  | cons value values ih=>
    cases bits with
    | nil=>simp at countEq
    | cons bit bits=>
      have indexBound : start<nodes.length:=by simp only [List.length_cons] at inside;omega
      let index : Fin nodes.length:=⟨start,indexBound⟩
      let consumed:=Function.update store 23 bits
      let remaining:=Encoding.sequence Encoding.natural values++suffix
      have consumedWork (r : Fin 32) (small : r.val<17) (different : r≠1) : consumed r=[]:=by
        have n23 : r≠23:=by intro same;subst r;norm_num at small
        simp [consumed,n23,work r small different]
      have headInput : consumed 20=Encoding.natural.encode value++remaining:=by
        simpa only [consumed,Function.update_of_ne (by decide : (20:Fin 32)≠23),
          Encoding.sequence,List.append_assoc] using input
      obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalt,bodyStore⟩:=demandItem_executes consumed accepted tail
        (by simp [consumed,status]) consumedWork (by simp [consumed,e19])
        (by simp [consumed,e24]) (by simp [consumed,e27]) (by simp [consumed,e28]) (by simp [consumed,e29]) (by simp [consumed,e30]) (by simp [consumed,e31]) nodes index nodeSuffix
        (by simp [consumed,nodeInput]) (by simp [consumed,index,indexCounter]) target old total value
        (by simp [consumed,level]) (by simp [consumed,parent]) (by simp [consumed,accumulator]) remaining headInput
      let middle:=demandItemStore consumed nodes[index] target old total value remaining
      let nextTotal:=total+demandEdges nodes[index].level target old value nodes[index].incoming
      have middleWork (r : Fin 32) (small : r.val<17) (different : r≠1) : middle r=[]:=by
        have n18 : r≠18:=by intro same;subst r;norm_num at small
        have n20 : r≠20:=by intro same;subst r;norm_num at small
        have n26 : r≠26:=by intro same;subst r;norm_num at small
        simp [middle,demandItemStore,n18,n20,n26,consumedWork r small different]
      have sourceSame : middle 17=store 17:=by simp [middle,demandItemStore,consumed]
      obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalt,tailStore⟩:=ih middle
        (by simp [middle,demandItemStore,consumed,status]) middleWork
        (by simp [middle,demandItemStore,consumed,e19]) (by simp [middle,demandItemStore,consumed,e24])
        (by simp [middle,demandItemStore,consumed,e27]) (by simp [middle,demandItemStore,consumed,e28])
        (by simp [middle,demandItemStore,consumed,e29]) (by simp [middle,demandItemStore,consumed,e30])
        (by simp [middle,demandItemStore,consumed,e31]) (start+1) (by simp only [List.length_cons] at inside;omega)
        (sourceSame.trans nodeInput) (by simp [middle,demandItemStore,consumed,indexCounter])
        nextTotal (by simp [middle,demandItemStore,consumed,level])
        (by simp [middle,demandItemStore,consumed,parent]) (by simp [middle,demandItemStore,nextTotal])
        (by simp [middle,demandItemStore,remaining]) bits
        (by simp [middle,demandItemStore,consumed]) (by simpa using countEq)
      have firstRun:=repeat_iteration (23:Fin 32) demandItem store bit bits counter bodyTime finishBody bodyRun bodyHalt
      have selected : nodes[index]=nodes[start]?.getD default:=by simp [index,indexBound]
      have final : demandLoopStore middle nodes target old (start+1) nextTotal values suffix=
          demandLoopStore store nodes target old start total (value::values) suffix:=by
        funext r
        by_cases r18 : r=18 <;> by_cases r20 : r=20 <;> by_cases r26 : r=26 <;> by_cases r23 : r=23 <;>
          simp [demandLoopStore,demandRangeSum,middle,demandItemStore,consumed,nextTotal,selected,
            r18,r20,r26,r23,Nat.add_assoc,List.replicate_succ',List.append_assoc]
      refine ⟨bodyTime+2+tailTime,?_,finishTail,?_,tailHalt,tailStore.trans final⟩
      · have nodeSame : consumed 17=store 17:=by simp [consumed]
        have weightSame : consumed 20=store 20:=by simp [consumed]
        rw [nodeSame,weightSame] at bodyBound
        rw [sourceSame] at tailBound
        have nodeLength : (Encoding.node.encode nodes[index]).length ≤ (store 17).length:=by
          have member:=DagValidation.node_sequence_member_le nodes nodes[index] (List.getElem_mem index.isLt)
          rw [nodeInput,List.length_append]
          omega
        have sourceSize : (middle 20).length+nextTotal.size ≤ (store 20).length+total.size+(store 17).length:=by
          have sizeBound:=demandNode_total_size nodes[index] target old total value (sorted nodes[index] (List.getElem_mem index.isLt))
          rw [input]
          simp only [middle,demandItemStore,Function.update_of_ne (by decide : (20:Fin 32)≠18),
            Function.update_of_ne (by decide : (20:Fin 32)≠26),Function.update_self]
          simp only [remaining,Encoding.sequence,List.length_append,Encoding.natural_length]
          dsimp only [nextTotal]
          omega
        let base:=(store 17).length+(store 20).length+total.size+target.size+old.size+1+
          (value::values).length*(store 17).length
        have bodyLimit : bodyTime ≤ 720000*base^7:=by
          apply bodyBound.trans
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [base];omega) 7)
        have tailLimit : tailTime ≤ values.length*(720000*base^7+2)+1:=by
          apply tailBound.trans
          have totalSize : (store 17).length+(middle 20).length+nextTotal.size+target.size+old.size+1+
              values.length*(store 17).length ≤ base:=by
            dsimp only [base]
            simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
            omega
          exact Nat.add_le_add_right (Nat.mul_le_mul_left _
            (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left totalSize 7)) 2)) 1
        change bodyTime+2+tailTime ≤ (value::values).length*(720000*base^7+2)+1
        simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
        omega
      · rw [Machine.run_add,firstRun,Option.bind_some,bodyStore]
        exact tailRun
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
attribute [local irreducible] demandItem
def demandNodeHeaderRoles : FullListWorkspace 15:=⟨![17,1,0,2,23,3,8,9,4,10,11,5,6,7,12,13,14],by decide⟩
def demandWeightHeaderRoles : FullListWorkspace 15:=⟨![20,1,0,2,29,3,8,9,4,10,11,5,6,7,12,13,14],by decide⟩
def demandPrefix : Routine 30:=sequence (readListHeader 15 demandNodeHeaderRoles)
  (sequence (readListHeader 15 demandWeightHeaderRoles)
    (sequence (clear 29) (sequence (forEach 23 demandItem) (clear 18))))
def demandPrefixStore (store : Store 30) (nodes : List Executable.Node) (values : List Nat)
    (target old total : Nat) (nodeSuffix weightSuffix : List Bool) : Store 30:=
  Function.update (Function.update (Function.update store
    17 (Encoding.sequence Encoding.node nodes++nodeSuffix)) 20 weightSuffix)
    26 (total+demandRangeSum nodes target old 0 values).bits
theorem demandPrefix_executes (store : Store 30) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 32,r.val<17 → r≠1 → store r=[])
    (e18 : store 18=[]) (e19 : store 19=[]) (e23 : store 23=[]) (e24 : store 24=[]) (e27 : store 27=[]) (e28 : store 28=[]) (e29 : store 29=[]) (e30 : store 30=[]) (e31 : store 31=[])
    (nodes : List Executable.Node) (sorted : ∀ node∈nodes, Executable.countsSorted node.incoming=true)
    (values : List Nat) (length : values.length=nodes.length)
    (nodeSuffix weightSuffix : List Bool)
    (nodeInput : store 17=(Encoding.list Encoding.node).encode nodes++nodeSuffix)
    (weightInput : store 20=(Encoding.list Encoding.natural).encode values++weightSuffix)
    (target old total : Nat) (level : store 22=target.bits) (parent : store 25=old.bits) (accumulator : store 26=total.bits) :
    ∃ time ≤ 93000000*((store 17).length+(store 20).length+total.size+target.size+old.size+1)^15,
      Executes demandPrefix store time (demandPrefixStore store nodes values target old total nodeSuffix weightSuffix):=by
  have nodePositive (node : Executable.Node) : 0<(Encoding.node.encode node).length:=by
    rw [Encoding.node_length];unfold Encoding.nodeBits;omega
  have countPositive (value : Nat) : 0<(Encoding.natural.encode value).length:=by simp only [Encoding.natural_length];omega
  have nodeWork (i : Fin 17) (member : i∈({2,3,4,5,8,11,12,13,14,15,16}:Finset (Fin 17))) :
      store (demandNodeHeaderRoles i)=[]:=by
    fin_cases i
    all_goals simp only [Finset.mem_insert,Finset.mem_singleton] at member
    all_goals first | contradiction | simp [demandNodeHeaderRoles,work,e23]
  obtain ⟨nodeTime,nodeBound,nodeRead⟩:=readListHeader_canonical 15 demandNodeHeaderRoles store accepted tail
    status nodeWork Encoding.node nodePositive nodes nodeSuffix nodeInput
  let nodeReady:=Function.update (Function.update store 17 (Encoding.sequence Encoding.node nodes++nodeSuffix))
    23 (List.replicate nodes.length true)
  have weightWork (i : Fin 17) (member : i∈({2,3,4,5,8,11,12,13,14,15,16}:Finset (Fin 17))) :
      nodeReady (demandWeightHeaderRoles i)=[]:=by
    fin_cases i
    all_goals simp only [Finset.mem_insert,Finset.mem_singleton] at member
    all_goals first | contradiction | simp [nodeReady,demandWeightHeaderRoles,work,e29]
  obtain ⟨weightTime,weightBound,weightRead⟩:=readListHeader_canonical 15 demandWeightHeaderRoles nodeReady accepted tail
    (by simp [demandWeightHeaderRoles,nodeReady,status]) weightWork Encoding.natural countPositive values weightSuffix
    (by simp [demandWeightHeaderRoles,nodeReady,weightInput])
  let bothReady:=Function.update (Function.update nodeReady 20 (Encoding.sequence Encoding.natural values++weightSuffix))
    29 (List.replicate values.length true)
  have clearing:=clear_executes (29:Fin 32) bothReady
  have countAt : bothReady 29=List.replicate values.length true:=by simp [bothReady]
  rw [countAt,List.length_replicate] at clearing
  let ready:=Function.update bothReady 29 []
  have readyWork (r : Fin 32) (small : r.val<17) (different : r≠1) : ready r=[]:=by
    have n17 : r≠17:=by intro same;subst r;norm_num at small
    have n20 : r≠20:=by intro same;subst r;norm_num at small
    have n23 : r≠23:=by intro same;subst r;norm_num at small
    have n29 : r≠29:=by intro same;subst r;norm_num at small
    simp [ready,bothReady,nodeReady,n17,n20,n23,n29,work r small different]
  obtain ⟨loopTime,loopBound,loopRun⟩:=demandLoop_executes ready accepted tail
    (by simp [ready,bothReady,nodeReady,status]) readyWork
    (by simp [ready,bothReady,nodeReady,e19]) (by simp [ready,bothReady,nodeReady,e24])
    (by simp [ready,bothReady,nodeReady,e27]) (by simp [ready,bothReady,nodeReady,e28]) (by simp [ready])
    (by simp [ready,bothReady,nodeReady,e30]) (by simp [ready,bothReady,nodeReady,e31])
    nodes sorted 0 values (by omega) nodeSuffix (by simp [ready,bothReady,nodeReady])
    (by simp [ready,bothReady,nodeReady,e18]) target old total
    (by simp [ready,bothReady,nodeReady,level]) (by simp [ready,bothReady,nodeReady,parent])
    (by simp [ready,bothReady,nodeReady,accumulator])
    weightSuffix (by simp [ready,bothReady]) (List.replicate nodes.length true)
    (by simp [ready,bothReady,nodeReady]) (by simp [length])
  let scanned:=demandLoopStore ready nodes target old 0 total values weightSuffix
  have clearIndex:=clear_executes (18:Fin 32) scanned
  have indexAt : scanned 18=List.replicate values.length true:=by
    simp [scanned,demandLoopStore,ready,bothReady,nodeReady,e18]
  rw [indexAt,List.length_replicate] at clearIndex
  have final : Function.update scanned 18 []=demandPrefixStore store nodes values target old total nodeSuffix weightSuffix:=by
    funext r
    fin_cases r <;> simp [scanned,demandLoopStore,ready,bothReady,nodeReady,demandPrefixStore,e18,e23,e29]
  rw [final] at clearIndex
  have nodeShorter : (ready 17).length≤(store 17).length:=by
    rw [nodeInput]
    change (Encoding.sequence Encoding.node nodes++nodeSuffix).length≤
      ((Encoding.natural.encode nodes.length++Encoding.sequence Encoding.node nodes)++nodeSuffix).length
    simp only [List.length_append];omega
  have weightShorter : (ready 20).length≤(store 20).length:=by
    rw [weightInput]
    change (Encoding.sequence Encoding.natural values++weightSuffix).length≤
      ((Encoding.natural.encode values.length++Encoding.sequence Encoding.natural values)++weightSuffix).length
    simp only [List.length_append];omega
  have countBound : values.length≤(store 17).length:=by
    have count:=DagValidation.node_sequence_count_le nodes
    rw [nodeInput]
    change values.length≤((Encoding.natural.encode nodes.length++Encoding.sequence Encoding.node nodes)++nodeSuffix).length
    simp only [List.length_append];omega
  let S:=(store 17).length+(store 20).length+total.size+target.size+old.size+1
  have positive : 1≤ S:=by dsimp only [S];omega
  have countS : values.length≤ S:=by dsimp only [S];omega
  have readNode : nodeTime≤1820*S^3:=by apply nodeBound.trans;gcongr;change (store 17).length+1≤ S;dsimp only [S];omega
  have readWeight : weightTime≤1820*S^3:=by apply weightBound.trans;gcongr;change (store 20).length+1≤ S;dsimp only [S];omega
  have inputS : (ready 17).length+(ready 20).length+total.size+target.size+old.size+1≤ S:=by dsimp only [S];omega
  have sourceS : (ready 17).length ≤ S:=by dsimp only [S];omega
  have extra : values.length*(ready 17).length ≤ S^2:=by
    simpa only [pow_two] using Nat.mul_le_mul countS sourceS
  have linearSquare : S ≤ S^2:=Nat.le_self_pow (by decide) _
  have augmented : (ready 17).length+(ready 20).length+total.size+target.size+old.size+1+
      values.length*(ready 17).length ≤ 2*S^2:=by omega
  have loopLimit : loopTime ≤ 92160000*S^15+2*S+1:=by
    have bound : loopTime ≤ S*(720000*(2*S^2)^7+2)+1:=by
      apply loopBound.trans
      exact Nat.add_le_add_right (Nat.mul_le_mul countS
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left augmented 7)) 2)) 1
    have expansion (x : Nat) : x*(720000*(2*x^2)^7+2)+1=92160000*x^15+2*x+1:=by ring
    exact expansion S ▸ bound
  have cube : S^3 ≤ S^15:=Nat.pow_le_pow_right positive (by decide)
  have linear : S ≤ S^15:=Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^15:=Nat.one_le_pow _ _ positive
  exact ⟨_,by change _≤93000000*S^15;omega,
    nodeRead.sequence (weightRead.sequence (clearing.sequence (loopRun.sequence clearIndex)))⟩
end Counting.StackMachine.RealizabilityCheck
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RealizabilityCheck
theorem supplyRangeSum_size (nodes : List Executable.Node) (target old start total : Nat)
    (values : List Nat) (inside : start+values.length ≤ nodes.length) (B : Nat)
    (bounded : ∀ node∈nodes,(Encoding.node.encode node).length ≤ B) :
    (total+supplyRangeSum nodes target old start values).size ≤
      total.size+(Encoding.sequence Encoding.natural values).length+values.length*B:=by
  induction values generalizing start total with
  | nil=>simp [supplyRangeSum,Encoding.sequence]
  | cons value values ih=>
    have indexBound : start<nodes.length:=by simp only [List.length_cons] at inside;omega
    let node:=nodes[start]
    have selected : nodes[start]?.getD default=node:=by simp [node,indexBound]
    have degreeBound : node.degree.size ≤ B:=by
      have fields:=node_supply_fields_size node
      have code:=bounded node (List.getElem_mem indexBound)
      omega
    let nextTotal:=total+supplyContribution node target old value
    have nextSize:=supply_total_size node target old total value
    have tailBound:=ih (start+1) nextTotal (by simp only [List.length_cons] at inside;omega)
    simp only [supplyRangeSum,selected,←Nat.add_assoc]
    change (nextTotal+supplyRangeSum nodes target old (start+1) values).size ≤ _
    simp only [Encoding.sequence,List.length_append,Encoding.natural_length,List.length_cons,Nat.add_mul,Nat.one_mul]
    dsimp only [nextTotal] at tailBound ⊢
    omega
theorem demandRangeSum_size (nodes : List Executable.Node) (target old start total : Nat)
    (values : List Nat) (inside : start+values.length ≤ nodes.length) (B : Nat)
    (bounded : ∀ node∈nodes,(Encoding.node.encode node).length ≤ B)
    (sorted : ∀ node∈nodes,Executable.countsSorted node.incoming=true) :
    (total+demandRangeSum nodes target old start values).size ≤
      total.size+(Encoding.sequence Encoding.natural values).length+values.length*B:=by
  induction values generalizing start total with
  | nil=>simp [demandRangeSum,Encoding.sequence]
  | cons value values ih=>
    have indexBound : start<nodes.length:=by simp only [List.length_cons] at inside;omega
    let node:=nodes[start]
    have selected : nodes[start]?.getD default=node:=by simp [node,indexBound]
    have member : node∈nodes:=List.getElem_mem indexBound
    have code:=bounded node member
    let nextTotal:=total+demandEdges node.level target old value node.incoming
    have nextSize:=demandNode_total_size node target old total value (sorted node member)
    have tailBound:=ih (start+1) nextTotal (by simp only [List.length_cons] at inside;omega)
    simp only [demandRangeSum,selected,←Nat.add_assoc]
    change (nextTotal+demandRangeSum nodes target old (start+1) values).size ≤ _
    simp only [Encoding.sequence,List.length_append,Encoding.natural_length,List.length_cons,Nat.add_mul,Nat.one_mul]
    dsimp only [nextTotal] at tailBound ⊢
    omega
theorem levelRangeSum_size (nodes : List Executable.Node) (target start total : Nat)
    (values : List Nat) :
    (total+levelRangeSum nodes target start values).size ≤
      total.size+(Encoding.sequence Encoding.natural values).length:=by
  induction values generalizing start total with
  | nil=>simp [levelRangeSum,Encoding.sequence]
  | cons value values ih=>
    let node:=nodes[start]?.getD default
    let nextTotal:=total+levelContribution node target value
    have nextSize:=level_total_size node target total value
    have tailBound:=ih (start+1) nextTotal
    simp only [levelRangeSum,←Nat.add_assoc]
    change (nextTotal+levelRangeSum nodes target (start+1) values).size ≤ _
    simp only [Encoding.sequence,List.length_append,Encoding.natural_length]
    dsimp only [nextTotal] at tailBound ⊢
    omega
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
def reachSeenRoles : Fin 7 ↪ Fin 14:=⟨![1,3,6,8,9,10,11],by decide⟩
def reachArcRoles : Fin 7 ↪ Fin 14:=⟨![0,4,7,8,9,10,11],by decide⟩
def reachItem : Routine 12:=sequence (bitLookup 7 reachSeenRoles)
  (sequence (bitLookup 7 reachArcRoles)
    (sequence (BooleanFold.single .conjunction 6 7)
      (sequence (BooleanFold.single .disjunction 7 5)
        (sequence (pushBit 3 true) (ofProgram (ListPrograms.copyProgram 11 2 4 12))))))
def reachContribution (store : Store 12) : Bool:=
  RealizabilityVerifier.BitGraph.bitAt (store 1) (store 3).length &&
    RealizabilityVerifier.BitGraph.bitAt (store 0) (store 4).length
def reachItemStore (store : Store 12) (value : Bool) (tail : List Bool) : Store 12:=
  Function.update (Function.update (Function.update store 5 ((value || reachContribution store)::tail))
    3 (true::store 3)) 4 (store 2++store 4)
theorem reachItem_executes (store : Store 12) (value : Bool) (tail : List Bool)
    (accumulated : store 5=value::tail)
    (e6 : store 6=[]) (e7 : store 7=[])
    (e9 : store 9=[]) (e10 : store 10=[]) (e11 : store 11=[]) (e12 : store 12=[]) :
    ∃ time ≤ 60*((store 0).length+(store 1).length+(store 2).length+
        (store 3).length+(store 4).length+1),
      Executes reachItem store time (reachItemStore store value tail):=by
  let seen:=RealizabilityVerifier.BitGraph.bitAt (store 1) (store 3).length
  let arc:=RealizabilityVerifier.BitGraph.bitAt (store 0) (store 4).length
  obtain ⟨seenTime,seenBound,seenRun⟩:=bitLookup_executes 7 reachSeenRoles store e9 e10 e11
  change seenTime ≤ 6*(store 1).length+7*(store 3).length+16 at seenBound
  change Executes (bitLookup 7 reachSeenRoles) store seenTime (Function.update store 6 (seen::store 6)) at seenRun
  rw [e6] at seenRun
  let withSeen:=Function.update store 6 [seen]
  obtain ⟨arcTime,arcBound,arcRun⟩:=bitLookup_executes 7 reachArcRoles withSeen
    (by simp [withSeen,reachArcRoles,e9]) (by simp [withSeen,reachArcRoles,e10])
    (by simp [withSeen,reachArcRoles,e11])
  change arcTime ≤ 6*(withSeen 0).length+7*(withSeen 4).length+16 at arcBound
  have at0 : withSeen 0=store 0:=by simp [withSeen]
  have at4 : withSeen 4=store 4:=by simp [withSeen]
  rw [at0,at4] at arcBound
  change Executes (bitLookup 7 reachArcRoles) withSeen arcTime
    (Function.update withSeen 7 (RealizabilityVerifier.BitGraph.bitAt (withSeen 0) (withSeen 4).length::withSeen 7)) at arcRun
  have arcStore : Function.update withSeen 7
      (RealizabilityVerifier.BitGraph.bitAt (withSeen 0) (withSeen 4).length::withSeen 7)=
        Function.update withSeen 7 [arc]:=by simp [withSeen,arc,e7]
  rw [arcStore] at arcRun
  let read:=Function.update withSeen 7 [arc]
  have andRun:=BooleanFold.single_executes .conjunction (6:Fin 14) 7 (by decide) read seen arc [] []
    (by simp [read,withSeen]) (by simp [read])
  let joined:=BooleanFold.updated 6 7 read [] (arc && seen) []
  have orRun:=BooleanFold.single_executes .disjunction (7:Fin 14) 5 (by decide) joined (arc&&seen) value [] tail
    (by simp [joined,BooleanFold.updated])
    (by simp [joined,BooleanFold.updated,read,withSeen,accumulated])
  let folded:=BooleanFold.updated 7 5 joined [] (value || (arc&&seen)) tail
  have increment:=pushBit_executes (3:Fin 14) true folded
  have oldIndex : folded 3=store 3:=by simp [folded,joined,BooleanFold.updated,read,withSeen]
  rw [oldIndex] at increment
  let indexed:=Function.update folded 3 (true::store 3)
  have copy:=copy_executes 11 2 4 12 (by decide) (by decide) (by decide) indexed
    (by simp [indexed,folded,joined,BooleanFold.updated,read,withSeen,e12])
  have width : indexed 2=store 2:=by simp [indexed,folded,joined,BooleanFold.updated,read,withSeen]
  have index : indexed 4=store 4:=by simp [indexed,folded,joined,BooleanFold.updated,read,withSeen]
  rw [width,index] at copy
  have final : Function.update indexed 4 (store 2++store 4)=reachItemStore store value tail:=by
    funext r
    fin_cases r <;> simp [indexed,folded,joined,BooleanFold.updated,read,withSeen,
      reachItemStore,reachContribution,seen,arc,Bool.and_comm,e6,e7]
  rw [final] at copy
  exact ⟨_,by omega,seenRun.sequence (arcRun.sequence (andRun.sequence (orRun.sequence (increment.sequence copy))))⟩
end Counting.StackMachine.RealizabilityCheck
end


