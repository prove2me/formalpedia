-- Prove2me | Definitions.hex_a6.hex_c6.Def_ADDN_A01_042
-- name    : ADDN_A01_042
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:23:17.063533+00:00
-- url     : https://prove2.me/theorems/a6c643df-1e16-5b9e-a925-11669112f459
-- title:
--   ADDN library part A01_042
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackLexFlags`, `Counting.StackLexPair`, `Counting.StackLexNatural`, `Counting.StackLexReadPair`, `Counting.StackBranchNonempty`, `Counting.StackLexShort`, `Counting.StackRealizabilityInputComponents`, `Counting.StackRealizabilityInputSplit`, `Counting.StackRealizabilityInputValidate`, `Counting.StackRealizabilityInputNodes`, `Counting.StackRealizabilityInputCount`, `Counting.StackRealizabilityDepthPrepare`, `Counting.StackRealizabilityInitialHeader`, `Counting.StackRealizabilityOne`, `Counting.StackRealizabilityRoundGuards`, `Counting.StackRealizabilityMassFlags`, `Counting.StackRealizabilityPointNumeric`, `Counting.RealizabilityActiveReachability`, `Counting.RealizabilityBitGraph`, `Counting.StackRealizabilityMaskFields`, `Counting.StackRealizabilityMaskItem`, `Counting.StackRealizabilityMaskLoop`, `Counting.StackRealizabilityMaskTable`, `Counting.RealizabilityCompactGraph`, `Counting.StackCompareLengthEquality`, `Counting.StackRealizabilityStatusOutput`, `Counting.HistoryRelabel` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_P02_03`, `Definitions.Def_ADDN_P03_01`, `Definitions.Def_ADDN_Q01_02`, `Definitions.Def_ADDN_Q01_03`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_ca.hex_be.Def_ADDN_P02_03
import Definitions.hex_3f.hex_37.Def_ADDN_P03_01
import Definitions.hex_21.hex_c2.Def_ADDN_Q01_02
import Definitions.hex_f1.hex_41.Def_ADDN_Q01_03

section
namespace Counting.StackMachine.Lexicographic
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def keepAnswer : Routine 6 := sequence (clear 4) (clear 5)
def replaceAnswer : Routine 6 := sequence (clear 3)
  (sequence (move 5 5 3 6) (sequence (clear 2) (pushBit 2 false)))
def firstDifference : Routine 6 := branchRoutine 4 (clear 5) replaceAnswer
def settle : Routine 6 := branchRead 2 firstDifference keepAnswer
def settleCost (unresolved equal : Bool) : Nat := if unresolved then (if equal then 6 else 22) else 8
def settled (store : Store 6) (unresolved answer equal lessEqual : Bool) : Store 6 :=
  Function.update (Function.update (Function.update (Function.update store 2 [unresolved && equal])
    3 [if unresolved && !equal then lessEqual else answer]) 4 []) 5 []
private theorem replaceAnswer_executes (store : Store 6) (answer lessEqual : Bool)
    (openAt : store 2=[true]) (answerAt : store 3=[answer]) (lessAt : store 5=[lessEqual])
    (empty : store 6=[]) :
    Executes replaceAnswer store 18
      (Function.update (Function.update (Function.update store 3 [lessEqual]) 5 []) 2 [false]) := by
  have erase := clear_executes (3:Fin 8) store
  rw [answerAt,List.length_singleton] at erase
  let erased := Function.update store 3 []
  have moving := move_executes 5 (5:Fin 8) 3 6 (by decide) (by decide) (by decide) erased
    (by simp [erased,empty])
  have operand : erased 5=[lessEqual] := by simp [erased,lessAt]
  have output : erased 3=[] := by simp [erased]
  rw [operand,output,List.append_nil,List.length_singleton] at moving
  let moved := Function.update (Function.update erased 3 [lessEqual]) 5 []
  have close := clear_executes (2:Fin 8) moved
  have stillOpen : moved 2=[true] := by simp [moved,erased,openAt]
  rw [stillOpen,List.length_singleton] at close
  let closed := Function.update moved 2 []
  have mark := pushBit_executes (2:Fin 8) false closed
  have closedAt : closed 2=[] := by simp [closed]
  rw [closedAt] at mark
  have final : Function.update closed 2 [false]=
      Function.update (Function.update (Function.update store 3 [lessEqual]) 5 []) 2 [false] := by
    simp only [closed,moved,erased,Function.update_idem]
  rw [final] at mark
  exact erase.sequence (moving.sequence (close.sequence mark))
theorem settle_executes (store : Store 6) (unresolved answer equal lessEqual : Bool)
    (openAt : store 2=[unresolved]) (answerAt : store 3=[answer])
    (equalAt : store 4=[equal]) (lessAt : store 5=[lessEqual]) (empty : store 6=[]) :
    Executes settle store (settleCost unresolved equal) (settled store unresolved answer equal lessEqual) := by
  cases unresolved with
  | false =>
    have eraseEqual := clear_executes (4:Fin 8) store
    rw [equalAt,List.length_singleton] at eraseEqual
    let first := Function.update store 4 []
    have eraseLess := clear_executes (5:Fin 8) first
    have lastAt : first 5=[lessEqual] := by simp [first,lessAt]
    rw [lastAt,List.length_singleton] at eraseLess
    have final : Function.update first 5 []=settled store false answer equal lessEqual := by
      funext r
      by_cases r2 : r=2 <;> by_cases r3 : r=3 <;> by_cases r4 : r=4 <;> by_cases r5 : r=5 <;>
        simp [settled,first,r2,r3,r4,r5,openAt,answerAt]
    rw [final] at eraseLess
    exact branchRead_executes (2:Fin 8) firstDifference keepAnswer false [] store _ 5 openAt
      (eraseEqual.sequence eraseLess)
  | true =>
    cases equal with
    | true =>
      let consumed := Function.update store 4 []
      have erase := clear_executes (5:Fin 8) consumed
      have less : consumed 5=[lessEqual] := by simp [consumed,lessAt]
      rw [less,List.length_singleton] at erase
      have final : Function.update consumed 5 []=settled store true answer true lessEqual := by
        funext r
        by_cases r2 : r=2 <;> by_cases r3 : r=3 <;> by_cases r4 : r=4 <;> by_cases r5 : r=5 <;>
          simp [settled,consumed,r2,r3,r4,r5,openAt,answerAt]
      rw [final] at erase
      have chosen := branch_executes_true (4:Fin 8) (clear 5) replaceAnswer store _ [] 2 equalAt erase
      exact branchRead_executes (2:Fin 8) firstDifference keepAnswer true [] store _ 3 openAt chosen
    | false =>
      let consumed := Function.update store 4 []
      have replace := replaceAnswer_executes consumed answer lessEqual
        (by simp [consumed,openAt]) (by simp [consumed,answerAt])
        (by simp [consumed,lessAt]) (by simp [consumed,empty])
      have final : Function.update (Function.update (Function.update consumed 3 [lessEqual]) 5 []) 2 [false]=
          settled store true answer false lessEqual := by
        funext r
        by_cases r2 : r=2 <;> by_cases r3 : r=3 <;> by_cases r4 : r=4 <;> by_cases r5 : r=5 <;>
          simp [settled,consumed,r2,r3,r4,r5]
      rw [final] at replace
      have chosen := branch_executes_false (4:Fin 8) (clear 5) replaceAnswer store _ [] 18 equalAt replace
      exact branchRead_executes (2:Fin 8) firstDifference keepAnswer true [] store _ 19 openAt chosen
theorem settleCost_le (unresolved equal : Bool) : settleCost unresolved equal ≤ 22 := by
  cases unresolved <;> cases equal <;> decide
end Counting.StackMachine.Lexicographic
end
section
namespace Counting.StackMachine.Lexicographic
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def comparisonRoles : Fin 6 ↪ Fin 10 := ⟨![0,1,5,7,8,9],by decide⟩
def settleRoles : Fin 8 ↪ Fin 10 :=
  ⟨fun r=>⟨r.val,by omega⟩,by intro a b equal;exact Fin.ext (congrArg (fun r : Fin 10=>r.val) equal)⟩
def pair : Routine 8 := sequence (Binary.preservingComparison 4 comparisonRoles)
  (sequence (ofProgram (Compare.equalityProgram 8 0 1 4)) (relocate settle settleRoles))
def pairCost (left right : List Bool) (unresolved : Bool) : Nat :=
  Binary.preservingCompareCost left right+Compare.equalityCost left right+
    settleCost unresolved (decide (left=right))+2
def pairResult (store : Store 8) (left right : List Bool) (unresolved answer : Bool) : Store 8 :=
  Function.update (Function.update (Function.update (Function.update store 0 []) 1 [])
    2 [unresolved && decide (left=right)])
    3 [if unresolved && !(decide (left=right)) then Binary.compareBits true left right else answer]
theorem pair_executes (store : Store 8) (unresolved answer : Bool)
    (openAt : store 2=[unresolved]) (answerAt : store 3=[answer])
    (empty : ∀ r : Fin 10,4 ≤ r.val → store r=[]) :
    Executes pair store (pairCost (store 0) (store 1) unresolved)
      (pairResult store (store 0) (store 1) unresolved answer) := by
  let left := store 0
  let right := store 1
  let leFlag := Binary.compareBits true left right
  let eqFlag := decide (left=right)
  have comparison := Binary.preservingComparison_executes 4 comparisonRoles store
    (empty 7 (by decide)) (empty 8 (by decide)) (empty 9 (by decide))
  have flagEmpty : store (comparisonRoles 2)=[] := empty 5 (by decide)
  rw [flagEmpty] at comparison
  let compared := Function.update store 5 [leFlag]
  change Executes (Binary.preservingComparison 4 comparisonRoles) store
    (Binary.preservingCompareCost left right) compared at comparison
  have equality := Compare.equality_executes 8 (0:Fin 10) 1 4 (by decide) (by decide) (by decide) compared
  have leftAt : compared 0=left := by simp [compared,left]
  have rightAt : compared 1=right := by simp [compared,right]
  have equalEmpty : compared 4=[] := by simp [compared,empty]
  rw [leftAt,rightAt,equalEmpty] at equality
  let equalized := Function.update (Function.update (Function.update compared 0 []) 1 []) 4 [eqFlag]
  let localStore : Store 6 := equalized ∘ settleRoles
  have settling := settle_executes localStore unresolved answer eqFlag leFlag
    (by simp [localStore,settleRoles,equalized,compared,openAt])
    (by simp [localStore,settleRoles,equalized,compared,answerAt])
    (by simp [localStore,settleRoles,equalized])
    (by simp [localStore,settleRoles,equalized,compared])
    (by simp [localStore,settleRoles,equalized,compared,empty])
  have relocated : Executes (relocate settle settleRoles) equalized
      (settleCost unresolved eqFlag) (pairResult store left right unresolved answer) := by
    apply relocate_executes_frame settle settleRoles equalized _ localStore
      (settled localStore unresolved answer eqFlag leFlag) _ rfl _ _ settling
    · intro r
      fin_cases r <;> simp [settleRoles,settled,localStore,equalized,compared,pairResult,eqFlag,leFlag,empty]
    · intro r outside
      have n0 : r≠0 := fun equal=>outside 0 (by simpa [settleRoles] using equal.symm)
      have n1 : r≠1 := fun equal=>outside 1 (by simpa [settleRoles] using equal.symm)
      have n2 : r≠2 := fun equal=>outside 2 (by simpa [settleRoles] using equal.symm)
      have n3 : r≠3 := fun equal=>outside 3 (by simpa [settleRoles] using equal.symm)
      have n4 : r≠4 := fun equal=>outside 4 (by simpa [settleRoles] using equal.symm)
      have n5 : r≠5 := fun equal=>outside 5 (by simpa [settleRoles] using equal.symm)
      simp [pairResult,equalized,compared,n0,n1,n2,n3,n4,n5]
  convert comparison.sequence (equality.sequence relocated) using 1 <;>
    first | rfl | (dsimp only [pairCost,eqFlag,left,right];omega)
theorem pairCost_le (left right : List Bool) (unresolved : Bool) :
    pairCost left right unresolved ≤ 8*(left.length+right.length)+38 := by
  have first := Binary.preservingCompareCost_le left right
  have second := Compare.equalityCost_le left right
  have third := settleCost_le unresolved (decide (left=right))
  unfold pairCost
  omega
end Counting.StackMachine.Lexicographic
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Lexicographic
open Routine
theorem compareBits_natural (left right : Nat) :
    Binary.compareBits true left.bits right.bits=decide (left≤ right) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Binary.compareBits_le,Encoding.value_bits,decide_eq_true_eq]
theorem bits_equal_natural (left right : Nat) :
    decide (left.bits=right.bits)=decide (left=right) := by
  simp only [Encoding.bits_injective.eq_iff]
def naturalPairResult (store : Store 8) (left right : Nat) (unresolved answer : Bool) : Store 8 :=
  Function.update (Function.update (Function.update (Function.update store 0 []) 1 [])
    2 [unresolved && decide (left=right)])
    3 [if unresolved && !(decide (left=right)) then decide (left≤ right) else answer]
theorem pair_naturals (store : Store 8) (left right : Nat) (unresolved answer : Bool)
    (leftAt : store 0=left.bits) (rightAt : store 1=right.bits)
    (openAt : store 2=[unresolved]) (answerAt : store 3=[answer])
    (empty : ∀ r : Fin 10,4≤ r.val → store r=[]) :
    Executes pair store (pairCost left.bits right.bits unresolved)
      (naturalPairResult store left right unresolved answer) := by
  have run := pair_executes store unresolved answer openAt answerAt empty
  simpa only [leftAt,rightAt,pairResult,compareBits_natural,bits_equal_natural,naturalPairResult] using run
end Counting.StackMachine.Lexicographic
end
section
namespace Counting.StackMachine.Lexicographic
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def pairRoles : Fin 10 ↪ Fin 16 :=
  ⟨fun r=>⟨r.val,by omega⟩,by intro a b equal;exact Fin.ext (congrArg (fun r : Fin 16=>r.val) equal)⟩
def readPair : Routine 14 := sequence (ofProgram (unframeProgram 13 10 0 12))
  (sequence (ofProgram (unframeProgram 13 11 1 12)) (relocate pair pairRoles))
def readPairCost (left right : Nat) (unresolved : Bool) : Nat :=
  5*left.bits.length+5*right.bits.length+pairCost left.bits right.bits unresolved+6
def readPairResult (store : Store 14) (left right : Nat) (leftRest rightRest : List Bool)
    (unresolved answer : Bool) : Store 14 :=
  Function.update (Function.update (Function.update (Function.update store 10 leftRest) 11 rightRest)
    2 [unresolved && decide (left=right)])
    3 [if unresolved && !(decide (left=right)) then decide (left≤ right) else answer]
theorem readPair_executes (store : Store 14) (left right : Nat) (leftRest rightRest : List Bool)
    (unresolved answer : Bool)
    (leftAt : store 10=Encoding.natural.encode left++leftRest)
    (rightAt : store 11=Encoding.natural.encode right++rightRest)
    (openAt : store 2=[unresolved]) (answerAt : store 3=[answer])
    (empty : ∀ r : Fin 16,r=0 ∨ r=1 ∨ (4≤ r.val ∧ r.val≤9) ∨ r=12 → store r=[]) :
    Executes readPair store (readPairCost left right unresolved)
      (readPairResult store left right leftRest rightRest unresolved answer) := by
  have first := unframe_canonical_executes 13 (10:Fin 16) 0 12 (by decide) (by decide) (by decide)
    store left.bits leftRest leftAt (empty 12 (by simp))
  rw [empty 0 (by simp),List.append_nil] at first
  let firstRead := Function.update (Function.update store 10 leftRest) 0 left.bits
  have second := unframe_canonical_executes 13 (11:Fin 16) 1 12 (by decide) (by decide) (by decide)
    firstRead right.bits rightRest (by simp [firstRead,rightAt,Encoding.natural])
    (by simp [firstRead,empty])
  have secondEmpty : firstRead 1=[] := by simp [firstRead,empty]
  rw [secondEmpty,List.append_nil] at second
  let bothRead := Function.update (Function.update firstRead 11 rightRest) 1 right.bits
  let localStore : Store 8 := bothRead ∘ pairRoles
  have comparison := pair_naturals localStore left right unresolved answer
    (by simp [localStore,pairRoles,bothRead,firstRead])
    (by simp [localStore,pairRoles,bothRead])
    (by simp [localStore,pairRoles,bothRead,firstRead,openAt])
    (by simp [localStore,pairRoles,bothRead,firstRead,answerAt]) (by
      intro r lower
      fin_cases r <;> simp_all [localStore,pairRoles,bothRead,firstRead])
  have mapped : Executes (relocate pair pairRoles) bothRead
      (pairCost left.bits right.bits unresolved)
      (readPairResult store left right leftRest rightRest unresolved answer) := by
    apply relocate_executes_frame pair pairRoles bothRead _ localStore
      (naturalPairResult localStore left right unresolved answer) _ rfl _ _ comparison
    · intro r
      fin_cases r <;> simp [pairRoles,readPairResult,naturalPairResult,localStore,bothRead,firstRead,empty]
    · intro r outside
      have n0 : r≠0 := fun same=>outside 0 (by simpa [pairRoles] using same.symm)
      have n1 : r≠1 := fun same=>outside 1 (by simpa [pairRoles] using same.symm)
      have n2 : r≠2 := fun same=>outside 2 (by simpa [pairRoles] using same.symm)
      have n3 : r≠3 := fun same=>outside 3 (by simpa [pairRoles] using same.symm)
      by_cases r10 : r=10 <;> by_cases r11 : r=11 <;>
        simp [readPairResult,bothRead,firstRead,n0,n1,n2,n3,r10,r11]
  convert first.sequence (second.sequence mapped) using 1 <;>
    first | rfl | (dsimp only [readPairCost];omega)
theorem readPairCost_le (left right : Nat) (unresolved : Bool) :
    readPairCost left right unresolved≤13*(left.bits.length+right.bits.length)+44 := by
  have pairBound := pairCost_le left.bits right.bits unresolved
  unfold readPairCost
  omega
end Counting.StackMachine.Lexicographic
end
section
namespace Counting.StackMachine.Routine
set_option backward.isDefEq.respectTransparency false
def nonemptyYesControl {registers : Nat} (yes no : Routine registers) (control : Control yes.program) :
    Fin (yes.states+no.states+6) := ⟨4+control.val,by have:=control.isLt;change control.val<yes.states+1 at this;omega⟩
def nonemptyNoControl {registers : Nat} (yes no : Routine registers) (control : Control no.program) :
    Fin (yes.states+no.states+6) := ⟨yes.states+5+control.val,by have:=control.isLt;change control.val<no.states+1 at this;omega⟩
def branchNonempty {registers : Nat} (source : Fin (registers+2)) (yes no : Routine registers) : Routine registers where
  states:=yes.states+no.states+5
  code control:=
    if control.val=0 then .pop source (nonemptyNoControl yes no 0) ⟨1,by omega⟩ ⟨2,by omega⟩
    else if control.val=1 then .push source false ⟨3,by omega⟩
    else if control.val=2 then .push source true ⟨3,by omega⟩
    else if control.val=3 then .jump (nonemptyYesControl yes no 0)
    else if inside : control.val<yes.states+5 then
      (yes.code ⟨control.val-4,by omega⟩).relabel (nonemptyYesControl yes no)
    else (no.code ⟨control.val-(yes.states+5),by have:=control.isLt;omega⟩).relabel (nonemptyNoControl yes no)
def nonemptyYesConfig {registers : Nat} (source : Fin (registers+2)) (yes no : Routine registers)
    (config : Config yes.program) : Config (branchNonempty source yes no).program :=
  ⟨nonemptyYesControl yes no config.control,config.store⟩
def nonemptyNoConfig {registers : Nat} (source : Fin (registers+2)) (yes no : Routine registers)
    (config : Config no.program) : Config (branchNonempty source yes no).program :=
  ⟨nonemptyNoControl yes no config.control,config.store⟩
theorem nonempty_yes_code {registers : Nat} (source : Fin (registers+2)) (yes no : Routine registers)
    (control : Control yes.program) :
    (branchNonempty source yes no).code (nonemptyYesControl yes no control)=
      (yes.code control).relabel (nonemptyYesControl yes no) := by
  have inside : 4+control.val<yes.states+5 := by have:=control.isLt;change control.val<yes.states+1 at this;omega
  simp only [branchNonempty,nonemptyYesControl,show ¬4+control.val=0 by omega,
    show ¬4+control.val=1 by omega,show ¬4+control.val=2 by omega,
    show ¬4+control.val=3 by omega,if_false,dif_pos inside,Nat.add_sub_cancel_left]
theorem nonempty_no_code {registers : Nat} (source : Fin (registers+2)) (yes no : Routine registers)
    (control : Control no.program) :
    (branchNonempty source yes no).code (nonemptyNoControl yes no control)=
      (no.code control).relabel (nonemptyNoControl yes no) := by
  simp only [branchNonempty,nonemptyNoControl,show ¬yes.states+5+control.val=0 by omega,
    show ¬yes.states+5+control.val=1 by omega,show ¬yes.states+5+control.val=2 by omega,
    show ¬yes.states+5+control.val=3 by omega,if_false,
    dif_neg (show ¬yes.states+5+control.val<yes.states+5 by omega),Nat.add_sub_cancel_left]
theorem nonempty_yes_step {registers : Nat} (source : Fin (registers+2)) (yes no : Routine registers)
    (config : Config yes.program) :
    step (branchNonempty source yes no).program (nonemptyYesConfig source yes no config)=
      (step yes.program config).map (nonemptyYesConfig source yes no) := by
  unfold step
  dsimp only [nonemptyYesConfig,program]
  rw [nonempty_yes_code]
  cases instruction:yes.code config.control <;>
    simp only [Instruction.relabel,nonemptyYesConfig,Option.map_none,Option.map_some]
  try rfl
  split <;> simp only [Option.map_some,nonemptyYesConfig]
  split <;> rfl
theorem nonempty_no_step {registers : Nat} (source : Fin (registers+2)) (yes no : Routine registers)
    (config : Config no.program) :
    step (branchNonempty source yes no).program (nonemptyNoConfig source yes no config)=
      (step no.program config).map (nonemptyNoConfig source yes no) := by
  unfold step
  dsimp only [nonemptyNoConfig,program]
  rw [nonempty_no_code]
  cases instruction:no.code config.control <;>
    simp only [Instruction.relabel,nonemptyNoConfig,Option.map_none,Option.map_some]
  try rfl
  split <;> simp only [Option.map_some,nonemptyNoConfig]
  split <;> rfl
theorem branchNonempty_empty {registers : Nat} (source : Fin (registers+2)) (yes no : Routine registers)
    (store result : Store registers) (time : Nat) (empty : store source=[])
    (executed : Executes no store time result) :
    Executes (branchNonempty source yes no) store (1+time) result := by
  obtain ⟨finish,ran,halted,output⟩:=executed
  have first : Machine.run (step (branchNonempty source yes no).program) 1 ⟨0,store⟩=
      some (nonemptyNoConfig source yes no ⟨0,store⟩) := by
    simp [Machine.run,step,branchNonempty,empty,nonemptyNoConfig]
  have simulation:=Machine.run_simulation _ _ _
    (fun config=>(nonempty_no_step source yes no config).symm) time (⟨0,store⟩ : Config no.program)
  refine ⟨nonemptyNoConfig source yes no finish,?_,?_,output⟩
  · rw [Machine.run_add,first,Option.bind_some,←simulation,ran]
    rfl
  · rw [nonempty_no_step,halted]
    rfl
theorem branchNonempty_cons {registers : Nat} (source : Fin (registers+2)) (yes no : Routine registers)
    (store result : Store registers) (bit : Bool) (tail : List Bool) (time : Nat)
    (nonempty : store source=bit::tail) (executed : Executes yes store time result) :
    Executes (branchNonempty source yes no) store (time+3) result := by
  obtain ⟨finish,ran,halted,output⟩:=executed
  have restore : Function.update (Function.update store source tail) source (bit::tail)=store := by
    rw [Function.update_idem,←nonempty,Function.update_eq_self]
  have first : Machine.run (step (branchNonempty source yes no).program) 3 ⟨0,store⟩=
      some (nonemptyYesConfig source yes no ⟨0,store⟩) := by
    cases bit <;> simp [Machine.run,step,branchNonempty,nonempty,nonemptyYesConfig,restore]
  have simulation:=Machine.run_simulation _ _ _
    (fun config=>(nonempty_yes_step source yes no config).symm) time (⟨0,store⟩ : Config yes.program)
  refine ⟨nonemptyYesConfig source yes no finish,?_,?_,output⟩
  · rw [show time+3=3+time by omega,Machine.run_add,first,Option.bind_some,←simulation,ran]
    rfl
  · rw [nonempty_yes_step,halted]
    rfl
end Counting.StackMachine.Routine
end
section
namespace Counting.StackMachine.Lexicographic
open Routine
set_option backward.isDefEq.respectTransparency false
def rejectUnresolved : Routine 14 := sequence (clear 3)
  (sequence (pushBit 3 false) (sequence (clear 2) (pushBit 2 false)))
def shortRight : Routine 14 := sequence (branchRead 2 rejectUnresolved (skip 14)) (clear 10)
def shortResult (store : Store 14) (unresolved answer : Bool) : Store 14 :=
  Function.update (Function.update (Function.update store 2 [false]) 3 [if unresolved then false else answer]) 10 []
private theorem rejectUnresolved_executes (store : Store 14) (answer : Bool)
    (openAt : store 2=[true]) (answerAt : store 3=[answer]) :
    Executes rejectUnresolved store 9 (Function.update (Function.update store 3 [false]) 2 [false]) := by
  have first := clear_executes (3:Fin 16) store
  rw [answerAt,List.length_singleton] at first
  let s1 := Function.update store 3 []
  have second := pushBit_executes (3:Fin 16) false s1
  have empty : s1 3=[] := by simp [s1]
  rw [empty] at second
  let s2 := Function.update s1 3 [false]
  have third := clear_executes (2:Fin 16) s2
  have opened : s2 2=[true] := by simp [s2,s1,openAt]
  rw [opened,List.length_singleton] at third
  let s3 := Function.update s2 2 []
  have fourth := pushBit_executes (2:Fin 16) false s3
  have erased : s3 2=[] := by simp [s3]
  rw [erased] at fourth
  simpa only [rejectUnresolved,s3,s2,s1,Function.update_idem] using first.sequence (second.sequence (third.sequence fourth))
theorem shortRight_executes (store : Store 14) (unresolved answer : Bool)
    (openAt : store 2=[unresolved]) (answerAt : store 3=[answer]) :
    Executes shortRight store ((store 10).length+(if unresolved then 14 else 5))
      (shortResult store unresolved answer) := by
  cases unresolved with
  | false =>
    have selected := branchRead_executes (2:Fin 16) rejectUnresolved (skip 14) false []
      store store 0 openAt (skip_executes store)
    have erase := clear_executes (10:Fin 16) store
    have final : Function.update store 10 []=shortResult store false answer := by
      simp [shortResult,←openAt,←answerAt]
    rw [final] at erase
    convert selected.sequence erase using 1 <;> first | rfl | (simp;omega)
  | true =>
    have selected := branchRead_executes (2:Fin 16) rejectUnresolved (skip 14) true [] store _ 9 openAt
      (rejectUnresolved_executes store answer openAt answerAt)
    let s1 := Function.update (Function.update store 3 [false]) 2 [false]
    have erase := clear_executes (10:Fin 16) s1
    have stream : s1 10=store 10 := by simp [s1]
    rw [stream] at erase
    have final : Function.update s1 10 []=shortResult store true answer := by
      funext r
      fin_cases r <;> simp [s1,shortResult]
    rw [final] at erase
    convert selected.sequence erase using 1 <;> first | rfl | (simp;omega)
end Counting.StackMachine.Lexicographic
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def componentRoles : Fin 17 ↪ Fin 100 :=
  ⟨![70,85,71,0,1,2,3,4,5,6,7,8,9,10,11,12,13],by decide⟩
def readComponent {α : Type} {codec : Encoding.Codec α}
    (parser : VerifiedParser 15 0 1 2 α codec) (target : Fin 100) : Routine 98 :=
  sequence (mapRegisters componentRoles parser.routine)
    (ofProgram (ListPrograms.reverseProgram 98 71 target))
theorem readComponent_executes {α : Type} {codec : Encoding.Codec α}
    (parser : VerifiedParser 15 0 1 2 α codec) (target : Fin 100)
    (targetSource : target≠70) (targetTemporary : target≠71)
    (store : Store 98) (value : α) (suffix : List Bool)
    (accepted : Bool) (tail : List Bool)
    (input : store 70=codec.encode value++suffix) (status : store 85=accepted::tail)
    (temporary : store 71=[]) (output : store target=[])
    (work : ∀i:Fin 17,i≠0 → i≠1 → i≠2 → store (componentRoles i)=[]) :
    ∃ time ≤ Complexity.polynomial parser.coefficient parser.exponent (store 70).length+
        2*(codec.encode value).length+2,
      Executes (readComponent parser target) store time
        (Function.update (Function.update store 70 suffix) target (codec.encode value)) := by
  let relocated := parser.relabel componentRoles
  have empty (r : Fin 100) (member : r∈relocated.work) : store r=[] := by
    change r∈parser.work.map componentRoles at member
    obtain ⟨i,inWork,rfl⟩ := Finset.mem_map.mp member
    obtain ⟨a,b,c⟩ := parser.separate i inWork
    exact work i a b c
  obtain ⟨time,bound,parsing⟩ := relocated.executes store accepted tail status empty
  change time ≤ Complexity.polynomial parser.coefficient parser.exponent (store 70).length at bound
  change Executes (mapRegisters componentRoles parser.routine) store time
    (parseStore (70:Fin 100) 85 71 store accepted tail (parser.effect (store 70))) at parsing
  rw [input,parser.roundtrip] at parsing
  let parsed := Function.update (Function.update store 70 suffix) 71 (codec.encode value).reverse
  have parsedStore : parseStore (70:Fin 100) 85 71 store accepted tail
      ⟨suffix,codec.encode value,true⟩=parsed := by
    funext r
    by_cases a:r=70 <;> by_cases b:r=85 <;> by_cases c:r=71 <;>
      simp_all [parseStore,parsed]
  rw [parsedStore] at parsing
  have reversing := reverse_executes 98 (71:Fin 100) target (Ne.symm targetTemporary) parsed
  have sourceAt : parsed 71=(codec.encode value).reverse := by simp [parsed]
  have targetAt : parsed target=[] := by simp [parsed,targetSource,targetTemporary,output]
  rw [sourceAt,targetAt,List.reverse_reverse,List.append_nil,List.length_reverse] at reversing
  have final : Function.update (Function.update parsed 71 []) target (codec.encode value)=
      Function.update (Function.update store 70 suffix) target (codec.encode value) := by
    funext r
    by_cases a:r=target <;> by_cases b:r=71 <;> by_cases c:r=70 <;>
      simp_all [parsed]
  rw [final] at reversing
  exact ⟨_,by omega,
    parsing.sequence reversing⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def inputSplit : Routine 98 := sequence (readComponent DagParser.vista 99)
  (sequence (readComponent DagParser.naturals 81)
    (sequence (readNaturalPayload 96 70 98 0 85) (readNaturalPayload 96 70 82 0 85)))
def inputSplitStore (input status : List Bool) : Store 98 := fun r =>
  if r=70 then input else if r=85 then status else []
def inputFieldsStore (vista : Executable.Vista) (values : List Nat) (ell order : Nat)
    (status : List Bool) : Store 98 := fun r =>
  if r=99 then Encoding.vista.encode vista else
  if r=81 then (Encoding.list Encoding.natural).encode values else
  if r=98 then ell.bits else if r=82 then order.bits else if r=85 then status else []
theorem inputSplit_executes (vista : Executable.Vista) (values : List Nat) (ell order : Nat)
    (accepted : Bool) (tail : List Bool) :
    ∃ time ≤ 6000*((Encoding.verifierInput.encode (vista,values,ell,order)).length+1)^4,
      Executes inputSplit (inputSplitStore (Encoding.verifierInput.encode (vista,values,ell,order)) (accepted::tail))
        time (inputFieldsStore vista values ell order (accepted::tail)) := by
  let whole := Encoding.verifierInput.encode (vista,values,ell,order)
  let rest := (Encoding.list Encoding.natural).encode values++
    (Encoding.natural.encode ell++Encoding.natural.encode order)
  let numbers := Encoding.natural.encode ell++Encoding.natural.encode order
  let start := inputSplitStore whole (accepted::tail)
  have input : start 70=Encoding.vista.encode vista++rest := rfl
  obtain ⟨t0,b0,r0⟩ := readComponent_executes DagParser.vista (99:Fin 100)
    (by decide) (by decide) start vista rest accepted tail input
    (by simp [start,inputSplitStore]) (by simp [start,inputSplitStore])
    (by simp [start,inputSplitStore]) (by
      intro i a b c;fin_cases i <;> simp_all [start,inputSplitStore,componentRoles])
  let s1 := Function.update (Function.update start 70 rest) 99 (Encoding.vista.encode vista)
  obtain ⟨t1,b1,r1⟩ := readComponent_executes DagParser.naturals (81:Fin 100)
    (by decide) (by decide) s1 values numbers accepted tail (by simp [s1,rest,numbers])
    (by simp [s1,start,inputSplitStore]) (by simp [s1,start,inputSplitStore])
    (by simp [s1,start,inputSplitStore]) (by
      intro i a b c;fin_cases i <;> simp_all [s1,start,inputSplitStore,componentRoles])
  let s2 := Function.update (Function.update s1 70 numbers) 81 ((Encoding.list Encoding.natural).encode values)
  obtain ⟨t2,b2,r2⟩ := readNaturalPayload_executes 96 (70:Fin 100) 98 0 85
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    s2 ell (Encoding.natural.encode order) accepted tail
    (by simp [s2,numbers]) (by simp [s2,s1,start,inputSplitStore])
    (by simp [s2,s1,start,inputSplitStore]) (by simp [s2,s1,start,inputSplitStore])
  let s3 := Function.update (Function.update s2 70 (Encoding.natural.encode order)) 98 ell.bits
  obtain ⟨t3,b3,r3⟩ := readNaturalPayload_executes 96 (70:Fin 100) 82 0 85
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    s3 order [] accepted tail (by simp [s3]) (by simp [s3,s2,s1,start,inputSplitStore])
    (by simp [s3,s2,s1,start,inputSplitStore]) (by simp [s3,s2,s1,start,inputSplitStore])
  have final : Function.update (Function.update s3 70 []) 82 order.bits=
      inputFieldsStore vista values ell order (accepted::tail) := by
    funext r
    by_cases a:r=70 <;> by_cases b:r=99 <;> by_cases c:r=81 <;>
      by_cases d:r=98 <;> by_cases e:r=82 <;> by_cases f:r=85 <;>
      simp_all [s3,s2,s1,start,inputSplitStore,inputFieldsStore]
  rw [final] at r3
  change t0 ≤ 3890*(whole.length+1)^4+2*(Encoding.vista.encode vista).length+2 at b0
  change t1 ≤ 1860*(rest.length+1)^3+2*((Encoding.list Encoding.natural).encode values).length+2 at b1
  change t2 ≤ 3*numbers.length+8 at b2
  change t3 ≤ 3*(Encoding.natural.encode order).length+8 at b3
  have split : whole.length=(Encoding.vista.encode vista).length+
      ((Encoding.list Encoding.natural).encode values).length+
      (Encoding.natural.encode ell).length+(Encoding.natural.encode order).length := by
    simp [whole,Encoding.verifierInput,Encoding.product,List.length_append,Nat.add_assoc]
  have restLength : rest.length ≤ whole.length := by
    simp only [rest,List.length_append];omega
  have numbersLength : numbers.length ≤ whole.length := by
    simp only [numbers,List.length_append];omega
  have cube : (rest.length+1)^3 ≤ (whole.length+1)^4 :=
    (Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have second := b1.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 1860 cube) _) _)
  have linear : whole.length+1 ≤ (whole.length+1)^4 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ (whole.length+1)^4 := Nat.one_le_pow _ _ (by omega)
  exact ⟨_,by change t0+1+(t1+1+(t2+1+t3)) ≤ 6000*(whole.length+1)^4;omega,
    r0.sequence (r1.sequence (r2.sequence r3))⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
def inputValidationRoles : Fin 37 ↪ Fin 100 :=
  ⟨![0,85,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,99,36],by decide⟩
def inputValidate : Routine 98 := mapRegisters inputValidationRoles DagValidation.semanticRoutine
theorem inputValidate_executes (vista : Executable.Vista) (values : List Nat) (ell order : Nat)
    (accepted : Bool) (tail : List Bool) :
    ∃ time ≤ 224000000*((Encoding.vista.encode vista).length+1)^6,
      Executes inputValidate (inputFieldsStore vista values ell order (accepted::tail)) time
        (inputFieldsStore vista values ell order ((accepted && vista.valid)::tail)) := by
  obtain ⟨time,bound,run⟩ := DagValidation.semanticRoutine_executes vista accepted tail
  refine ⟨time,bound,?_⟩
  apply relocate_executes_frame DagValidation.semanticRoutine inputValidationRoles
    (inputFieldsStore vista values ell order (accepted::tail))
    (inputFieldsStore vista values ell order ((accepted && vista.valid)::tail))
    (DagValidation.validatorStore (Encoding.vista.encode vista) (accepted::tail))
    (DagValidation.validatorStore (Encoding.vista.encode vista) ((accepted && vista.valid)::tail))
    time _ _ _ run
  · funext r
    fin_cases r <;> simp [inputFieldsStore,inputValidationRoles,DagValidation.validatorStore]
  · intro r
    fin_cases r <;> simp [inputFieldsStore,inputValidationRoles,DagValidation.validatorStore]
  · intro r outside
    have different : r≠85 := by intro same;subst r;exact outside 1 rfl
    simp [inputFieldsStore,different]
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def inputNodes : Routine 98 := sequence (ofProgram (ListPrograms.copyProgram 97 99 70 0))
  (sequence (readComponent DagParser.nodes 80) (clear 70))
def inputNodesStore (vista : Executable.Vista) (values : List Nat) (ell order : Nat)
    (status : List Bool) : Store 98 :=
  Function.update (inputFieldsStore vista values ell order status) 80
    ((Encoding.list Encoding.node).encode vista.nodes.toList)
theorem inputNodes_executes (vista : Executable.Vista) (values : List Nat) (ell order : Nat)
    (accepted : Bool) (tail : List Bool) :
    ∃ time ≤ 4000*((Encoding.vista.encode vista).length+1)^4,
      Executes inputNodes (inputFieldsStore vista values ell order (accepted::tail)) time
        (inputNodesStore vista values ell order (accepted::tail)) := by
  let start := inputFieldsStore vista values ell order (accepted::tail)
  have copying := copy_executes 97 (99:Fin 100) 70 0 (by decide) (by decide) (by decide)
    start (by simp [start,inputFieldsStore])
  have fromAt : start 99=Encoding.vista.encode vista := by simp [start,inputFieldsStore]
  have empty : start 70=[] := by simp [start,inputFieldsStore]
  rw [fromAt,empty,List.append_nil] at copying
  let copied := Function.update start 70 (Encoding.vista.encode vista)
  obtain ⟨time,bound,parsing⟩ := readComponent_executes DagParser.nodes (80:Fin 100)
    (by decide) (by decide) copied vista.nodes.toList (Encoding.natural.encode vista.bottom)
    accepted tail (by simp only [copied,Function.update_self];rfl)
    (by simp [copied,start,inputFieldsStore]) (by simp [copied,start,inputFieldsStore])
    (by simp [copied,start,inputFieldsStore])
    (by intro i a b c;fin_cases i <;> simp_all [copied,start,inputFieldsStore,componentRoles])
  let parsed := Function.update (Function.update copied 70 (Encoding.natural.encode vista.bottom))
    80 ((Encoding.list Encoding.node).encode vista.nodes.toList)
  have clearing := clear_executes (70:Fin 100) parsed
  have suffixAt : parsed 70=Encoding.natural.encode vista.bottom := by simp [parsed]
  rw [suffixAt] at clearing
  have final : Function.update parsed 70 []=inputNodesStore vista values ell order (accepted::tail) := by
    funext r
    by_cases a:r=70 <;> by_cases b:r=80 <;> simp_all [parsed,copied,start,inputNodesStore,inputFieldsStore]
  rw [final] at clearing
  change time ≤ 3849*((Encoding.vista.encode vista).length+1)^4+
    2*((Encoding.list Encoding.node).encode vista.nodes.toList).length+2 at bound
  have split : (Encoding.vista.encode vista).length=
      ((Encoding.list Encoding.node).encode vista.nodes.toList).length+(Encoding.natural.encode vista.bottom).length := by
    change (((Encoding.list Encoding.node).encode vista.nodes.toList)++
      Encoding.natural.encode vista.bottom).length=_
    exact List.length_append
  have linear := Nat.le_self_pow (by decide : 4≠0) ((Encoding.vista.encode vista).length+1)
  have one := Nat.one_le_pow 4 ((Encoding.vista.encode vista).length+1) (by omega)
  exact ⟨_,by omega,
    copying.sequence (parsing.sequence clearing)⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def inputCountRoles : FullListWorkspace 83 :=
  ⟨![70,85,0,2,87,3,4,5,6,7,8,9,10,11,12,13,14],by decide⟩
def inputCount : Routine 98 := sequence (ofProgram (ListPrograms.copyProgram 97 80 70 0))
  (sequence (readListHeader 83 inputCountRoles) (clear 70))
def inputCountStore (vista : Executable.Vista) (values : List Nat) (ell order : Nat)
    (status : List Bool) : Store 98 :=
  Function.update (inputNodesStore vista values ell order status) 87 (List.replicate vista.nodes.size true)
theorem inputCount_executes (vista : Executable.Vista) (values : List Nat) (ell order : Nat)
    (accepted : Bool) (tail : List Bool) :
    ∃ time ≤ 1900*(((Encoding.list Encoding.node).encode vista.nodes.toList).length+1)^3,
      Executes inputCount (inputNodesStore vista values ell order (accepted::tail)) time
        (inputCountStore vista values ell order (accepted::tail)) := by
  let start := inputNodesStore vista values ell order (accepted::tail)
  let word := (Encoding.list Encoding.node).encode vista.nodes.toList
  have copying := copy_executes 97 (80:Fin 100) 70 0 (by decide) (by decide) (by decide)
    start (by simp [start,inputNodesStore,inputFieldsStore])
  have sourceAt : start 80=word := by simp [start,inputNodesStore,word]
  have emptyAt : start 70=[] := by simp [start,inputNodesStore,inputFieldsStore]
  rw [sourceAt,emptyAt,List.append_nil] at copying
  let copied := Function.update start 70 word
  obtain ⟨time,bound,reading⟩ := readListHeader_canonical 83 inputCountRoles copied accepted tail
    (by simp [copied,start,inputNodesStore,inputFieldsStore,inputCountRoles])
    (by intro i member;fin_cases i <;> simp_all [copied,start,inputNodesStore,inputFieldsStore,inputCountRoles])
    Encoding.node (by intro node;rw [Encoding.node_length];unfold Encoding.nodeBits;omega)
    vista.nodes.toList [] (by simp [copied,word,inputCountRoles])
  let parsed := Function.update (Function.update copied 70 (Encoding.sequence Encoding.node vista.nodes.toList))
    87 (List.replicate vista.nodes.size true)
  change Executes (readListHeader 83 inputCountRoles) copied time
    (Function.update (Function.update copied 70 (Encoding.sequence Encoding.node vista.nodes.toList++[]))
      87 (List.replicate vista.nodes.toList.length true)) at reading
  simp only [List.append_nil,Array.length_toList] at reading
  have clearing := clear_executes (70:Fin 100) parsed
  have suffixAt : parsed 70=Encoding.sequence Encoding.node vista.nodes.toList := by simp [parsed]
  rw [suffixAt] at clearing
  have final : Function.update parsed 70 []=inputCountStore vista values ell order (accepted::tail) := by
    funext r
    by_cases a:r=70 <;> by_cases b:r=87 <;>
      simp_all [parsed,copied,start,inputCountStore,inputNodesStore,inputFieldsStore]
  rw [final] at clearing
  change time ≤ 1820*(word.length+1)^3 at bound
  have sequenceSmall : (Encoding.sequence Encoding.node vista.nodes.toList).length ≤ word.length := by
    change _ ≤ (Encoding.natural.encode vista.nodes.toList.length++Encoding.sequence Encoding.node vista.nodes.toList).length
    rw [List.length_append];omega
  have linear := Nat.le_self_pow (by decide : 3≠0) (word.length+1)
  have one := Nat.one_le_pow 3 (word.length+1) (by omega)
  exact ⟨_,by change 5*word.length+2+1+(time+1+((Encoding.sequence Encoding.node vista.nodes.toList).length+1)) ≤ 1900*(word.length+1)^3;omega,
    copying.sequence (reading.sequence clearing)⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
def depthPrepare : Routine 98 := sequence (ofProgram (ListPrograms.copyProgram 97 80 70 0))
  (sequence (ofProgram (FieldAccess.skipProgram 98 70))
    (sequence (ofProgram (ListPrograms.copyProgram 97 87 73 0)) (discardBit 73)))
def depthPreparedStore (vista : Executable.Vista) (values : List Nat) (ell order : Nat)
    (status : List Bool) : Store 98 :=
  Function.update (Function.update (inputCountStore vista values ell order status)
    70 (Encoding.sequence Encoding.node vista.nodes.toList))
    73 (List.replicate (vista.nodes.size-1) true)
theorem depthPrepare_executes (vista : Executable.Vista) (values : List Nat) (ell order : Nat)
    (status : List Bool) :
    ∃ time ≤ 20*(((Encoding.list Encoding.node).encode vista.nodes.toList).length+vista.nodes.size+1),
      Executes depthPrepare (inputCountStore vista values ell order status) time
        (depthPreparedStore vista values ell order status) := by
  let start := inputCountStore vista values ell order status
  let word := (Encoding.list Encoding.node).encode vista.nodes.toList
  have first := copy_executes 97 (80:Fin 100) 70 0 (by decide) (by decide) (by decide)
    start (by simp [start,inputCountStore,inputNodesStore,inputFieldsStore])
  have sourceAt : start 80=word := by simp [start,inputCountStore,inputNodesStore,word]
  have emptyAt : start 70=[] := by simp [start,inputCountStore,inputNodesStore,inputFieldsStore]
  rw [sourceAt,emptyAt,List.append_nil] at first
  let copied := Function.update start 70 word
  have skipping := FieldAccess.skip_executes 98 (70:Fin 100) copied
  have copiedAt : copied 70=word := by simp [copied]
  rw [copiedAt] at skipping
  have suffix : FieldAccess.skipRest word=Encoding.sequence Encoding.node vista.nodes.toList := by
    exact FieldAccess.skipRest_frame vista.nodes.toList.length.bits _
  rw [suffix,Function.update_idem] at skipping
  let sequenceStore := Function.update start 70 (Encoding.sequence Encoding.node vista.nodes.toList)
  have indexCopy := copy_executes 97 (87:Fin 100) 73 0 (by decide) (by decide) (by decide)
    sequenceStore (by simp [sequenceStore,start,inputCountStore,inputNodesStore,inputFieldsStore])
  have indexAt : sequenceStore 87=List.replicate vista.nodes.size true := by
    simp [sequenceStore,start,inputCountStore]
  have targetAt : sequenceStore 73=[] := by
    simp [sequenceStore,start,inputCountStore,inputNodesStore,inputFieldsStore]
  rw [indexAt,targetAt,List.append_nil,List.length_replicate] at indexCopy
  let indexed := Function.update sequenceStore 73 (List.replicate vista.nodes.size true)
  have popping := discardBit_executes (73:Fin 100) indexed
  have tailAt : indexed 73=List.replicate vista.nodes.size true := by simp [indexed]
  rw [tailAt,List.tail_replicate,Function.update_idem] at popping
  have skipBound := FieldAccess.skipCost_le word
  exact ⟨_,by change 5*word.length+2+1+(FieldAccess.skipCost word+1+(5*vista.nodes.size+2+1+1)) ≤
      20*(word.length+vista.nodes.size+1);omega,
    first.sequence (skipping.sequence (indexCopy.sequence popping))⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
def initialHeaderRoles : Fin 20 ↪ Fin 26 where
  toFun r:=⟨r.val,by omega⟩
  inj':=by intro a b same;apply Fin.ext;exact congrArg (fun r:Fin 26=>r.val) same
def initialHeader : Routine 24:=mapRegisters initialHeaderRoles DagValidation.selectedHeader
def initialHeaderStore (store : Store 24) (node : Executable.Node) : Store 24:=
  fun r=>if r=19 then DagValidation.nodeSuffix node else if r=0 then node.level.bits
    else if r=2 then (DagValidation.parentCode node).bits else if r=3 then [node.leader] else store r
theorem initialHeader_executes (store : Store 24) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 26,r.val<17 → r≠1 → store r=[])
    (e19 : store 19=[]) (nodes : List Executable.Node) (index : Fin nodes.length)
    (suffix : List Bool) (input : store 17=Encoding.sequence Encoding.node nodes++suffix)
    (counter : (store 18).length=index.val) :
    ∃ time ≤ 7000*((store 17).length+1)^4,
      Executes initialHeader store time (initialHeaderStore store nodes[index]):=by
  let original : Store 18:=store ∘ initialHeaderRoles
  have originalWork (r : Fin 17) (different : r≠1) : original (DagParser.nodeRoles r)=[]:=by
    apply work (initialHeaderRoles (DagParser.nodeRoles r)) (by exact r.isLt)
    intro same
    apply different
    apply Fin.ext
    simpa [initialHeaderRoles,DagParser.nodeRoles] using congrArg (fun r:Fin 26=>r.val) same
  obtain ⟨time,bound,ran⟩:=DagValidation.selectedHeader_get original accepted tail status originalWork e19
    nodes index suffix input counter
  have relocated : Executes initialHeader store time (initialHeaderStore store nodes[index]):=by
    apply relocate_executes_frame DagValidation.selectedHeader initialHeaderRoles store _ original
      (DagValidation.selectedHeaderStore original nodes[index]) time rfl _ _ ran
    · intro r
      fin_cases r <;> simp [initialHeaderStore,DagValidation.selectedHeaderStore,original,initialHeaderRoles]
    · intro r outside
      have n0 : r≠0:=by intro same;subst r;exact outside 0 rfl
      have n2 : r≠2:=by intro same;subst r;exact outside 2 rfl
      have n3 : r≠3:=by intro same;subst r;exact outside 3 rfl
      have n19 : r≠19:=by intro same;subst r;exact outside 19 rfl
      simp [initialHeaderStore,n0,n2,n3,n19]
  change time≤(2*(store 18).length+3)*2029*((store 17).length+1)^3+
    6*(store 17).length+7*(store 18).length+6*(Encoding.node.encode nodes[index]).length+36 at bound
  rw [counter] at bound
  have entryCount:=DagValidation.node_sequence_count_le nodes
  have entryLength:=DagValidation.node_sequence_member_le nodes nodes[index] (List.getElem_mem index.isLt)
  have indexBound : index.val≤(store 17).length:=by rw [input,List.length_append];have:=index.isLt;omega
  have nodeBound : (Encoding.node.encode nodes[index]).length≤(store 17).length:=by rw [input,List.length_append];omega
  let S:=(store 17).length+1
  have factor : 2*index.val+3≤3*S:=by dsimp only [S];omega
  have leading : (2*index.val+3)*2029*((store 17).length+1)^3≤6087*S^4:=by
    calc
      _ ≤ (3*S)*2029*S^3:=by gcongr
      _ = _:=by ring
  have linear : S≤ S^4:=Nat.le_self_pow (by decide) _
  refine ⟨time,?_,relocated⟩
  change time≤7000*S^4
  dsimp only [S] at leading linear ⊢
  omega
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
def countOneReaderRoles : Fin 8 ↪ Fin 9:=⟨![0,1,3,2,5,6,7,8],by decide⟩
def countOneCompareRoles : Fin 6 ↪ Fin 9:=⟨![3,4,2,5,6,7],by decide⟩
def countOneGuard : Routine 7:=sequence (FieldAccess.preservingRead 1 countOneReaderRoles)
  (sequence (ofProgram (combineFlagsProgram 7 2))
    (sequence (pushBit 4 true)
      (sequence (DagValidation.equalityGuard 3 countOneCompareRoles)
        (sequence (clear 3) (clear 4)))))
theorem selectPayload_length_le (input : List Bool) (index : Nat) :
    ((FieldAccess.selectPayload input index).getD []).length ≤ input.length:=by
  have payloadBound:=unframe_payload_length (FieldAccess.skipMany index input)
  have remaining:=FieldAccess.skipMany_length index input
  exact payloadBound.trans remaining
theorem countOneGuard_executes (store : Store 7) (accepted : Bool) (tail : List Bool)
    (status : store 2=accepted::tail)
    (empty : ∀ r : Fin 9,3≤ r.val → store r=[]) :
    ∃ time ≤ 60*((store 0).length+(store 1).length+1),
      Executes countOneGuard store time (Function.update store 2
        ((accepted && decide (FieldAccess.selectPayload (store 0) (store 1).length=some [true]))::tail)):=by
  let selected:=FieldAccess.selectPayload (store 0) (store 1).length
  obtain ⟨readTime,readBound,reading⟩:=FieldAccess.preservingRead_executes 1 countOneReaderRoles store
    (empty 5 (by decide)) (empty 6 (by decide)) (empty 7 (by decide)) (empty 8 (by decide))
  let readStore:=Function.update (Function.update store 3 (selected.getD [])) 2 (selected.isSome::accepted::tail)
  have readAs : Executes (FieldAccess.preservingRead 1 countOneReaderRoles) store readTime readStore:=by
    simpa [countOneReaderRoles,selected,empty,status,readStore] using reading
  have combining:=combineFlags_executes 7 2 readStore accepted selected.isSome tail (by simp [readStore])
  let combined:=Function.update readStore 2 ((accepted && selected.isSome)::tail)
  have pushing:=pushBit_executes (4:Fin 9) true combined
  have four : combined 4=[]:=by simp [combined,readStore,empty]
  rw [four] at pushing
  let ready:=Function.update combined 4 [true]
  have comparing:=DagValidation.equalityGuard_executes 3 countOneCompareRoles ready
    (accepted && selected.isSome) tail (by simp [ready,combined,countOneCompareRoles])
    (by simp [ready,combined,readStore,countOneCompareRoles,empty])
    (by simp [ready,combined,readStore,countOneCompareRoles,empty])
    (by simp [ready,combined,readStore,countOneCompareRoles,empty])
  have first : ready (countOneCompareRoles 0)=selected.getD []:=by simp [ready,combined,readStore,countOneCompareRoles]
  have second : ready (countOneCompareRoles 1)=[true]:=by simp [ready,countOneCompareRoles]
  rw [first,second] at comparing
  let checked:=Function.update ready 2 (((accepted && selected.isSome) && decide (selected.getD []=[true]))::tail)
  have clearingPayload:=clear_executes (3:Fin 9) checked
  have payload : checked 3=selected.getD []:=by simp [checked,ready,combined,readStore]
  rw [payload] at clearingPayload
  let almost:=Function.update checked 3 []
  have clearingOne:=clear_executes (4:Fin 9) almost
  have one : almost 4=[true]:=by simp [almost,checked,ready]
  rw [one] at clearingOne
  have predicate : ((accepted && selected.isSome) && decide (selected.getD []=[true]))=
      (accepted && decide (selected=some [true])):=by
    cases selected <;> simp
  have final : Function.update almost 4 []=Function.update store 2 ((accepted && decide (selected=some [true]))::tail):=by
    funext r
    fin_cases r <;> simp [almost,checked,ready,combined,readStore,empty,predicate]
  rw [final] at clearingOne
  have selectedLength:=selectPayload_length_le (store 0) (store 1).length
  have compareBound:=Compare.preservingCost_le (selected.getD []) [true]
  change readTime≤10*(store 0).length+8*(store 1).length+14 at readBound
  refine ⟨_,?_,readAs.sequence (combining.sequence (pushing.sequence (comparing.sequence
    (clearingPayload.sequence clearingOne))))⟩
  simp only [List.length_cons,List.length_nil] at compareBound ⊢
  change (selected.getD []).length≤(store 0).length at selectedLength
  omega
theorem countOneGuard_naturalList (values : List Nat) (index : Nat) :
    FieldAccess.selectPayload ((Encoding.list Encoding.natural).encode values) (index+1)=some [true] ↔
      values[index]?=some 1:=by
  rw [FieldAccess.selectPayload_naturalList]
  cases valueEq:values[index]? with
  | none=>simp
  | some value=>
    simp only [Option.map_some,Option.some.injEq]
    rw [←show (1:Nat).bits=[true] by decide]
    exact Encoding.bits_injective.eq_iff
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
def ifLe (extra : Nat) (roles : Fin 6 ↪ Fin (extra+6))
    (yes no : Routine (extra+4)) : Routine (extra+4) :=
  sequence (Binary.preservingComparison extra roles) (branchRoutine (roles 2) yes no)
theorem ifLe_executes (extra : Nat) (roles : Fin 6 ↪ Fin (extra+6))
    (yes no : Routine (extra+4)) (store result : Store (extra+4)) (time : Nat)
    (a : store (roles 3)=[]) (b : store (roles 4)=[]) (c : store (roles 5)=[])
    (run : Executes (if Binary.compareBits true (store (roles 0)) (store (roles 1)) then yes else no)
      store time result) :
    Executes (ifLe extra roles yes no) store
      (Binary.preservingCompareCost (store (roles 0)) (store (roles 1))+1+(1+time)) result := by
  have compared:=Binary.preservingComparison_executes extra roles store a b c
  let checked:=Function.update store (roles 2)
    (Binary.compareBits true (store (roles 0)) (store (roles 1))::store (roles 2))
  have reset : Function.update checked (roles 2) (store (roles 2))=store := by
    simp only [checked,Function.update_idem,Function.update_eq_self]
  have branch : Executes (branchRoutine (roles 2) yes no) checked (1+time) result := by
    cases flag : Binary.compareBits true (store (roles 0)) (store (roles 1))
    · apply branch_executes_false (roles 2) yes no checked result (store (roles 2)) time
        (by simp [checked,flag])
      rw [reset]
      simpa only [flag,Bool.false_eq_true,if_false] using run
    · apply branch_executes_true (roles 2) yes no checked result (store (roles 2)) time
        (by simp [checked,flag])
      rw [reset]
      simpa only [flag,if_true] using run
  exact compared.sequence branch
private theorem compare_nat (a b : Nat) : Binary.compareBits true a.bits b.bits=decide (a ≤ b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Binary.compareBits_le,Encoding.value_bits,decide_eq_true_eq]
private theorem bits_injective (a b : Nat) : a.bits=b.bits ↔ a=b := by
  constructor
  · intro same
    simpa only [Encoding.value_bits] using congrArg Encoding.value same
  · rintro rfl; rfl
def roundIdle : Routine 8 := ⟨0,fun _=>.halt⟩
theorem roundIdle_executes (store : Store 8) : Executes roundIdle store 0 store :=
  ⟨⟨0,store⟩,rfl,rfl,rfl⟩
def refinementRoles : Fin 6 ↪ Fin 10 := ⟨![0,1,6,7,8,9],by decide⟩
def fullRoles : Fin 6 ↪ Fin 10 := ⟨![5,4,6,7,8,9],by decide⟩
def noLeavingRoles : Fin 6 ↪ Fin 10 := ⟨![1,0,6,7,8,9],by decide⟩
def balanceRoles : Fin 6 ↪ Fin 10 := ⟨![2,3,6,7,8,9],by decide⟩
def demandRoles : Fin 6 ↪ Fin 10 := ⟨![3,2,6,7,8,9],by decide⟩
def partialRoundGuard : Routine 8 :=
  ifLe 4 noLeavingRoles (DagValidation.leGuard 4 demandRoles) roundIdle
def balanceRoundGuard : Routine 8 :=
  ifLe 4 fullRoles (DagValidation.equalityGuard 4 balanceRoles) partialRoundGuard
def roundBoundsGuard : Routine 8 :=
  sequence (DagValidation.leGuard 4 refinementRoles) balanceRoundGuard
def roundBoundsCheck (child weight supply demand visible order : Nat) : Bool :=
  decide (child ≤ weight ∧ (order ≤ visible → supply=demand) ∧
    (visible < order → (weight ≤ child → demand ≤ supply)))
theorem roundBoundsCheck_subtraction (child weight supply demand visible order : Nat) :
    roundBoundsCheck child weight supply demand visible order=
      decide (child ≤ weight ∧ (order-visible=0 → supply=demand) ∧
        (0 < order-visible → (weight-child=0 → demand ≤ supply))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [roundBoundsCheck,decide_eq_true_eq]
  omega
theorem roundBoundsCheck_branch (child weight supply demand visible order : Nat) :
    roundBoundsCheck child weight supply demand visible order=
      (decide (child ≤ weight) &&
        if order ≤ visible then decide (supply=demand)
        else if weight ≤ child then decide (demand ≤ supply) else true) := by
  by_cases full : order ≤ visible <;> by_cases noLeaving : weight ≤ child <;>
    simp [roundBoundsCheck,full,noLeaving,show visible < order ↔ ¬order ≤ visible by omega]
private theorem partialRoundGuard_executes (store : Store 8) (child weight supply demand : Nat)
    (hc : store 0=child.bits) (hw : store 1=weight.bits)
    (hs : store 2=supply.bits) (hd : store 3=demand.bits)
    (accepted : Bool) (tail : List Bool) (status : store 6=accepted::tail)
    (empty : ∀ r : Fin 10,7 ≤ r.val → store r=[]) :
    ∃ time ≤ 30*(child.size+weight.size+supply.size+demand.size+1),
      Executes partialRoundGuard store time
        (Function.update store 6 ((accepted && if weight ≤ child then decide (demand ≤ supply) else true)::tail)) := by
  have conditional (result : Store 8) (time : Nat):=ifLe_executes 4 noLeavingRoles (DagValidation.leGuard 4 demandRoles) roundIdle
    store result time (empty 7 (by decide)) (empty 8 (by decide)) (empty 9 (by decide))
  simp only [noLeavingRoles,Function.Embedding.coeFn_mk,Matrix.cons_val_zero,
    Matrix.cons_val_one,hw,hc,compare_nat,decide_eq_true_eq] at conditional
  have compareBound:=Binary.preservingCompareCost_le weight.bits child.bits
  simp only [Encoding.bits_length] at compareBound
  by_cases noLeaving : weight ≤ child
  · simp only [if_pos noLeaving] at conditional
    have body:=DagValidation.leGuard_executes 4 demandRoles store accepted tail
      status (empty 7 (by decide)) (empty 8 (by decide)) (empty 9 (by decide))
    change Executes (DagValidation.leGuard 4 demandRoles) store
      (Binary.preservingCompareCost (store 3) (store 2)+4)
      (Function.update store 6 ((accepted && Binary.compareBits true (store 3) (store 2))::tail)) at body
    rw [hd,hs,compare_nat] at body
    have bodyBound:=Binary.preservingCompareCost_le demand.bits supply.bits
    simp only [Encoding.bits_length] at bodyBound
    refine ⟨Binary.preservingCompareCost weight.bits child.bits+1+(1+(Binary.preservingCompareCost demand.bits supply.bits+4)),by omega,?_⟩
    simpa only [if_pos noLeaving,partialRoundGuard,noLeavingRoles] using conditional _ _ body
  · simp only [if_neg noLeaving] at conditional
    have body:=roundIdle_executes store
    have final : Function.update store 6 ((accepted && if weight ≤ child then decide (demand ≤ supply) else true)::tail)=store := by
      simp only [if_neg noLeaving,Bool.and_true,←status,Function.update_eq_self]
    rw [final]
    exact ⟨Binary.preservingCompareCost weight.bits child.bits+1+(1+0),by omega,conditional _ _ body⟩
private theorem balanceRoundGuard_executes (store : Store 8)
    (child weight supply demand visible order : Nat)
    (hc : store 0=child.bits) (hw : store 1=weight.bits)
    (hs : store 2=supply.bits) (hd : store 3=demand.bits)
    (hv : store 4=visible.bits) (hn : store 5=order.bits)
    (accepted : Bool) (tail : List Bool) (status : store 6=accepted::tail)
    (empty : ∀ r : Fin 10,7 ≤ r.val → store r=[]) :
    ∃ time ≤ 60*(child.size+weight.size+supply.size+demand.size+visible.size+order.size+1),
      Executes balanceRoundGuard store time
        (Function.update store 6 ((accepted &&
          if order ≤ visible then decide (supply=demand)
          else if weight ≤ child then decide (demand ≤ supply) else true)::tail)) := by
  have conditional (result : Store 8) (time : Nat):=ifLe_executes 4 fullRoles (DagValidation.equalityGuard 4 balanceRoles) partialRoundGuard
    store result time (empty 7 (by decide)) (empty 8 (by decide)) (empty 9 (by decide))
  simp only [fullRoles,Function.Embedding.coeFn_mk,Matrix.cons_val_zero,
    Matrix.cons_val_one,hn,hv,compare_nat,decide_eq_true_eq] at conditional
  have compareBound:=Binary.preservingCompareCost_le order.bits visible.bits
  simp only [Encoding.bits_length] at compareBound
  by_cases full : order ≤ visible
  · simp only [if_pos full] at conditional
    have body:=DagValidation.equalityGuard_executes 4 balanceRoles store accepted tail
      status (empty 7 (by decide)) (empty 8 (by decide)) (empty 9 (by decide))
    change Executes (DagValidation.equalityGuard 4 balanceRoles) store
      (Compare.preservingCost (store 2) (store 3)+4)
      (Function.update store 6 ((accepted && decide (store 2=store 3))::tail)) at body
    simp only [hs,hd,bits_injective] at body
    have bodyBound:=Compare.preservingCost_le supply.bits demand.bits
    simp only [Encoding.bits_length] at bodyBound
    refine ⟨Binary.preservingCompareCost order.bits visible.bits+1+(1+(Compare.preservingCost supply.bits demand.bits+4)),by omega,?_⟩
    simpa only [if_pos full,balanceRoundGuard,fullRoles] using conditional _ _ body
  · simp only [if_neg full] at conditional
    obtain ⟨bodyTime,bodyBound,body⟩:=partialRoundGuard_executes store child weight supply demand
      hc hw hs hd accepted tail status empty
    refine ⟨Binary.preservingCompareCost order.bits visible.bits+1+(1+bodyTime),by omega,?_⟩
    simpa only [if_neg full,balanceRoundGuard,fullRoles] using conditional _ _ body
theorem roundBoundsGuard_executes (store : Store 8)
    (child weight supply demand visible order : Nat)
    (hc : store 0=child.bits) (hw : store 1=weight.bits)
    (hs : store 2=supply.bits) (hd : store 3=demand.bits)
    (hv : store 4=visible.bits) (hn : store 5=order.bits)
    (accepted : Bool) (tail : List Bool) (status : store 6=accepted::tail)
    (empty : ∀ r : Fin 10,7 ≤ r.val → store r=[]) :
    ∃ time ≤ 100*(child.size+weight.size+supply.size+demand.size+visible.size+order.size+1),
      Executes roundBoundsGuard store time
        (Function.update store 6 ((accepted && roundBoundsCheck child weight supply demand visible order)::tail)) := by
  have first:=DagValidation.leGuard_executes 4 refinementRoles store accepted tail status
    (empty 7 (by decide)) (empty 8 (by decide)) (empty 9 (by decide))
  change Executes (DagValidation.leGuard 4 refinementRoles) store
    (Binary.preservingCompareCost (store 0) (store 1)+4)
    (Function.update store 6 ((accepted && Binary.compareBits true (store 0) (store 1))::tail)) at first
  rw [hc,hw,compare_nat] at first
  let middle:=Function.update store 6 ((accepted && decide (child ≤ weight))::tail)
  obtain ⟨time,bound,second⟩:=balanceRoundGuard_executes middle child weight supply demand visible order
    (by simp [middle,hc]) (by simp [middle,hw]) (by simp [middle,hs]) (by simp [middle,hd])
    (by simp [middle,hv]) (by simp [middle,hn]) (accepted && decide (child ≤ weight)) tail (by simp [middle])
    (by intro r hr; have different : r≠6:=by intro same; subst r; simp at hr
        simp [middle,Function.update_of_ne different,empty r hr])
  simp only [middle,Function.update_idem,Bool.and_assoc,←roundBoundsCheck_branch] at second
  have compareBound:=Binary.preservingCompareCost_le child.bits weight.bits
  simp only [Encoding.bits_length] at compareBound
  exact ⟨Binary.preservingCompareCost child.bits weight.bits+4+1+time,by omega,first.sequence second⟩
theorem roundBoundsCheck_verifier_component (vista : Executable.Vista) (weights : Array Nat)
    (r old order : Nat) :
    roundBoundsCheck (RealizabilityVerifier.childCount vista weights r old)
      (RealizabilityVerifier.weight weights old) (RealizabilityVerifier.supply vista weights r old)
      (RealizabilityVerifier.demand vista weights r old)
      (((Executable.levelNodes vista (r+1)).map (RealizabilityVerifier.weight weights)).sum) order =
    decide (RealizabilityVerifier.childCount vista weights r old ≤ RealizabilityVerifier.weight weights old ∧
      (RealizabilityVerifier.hidden order vista weights r=0 →
        RealizabilityVerifier.supply vista weights r old=RealizabilityVerifier.demand vista weights r old) ∧
      (0 < RealizabilityVerifier.hidden order vista weights r →
        (RealizabilityVerifier.leaving vista weights r old=0 →
          RealizabilityVerifier.demand vista weights r old ≤ RealizabilityVerifier.supply vista weights r old))) :=
  roundBoundsCheck_subtraction _ _ _ _ _ _
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
def differencePositive (extra : Nat) (roles : Fin 6 ↪ Fin (extra+6)) : Routine (extra+4):=
  sequence (Binary.preservingComparison extra roles) (negateFlag (extra+4) (roles 2))
theorem differencePositive_executes (extra : Nat) (roles : Fin 6 ↪ Fin (extra+6))
    (store : Store (extra+4)) (first second : Nat)
    (a : store (roles 0)=first.bits) (b : store (roles 1)=second.bits)
    (e3 : store (roles 3)=[]) (e4 : store (roles 4)=[]) (e5 : store (roles 5)=[]) :
    Executes (differencePositive extra roles) store
      (Binary.preservingCompareCost first.bits second.bits+3)
      (Function.update store (roles 2) (decide (0<first-second)::store (roles 2))):=by
  have comparing:=Binary.preservingComparison_executes extra roles store e3 e4 e5
  rw [a,b] at comparing
  let checked:=Function.update store (roles 2)
    (Binary.compareBits true first.bits second.bits::store (roles 2))
  have negating:=negateFlag_executes (extra+4) (roles 2) checked
    (Binary.compareBits true first.bits second.bits) (store (roles 2)) (by simp [checked])
  have answer : (!Binary.compareBits true first.bits second.bits)=decide (0<first-second):=by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_true_eq]
    have correct:=Binary.compareBits_le first.bits second.bits
    rw [Encoding.value_bits,Encoding.value_bits] at correct
    cases flag : Binary.compareBits true first.bits second.bits <;> simp_all
  simp only [checked,Function.update_idem,answer] at negating
  exact comparing.sequence negating
def leavingFlagRoles : Fin 6 ↪ Fin 12:=⟨![1,0,6,9,10,11],by decide⟩
def deficitFlagRoles : Fin 6 ↪ Fin 12:=⟨![2,3,7,9,10,11],by decide⟩
def outsideFlagRoles : Fin 6 ↪ Fin 12:=⟨![5,4,8,9,10,11],by decide⟩
def massFlags : Routine 10:=sequence (differencePositive 6 leavingFlagRoles)
  (sequence (differencePositive 6 deficitFlagRoles) (differencePositive 6 outsideFlagRoles))
def massFlagsStore (store : Store 10) (child weight supply demand visible order : Nat) : Store 10:=
  Function.update (Function.update (Function.update store
    6 (decide (0<weight-child)::store 6))
    7 (decide (demand<supply)::store 7))
    8 (decide (0<order-visible)::store 8)
theorem massFlags_executes (store : Store 10) (child weight supply demand visible order : Nat)
    (hc : store 0=child.bits) (hw : store 1=weight.bits)
    (hs : store 2=supply.bits) (hd : store 3=demand.bits)
    (hv : store 4=visible.bits) (hn : store 5=order.bits)
    (e9 : store 9=[]) (e10 : store 10=[]) (e11 : store 11=[]) :
    ∃ time ≤ 50*(child.size+weight.size+supply.size+demand.size+visible.size+order.size+1),
      Executes massFlags store time (massFlagsStore store child weight supply demand visible order):=by
  have first:=differencePositive_executes 6 leavingFlagRoles store weight child hw hc e9 e10 e11
  let left:=Function.update store 6 (decide (0<weight-child)::store 6)
  have second:=differencePositive_executes 6 deficitFlagRoles left supply demand
    (by simp [left,deficitFlagRoles,hs]) (by simp [left,deficitFlagRoles,hd])
    (by simp [left,deficitFlagRoles,e9]) (by simp [left,deficitFlagRoles,e10])
    (by simp [left,deficitFlagRoles,e11])
  have deficit : (0<supply-demand) ↔ demand<supply:=by omega
  change Executes (differencePositive 6 deficitFlagRoles) left
    (Binary.preservingCompareCost supply.bits demand.bits+3)
    (Function.update left 7 (decide (0<supply-demand)::left 7)) at second
  have leftTail : left 7=store 7:=by simp [left]
  rw [leftTail] at second
  simp only [deficit] at second
  let middle:=Function.update left 7 (decide (demand<supply)::store 7)
  have third:=differencePositive_executes 6 outsideFlagRoles middle order visible
    (by simp [middle,left,outsideFlagRoles,hn]) (by simp [middle,left,outsideFlagRoles,hv])
    (by simp [middle,left,outsideFlagRoles,e9]) (by simp [middle,left,outsideFlagRoles,e10])
    (by simp [middle,left,outsideFlagRoles,e11])
  have outsideTail : middle (outsideFlagRoles 2)=store 8:=by simp [middle,left,outsideFlagRoles]
  rw [outsideTail] at third
  have firstBound:=Binary.preservingCompareCost_le weight.bits child.bits
  have secondBound:=Binary.preservingCompareCost_le supply.bits demand.bits
  have thirdBound:=Binary.preservingCompareCost_le order.bits visible.bits
  simp only [Encoding.bits_length] at firstBound secondBound thirdBound
  have execution:=first.sequence (second.sequence third)
  exact ⟨_,by omega,execution⟩
theorem massFlags_verifier_component (vista : Executable.Vista) (weights : Array Nat)
    (round old order : Nat) (store : Store 10) :
    massFlagsStore store (RealizabilityVerifier.childCount vista weights round old)
      (RealizabilityVerifier.weight weights old) (RealizabilityVerifier.supply vista weights round old)
      (RealizabilityVerifier.demand vista weights round old)
      (((Executable.levelNodes vista (round+1)).map (RealizabilityVerifier.weight weights)).sum) order=
    Function.update (Function.update (Function.update store
      6 (decide (0<RealizabilityVerifier.leaving vista weights round old)::store 6))
      7 (decide (RealizabilityVerifier.demand vista weights round old<
        RealizabilityVerifier.supply vista weights round old)::store 7))
      8 (decide (0<RealizabilityVerifier.hidden order vista weights round)::store 8):=rfl
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def pointLeavingRoles : Fin 6 ↪ Fin 60 := ⟨![43,21,46,0,2,3],by decide⟩
def pointDeficitRoles : Fin 6 ↪ Fin 60 := ⟨![37,26,47,0,2,3],by decide⟩
def pointGuardRoles : Fin 10 ↪ Fin 60 := ⟨![21,43,37,26,45,44,1,0,2,3],by decide⟩
def pointGuard : Routine 58 := mapRegisters pointGuardRoles roundBoundsGuard
def pointConditionalGuard : Routine 58 := branchRead 50 pointGuard (skip 58)
theorem pointConditionalGuard_executes (store : Store 58)
    (child weight supply demand visible order : Nat)
    (hc : store 21=child.bits) (hw : store 43=weight.bits)
    (hs : store 37=supply.bits) (hd : store 26=demand.bits)
    (hv : store 45=visible.bits) (hn : store 44=order.bits)
    (accepted active : Bool) (tail maskTail : List Bool)
    (status : store 1=accepted::tail) (mask : store 50=active::maskTail)
    (e0 : store 0=[]) (e2 : store 2=[]) (e3 : store 3=[]) :
    ∃ time ≤ 100*(child.size+weight.size+supply.size+demand.size+visible.size+order.size+1)+3,
      Executes pointConditionalGuard store time (Function.update store 1
        ((accepted && (if active then roundBoundsCheck child weight supply demand visible order else true))::tail)) := by
  cases active with
  | false =>
    have run := skip_executes store
    have conditional := branchRead_executes (50:Fin 60) pointGuard (skip 58) false maskTail store store 0 mask run
    have final : Function.update store 1 ((accepted && (if false then roundBoundsCheck child weight supply demand visible order else true))::tail)=store := by
      simp only [Bool.false_eq_true,if_false,Bool.and_true,←status,Function.update_eq_self]
    rw [final]
    exact ⟨3,by omega,conditional⟩
  | true =>
    let localStore : Store 8 := store ∘ pointGuardRoles
    have work (r : Fin 10) (lo : 7≤ r.val) : localStore r=[] := by
      fin_cases r <;> simp_all [localStore,pointGuardRoles]
    obtain ⟨time,bound,run⟩ := roundBoundsGuard_executes localStore child weight supply demand visible order
      (by simpa [localStore,pointGuardRoles] using hc) (by simpa [localStore,pointGuardRoles] using hw)
      (by simpa [localStore,pointGuardRoles] using hs) (by simpa [localStore,pointGuardRoles] using hd)
      (by simpa [localStore,pointGuardRoles] using hv) (by simpa [localStore,pointGuardRoles] using hn)
      accepted tail (by simpa [localStore,pointGuardRoles] using status) work
    let final := Function.update store 1 ((accepted && roundBoundsCheck child weight supply demand visible order)::tail)
    have guardRun : Executes pointGuard store time final := by
      apply relocate_executes_frame roundBoundsGuard pointGuardRoles store final localStore _ time rfl _ _ run
      · intro r;fin_cases r <;> simp [final,localStore,pointGuardRoles]
      · intro r outside
        have different : r≠1 := by intro same;subst r;exact outside 6 rfl
        simp [final,different]
    have conditional := branchRead_executes (50:Fin 60) pointGuard (skip 58) true maskTail store final time mask guardRun
    exact ⟨time+3,by omega,conditional⟩
def pointNumeric : Routine 58 := sequence (differencePositive 54 pointLeavingRoles)
  (sequence (differencePositive 54 pointDeficitRoles) pointConditionalGuard)
def pointNumericStore (store : Store 58) (child weight supply demand visible order : Nat)
    (accepted active : Bool) (tail : List Bool) : Store 58 :=
  Function.update (Function.update (Function.update store 46
    (decide (0<weight-child)::store 46)) 47 (decide (demand<supply)::store 47))
    1 ((accepted && (if active then roundBoundsCheck child weight supply demand visible order else true))::tail)
theorem pointNumeric_executes (store : Store 58)
    (child weight supply demand visible order : Nat)
    (hc : store 21=child.bits) (hw : store 43=weight.bits)
    (hs : store 37=supply.bits) (hd : store 26=demand.bits)
    (hv : store 45=visible.bits) (hn : store 44=order.bits)
    (accepted active : Bool) (tail maskTail : List Bool)
    (status : store 1=accepted::tail) (mask : store 50=active::maskTail)
    (e0 : store 0=[]) (e2 : store 2=[]) (e3 : store 3=[]) :
    ∃ time ≤ 200*(child.size+weight.size+supply.size+demand.size+visible.size+order.size+1),
      Executes pointNumeric store time (pointNumericStore store child weight supply demand visible order accepted active tail) := by
  have leaving := differencePositive_executes 54 pointLeavingRoles store weight child hw hc e0 e2 e3
  let left := Function.update store 46 (decide (0<weight-child)::store 46)
  have deficit := differencePositive_executes 54 pointDeficitRoles left supply demand
    (by simp [left,pointDeficitRoles,hs]) (by simp [left,pointDeficitRoles,hd])
    (by simp [left,pointDeficitRoles,e0]) (by simp [left,pointDeficitRoles,e2])
    (by simp [left,pointDeficitRoles,e3])
  change Executes (differencePositive 54 pointDeficitRoles) left
    (Binary.preservingCompareCost supply.bits demand.bits+3)
    (Function.update left 47 (decide (0<supply-demand)::left 47)) at deficit
  have positive : (0<supply-demand) ↔ demand<supply := by omega
  have left47 : left 47=store 47 := by simp [left]
  rw [left47] at deficit
  simp only [positive] at deficit
  let ready := Function.update left 47 (decide (demand<supply)::store 47)
  obtain ⟨guardTime,guardBound,guardRun⟩ := pointConditionalGuard_executes ready
    child weight supply demand visible order
    (by simp [ready,left,hc]) (by simp [ready,left,hw]) (by simp [ready,left,hs])
    (by simp [ready,left,hd]) (by simp [ready,left,hv]) (by simp [ready,left,hn])
    accepted active tail maskTail (by simp [ready,left,status]) (by simp [ready,left,mask])
    (by simp [ready,left,e0]) (by simp [ready,left,e2]) (by simp [ready,left,e3])
  have leavingBound := Binary.preservingCompareCost_le weight.bits child.bits
  have deficitBound := Binary.preservingCompareCost_le supply.bits demand.bits
  simp only [Encoding.bits_length] at leavingBound deficitBound
  have execution := leaving.sequence (deficit.sequence guardRun)
  exact ⟨_,by omega,execution⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.RealizabilityVerifier
def activeConnectedCheck {V : Type*} [Fintype V] [DecidableEq V]
    (active : V → Bool) (arc : V → V → Bool) : Bool :=
  decide (∀ source, active source = true → ∀ target, active target = true →
    target ∈ reachable arc source (Fintype.card V))
theorem reachable_active {V : Type*} [Fintype V] [DecidableEq V]
    (active : V → Bool) (arc : V → V → Bool)
    (closed : ∀ x y, arc x y = true → active y = true)
    (source : V) (initial : active source = true) (k : Nat) :
    ∀ target ∈ reachable arc source k, active target = true := by
  induction k with
  | zero =>
    intro target member
    have same : target = source := by simpa [reachable] using member
    simpa only [same] using initial
  | succ k ih =>
    intro target member
    rcases (mem_reachStep _ _ _).mp member with old | ⟨previous,_,edge⟩
    · exact ih target old
    · exact closed previous target edge
theorem reachable_subtype_iff {V : Type*} [Fintype V] [DecidableEq V]
    (active : V → Bool) (arc : V → V → Bool)
    (closed : ∀ x y, arc x y = true → active y = true)
    (source : {v : V // active v = true}) (k : Nat) :
    ∀ target : {v : V // active v = true},
      target.val ∈ reachable arc source.val k ↔
        target ∈ reachable (fun x y : {v : V // active v = true} => arc x.val y.val) source k := by
  induction k with
  | zero => intro target; simp [reachable,Subtype.ext_iff]
  | succ k ih =>
    intro target
    simp only [reachable,mem_reachStep]
    constructor
    · rintro (old | ⟨previous,member,edge⟩)
      · exact Or.inl ((ih target).mp old)
      · have present := reachable_active active arc closed source.val source.property k previous member
        exact Or.inr ⟨⟨previous,present⟩,(ih ⟨previous,present⟩).mp member,edge⟩
    · rintro (old | ⟨previous,member,edge⟩)
      · exact Or.inl ((ih target).mpr old)
      · exact Or.inr ⟨previous.val,(ih previous).mpr member,edge⟩
theorem activeConnectedCheck_iff {V : Type*} [Fintype V] [DecidableEq V]
    (active : V → Bool) (arc : V → V → Bool)
    (closed : ∀ x y, arc x y = true → active y = true) :
    activeConnectedCheck active arc = true ↔
      DirectedCounting.StronglyConnected (fun x y : {v : V // active v = true} => arc x.val y.val = true) := by
  simp only [activeConnectedCheck,decide_eq_true_eq]
  constructor
  · intro accepted source target
    apply reachable_sound (fun x y : {v : V // active v = true} => arc x.val y.val) source
      (Fintype.card V) target
    exact (reachable_subtype_iff active arc closed source (Fintype.card V) target).mp
      (accepted source.val source.property target.val target.property)
  · intro connected source sourceActive target targetActive
    let start : {v : V // active v = true} := ⟨source,sourceActive⟩
    let finish : {v : V // active v = true} := ⟨target,targetActive⟩
    apply (reachable_subtype_iff active arc closed start (Fintype.card V) finish).mpr
    apply reachable_mono _ start (Fintype.card_subtype_le (fun v : V => active v = true))
    rw [reachable_complete _ connected start]
    exact Finset.mem_univ finish
end Counting.RealizabilityVerifier
end
section
namespace Counting.RealizabilityVerifier.BitGraph
def bitAt (bits : List Bool) (index : Nat) : Bool := bits[index]?.getD false
def edge (size : Nat) (bits : List Bool) (source target : Fin size) : Bool :=
  bitAt bits (source.val*size+target.val)
def initial (size : Nat) (source : Fin size) : List Bool :=
  (List.finRange size).map (fun target => target == source)
def reachPass (size : Nat) (arcs seen : List Bool) : List Bool :=
  (List.finRange size).map (fun target => bitAt seen target.val ||
    (List.finRange size).any (fun source => bitAt seen source.val && edge size arcs source target))
def iterate (size : Nat) (arcs : List Bool) (source : Fin size) : Nat → List Bool
  | 0 => initial size source
  | steps+1 => reachPass size arcs (iterate size arcs source steps)
def check (size : Nat) (arcs active : List Bool) : Bool :=
  (List.finRange size).all (fun source => !bitAt active source.val ||
    (List.finRange size).all (fun target => !bitAt active target.val ||
      bitAt (iterate size arcs source size) target.val))
theorem initial_at (size : Nat) (source target : Fin size) :
    bitAt (initial size source) target.val = (target == source) := by
  simp only [bitAt,initial,←List.ofFn_eq_map,List.getElem?_ofFn,dif_pos target.isLt,Option.getD_some]
theorem reachPass_at (size : Nat) (arcs seen : List Bool) (target : Fin size) :
    bitAt (reachPass size arcs seen) target.val =
      (bitAt seen target.val || (List.finRange size).any
        (fun source => bitAt seen source.val && edge size arcs source target)) := by
  simp only [bitAt,reachPass,←List.ofFn_eq_map,List.getElem?_ofFn,dif_pos target.isLt,Option.getD_some]
@[simp] theorem reachPass_length (size : Nat) (arcs seen : List Bool) :
    (reachPass size arcs seen).length=size := by simp [reachPass]
@[simp] theorem iterate_length (size : Nat) (arcs : List Bool) (source : Fin size) (steps : Nat) :
    (iterate size arcs source steps).length=size := by
  cases steps <;> simp [iterate,initial]
theorem iterate_mem (size : Nat) (arcs : List Bool) (source : Fin size) (steps : Nat) :
    ∀ target : Fin size,bitAt (iterate size arcs source steps) target.val=true ↔
      target ∈ reachable (edge size arcs) source steps := by
  induction steps with
  | zero => intro target; simp only [iterate,initial_at,beq_iff_eq,reachable,Finset.mem_singleton]
  | succ steps ih =>
    intro target
    simp only [iterate,reachPass_at,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,
      List.mem_finRange,true_and,ih,reachable,mem_reachStep]
theorem check_eq (size : Nat) (arcs active : List Bool) :
    check size arcs active = activeConnectedCheck (fun i : Fin size => bitAt active i.val) (edge size arcs) := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,List.all_eq_true,List.mem_finRange,true_implies,Bool.or_eq_true,
    Bool.not_eq_true',iterate_mem,activeConnectedCheck,decide_eq_true_eq,Fintype.card_fin]
  constructor
  · intro accepted source sourceActive target targetActive
    have fromSource := accepted source
    simp only [sourceActive,Bool.true_eq_false,false_or] at fromSource
    have toTarget := fromSource target
    simpa only [targetActive,Bool.true_eq_false,false_or] using toTarget
  · intro accepted source
    cases sourceActive : bitAt active source.val
    · exact Or.inl rfl
    · right
      intro target
      cases targetActive : bitAt active target.val
      · exact Or.inl rfl
      · exact Or.inr (accepted source sourceActive target targetActive)
end Counting.RealizabilityVerifier.BitGraph
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
def maskOldRoles : Fin 6 ↪ Fin 30:=⟨![0,22,24,4,5,6],by decide⟩
def maskNewRoles : Fin 6 ↪ Fin 30:=⟨![0,23,25,4,5,6],by decide⟩
def maskFields : Routine 28:=sequence (Compare.preservingEquality 24 maskOldRoles)
  (sequence (Compare.preservingEquality 24 maskNewRoles)
    (sequence (DagValidation.emptyFlag 27 26) (negateFlag 28 26)))
def maskFieldsStore (store : Store 28) (node : Executable.Node) (old next : Nat) : Store 28:=
  Function.update (Function.update (Function.update store
    24 (decide (node.level=old)::store 24))
    25 (decide (node.level=next)::store 25))
    26 (decide (0<node.degree)::store 26)
theorem maskFields_executes (store : Store 28) (node : Executable.Node) (old next : Nat)
    (level : store 0=node.level.bits) (oldAt : store 22=old.bits) (nextAt : store 23=next.bits)
    (degree : store 27=node.degree.bits) (e4 : store 4=[]) (e5 : store 5=[]) (e6 : store 6=[]) :
    ∃ time ≤ 40*(node.level.size+old.size+next.size+1),
      Executes maskFields store time (maskFieldsStore store node old next):=by
  have first:=Compare.preservingEquality_executes 24 maskOldRoles store e4 e5 e6
  have firstBound:=Compare.preservingCost_le (store 0) (store 22)
  change Executes (Compare.preservingEquality 24 maskOldRoles) store
    (Compare.preservingCost (store 0) (store 22))
    (Function.update store 24 (decide (store 0=store 22)::store 24)) at first
  rw [level,oldAt] at first
  simp only [Encoding.bits_injective.eq_iff] at first
  rw [level,oldAt,Encoding.bits_length,Encoding.bits_length] at firstBound
  let checkedOld:=Function.update store 24 (decide (node.level=old)::store 24)
  have second:=Compare.preservingEquality_executes 24 maskNewRoles checkedOld
    (by simp [checkedOld,maskNewRoles,e4]) (by simp [checkedOld,maskNewRoles,e5])
    (by simp [checkedOld,maskNewRoles,e6])
  change Executes (Compare.preservingEquality 24 maskNewRoles) checkedOld
    (Compare.preservingCost (checkedOld 0) (checkedOld 23))
    (Function.update checkedOld 25 (decide (checkedOld 0=checkedOld 23)::checkedOld 25)) at second
  have firstAt : checkedOld 0=node.level.bits:=by simp [checkedOld,level]
  have nextValue : checkedOld 23=next.bits:=by simp [checkedOld,nextAt]
  have newTail : checkedOld 25=store 25:=by simp [checkedOld]
  rw [firstAt,nextValue,newTail] at second
  simp only [Encoding.bits_injective.eq_iff] at second
  have secondBound:=Compare.preservingCost_le node.level.bits next.bits
  rw [Encoding.bits_length,Encoding.bits_length] at secondBound
  let checkedNew:=Function.update checkedOld 25 (decide (node.level=next)::store 25)
  have testing:=DagValidation.emptyFlag_executes (27:Fin 30) 26 checkedNew
  have degreeAt : checkedNew 27=node.degree.bits:=by simp [checkedNew,checkedOld,degree]
  have degreeTail : checkedNew 26=store 26:=by simp [checkedNew,checkedOld]
  rw [degreeAt,degreeTail] at testing
  let tested:=Function.update checkedNew 26 (decide (node.degree.bits=[])::store 26)
  have negating:=negateFlag_executes 28 26 tested (decide (node.degree.bits=[])) (store 26) (by simp [tested])
  have positive : (!decide (node.degree.bits=[]))=decide (0<node.degree):=by
    have zero : node.degree.bits=[] ↔ node.degree=0:=by
      constructor
      · intro same
        have equal:=congrArg Encoding.value same
        simpa only [Encoding.value_bits,Encoding.value] using equal
      · intro same;rw [same];rfl
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,zero]
    omega
  rw [positive] at negating
  have final : Function.update tested 26 (decide (0<node.degree)::store 26)=maskFieldsStore store node old next:=by
    simp [tested,checkedNew,checkedOld,maskFieldsStore]
  rw [final] at negating
  have emptyCost : DagValidation.emptyFlagCost node.degree.bits ≤ 3:=by
    unfold DagValidation.emptyFlagCost
    split_ifs <;> omega
  exact ⟨_,by omega,first.sequence (second.sequence (testing.sequence negating))⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
def maskMetadata : List (Fin 30):=[0,2,3,19,27]
def maskItem : Routine 28:=sequence supplyHeader
  (sequence (ofProgram (unframeProgram 27 19 27 4))
    (sequence maskFields (sequence (clearRegisters maskMetadata) (pushBit 18 true))))
def maskItemStore (store : Store 28) (node : Executable.Node) (old next : Nat) : Store 28:=
  Function.update (maskFieldsStore store node old next) 18 (true::store 18)
theorem maskItem_executes (store : Store 28) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 30,r.val<17 → r≠1 → store r=[])
    (e19 : store 19=[]) (e27 : store 27=[])
    (nodes : List Executable.Node) (index : Fin nodes.length)
    (suffix : List Bool) (input : store 17=Encoding.sequence Encoding.node nodes++suffix)
    (counter : (store 18).length=index.val)
    (old next : Nat) (oldAt : store 22=old.bits) (nextAt : store 23=next.bits) :
    ∃ time ≤ 8000*((store 17).length+old.size+next.size+1)^4,
      Executes maskItem store time (maskItemStore store nodes[index] old next):=by
  obtain ⟨headerTime,headerBound,headerRun⟩:=supplyHeader_executes store accepted tail status work e19
    nodes index suffix input counter
  let node:=nodes[index]
  let parsed:=supplyHeaderStore store node
  let incoming:=(Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode node.incoming
  have parsing:=unframe_canonical_executes 27 19 27 4 (by decide) (by decide) (by decide)
    parsed node.degree.bits incoming
    (by simp [parsed,supplyHeaderStore,DagValidation.nodeSuffix,incoming,Encoding.natural])
    (by simp [parsed,supplyHeaderStore,work])
  have degreeEmpty : parsed 27=[]:=by simp [parsed,supplyHeaderStore,e27]
  rw [degreeEmpty,List.append_nil] at parsing
  let withDegree:=Function.update (Function.update parsed 19 incoming) 27 node.degree.bits
  obtain ⟨fieldTime,fieldBound,fieldRun⟩:=maskFields_executes withDegree node old next
    (by simp [withDegree,parsed,supplyHeaderStore])
    (by simp [withDegree,parsed,supplyHeaderStore,oldAt])
    (by simp [withDegree,parsed,supplyHeaderStore,nextAt])
    (by simp [withDegree])
    (by simp [withDegree,parsed,supplyHeaderStore,work])
    (by simp [withDegree,parsed,supplyHeaderStore,work])
    (by simp [withDegree,parsed,supplyHeaderStore,work])
  let masked:=maskFieldsStore withDegree node old next
  have metadata:=DagValidation.node_metadata_size_le node
  have degreeSize : node.degree.size ≤ (Encoding.node.encode node).length:=by
    rw [Encoding.node_length]
    unfold Encoding.nodeBits
    omega
  have suffixSize:=DagValidation.nodeSuffix_length_le node
  have incomingSize : incoming.length ≤ (Encoding.node.encode node).length:=by
    change (Encoding.natural.encode node.degree++incoming).length ≤ _ at suffixSize
    simp only [List.length_append] at suffixSize
    omega
  have positive : 0<(Encoding.node.encode node).length:=by
    rw [Encoding.node_length]
    unfold Encoding.nodeBits
    omega
  have cleanupBound (r : Fin 30) (member : r∈maskMetadata) :
      (masked r).length ≤ (Encoding.node.encode node).length:=by
    simp only [maskMetadata,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl
    · change node.level.bits.length ≤ _;rw [Encoding.bits_length];omega
    · change (DagValidation.parentCode node).bits.length ≤ _;rw [Encoding.bits_length];omega
    · change 1 ≤ _;omega
    · change incoming.length ≤ _;exact incomingSize
    · change node.degree.bits.length ≤ _;rw [Encoding.bits_length];exact degreeSize
  obtain ⟨clearTime,clearBound,clearing⟩:=DagValidation.clear_selected_executes maskMetadata masked
    (Encoding.node.encode node).length cleanupBound
  let cleaned:=clearedStore maskMetadata masked
  have pushing:=pushBit_executes (18:Fin 30) true cleaned
  have indexAt : cleaned 18=store 18:=by
    simp [cleaned,clearedStore,maskMetadata,masked,maskFieldsStore,withDegree,parsed,supplyHeaderStore]
  rw [indexAt] at pushing
  have final : Function.update cleaned 18 (true::store 18)=maskItemStore store node old next:=by
    funext r
    fin_cases r <;> simp [cleaned,clearedStore,maskMetadata,masked,maskFieldsStore,withDegree,parsed,
      supplyHeaderStore,maskItemStore,work,e19,e27]
  rw [final] at pushing
  have entry:=DagValidation.node_sequence_member_le nodes node (List.getElem_mem index.isLt)
  have nodeLength : (Encoding.node.encode node).length ≤ (store 17).length:=by
    rw [input,List.length_append]
    omega
  let S:=(store 17).length+old.size+next.size+1
  have headerLimit : headerTime ≤ 7000*S^4:=by
    apply headerBound.trans
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [S];omega) 4)
  have fieldLimit : fieldTime ≤ 40*S:=by
    apply fieldBound.trans
    dsimp only [S]
    omega
  have linear : S ≤ S^4:=Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^4:=Nat.one_le_pow _ _ (by dsimp only [S];omega)
  change clearTime ≤ 5*((Encoding.node.encode node).length+2) at clearBound
  refine ⟨_,?_,headerRun.sequence (parsing.sequence (fieldRun.sequence (clearing.sequence pushing)))⟩
  simp only [Encoding.bits_length]
  change _ ≤ 8000*S^4
  dsimp only [S] at headerLimit fieldLimit linear one ⊢
  omega
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
def maskRange (nodes : List Executable.Node) (predicate : Executable.Node → Bool) : Nat → Nat → List Bool
  | _,0=>[]
  | start,count+1=>predicate (nodes[start]?.getD default)::maskRange nodes predicate (start+1) count
@[simp] theorem maskRange_length (nodes : List Executable.Node) (predicate : Executable.Node → Bool)
    (start count : Nat) : (maskRange nodes predicate start count).length=count:=by
  induction count generalizing start with
  | zero=>rfl
  | succ count ih=>simp [maskRange,ih]
def maskLoopStore (store : Store 28) (nodes : List Executable.Node) (old next start count : Nat) : Store 28:=
  Function.update (Function.update (Function.update (Function.update (Function.update store 21 [])
    24 ((maskRange nodes (fun node=>decide (node.level=old)) start count).reverse++store 24))
    25 ((maskRange nodes (fun node=>decide (node.level=next)) start count).reverse++store 25))
    26 ((maskRange nodes (fun node=>decide (0<node.degree)) start count).reverse++store 26))
    18 (List.replicate count true++store 18)
theorem maskLoop_executes (store : Store 28) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 30,r.val<17 → r≠1 → store r=[])
    (e19 : store 19=[]) (e27 : store 27=[])
    (nodes : List Executable.Node) (start : Nat) (counter : List Bool)
    (inside : start+counter.length ≤ nodes.length)
    (suffix : List Bool) (input : store 17=Encoding.sequence Encoding.node nodes++suffix)
    (indexAt : (store 18).length=start) (counted : store 21=counter)
    (old next : Nat) (oldAt : store 22=old.bits) (nextAt : store 23=next.bits) :
    ∃ time ≤ counter.length*(8000*((store 17).length+old.size+next.size+1)^4+2)+1,
      Executes (forEach 21 maskItem) store time (maskLoopStore store nodes old next start counter.length):=by
  induction counter generalizing store start with
  | nil=>
    obtain ⟨ran,halted⟩:=repeat_empty (21:Fin 30) maskItem store counted
    have final : maskLoopStore store nodes old next start 0=store:=by
      funext r
      by_cases r18 : r=18 <;> by_cases r21 : r=21 <;> by_cases r24 : r=24 <;>
        by_cases r25 : r=25 <;> by_cases r26 : r=26 <;>
          simp [maskLoopStore,maskRange,r18,r21,r24,r25,r26,counted]
    exact ⟨1,by simp,⟨1,store⟩,ran,halted,final.symm⟩
  | cons bit counter ih=>
    have indexBound : start<nodes.length:=by simp only [List.length_cons] at inside;omega
    let index : Fin nodes.length:=⟨start,indexBound⟩
    let consumed:=Function.update store 21 counter
    have consumedWork (r : Fin 30) (small : r.val<17) (different : r≠1) : consumed r=[]:=by
      have n21 : r≠21:=by intro same;subst r;norm_num at small
      simp [consumed,n21,work r small different]
    obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalted,bodyStore⟩:=maskItem_executes consumed accepted tail
      (by simp [consumed,status]) consumedWork (by simp [consumed,e19]) (by simp [consumed,e27])
      nodes index suffix (by simp [consumed,input]) (by simp [consumed,index,indexAt])
      old next (by simp [consumed,oldAt]) (by simp [consumed,nextAt])
    let middle:=maskItemStore consumed nodes[index] old next
    have middleWork (r : Fin 30) (small : r.val<17) (different : r≠1) : middle r=[]:=by
      have n18 : r≠18:=by intro same;subst r;norm_num at small
      have n24 : r≠24:=by intro same;subst r;norm_num at small
      have n25 : r≠25:=by intro same;subst r;norm_num at small
      have n26 : r≠26:=by intro same;subst r;norm_num at small
      simp [middle,maskItemStore,maskFieldsStore,n18,n24,n25,n26,consumedWork r small different]
    have sourceSame : middle 17=store 17:=by simp [middle,maskItemStore,maskFieldsStore,consumed]
    obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalted,tailStore⟩:=ih middle
      (by simp [middle,maskItemStore,maskFieldsStore,consumed,status]) middleWork
      (by simp [middle,maskItemStore,maskFieldsStore,consumed,e19])
      (by simp [middle,maskItemStore,maskFieldsStore,consumed,e27]) (start+1)
      (by simp only [List.length_cons] at inside;omega) (sourceSame.trans input)
      (by simp [middle,maskItemStore,maskFieldsStore,consumed,indexAt])
      (by simp [middle,maskItemStore,maskFieldsStore,consumed])
      (by simp [middle,maskItemStore,maskFieldsStore,consumed,oldAt])
      (by simp [middle,maskItemStore,maskFieldsStore,consumed,nextAt])
    have firstRun:=repeat_iteration (21:Fin 30) maskItem store bit counter counted bodyTime finishBody bodyRun bodyHalted
    have selected : nodes[index]=nodes[start]?.getD default:=by simp [index,indexBound]
    have final : maskLoopStore middle nodes old next (start+1) counter.length=
        maskLoopStore store nodes old next start (bit::counter).length:=by
      funext r
      by_cases r18 : r=18 <;> by_cases r21 : r=21 <;> by_cases r24 : r=24 <;>
        by_cases r25 : r=25 <;> by_cases r26 : r=26 <;>
          simp [maskLoopStore,maskRange,middle,maskItemStore,maskFieldsStore,consumed,selected,
            r18,r21,r24,r25,r26,List.replicate_succ',List.append_assoc]
    refine ⟨bodyTime+2+tailTime,?_,finishTail,?_,tailHalted,tailStore.trans final⟩
    · rw [sourceSame] at tailBound
      have same : consumed 17=store 17:=by simp [consumed]
      rw [same] at bodyBound
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    · rw [Machine.run_add,firstRun,Option.bind_some,bodyStore]
      exact tailRun
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
theorem maskRange_map (nodes : List Executable.Node) (predicate : Executable.Node → Bool)
    (start count : Nat) : maskRange nodes predicate start count=
      (List.range count).map (fun i=>predicate (nodes[start+i]?.getD default)):=by
  induction count generalizing start with
  | zero=>rfl
  | succ count ih=>
    simp only [maskRange,ih,List.range_succ_eq_map,List.map_cons,List.map_map,Nat.add_zero]
    congr 1
    apply congrArg (fun f=>(List.range count).map f)
    funext i
    rw [show start+1+i=start+(i+1) by omega]
    rfl
theorem maskRange_all (nodes : List Executable.Node) (predicate : Executable.Node → Bool) :
    maskRange nodes predicate 0 nodes.length=nodes.map predicate:=by
  rw [maskRange_map]
  apply List.ext_getElem
  · simp
  · intro i left right
    have inside : i<nodes.length:=by simpa using left
    simp only [List.getElem_map,List.getElem_range,Nat.zero_add,List.getElem?_eq_getElem inside,Option.getD_some]
def maskTable : Routine 28:=sequence (ofProgram (ListPrograms.copyProgram 27 20 21 4))
  (sequence (forEach 21 maskItem) (sequence (clear 18)
    (sequence (ofProgram (ListPrograms.reverseProgram 28 24 27))
      (sequence (ofProgram (ListPrograms.reverseProgram 28 25 28))
        (ofProgram (ListPrograms.reverseProgram 28 26 29))))))
def maskTableStore (store : Store 28) (nodes : List Executable.Node) (old next : Nat) : Store 28:=
  Function.update (Function.update (Function.update store
    27 (nodes.map (fun node=>decide (node.level=old))))
    28 (nodes.map (fun node=>decide (node.level=next))))
    29 (nodes.map (fun node=>decide (0<node.degree)))
theorem maskTable_executes (store : Store 28) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 30,r.val<17 → r≠1 → store r=[])
    (e18 : store 18=[]) (e19 : store 19=[]) (e21 : store 21=[])
    (e24 : store 24=[]) (e25 : store 25=[]) (e26 : store 26=[])
    (e27 : store 27=[]) (e28 : store 28=[]) (e29 : store 29=[])
    (nodes : List Executable.Node) (suffix : List Bool)
    (input : store 17=Encoding.sequence Encoding.node nodes++suffix)
    (count : (store 20).length=nodes.length)
    (old next : Nat) (oldAt : store 22=old.bits) (nextAt : store 23=next.bits) :
    ∃ time ≤ 9000*((store 17).length+old.size+next.size+1)^5,
      Executes maskTable store time (maskTableStore store nodes old next):=by
  have copying:=copy_executes 27 20 21 4 (by decide) (by decide) (by decide) store (work 4 (by decide) (by decide))
  rw [e21,List.append_nil] at copying
  let prepared:=Function.update store 21 (store 20)
  have preparedWork (r : Fin 30) (small : r.val<17) (different : r≠1) : prepared r=[]:=by
    have ne : r≠21:=by intro same;subst r;norm_num at small
    simp [prepared,ne,work r small different]
  obtain ⟨loopTime,loopBound,loopRun⟩:=maskLoop_executes prepared accepted tail
    (by simp [prepared,status]) preparedWork (by simp [prepared,e19]) (by simp [prepared,e27])
    nodes 0 (store 20) (by omega) suffix (by simp [prepared,input])
    (by simp [prepared,e18]) (by simp [prepared]) old next (by simp [prepared,oldAt]) (by simp [prepared,nextAt])
  rw [count] at loopRun loopBound
  let scanned:=maskLoopStore prepared nodes old next 0 nodes.length
  have cleaning:=clear_executes (18:Fin 30) scanned
  have indexAt : scanned 18=List.replicate nodes.length true:=by simp [scanned,maskLoopStore,prepared,e18]
  rw [indexAt,List.length_replicate] at cleaning
  let cleaned:=Function.update scanned 18 []
  have first:=reverse_executes 28 24 27 (by decide) cleaned
  have oldMask : cleaned 24=(nodes.map (fun node=>decide (node.level=old))).reverse:=by
    simp [cleaned,scanned,maskLoopStore,prepared,e24,maskRange_all]
  have firstEmpty : cleaned 27=[]:=by simp [cleaned,scanned,maskLoopStore,prepared,e27]
  rw [oldMask,firstEmpty,List.append_nil,List.reverse_reverse,List.length_reverse,List.length_map] at first
  let oldDone:=Function.update (Function.update cleaned 24 []) 27 (nodes.map (fun node=>decide (node.level=old)))
  have second:=reverse_executes 28 25 28 (by decide) oldDone
  have newMask : oldDone 25=(nodes.map (fun node=>decide (node.level=next))).reverse:=by
    simp [oldDone,cleaned,scanned,maskLoopStore,prepared,e25,maskRange_all]
  have secondEmpty : oldDone 28=[]:=by simp [oldDone,cleaned,scanned,maskLoopStore,prepared,e28]
  rw [newMask,secondEmpty,List.append_nil,List.reverse_reverse,List.length_reverse,List.length_map] at second
  let newDone:=Function.update (Function.update oldDone 25 []) 28 (nodes.map (fun node=>decide (node.level=next)))
  have third:=reverse_executes 28 26 29 (by decide) newDone
  have degreeMask : newDone 26=(nodes.map (fun node=>decide (0<node.degree))).reverse:=by
    simp [newDone,oldDone,cleaned,scanned,maskLoopStore,prepared,e26,maskRange_all]
  have thirdEmpty : newDone 29=[]:=by simp [newDone,oldDone,cleaned,scanned,maskLoopStore,prepared,e29]
  rw [degreeMask,thirdEmpty,List.append_nil,List.reverse_reverse,List.length_reverse,List.length_map] at third
  have final : Function.update (Function.update newDone 26 []) 29 (nodes.map (fun node=>decide (0<node.degree)))=
      maskTableStore store nodes old next:=by
    funext r
    fin_cases r <;> simp [newDone,oldDone,cleaned,scanned,maskLoopStore,prepared,maskTableStore,
      e18,e21,e24,e25,e26]
  rw [final] at third
  have nodeCount:=DagValidation.node_sequence_count_le nodes
  have lengthBound : nodes.length ≤ (store 17).length:=by rw [input,List.length_append];omega
  let S:=(store 17).length+old.size+next.size+1
  have width : nodes.length ≤ S:=by dsimp only [S];omega
  have loopLimit : loopTime ≤ 8000*S^5+2*S+1:=by
    have same : prepared 17=store 17:=by simp [prepared]
    rw [same] at loopBound
    have b : loopTime ≤ S*(8000*S^4+2)+1:=by
      apply loopBound.trans
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ width) 1
    have expansion (x : Nat) : x*(8000*x^4+2)+1=8000*x^5+2*x+1:=by ring
    exact expansion S ▸ b
  have linear : S ≤ S^5:=Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^5:=Nat.one_le_pow _ _ (by dsimp only [S];omega)
  rw [count] at copying
  exact ⟨_,by change _ ≤ 9000*S^5;dsimp only [S] at loopLimit linear one ⊢;omega,
    copying.sequence (loopRun.sequence (cleaning.sequence (first.sequence (second.sequence third))))⟩
end Counting.StackMachine.RealizabilityCheck
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.RealizabilityVerifier.CompactGraph
open Counting.Executable
abbrev Slot (vista : Vista) := Fin (vista.nodes.size + 1)
def isNew (vista : Vista) (r : Nat) (i : Slot vista) : Bool :=
  decide (i.val < vista.nodes.size ∧ (vista.node i.val).level = r + 1)
def isOld (vista : Vista) (r : Nat) (i : Slot vista) : Bool :=
  decide (i.val < vista.nodes.size ∧ (vista.node i.val).level = r)
def isOutside (N : Nat) (vista : Vista) (weights : Array Nat) (r : Nat)
    (i : Slot vista) : Bool :=
  decide (i.val = vista.nodes.size ∧ 0 < hidden N vista weights r)
def active (N : Nat) (vista : Vista) (weights : Array Nat) (r : Nat)
    (i : Slot vista) : Bool :=
  isNew vista r i || isOld vista r i || isOutside N vista weights r i
abbrev Vertex (N : Nat) (vista : Vista) (weights : Array Nat) (r : Nat) :=
  {i : Slot vista // active N vista weights r i = true}
def arc (N : Nat) (vista : Vista) (weights : Array Nat) (r : Nat)
    (x y : Slot vista) : Bool :=
  (isNew vista r x && isOld vista r y &&
    ((vista.node x.val).parent == some y.val && 0 < (vista.node x.val).degree)) ||
  (isOld vista r x && isNew vista r y && 0 < countFrom (vista.node y.val) x.val) ||
  (isOutside N vista weights r x && isOld vista r y && 0 < leaving vista weights r y.val) ||
  (isOld vista r x && isOutside N vista weights r y &&
    (0 < leaving vista weights r x.val || demand vista weights r x.val < supply vista weights r x.val))
def embedSlot (N : Nat) (vista : Vista) (weights : Array Nat) (r : Nat) :
    RoundVertex N vista weights r → Slot vista
  | .inl v => ⟨v.val.val, by have := v.val.isLt; omega⟩
  | .inr (.inl u) => ⟨u.val.val, by have := u.val.isLt; omega⟩
  | .inr (.inr _) => ⟨vista.nodes.size, by omega⟩
theorem outside_positive (N : Nat) (vista : Vista) (weights : Array Nat) (r : Nat)
    (i : Fin (outsideSize N vista weights r)) : 0 < hidden N vista weights r := by
  have bound := i.isLt
  unfold outsideSize at bound
  split_ifs at bound with positive
  · exact positive
  · omega
@[simp] theorem embed_new_roles (N : Nat) (vista : Vista) (weights : Array Nat) (r : Nat)
    (v : LevelIndex vista (r + 1)) :
    isNew vista r (embedSlot N vista weights r (.inl v)) = true ∧
    isOld vista r (embedSlot N vista weights r (.inl v)) = false ∧
    isOutside N vista weights r (embedSlot N vista weights r (.inl v)) = false := by
  have inside := v.val.isLt
  have level := v.property
  simp [isNew,isOld,isOutside,embedSlot,inside,level,show v.val.val ≠ vista.nodes.size by omega]
@[simp] theorem embed_old_roles (N : Nat) (vista : Vista) (weights : Array Nat) (r : Nat)
    (u : LevelIndex vista r) :
    isNew vista r (embedSlot N vista weights r (.inr (.inl u))) = false ∧
    isOld vista r (embedSlot N vista weights r (.inr (.inl u))) = true ∧
    isOutside N vista weights r (embedSlot N vista weights r (.inr (.inl u))) = false := by
  have inside := u.val.isLt
  have level := u.property
  simp [isNew,isOld,isOutside,embedSlot,inside,level,show u.val.val ≠ vista.nodes.size by omega]
@[simp] theorem embed_outside_roles (N : Nat) (vista : Vista) (weights : Array Nat) (r : Nat)
    (i : Fin (outsideSize N vista weights r)) :
    isNew vista r (embedSlot N vista weights r (.inr (.inr i))) = false ∧
    isOld vista r (embedSlot N vista weights r (.inr (.inr i))) = false ∧
    isOutside N vista weights r (embedSlot N vista weights r (.inr (.inr i))) = true := by
  simp [isNew,isOld,isOutside,embedSlot,outside_positive N vista weights r i]
theorem embed_active (N : Nat) (vista : Vista) (weights : Array Nat) (r : Nat)
    (v : RoundVertex N vista weights r) : active N vista weights r (embedSlot N vista weights r v) = true := by
  rcases v with v | u | i
  · obtain ⟨hn,ho,hx⟩ := embed_new_roles N vista weights r v
    simp only [active,hn,ho,hx,Bool.true_or]
  · obtain ⟨hn,ho,hx⟩ := embed_old_roles N vista weights r u
    simp only [active,hn,ho,hx,Bool.false_or,Bool.true_or]
  · obtain ⟨hn,ho,hx⟩ := embed_outside_roles N vista weights r i
    simp only [active,hn,ho,hx,Bool.false_or]
def embed (N : Nat) (vista : Vista) (weights : Array Nat) (r : Nat)
    (v : RoundVertex N vista weights r) : Vertex N vista weights r :=
  ⟨embedSlot N vista weights r v,embed_active N vista weights r v⟩
theorem embed_injective (N : Nat) (vista : Vista) (weights : Array Nat) (r : Nat) :
    Function.Injective (embed N vista weights r) := by
  intro x y same
  have values := congrArg (fun v : Vertex N vista weights r => v.val.val) same
  rcases x with v | u | i <;> rcases y with w | z | j
  all_goals change _ = _ at values
  · congr 1; apply Subtype.ext; exact Fin.ext values
  · have hv := v.property; have hz := z.property
    change v.val.val = z.val.val at values
    rw [values] at hv
    omega
  · have bound := v.val.isLt; change v.val.val = vista.nodes.size at values; omega
  · have hu := u.property; have hw := w.property
    change u.val.val = w.val.val at values
    rw [values] at hu
    omega
  · congr 2; apply Subtype.ext; exact Fin.ext values
  · have bound := u.val.isLt; change u.val.val = vista.nodes.size at values; omega
  · have bound := w.val.isLt; change vista.nodes.size = w.val.val at values; omega
  · have bound := z.val.isLt; change vista.nodes.size = z.val.val at values; omega
  · have hi := i.isLt; have hj := j.isLt
    unfold outsideSize at hi hj
    split_ifs at hi hj <;> congr 2 <;> apply Fin.ext <;> omega
theorem embed_surjective (N : Nat) (vista : Vista) (weights : Array Nat) (r : Nat) :
    Function.Surjective (embed N vista weights r) := by
  intro x
  have isActive := x.property
  simp only [active,Bool.or_eq_true,isNew,isOld,isOutside,decide_eq_true_eq] at isActive
  rcases isActive with (⟨inside,level⟩ | ⟨inside,level⟩) | ⟨last,positive⟩
  · refine ⟨.inl ⟨⟨x.val.val,inside⟩,level⟩,?_⟩
    apply Subtype.ext; apply Fin.ext; rfl
  · refine ⟨.inr (.inl ⟨⟨x.val.val,inside⟩,level⟩),?_⟩
    apply Subtype.ext; apply Fin.ext; rfl
  · refine ⟨.inr (.inr ⟨0,by simp [outsideSize,positive]⟩),?_⟩
    apply Subtype.ext; apply Fin.ext; exact last.symm
noncomputable def vertexEquiv (N : Nat) (vista : Vista) (weights : Array Nat) (r : Nat) :
    RoundVertex N vista weights r ≃ Vertex N vista weights r :=
  Equiv.ofBijective (embed N vista weights r)
    ⟨embed_injective N vista weights r,embed_surjective N vista weights r⟩
@[simp] theorem isNew_embed (N : Nat) (vista : Vista) (weights : Array Nat) (r : Nat)
    (v : RoundVertex N vista weights r) :
    isNew vista r (embedSlot N vista weights r v) =
      match v with | .inl _ => true | _ => false := by
  rcases v with v | u | i
  · exact (embed_new_roles N vista weights r v).1
  · exact (embed_old_roles N vista weights r u).1
  · exact (embed_outside_roles N vista weights r i).1
@[simp] theorem isOld_embed (N : Nat) (vista : Vista) (weights : Array Nat) (r : Nat)
    (v : RoundVertex N vista weights r) :
    isOld vista r (embedSlot N vista weights r v) =
      match v with | .inr (.inl _) => true | _ => false := by
  rcases v with v | u | i
  · exact (embed_new_roles N vista weights r v).2.1
  · exact (embed_old_roles N vista weights r u).2.1
  · exact (embed_outside_roles N vista weights r i).2.1
@[simp] theorem isOutside_embed (N : Nat) (vista : Vista) (weights : Array Nat) (r : Nat)
    (v : RoundVertex N vista weights r) :
    isOutside N vista weights r (embedSlot N vista weights r v) =
      match v with | .inr (.inr _) => true | _ => false := by
  rcases v with v | u | i
  · exact (embed_new_roles N vista weights r v).2.2
  · exact (embed_old_roles N vista weights r u).2.2
  · exact (embed_outside_roles N vista weights r i).2.2
theorem arc_embed (N : Nat) (vista : Vista) (weights : Array Nat) (r : Nat)
    (x y : RoundVertex N vista weights r) :
    arc N vista weights r (embedSlot N vista weights r x) (embedSlot N vista weights r y) =
      roundArc N vista weights r x y := by
  rcases x with v | u | i <;> rcases y with w | z | j <;>
    simp only [arc,isNew_embed,isOld_embed,isOutside_embed,
      Bool.false_and,Bool.true_and,Bool.or_false,Bool.false_or,Bool.and_false,Bool.and_true] <;> rfl
theorem connected_equivalent (N : Nat) (vista : Vista) (weights : Array Nat) (r : Nat) :
    DirectedCounting.StronglyConnected (fun x y => roundArc N vista weights r x y = true) ↔
    DirectedCounting.StronglyConnected (fun x y : Vertex N vista weights r =>
      arc N vista weights r x.val y.val = true) := by
  apply connected_equiv (vertexEquiv N vista weights r)
  intro x y
  change roundArc N vista weights r x y = true ↔
    arc N vista weights r (embedSlot N vista weights r x) (embedSlot N vista weights r y) = true
  rw [arc_embed]
theorem arc_active (N : Nat) (vista : Vista) (weights : Array Nat) (r : Nat)
    (x y : Slot vista) (edge : arc N vista weights r x y = true) :
    active N vista weights r x = true ∧ active N vista weights r y = true := by
  simp only [arc,Bool.or_eq_true,Bool.and_eq_true] at edge
  simp only [active,Bool.or_eq_true]
  rcases edge with ((⟨⟨xn,yo⟩,_⟩ | ⟨⟨xo,yn⟩,_⟩) | ⟨⟨xx,yo⟩,_⟩) | ⟨⟨xo,yx⟩,_⟩
  · exact ⟨Or.inl (Or.inl xn),Or.inl (Or.inr yo)⟩
  · exact ⟨Or.inl (Or.inr xo),Or.inl (Or.inl yn)⟩
  · exact ⟨Or.inr xx,Or.inl (Or.inr yo)⟩
  · exact ⟨Or.inl (Or.inr xo),Or.inr yx⟩
theorem vertex_card_bound (N : Nat) (vista : Vista) (weights : Array Nat) (r : Nat) :
    Fintype.card (Vertex N vista weights r) ≤ vista.nodes.size + 1 := by
  exact (Fintype.card_subtype_le _).trans (by simp [Slot])
theorem roundVertex_card_sharp (N : Nat) (vista : Vista) (weights : Array Nat) (r : Nat) :
    Fintype.card (RoundVertex N vista weights r) ≤ vista.nodes.size + 1 := by
  rw [Fintype.card_congr (vertexEquiv N vista weights r)]
  exact vertex_card_bound N vista weights r
def check (N : Nat) (vista : Vista) (weights : Array Nat) (r : Nat) : Bool :=
  activeConnectedCheck (active N vista weights r) (arc N vista weights r)
theorem check_iff (N : Nat) (vista : Vista) (weights : Array Nat) (r : Nat) :
    check N vista weights r = true ↔ connectedCheck (roundArc N vista weights r) = true := by
  rw [check,activeConnectedCheck_iff _ _ (fun x y edge => (arc_active N vista weights r x y edge).2),
    connectedCheck_iff]
  exact (connected_equivalent N vista weights r).symm
theorem check_eq (N : Nat) (vista : Vista) (weights : Array Nat) (r : Nat) :
    check N vista weights r = connectedCheck (roundArc N vista weights r) := by
  have same := check_iff N vista weights r
  cases h : check N vista weights r <;> cases g : connectedCheck (roundArc N vista weights r) <;>
    simp_all
end Counting.RealizabilityVerifier.CompactGraph
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Compare
def preservingLengthEquality (extra : Nat) (roles : Fin 6 ↪ Fin (extra+6)) : Routine (extra+4) :=
  Routine.sequence
    (Routine.ofProgram (Unary.lengthProgram (extra+3) (roles 0) (roles 3) (roles 5)))
    (Routine.sequence
      (Routine.ofProgram (ListPrograms.copyProgram (extra+3) (roles 1) (roles 4) (roles 5)))
      (Routine.ofProgram (equalityProgram (extra+4) (roles 3) (roles 4) (roles 2))))
def preservingLengthEqualityCost (a b : List Bool) : Nat := 5*a.length+2+1+(5*b.length+2+1+equalityCost (List.replicate a.length true) b)
theorem preservingLengthEqualityCost_le (a b : List Bool) :
    preservingLengthEqualityCost a b ≤ 6*(a.length+b.length)+11 := by
  have bounded := equalityCost_le (List.replicate a.length true) b
  simp only [List.length_replicate] at bounded
  dsimp only [preservingLengthEqualityCost]
  omega
theorem preservingLengthEquality_executes (extra : Nat) (roles : Fin 6 ↪ Fin (extra+6))
    (store : Fin (extra+6) → List Bool)
    (leftEmpty : store (roles 3) = []) (rightEmpty : store (roles 4) = [])
    (workEmpty : store (roles 5) = [])
    (unary : store (roles 1)=List.replicate (store (roles 1)).length true) :
    Routine.Executes (preservingLengthEquality extra roles) store
      (preservingLengthEqualityCost (store (roles 0)) (store (roles 1)))
      (Function.update store (roles 2) (decide ((store (roles 0)).length=(store (roles 1)).length)::store (roles 2))) := by
  have distinct (i j : Fin 6) (h : i ≠ j) : roles i ≠ roles j :=
    fun equal => h (roles.injective equal)
  let first := Function.update store (roles 3) (List.replicate (store (roles 0)).length true)
  let second := Function.update first (roles 4) (store (roles 1))
  have copiedLeft : Routine.Executes
      (Routine.ofProgram (Unary.lengthProgram (extra+3) (roles 0) (roles 3) (roles 5)))
      store (5*(store (roles 0)).length+2) first := by
    simpa +instances only [Unary.lengthProgram,first,leftEmpty,List.append_nil] using
      Routine.length_executes (extra+3) (roles 0) (roles 3) (roles 5)
        (distinct 0 3 (by decide)) (distinct 0 5 (by decide)) (distinct 3 5 (by decide)) store workEmpty
  have firstAt (i : Fin 6) (h : i ≠ 3) : first (roles i) = store (roles i) := by
    simp only [first,Function.update_of_ne (distinct i 3 h)]
  have copiedRight : Routine.Executes
      (Routine.ofProgram (ListPrograms.copyProgram (extra+3) (roles 1) (roles 4) (roles 5)))
      first (5*(store (roles 1)).length+2) second := by
    have run := Routine.copy_executes (extra+3) (roles 1) (roles 4) (roles 5)
      (distinct 1 4 (by decide)) (distinct 1 5 (by decide)) (distinct 4 5 (by decide)) first
      (by rw [firstAt 5 (by decide),workEmpty])
    simpa +instances only [ListPrograms.copyProgram,firstAt 1 (by decide),firstAt 4 (by decide),rightEmpty,List.append_nil,second] using run
  have secondLeft : second (roles 3) = List.replicate (store (roles 0)).length true := by
    simp only [second,Function.update_of_ne (distinct 3 4 (by decide)),first,Function.update_self]
  have secondRight : second (roles 4) = store (roles 1) := by simp only [second,Function.update_self]
  have secondOutput : second (roles 2) = store (roles 2) := by
    simp only [second,Function.update_of_ne (distinct 2 4 (by decide)),firstAt 2 (by decide)]
  have compared := equality_executes (extra+4) (roles 3) (roles 4) (roles 2)
    (distinct 3 4 (by decide)) (distinct 3 2 (by decide)) (distinct 4 2 (by decide)) second
  simp +instances only [equalityProgram] at compared
  rw [secondLeft,secondRight,secondOutput] at compared
  have restored : Function.update (Function.update second (roles 3) []) (roles 4) [] = store := by
    funext r
    by_cases a : r=roles 3
    · subst r
      simp only [Function.update_of_ne (distinct 3 4 (by decide)),Function.update_self,leftEmpty]
    · by_cases b : r=roles 4
      · subst r; simp only [Function.update_self,rightEmpty]
      · simp only [Function.update_of_ne b,Function.update_of_ne a,second,first]
  rw [restored] at compared
  have same : List.replicate (store (roles 0)).length true=store (roles 1) ↔
      (store (roles 0)).length=(store (roles 1)).length := by
    constructor
    · intro equal
      simpa only [List.length_replicate] using congrArg List.length equal
    · intro equal
      rw [equal,←unary]
  have flag : decide (List.replicate (store (roles 0)).length true=store (roles 1)) =
      decide ((store (roles 0)).length=(store (roles 1)).length) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using same
  rw [flag] at compared
  exact copiedLeft.sequence (copiedRight.sequence compared)
end Counting.StackMachine.Compare
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RealizabilityCheck
open Routine
def statusOutput : Routine 98 := ofProgram (ListPrograms.reverseProgram 98 85 1)
theorem statusOutput_executes (store : Store 98) (answer : Bool)
    (empty : store 1=[]) (status : store 85=[answer]) :
    ∃ result : Store 98, Executes statusOutput store 3 result ∧ result 1=[answer] := by
  have run := reverse_executes 98 (85:Fin 100) 1 (by decide) store
  rw [status,empty] at run
  simpa only [List.length_singleton,List.reverse_singleton,List.append_nil] using
    (show ∃ result,Executes statusOutput store (2*1+1) result ∧ result 1=[answer] from
      ⟨_,run,by simp⟩)
end Counting.StackMachine.RealizabilityCheck
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting
open DirectedCounting
open scoped BigOperators
theorem leaderCount_equiv {V W : Type} [Fintype V] [Fintype W]
    (e : V ≃ W) (left : V → Bool) (right : W → Bool)
    (labels : ∀ x, left x = right (e x)) : leaderCount left = leaderCount right := by
  classical
  simp only [leaderCount, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Fintype.sum_equiv e _ _ (fun x => by rw [labels x])
theorem connected_equiv {V W : Type} (e : V ≃ W) (left : V → V → Nat) (right : W → W → Nat)
    (edges : ∀ x y, left x y = right (e x) (e y))
    (connected : StronglyConnected (fun x y => 0 < right x y)) :
    StronglyConnected (fun x y => 0 < left x y) := by
  intro x y
  have path := Relation.ReflTransGen.lift e.symm
    (show (fun u v => 0 < right u v) ≤
      Function.onFun (fun u v => 0 < left u v) e.symm from by
        intro u v positive
        simpa only [Function.onFun, edges, e.apply_symm_apply] using positive)
    (e x) (e y) (connected (e x) (e y))
  simpa only [Function.onFun, e.symm_apply_apply] using path
theorem history_equiv {V W : Type} [Fintype V] [Fintype W]
    (e : V ≃ W) (G : Nat → V → V → Nat) (H : Nat → W → W → Nat)
    (left : V → Bool) (right : W → Bool) (t : Nat)
    (labels : ∀ x, left x = right (e x))
    (edges : ∀ r, 0 < r → r ≤ t → ∀ x y, G r x y = H r (e x) (e y)) (x : V) :
    history G left t x = history H right t (e x) := by
  induction t generalizing x with
  | zero => exact labels x
  | succ t ih =>
      have earlier : ∀ y, history G left t y = history H right t (e y) :=
        fun y => ih (fun r positive within => edges r positive (by omega)) y
      change (_, _, _) = (_, _, _)
      apply Prod.ext (earlier x)
      apply Prod.ext
      · exact Fintype.sum_equiv e _ _ (fun y => edges (t+1) (by omega) le_rfl x y)
      · unfold incoming
        exact Fintype.sum_equiv e _ _ (fun y => by
          rw [edges (t+1) (by omega) le_rfl y x, earlier y])
end Counting
end


