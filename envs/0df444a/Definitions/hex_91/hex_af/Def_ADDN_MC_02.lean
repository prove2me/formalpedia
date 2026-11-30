-- Prove2me | Definitions.hex_91.hex_af.Def_ADDN_MC_02
-- name    : ADDN_MC_02
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:14:39.458938+00:00
-- url     : https://prove2.me/theorems/91af1e64-24b0-495f-890b-7ffb43948c06
-- title:
--   ADDN library part MC-2
-- statement:
--   Part 2 of the linear chain `MC` (continuing chain `LB`) of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.MachineStackCleanup`, `Counting.StackCompilerComplete`, `Counting.StackCompare`, `Counting.StackComparePreserving`, `Counting.StackDagEmptyGuard`, `Counting.StackArithmeticBits`, `Counting.StackArithmeticProgram`, `Counting.StackArithmeticParse`, `Counting.StackArithmeticOutput`, `Counting.StackEncodingFrame`, `Counting.MachineFrame`, `Counting.MachineStride`, `Counting.MachineFrameBoot`, `Counting.StackEncodingUnframe`, `Counting.StackEncodingUnframeTotal`, `Counting.StackEncodingCanonical`, `Counting.StackEncodingNatural`, `Counting.StackEncodingFlagged`, `Counting.StackEncodingFlaggedCorrectness`, `Counting.StackEncodingRoutineInterfaces`, `Counting.StackEncodingFrameStore`, `Counting.StackUnframeCanonical`, `Counting.EncodingSigned`, `Counting.EncodingRationalRows`, `Counting.LinearSolver`, `Counting.StackRoutineRelocate`, `Counting.StackRoutineClean`, `Counting.StackNormalize`, `Counting.StackNaturalCall`, `Counting.StackBinarySubtractBits`, `Counting.StackBinaryDivisionBits`, `Counting.StackBinarySubtract`, `Counting.StackBinarySubtractRoutine`, `Counting.StackBitLoop`, `Counting.StackBinaryDivisionBody`, `Counting.StackBinaryDivisionLoop`, `Counting.StackEncodingPair`, `Counting.StackEncodingPairSemantics`, `Counting.StackBinaryDivisionParse`, `Counting.StackBinaryNormalize`, `Counting.StackRoutineMove`, `Counting.StackBinaryGcdReduce`, `Counting.StackBinaryGcdBody`, `Counting.StackRoutineUnary`, `Counting.StackBinaryGcdInitialize`, `Counting.BinaryEuclidIterations`, `Counting.StackBinaryGcdLoop`, `Counting.StackBinaryGcdOutput`, `Counting.StackBinaryAdd`, `Counting.StackBinaryAddRoutine`, `Counting.StackBinaryMultiplyBits`, `Counting.StackBinaryMultiplyBody`, `Counting.StackBinaryMultiplyLoop`, `Counting.StackBinaryMultiplyParse`, `Counting.StackBinaryMultiplyTotal`, `Counting.StackBinaryMultiplyOutput`, `Counting.StackBinaryDivisionOutput`, `Counting.StackNaturalCallArithmetic`, `Counting.StackSignedBits`, `Counting.StackSignedMagnitude`, `Counting.StackSignedAddition`, `Counting.StackSignedParser`, `Counting.StackSignedParseAddition`, `Counting.StackSignedOutput`, `Counting.RationalBinarySpecification`, `Counting.StackRationalReduce`, `Counting.StackRationalNormalize`, `Counting.StackRationalEncoding`, `Counting.StackRegisterFrames`, `Counting.StackRationalReader` in dependency order, each wrapped in its own section; it imports only the previous part.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_38.hex_d5.Def_ADDN_MC_01

section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Machine.StackCleanup
def program : Program where
  states := 10
  code state symbol := match state.val with
    | 0 => some (1, .write .blank)
    | 1 => some (2, .move .right)
    | 2 => if symbol = .separator then some (4, .write .mark) else some (3, .write .blank)
    | 3 => some (2, .move .right)
    | 4 => some (5, .move .right)
    | 5 => if symbol = .separator then some (6, .write .blank) else some (5, .move .right)
    | 6 => some (7, .move .right)
    | 7 => if symbol = .blank then some (8, .move .left) else some (6, .write .blank)
    | 8 => if symbol = .mark then some (9, .write .blank) else some (8, .move .left)
    | 9 => some (10, .move .right)
    | _ => none
  accept state := state == 10
def cleanAt (control : Control program) (left : List Symbol) (head : Symbol)
    (right : List Symbol) : Config program := ⟨control, ⟨left,head,right⟩⟩
def cleanData (control : Control program) (left data : List Symbol) : Config program :=
  cleanAt control left (data.headD .blank) data.tail
theorem erase_first (first : List Bool) (left rest : List Symbol) :
    run (step program) (2*first.length+2)
      (cleanData 2 left (first.map bitSymbol ++ .separator::rest)) =
      some (cleanData 5 (.mark :: (List.replicate first.length .blank++left)) rest) := by
  induction first generalizing left with
  | nil => rfl
  | cons bit first ih =>
      have two : run (step program) 2
          (cleanData 2 left ((bit::first).map bitSymbol ++ .separator::rest)) =
          some (cleanData 2 (.blank::left) (first.map bitSymbol ++ .separator::rest)) := by
        cases bit <;> rfl
      rw [List.length_cons, show 2*(first.length+1)+2 = 2+(2*first.length+2) by omega,
        run_add, two, Option.bind_some, ih]
      simp only [List.replicate_succ', List.append_assoc, List.singleton_append]
theorem scan_output (output : List Bool) (left rest : List Symbol) :
    run (step program) output.length
      (cleanData 5 left (output.map bitSymbol ++ .separator::rest)) =
      some (cleanAt 5 ((output.map bitSymbol).reverse++left) .separator rest) := by
  induction output generalizing left with
  | nil => rfl
  | cons bit output ih =>
      have first : step program (cleanData 5 left ((bit::output).map bitSymbol ++ .separator::rest)) =
          some (cleanData 5 (bitSymbol bit::left) (output.map bitSymbol ++ .separator::rest)) := by
        cases bit <;> rfl
      rw [List.length_cons, run, first, Option.bind_some, ih]
      simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
theorem erase_suffix (data left : List Symbol)
    (nonblank : ∀ symbol ∈ data, symbol ≠ .blank) :
    run (step program) (2*data.length) (cleanData 7 left data) =
      some (cleanAt 7 (List.replicate data.length .blank++left) .blank []) := by
  induction data generalizing left with
  | nil => rfl
  | cons symbol data ih =>
      have notBlank := nonblank symbol List.mem_cons_self
      have two : run (step program) 2 (cleanData 7 left (symbol::data)) =
          some (cleanData 7 (.blank::left) data) := by
        simp only [run, step, program, cleanData, cleanAt, List.headD_cons, List.tail_cons,
          notBlank, if_false, Tape.write, Tape.move]
        rfl
      rw [List.length_cons, show 2*(data.length+1)=2+2*data.length by omega,
        run_add, two, Option.bind_some,
        ih (.blank::left) (fun value member => nonblank value (List.mem_cons_of_mem symbol member))]
      simp only [List.replicate_succ', List.append_assoc, List.singleton_append]
theorem rewind (left erased : List Symbol) (head : Symbol) (right : List Symbol)
    (symbols : ∀ symbol ∈ left, symbol ≠ .mark) (current : head ≠ .mark) :
    run (step program) (left.length+1) (cleanAt 8 (left++(.mark::erased)) head right) =
      some (cleanAt 8 erased .mark (left.reverse++head::right)) := by
  induction left generalizing head right with
  | nil =>
      simp only [List.length_nil, List.nil_append, run, step, program, cleanAt, current,
        if_false, Tape.move, List.tail_cons, List.headD_cons]
      rfl
  | cons symbol left ih =>
      have notMark := symbols symbol List.mem_cons_self
      have next : step program (cleanAt 8 ((symbol::left)++(.mark::erased)) head right) =
          some (cleanAt 8 (left++(.mark::erased)) symbol (head::right)) := by
        simp only [step, program, cleanAt, current, if_false, Tape.move,
          List.cons_append, List.tail_cons, List.headD_cons]
        rfl
      rw [List.length_cons, Nat.add_right_comm _ 1 1, run, next, Option.bind_some,
        ih symbol (head::right) (fun value member => symbols value (List.mem_cons_of_mem symbol member)) notMark]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
theorem rewind_output (output : List Bool) (suffixLength : Nat) (erased : List Symbol) :
    run (step program) (suffixLength+output.length+2)
      (cleanAt 7 (List.replicate (suffixLength+1) .blank ++
        ((output.map bitSymbol).reverse ++ (.mark::erased))) .blank []) =
      some (cleanAt 8 erased .mark
        (output.map bitSymbol ++ List.replicate (suffixLength+2) .blank)) := by
  have first : step program
      (cleanAt 7 (List.replicate (suffixLength+1) .blank ++
        ((output.map bitSymbol).reverse ++ (.mark::erased))) .blank []) =
      some (cleanAt 8 (List.replicate suffixLength .blank ++
        ((output.map bitSymbol).reverse ++ (.mark::erased))) .blank [.blank]) := by
    simp only [List.replicate_succ, List.cons_append, step, program, cleanAt,
      if_true, Tape.move, List.tail_cons, List.headD_cons]
    rfl
  let before : List Symbol := List.replicate suffixLength .blank ++ (output.map bitSymbol).reverse
  have time : suffixLength+output.length+2 = (before.length+1)+1 := by simp [before]
  rw [time, run, first, Option.bind_some]
  rw [← List.append_assoc]
  change run (step program) (before.length+1)
    (cleanAt 8 (before++(.mark::erased)) .blank [.blank]) = _
  rw [rewind before erased .blank [.blank]]
  · simp only [before, List.reverse_append, List.reverse_reverse, List.reverse_replicate,
      List.append_assoc]
    rw [show List.replicate suffixLength Symbol.blank ++ [.blank,.blank] =
        List.replicate (suffixLength+2) .blank by rw [List.replicate_add]; rfl]
  · intro symbol member
    simp only [before, List.mem_append, List.mem_replicate, List.mem_reverse, List.mem_map] at member
    rcases member with ⟨_,rfl⟩ | ⟨bit,_,rfl⟩
    · decide
    · cases bit <;> decide
  · decide
def input (first output : List Bool) (tail : List Symbol) : Config program :=
  cleanAt 0 [] .mark
    (first.map bitSymbol ++ (.separator :: (output.map bitSymbol ++ (.separator::tail))))
def result (first output : List Bool) (tail : List Symbol) : Config program :=
  cleanData 10 (List.replicate (first.length+2) .blank)
    (output.map bitSymbol ++ List.replicate (tail.length+2) .blank)
theorem cleanup_run (first output : List Bool) (tail : List Symbol)
    (nonblank : ∀ symbol ∈ tail, symbol ≠ .blank) :
    run (step program) (2*first.length+2*output.length+3*tail.length+10)
      (input first output tail) = some (result first output tail) := by
  have setup : run (step program) 2 (input first output tail) =
      some (cleanData 2 [.blank]
        (first.map bitSymbol ++ .separator :: (output.map bitSymbol ++ .separator::tail))) := rfl
  have crossing : ∀ left, run (step program) 2 (cleanAt 5 left .separator tail) =
      some (cleanData 7 (.blank::left) tail) := fun _ => rfl
  have time : 2*first.length+2*output.length+3*tail.length+10 =
      2+((2*first.length+2)+(output.length+(2+(2*tail.length+((tail.length+output.length+2)+2))))) := by omega
  rw [time, run_add, setup, Option.bind_some, run_add, erase_first, Option.bind_some,
    run_add, scan_output, Option.bind_some, run_add, crossing, Option.bind_some,
    run_add, erase_suffix _ _ nonblank, Option.bind_some]
  have regroup : List.replicate tail.length Symbol.blank ++
      (.blank :: ((output.map bitSymbol).reverse ++
        (.mark :: (List.replicate first.length .blank ++ [.blank])))) =
      List.replicate (tail.length+1) .blank ++ ((output.map bitSymbol).reverse ++
        (.mark :: (List.replicate first.length .blank ++ [.blank]))) := by
    rw [List.replicate_succ', List.append_assoc, List.singleton_append]
  rw [regroup, run_add, rewind_output, Option.bind_some]
  have finish : ∀ erased data, run (step program) 2 (cleanAt 8 erased .mark data) =
      some (cleanData 10 (.blank::erased) data) := fun _ _ => rfl
  rw [finish]
  have erased : Symbol.blank :: (List.replicate first.length .blank ++ [.blank]) =
      List.replicate (first.length+2) .blank := by
    rw [← List.replicate_succ', ← List.replicate_succ]
  rw [erased]
  rfl
theorem cleanup_halted (first output : List Bool) (tail : List Symbol) :
    step program (result first output tail) = none := rfl
theorem trailing_blanks (word : List Symbol) (count : Nat) :
    Turing.ListBlank.mk (word++List.replicate count Symbol.blank) = Turing.ListBlank.mk word := by
  rw [← Turing.ListBlank.append_mk, blank_list_denotes, Turing.ListBlank.append_mk, List.append_nil]
theorem cleanData_denotes (control : Control program) (left data : List Symbol) :
    (cleanData control left data).tape.denotes = Turing.Tape.mk₂ left data := by
  cases data <;> rfl
theorem cleanup_tape (first output : List Bool) (tail : List Symbol) :
    (result first output tail).tape.denotes = Turing.Tape.mk₁ (output.map bitSymbol) := by
  rw [result, cleanData_denotes]
  unfold Turing.Tape.mk₂ Turing.Tape.mk₁
  rw [blank_list_denotes, trailing_blanks]
  rfl
theorem cleanup_steps_le (first output : List Bool) (tail : List Symbol) :
    2*first.length+2*output.length+3*tail.length+10 ≤
      3*(.mark :: (first.map bitSymbol ++ (.separator ::
        (output.map bitSymbol ++ (.separator::tail))))).length+1 := by
  simp only [List.length_cons, List.length_append, List.length_map]
  omega
theorem input_tape (first output : List Bool) (tail : List Symbol) :
    (input first output tail).tape.denotes =
      Turing.Tape.mk₁ (.mark :: (first.map bitSymbol ++ (.separator ::
        (output.map bitSymbol ++ (.separator::tail))))) := rfl
end Counting.Machine.StackCleanup
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Compiler
open Machine
def compile (program : StackMachine.Program) : Machine.Program :=
  Machine.compose (bootMachine program) StackCleanup.program
variable {program : StackMachine.Program}
theorem cleanup_config (config : StackMachine.Config program) :
    ∃ elapsed output, elapsed ≤ 3*config.encoded.length+1 ∧
      run (Machine.step StackCleanup.program) elapsed
        ⟨0,Tape.ofWord config.encoded⟩ = some output ∧
      Machine.step StackCleanup.program output = none ∧
      output.tape.denotes = Turing.Tape.mk₁ ((config.store 1).map bitSymbol) := by
  refine ⟨2*(config.store 0).length+2*(config.store 1).length+3*(after config.store 1).length+10,
    StackCleanup.result (config.store 0) (config.store 1) (after config.store 1),?_,?_,
    StackCleanup.cleanup_halted _ _ _,StackCleanup.cleanup_tape _ _ _⟩
  · rw [encoded_output]
    exact StackCleanup.cleanup_steps_le _ _ _
  · rw [encoded_output]
    exact StackCleanup.cleanup_run _ _ _ (blocks_ne_blank _)
theorem compile_halts {program : StackMachine.Program} {input : List Bool} {steps : Nat}
    {last : StackMachine.Config program} (halted : StackMachine.HaltsAt program input steps last) :
    ∃ time output, time ≤ 20*(input.length+program.extraRegisters+steps+4)^2 ∧
      Machine.HaltsAt (compile program) input time output ∧
      output.tape.denotes = Turing.Tape.mk₁ ((last.store 1).map bitSymbol) := by
  obtain ⟨firstTime,firstOutput,firstBound,firstHalts,firstTape⟩ := boot_halts halted
  obtain ⟨lastTime,lastOutput,lastBound,lastRun,lastHalt,lastTape⟩ := cleanup_config last
  let source : Machine.Config StackCleanup.program := ⟨0,firstOutput.tape⟩
  have same : (⟨0,Tape.ofWord last.encoded⟩ : Machine.Config StackCleanup.program).denotes = source.denotes := by
    change (⟨0,(Tape.ofWord last.encoded).denotes⟩ : Turing.TM0.Cfg Symbol (Machine.Control StackCleanup.program)) =
      ⟨0,firstOutput.tape.denotes⟩
    rw [firstTape]
  obtain ⟨finish,executed,finalTape⟩ := run_transport StackCleanup.program lastTime
    ⟨0,Tape.ofWord last.encoded⟩ source lastOutput same lastRun
  have finishHalt : Machine.step StackCleanup.program finish = none := halt_transport finalTape.symm lastHalt
  have size : last.encoded.length ≤ input.length+program.extraRegisters+steps+3 := by
    have data := run_dataLength (StackMachine.initial program input) last steps halted.1
    rw [initial_dataLength] at data
    rw [encoded_length]
    omega
  refine ⟨firstTime+1+lastTime,secondConfig (bootMachine program) StackCleanup.program finish,
    ?_,⟨?_,?_⟩,?_⟩
  · dsimp [Registers] at firstBound
    have bound := Nat.mul_le_mul_left 3 size
    nlinarith [sq_nonneg (input.length+program.extraRegisters+steps+4 : Int)]
  · change run (Machine.step (Machine.compose (bootMachine program) StackCleanup.program)) _
      (firstConfig (bootMachine program) StackCleanup.program (Machine.initial (bootMachine program) input)) = _
    rw [show firstTime+1+lastTime = firstTime+(lastTime+1) by omega,run_add,
      first_run _ firstHalts.1,Option.bind_some,run,first_halt firstHalts.2,Option.bind_some,
      second_run,executed]
    rfl
  · change Machine.step (Machine.compose (bootMachine program) StackCleanup.program)
      (secondConfig (bootMachine program) StackCleanup.program finish) = none
    rw [second_step,finishHalt]
    rfl
  · exact (congrArg Turing.TM0.Cfg.Tape finalTape).trans lastTape
theorem computesCleanIn {program : StackMachine.Program} {function : List Bool → List Bool}
    {bound : Nat → Nat} (computes : StackMachine.ComputesIn program function bound) :
    Complexity.ComputesCleanIn (compile program) function
      (fun length => 20*(length+program.extraRegisters+bound length+4)^2) := by
  intro input
  obtain ⟨steps,last,bounded,halted,value⟩ := computes input
  obtain ⟨time,output,cost,physicalHalts,tape⟩ := compile_halts halted
  refine ⟨time,output,?_,physicalHalts,?_⟩
  · exact cost.trans (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left (by omega) 2))
  · rw [value] at tape
    exact tape
theorem computesCleanIn_polynomial {program : StackMachine.Program} {function : List Bool → List Bool}
    (coefficient exponent : Nat)
    (computes : StackMachine.ComputesIn program function (Complexity.polynomial coefficient exponent)) :
    Complexity.ComputesCleanIn (compile program) function
      (Complexity.polynomial (20*(coefficient+program.extraRegisters+5)^2) (2*(exponent+1))) := by
  have physicalComputes := computesCleanIn computes
  intro input
  obtain ⟨steps,output,bounded,halted,tape⟩ := physicalComputes input
  refine ⟨steps,output,?_,halted,tape⟩
  apply bounded.trans
  have positive : 1 ≤ input.length+1 := by omega
  have power : 1 ≤ (input.length+1)^exponent := Nat.one_le_pow exponent _ positive
  have lengthBound : input.length ≤ (input.length+1)^(exponent+1) := by
    calc
      input.length ≤ input.length+1 := by omega
      _ ≤ (input.length+1)^(exponent+1) := by
        rw [pow_succ]
        nlinarith
  have powerBound : (input.length+1)^exponent ≤ (input.length+1)^(exponent+1) := by
    rw [pow_succ]
    nlinarith
  have baseBound : input.length+program.extraRegisters+Complexity.polynomial coefficient exponent input.length+4 ≤
      (coefficient+program.extraRegisters+5)*(input.length+1)^(exponent+1) := by
    dsimp [Complexity.polynomial]
    nlinarith
  calc
    _ ≤ 20*((coefficient+program.extraRegisters+5)*(input.length+1)^(exponent+1))^2 :=
      Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left baseBound 2)
    _ = _ := by simp only [Complexity.polynomial, mul_pow, ← pow_mul]; ring
end Counting.StackMachine.Compiler
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Compare
def equalityProgram (extra : Nat) (left right output : Fin (extra+2)) : Program where
  extraRegisters := extra
  states := 8
  code control := match control.val with
    | 0 => .pop left 1 2 3
    | 1 => .pop right 4 5 5
    | 2 => .pop right 5 0 5
    | 3 => .pop right 5 5 0
    | 4 => .push output true 8
    | 5 => .pop left 6 5 5
    | 6 => .pop right 7 6 6
    | 7 => .push output false 8
    | _ => .halt
def config (extra : Nat) (left right output : Fin (extra+2))
    (control : Control (equalityProgram extra left right output))
    (base : Fin (extra+2) → List Bool) (a b result : List Bool) :
    Config (equalityProgram extra left right output) :=
  ⟨control, fun r => if r=left then a else if r=right then b else if r=output then result else base r⟩
theorem clear_left_step (extra : Nat) (left right output : Fin (extra+2))
    (base : Fin (extra+2) → List Bool) (bit : Bool) (a b result : List Bool) :
    step (equalityProgram extra left right output) (config extra left right output 5 base (bit::a) b result) =
      some (config extra left right output 5 base a b result) := by
  cases bit <;> simp [step,equalityProgram,config]
  all_goals
    try refine ⟨rfl, ?_⟩
    funext r
    by_cases same : r=left
    · subst r; simp
    · simp [same]
theorem clear_left_run (extra : Nat) (left right output : Fin (extra+2))
    (base : Fin (extra+2) → List Bool) (a b result : List Bool) :
    Machine.run (step (equalityProgram extra left right output)) (a.length+1)
      (config extra left right output 5 base a b result) =
      some (config extra left right output 6 base [] b result) := by
  induction a with
  | nil => simp [Machine.run,step,equalityProgram,config] <;> try rfl
  | cons bit a ih =>
      rw [List.length_cons,Machine.run,clear_left_step extra left right output,
        Option.bind_some,ih]
theorem clear_right_step (extra : Nat) (left right output : Fin (extra+2))
    (lr : left ≠ right)
    (base : Fin (extra+2) → List Bool) (bit : Bool) (b result : List Bool) :
    step (equalityProgram extra left right output) (config extra left right output 6 base [] (bit::b) result) =
      some (config extra left right output 6 base [] b result) := by
  cases bit <;> simp [step,equalityProgram,config,Ne.symm lr]
  all_goals
    try refine ⟨rfl, ?_⟩
    funext r
    by_cases first : r=left
    · subst r; simp [lr]
    · by_cases second : r=right
      · subst r; simp [Ne.symm lr]
      · simp [first,second]
theorem clear_right_run (extra : Nat) (left right output : Fin (extra+2))
    (lr : left ≠ right)
    (base : Fin (extra+2) → List Bool) (b result : List Bool) :
    Machine.run (step (equalityProgram extra left right output)) (b.length+1)
      (config extra left right output 6 base [] b result) =
      some (config extra left right output 7 base [] [] result) := by
  induction b with
  | nil => simp [Machine.run,step,equalityProgram,config,Ne.symm lr] <;> try rfl
  | cons bit b ih =>
      rw [List.length_cons,Machine.run,clear_right_step extra left right output lr,
        Option.bind_some,ih]
theorem write_result (extra : Nat) (left right output : Fin (extra+2))
    (lo : left ≠ output) (ro : right ≠ output)
    (base : Fin (extra+2) → List Bool) (result : List Bool) (answer : Bool) :
    step (equalityProgram extra left right output)
      (config extra left right output (if answer then 4 else 7) base [] [] result) =
      some (config extra left right output 8 base [] [] (answer::result)) := by
  cases answer <;> simp [step,equalityProgram,config,Ne.symm lo,Ne.symm ro]
  all_goals
    try refine ⟨rfl, ?_⟩
    funext r
    by_cases first : r=left
    · subst r; simp [lo]
    · by_cases second : r=right
      · subst r; simp [ro]
      · by_cases third : r=output
        · subst r; simp [Ne.symm lo,Ne.symm ro]
        · simp [first,second,third]
theorem failure_run (extra : Nat) (left right output : Fin (extra+2))
    (lr : left ≠ right) (lo : left ≠ output) (ro : right ≠ output)
    (base : Fin (extra+2) → List Bool) (a b result : List Bool) :
    Machine.run (step (equalityProgram extra left right output)) (a.length+b.length+3)
      (config extra left right output 5 base a b result) =
      some (config extra left right output 8 base [] [] (false::result)) := by
  have emitted := write_result extra left right output lo ro base result false
  simp only [Bool.false_eq_true,if_false] at emitted
  rw [show a.length+b.length+3=(a.length+1)+((b.length+1)+1) by omega,
    Machine.run_add,clear_left_run extra left right output,Option.bind_some,
    Machine.run_add,clear_right_run extra left right output lr,Option.bind_some,
    Machine.run,emitted,Option.bind_some]
  rfl
theorem same_head (extra : Nat) (left right output : Fin (extra+2))
    (lr : left ≠ right) (base : Fin (extra+2) → List Bool) (bit : Bool)
    (a b result : List Bool) :
    Machine.run (step (equalityProgram extra left right output)) 2
      (config extra left right output 0 base (bit::a) (bit::b) result) =
      some (config extra left right output 0 base a b result) := by
  cases bit <;> simp [Machine.run,step,equalityProgram,config,Ne.symm lr]
  all_goals
    try refine ⟨rfl, ?_⟩
    funext r
    by_cases first : r=left
    · subst r; simp [lr]
    · by_cases second : r=right
      · subst r; simp [Ne.symm lr]
      · simp [first,second]
theorem different_head (extra : Nat) (left right output : Fin (extra+2))
    (lr : left ≠ right) (base : Fin (extra+2) → List Bool) (first second : Bool)
    (different : first ≠ second) (a b result : List Bool) :
    Machine.run (step (equalityProgram extra left right output)) 2
      (config extra left right output 0 base (first::a) (second::b) result) =
      some (config extra left right output 5 base a b result) := by
  cases first <;> cases second <;> simp_all [Machine.run,step,equalityProgram,config,Ne.symm lr]
  all_goals
    try refine ⟨rfl, ?_⟩
    funext r
    by_cases a : r=left
    · subst r; simp [lr]
    · by_cases b : r=right
      · subst r; simp [Ne.symm lr]
      · simp [a,b]
theorem left_empty (extra : Nat) (left right output : Fin (extra+2))
    (lr : left ≠ right) (base : Fin (extra+2) → List Bool) (bit : Bool) (b result : List Bool) :
    Machine.run (step (equalityProgram extra left right output)) 2
      (config extra left right output 0 base [] (bit::b) result) =
      some (config extra left right output 5 base [] b result) := by
  cases bit <;> simp [Machine.run,step,equalityProgram,config,Ne.symm lr]
  all_goals
    try refine ⟨rfl, ?_⟩
    funext r
    by_cases first : r=left
    · subst r; simp [lr]
    · by_cases second : r=right
      · subst r; simp [Ne.symm lr]
      · simp [first,second]
theorem right_empty (extra : Nat) (left right output : Fin (extra+2))
    (lr : left ≠ right) (base : Fin (extra+2) → List Bool) (bit : Bool) (a result : List Bool) :
    Machine.run (step (equalityProgram extra left right output)) 2
      (config extra left right output 0 base (bit::a) [] result) =
      some (config extra left right output 5 base a [] result) := by
  cases bit <;> simp [Machine.run,step,equalityProgram,config,Ne.symm lr]
  all_goals
    try refine ⟨rfl, ?_⟩
    funext r
    by_cases first : r=left
    · subst r; simp
    · simp [first]
theorem both_empty (extra : Nat) (left right output : Fin (extra+2))
    (lr : left ≠ right) (lo : left ≠ output) (ro : right ≠ output)
    (base : Fin (extra+2) → List Bool) (result : List Bool) :
    Machine.run (step (equalityProgram extra left right output)) 3
      (config extra left right output 0 base [] [] result) =
      some (config extra left right output 8 base [] [] (true::result)) := by
  have firstTwo : Machine.run (step (equalityProgram extra left right output)) 2
      (config extra left right output 0 base [] [] result) =
      some (config extra left right output 4 base [] [] result) := by
    simp [Machine.run,step,equalityProgram,config,Ne.symm lr]
    try rfl
  have emitted := write_result extra left right output lo ro base result true
  simp only [if_true] at emitted
  rw [show 3=2+1 by rfl,Machine.run_add,firstTwo,Option.bind_some,Machine.run,
    emitted,Option.bind_some]
  rfl
def equalityCost : List Bool → List Bool → Nat
  | [], [] => 3
  | [], _::b => 2+(b.length+3)
  | _::a, [] => 2+(a.length+3)
  | bit::a, other::b => if bit=other then 2+equalityCost a b else 2+(a.length+b.length+3)
theorem equalityCost_le (a b : List Bool) : equalityCost a b ≤ a.length+b.length+5 := by
  induction a generalizing b with
  | nil => cases b <;> simp [equalityCost]; omega
  | cons bit a ih =>
      cases b with
      | nil => simp [equalityCost]; omega
      | cons other b =>
          have tailBound := ih b
          simp only [equalityCost,List.length_cons]
          split_ifs <;> omega
theorem equality_exact_run (extra : Nat) (left right output : Fin (extra+2))
    (lr : left ≠ right) (lo : left ≠ output) (ro : right ≠ output)
    (base : Fin (extra+2) → List Bool) (a b result : List Bool) :
    Machine.run (step (equalityProgram extra left right output)) (equalityCost a b)
      (config extra left right output 0 base a b result) =
      some (config extra left right output 8 base [] [] (decide (a=b)::result)) := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => exact both_empty extra left right output lr lo ro base result
      | cons bit b =>
          rw [equalityCost,Machine.run_add,left_empty extra left right output lr,Option.bind_some]
          simpa using failure_run extra left right output lr lo ro base [] b result
  | cons bit a ih =>
      cases b with
      | nil =>
          rw [equalityCost,Machine.run_add,right_empty extra left right output lr,Option.bind_some]
          simpa using failure_run extra left right output lr lo ro base a [] result
      | cons other b =>
          by_cases equal : bit=other
          · subst other
            rw [equalityCost,if_pos rfl,Machine.run_add,same_head extra left right output lr,
              Option.bind_some,ih]
            simp only [List.cons.injEq,true_and]
          · rw [equalityCost,if_neg equal,Machine.run_add,
              different_head extra left right output lr base bit other equal,
              Option.bind_some,failure_run extra left right output lr lo ro]
            simp only [List.cons.injEq,equal,false_and,decide_false]
theorem equality_run (extra : Nat) (left right output : Fin (extra+2))
    (lr : left ≠ right) (lo : left ≠ output) (ro : right ≠ output)
    (base : Fin (extra+2) → List Bool) (a b result : List Bool) :
    ∃ steps ≤ a.length+b.length+5,
      Machine.run (step (equalityProgram extra left right output)) steps
        (config extra left right output 0 base a b result) =
        some (config extra left right output 8 base [] [] (decide (a=b)::result)) :=
  ⟨equalityCost a b,equalityCost_le a b,equality_exact_run extra left right output lr lo ro base a b result⟩
theorem equality_halted (extra : Nat) (left right output : Fin (extra+2))
    (base : Fin (extra+2) → List Bool) (a b result : List Bool) :
    step (equalityProgram extra left right output) (config extra left right output 8 base a b result) = none := rfl
theorem equality_executes (extra : Nat) (left right output : Fin (extra+2))
    (lr : left ≠ right) (lo : left ≠ output) (ro : right ≠ output)
    (store : Fin (extra+2) → List Bool) :
    Routine.Executes (Routine.ofProgram (equalityProgram extra left right output)) store
      (equalityCost (store left) (store right))
      (Function.update (Function.update (Function.update store left []) right []) output
        (decide (store left=store right)::store output)) := by
  have start : config extra left right output 0 store (store left) (store right) (store output) =
      (⟨0,store⟩ : Config (equalityProgram extra left right output)) := by
    apply congrArg (Config.mk _)
    funext r
    split_ifs <;> simp_all
  refine ⟨config extra left right output 8 store [] [] (decide (store left=store right)::store output),
    ?_,equality_halted _ _ _ _ _ _ _ _,?_⟩
  · rw [← start]
    exact equality_exact_run extra left right output lr lo ro store (store left) (store right) (store output)
  · funext r
    dsimp only [config]
    split_ifs <;> simp_all [Function.update]
    all_goals first | exact lo | exact ro
end Counting.StackMachine.Compare
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Compare
def preservingEquality (extra : Nat) (roles : Fin 6 ↪ Fin (extra+6)) : Routine (extra+4) :=
  Routine.sequence
    (Routine.ofProgram (ListPrograms.copyProgram (extra+3) (roles 0) (roles 3) (roles 5)))
    (Routine.sequence
      (Routine.ofProgram (ListPrograms.copyProgram (extra+3) (roles 1) (roles 4) (roles 5)))
      (Routine.ofProgram (equalityProgram (extra+4) (roles 3) (roles 4) (roles 2))))
def preservingCost (a b : List Bool) : Nat := 5*a.length+2+1+(5*b.length+2+1+equalityCost a b)
theorem preservingCost_le (a b : List Bool) : preservingCost a b ≤ 6*(a.length+b.length)+11 := by
  have bounded := equalityCost_le a b
  dsimp only [preservingCost]
  omega
theorem preservingEquality_executes (extra : Nat) (roles : Fin 6 ↪ Fin (extra+6))
    (store : Fin (extra+6) → List Bool)
    (leftEmpty : store (roles 3) = []) (rightEmpty : store (roles 4) = [])
    (workEmpty : store (roles 5) = []) :
    Routine.Executes (preservingEquality extra roles) store
      (preservingCost (store (roles 0)) (store (roles 1)))
      (Function.update store (roles 2) (decide (store (roles 0)=store (roles 1))::store (roles 2))) := by
  have distinct (i j : Fin 6) (h : i ≠ j) : roles i ≠ roles j :=
    fun equal => h (roles.injective equal)
  let first := Function.update store (roles 3) (store (roles 0))
  let second := Function.update first (roles 4) (store (roles 1))
  have copiedLeft : Routine.Executes
      (Routine.ofProgram (ListPrograms.copyProgram (extra+3) (roles 0) (roles 3) (roles 5)))
      store (5*(store (roles 0)).length+2) first := by
    simpa +instances only [ListPrograms.copyProgram,first,leftEmpty,List.append_nil] using
      Routine.copy_executes (extra+3) (roles 0) (roles 3) (roles 5)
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
  have secondLeft : second (roles 3) = store (roles 0) := by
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
  exact copiedLeft.sequence (copiedRight.sequence compared)
end Counting.StackMachine.Compare
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def emptyFlag {registers : Nat} (source flag : Fin (registers+2)) : Routine registers where
  states:=5
  code state:=match state.val with
    | 0=>.pop source 1 2 3
    | 1=>.push flag true 4
    | 2=>.push source false 5
    | 3=>.push source true 5
    | 5=>.push flag false 4
    | _=>.halt
def emptyFlagCost (input : List Bool) : Nat:=if input=[] then 2 else 3
theorem emptyFlag_executes {registers : Nat} (source flag : Fin (registers+2))
    (store : Store registers) :
    Executes (emptyFlag source flag) store (emptyFlagCost (store source))
      (Function.update store flag (decide (store source=[])::store flag)) := by
  generalize inputEq : store source=input
  cases input with
  | nil=>
    refine ⟨⟨4,Function.update store flag (true::store flag)⟩,?_,rfl,rfl⟩
    simp [emptyFlagCost,Machine.run,step,emptyFlag,inputEq]
  | cons bit bits=>
    have restored : Function.update (Function.update store source bits) source (bit::bits)=store:=by
      rw [Function.update_idem,←inputEq,Function.update_eq_self]
    refine ⟨⟨4,Function.update store flag (false::store flag)⟩,?_,rfl,rfl⟩
    cases bit <;>
      simp [emptyFlagCost,Machine.run,step,emptyFlag,inputEq,restored]
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.Arithmetic
def sumBit (carry a b : Bool) : Bool := xor (xor carry a) b
def carryBit (carry a b : Bool) : Bool := (a && b) || (carry && a) || (carry && b)
theorem fullAdder (carry a b : Bool) :
    (sumBit carry a b).toNat + 2*(carryBit carry a b).toNat = carry.toNat+a.toNat+b.toNat := by
  cases carry <;> cases a <;> cases b <;> decide
def addBits (carry : Bool) : List Bool → List Bool → List Bool
  | [], [] => if carry then [true] else []
  | a::first, [] => sumBit carry a false :: addBits (carryBit carry a false) first []
  | [], b::second => sumBit carry false b :: addBits (carryBit carry false b) [] second
  | a::first, b::second => sumBit carry a b :: addBits (carryBit carry a b) first second
theorem addBits_value (carry : Bool) (first second : List Bool) :
    Encoding.value (addBits carry first second) = Encoding.value first+Encoding.value second+carry.toNat := by
  induction first generalizing second carry with
  | nil =>
      induction second generalizing carry with
      | nil => cases carry <;> simp [addBits, Encoding.value]
      | cons b second ih =>
          rw [addBits]
          simp only [Encoding.value, Nat.bit_val]
          rw [ih]
          have sum := fullAdder carry false b
          simp only [Encoding.value, Bool.toNat_false] at *
          omega
  | cons a first ih =>
      cases second with
      | nil =>
          rw [addBits]
          simp only [Encoding.value, Nat.bit_val]
          rw [ih]
          have sum := fullAdder carry a false
          simp only [Encoding.value, Bool.toNat_false] at *
          omega
      | cons b second =>
          rw [addBits]
          simp only [Encoding.value, Nat.bit_val]
          rw [ih]
          have sum := fullAdder carry a b
          omega
theorem addBits_length (carry : Bool) (first second : List Bool) :
    (addBits carry first second).length ≤ first.length+second.length+1 := by
  induction first generalizing second carry with
  | nil =>
      induction second generalizing carry with
      | nil => cases carry <;> simp [addBits]
      | cons b second ih =>
          have bound := ih (carryBit carry false b)
          simp only [addBits, List.length_cons, List.length_nil] at *
          omega
  | cons a first ih =>
      cases second with
      | nil =>
          have bound := ih (carryBit carry a false) []
          simp only [addBits, List.length_cons, List.length_nil] at *
          omega
      | cons b second =>
          have bound := ih (carryBit carry a b) second
          simp only [addBits, List.length_cons] at *
          omega
def normalize : List Bool → List Bool
  | [] => []
  | bit::rest =>
      let tail := normalize rest
      if tail = [] ∧ bit = false then [] else bit::tail
theorem normalize_eq_bits (input : List Bool) : normalize input = (Encoding.value input).bits := by
  induction input with
  | nil => rfl
  | cons bit rest ih =>
      rw [normalize, ih]
      by_cases zero : Encoding.value rest = 0
      · rw [zero, Nat.zero_bits]
        cases bit <;> simp [Encoding.value, Nat.bit_val, zero]
      · have bits : (Encoding.value rest).bits ≠ [] := by
          intro empty
          have equal := congrArg Encoding.value empty
          simp only [Encoding.value_bits, Encoding.value] at equal
          exact zero equal
        rw [if_neg (by simp only [bits, false_and, not_false_eq_true])]
        exact (Nat.bits_append_bit _ _ (fun equal => (zero equal).elim)).symm
theorem normalize_value (input : List Bool) : Encoding.value (normalize input) = Encoding.value input := by
  rw [normalize_eq_bits, Encoding.value_bits]
theorem addBits_natural (first second : Nat) :
    normalize (addBits false first.bits second.bits) = (first+second).bits := by
  rw [normalize_eq_bits, addBits_value, Encoding.value_bits, Encoding.value_bits]
  rfl
end Counting.StackMachine.Arithmetic
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Arithmetic
def additionProgram : Program where
  extraRegisters := 5
  states := 41
  code state := match state.val with
    | 0 => .pop 0 40 5 1
    | 1 => .pop 0 40 2 3
    | 2 => .push 2 false 0
    | 3 => .push 2 true 0
    | 5 => .pop 0 40 10 6
    | 6 => .pop 0 40 7 8
    | 7 => .push 3 false 5
    | 8 => .push 3 true 5
    | 10 => .pop 2 14 11 12
    | 11 => .push 4 false 10
    | 12 => .push 4 true 10
    | 14 => .pop 3 18 15 16
    | 15 => .push 5 false 14
    | 16 => .push 5 true 14
    | 18 => .pop 4 20 21 22
    | 19 => .pop 4 23 24 25
    | 20 => .pop 5 34 26 27
    | 21 => .pop 5 26 26 27
    | 22 => .pop 5 27 27 28
    | 23 => .pop 5 29 27 28
    | 24 => .pop 5 27 27 28
    | 25 => .pop 5 28 28 30
    | 26 => .push 6 false 18
    | 27 => .push 6 true 18
    | 28 => .push 6 false 19
    | 29 => .push 6 true 34
    | 30 => .push 6 true 19
    | 34 => .push 1 false 35
    | 35 => .pop 6 41 35 36
    | 36 => .push 1 true 38
    | 37 => .push 1 false 38
    | 38 => .push 1 true 39
    | 39 => .pop 6 41 37 36
    | 40 => .push 1 false 41
    | _ => .halt
def carryControl (carry : Bool) : Control additionProgram := if carry then 19 else 18
def addConfig (state : Control additionProgram) (base : Register additionProgram → List Bool)
    (first second result : List Bool) : Config additionProgram :=
  ⟨state, fun r => if r = 4 then first else if r = 5 then second else if r = 6 then result else base r⟩
theorem add_pair (carry a b : Bool) (first second result : List Bool)
    (base : Register additionProgram → List Bool) :
    Machine.run (step additionProgram) 3
      (addConfig (carryControl carry) base (a::first) (b::second) result) =
      some (addConfig (carryControl (carryBit carry a b)) base first second
        (sumBit carry a b :: result)) := by
  cases carry <;> cases a <;> cases b <;>
    apply congrArg some <;> apply congrArg (Config.mk _) <;>
      funext r <;> fin_cases r <;> rfl
theorem add_left (carry a : Bool) (first result : List Bool)
    (base : Register additionProgram → List Bool) :
    Machine.run (step additionProgram) 3
      (addConfig (carryControl carry) base (a::first) [] result) =
      some (addConfig (carryControl (carryBit carry a false)) base first []
        (sumBit carry a false :: result)) := by
  cases carry <;> cases a <;>
    apply congrArg some <;> apply congrArg (Config.mk _) <;>
      funext r <;> fin_cases r <;> rfl
theorem add_right (carry b : Bool) (second result : List Bool)
    (base : Register additionProgram → List Bool) :
    Machine.run (step additionProgram) 3
      (addConfig (carryControl carry) base [] (b::second) result) =
      some (addConfig (carryControl (carryBit carry false b)) base [] second
        (sumBit carry false b :: result)) := by
  cases carry <;> cases b <;>
    apply congrArg some <;> apply congrArg (Config.mk _) <;>
      funext r <;> fin_cases r <;> rfl
theorem add_empty (carry : Bool) (result : List Bool) (base : Register additionProgram → List Bool) :
    Machine.run (step additionProgram) (if carry then 3 else 2)
      (addConfig (carryControl carry) base [] [] result) =
      some (addConfig 34 base [] [] ((addBits carry [] []).reverse++result)) := by
  cases carry <;>
    apply congrArg some <;> apply congrArg (Config.mk _) <;>
      funext r <;> fin_cases r <;> simp [addBits, addConfig] <;> rfl
theorem add_loop (carry : Bool) (first second result : List Bool)
    (base : Register additionProgram → List Bool) :
    ∃ steps ≤ 3*(first.length+second.length)+3,
      Machine.run (step additionProgram) steps
        (addConfig (carryControl carry) base first second result) =
        some (addConfig 34 base [] [] ((addBits carry first second).reverse++result)) := by
  induction first generalizing carry second result with
  | nil =>
      induction second generalizing carry result with
      | nil =>
          refine ⟨if carry then 3 else 2, ?_, add_empty carry result base⟩
          cases carry <;> simp
      | cons b second ih =>
          obtain ⟨steps, bound, executed⟩ := ih (carryBit carry false b) (sumBit carry false b::result)
          refine ⟨3+steps, by simp only [List.length_cons, List.length_nil] at *; omega, ?_⟩
          rw [Machine.run_add, add_right, Option.bind_some, executed]
          simp only [addBits, List.reverse_cons, List.append_assoc, List.singleton_append]
  | cons a first ih =>
      cases second with
      | nil =>
          obtain ⟨steps, bound, executed⟩ := ih (carryBit carry a false) [] (sumBit carry a false::result)
          refine ⟨3+steps, by simp only [List.length_cons, List.length_nil] at *; omega, ?_⟩
          rw [Machine.run_add, add_left, Option.bind_some, executed]
          simp only [addBits, List.reverse_cons, List.append_assoc, List.singleton_append]
      | cons b second =>
          obtain ⟨steps, bound, executed⟩ := ih (carryBit carry a b) second (sumBit carry a b::result)
          refine ⟨3+steps, by simp only [List.length_cons] at *; omega, ?_⟩
          rw [Machine.run_add, add_pair, Option.bind_some, executed]
          simp only [addBits, List.reverse_cons, List.append_assoc, List.singleton_append]
end Counting.StackMachine.Arithmetic
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Arithmetic
def arithConfig (state : Control additionProgram)
    (input output firstRev secondRev first second result : List Bool) : Config additionProgram :=
  ⟨state, fun r => match r.val with
    | 0 => input | 1 => output | 2 => firstRev | 3 => secondRev
    | 4 => first | 5 => second | _ => result⟩
theorem parse_first_bit (bit : Bool) (input output ar br a b result : List Bool) :
    Machine.run (step additionProgram) 3
      (arithConfig 0 (true::bit::input) output ar br a b result) =
      some (arithConfig 0 input output (bit::ar) br a b result) := by
  cases bit <;> apply congrArg some <;> apply congrArg (Config.mk _) <;>
    funext r <;> fin_cases r <;> rfl
theorem parse_first_end (input output ar br a b result : List Bool) :
    step additionProgram (arithConfig 0 (false::input) output ar br a b result) =
      some (arithConfig 5 input output ar br a b result) := by
  apply congrArg some
  apply congrArg (Config.mk _)
  funext r
  fin_cases r <;> rfl
theorem parse_first (bits suffix output ar br a b result : List Bool) :
    Machine.run (step additionProgram) (3*bits.length+1)
      (arithConfig 0 (Encoding.frame bits++suffix) output ar br a b result) =
      some (arithConfig 5 suffix output (bits.reverse++ar) br a b result) := by
  induction bits generalizing ar with
  | nil =>
      rw [show 3*([].length)+1=1 by rfl, Machine.run]
      change (step additionProgram (arithConfig 0 (false::suffix) output ar br a b result)).bind _ = _
      rw [parse_first_end, Option.bind_some]
      rfl
  | cons bit bits ih =>
      rw [List.length_cons, show 3*(bits.length+1)+1=3+(3*bits.length+1) by omega,
        Machine.run_add]
      simp only [Encoding.frame, List.cons_append]
      rw [parse_first_bit, Option.bind_some, ih]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
theorem parse_second_bit (bit : Bool) (input output ar br a b result : List Bool) :
    Machine.run (step additionProgram) 3
      (arithConfig 5 (true::bit::input) output ar br a b result) =
      some (arithConfig 5 input output ar (bit::br) a b result) := by
  cases bit <;> apply congrArg some <;> apply congrArg (Config.mk _) <;>
    funext r <;> fin_cases r <;> rfl
theorem parse_second_end (input output ar br a b result : List Bool) :
    step additionProgram (arithConfig 5 (false::input) output ar br a b result) =
      some (arithConfig 10 input output ar br a b result) := by
  apply congrArg some
  apply congrArg (Config.mk _)
  funext r
  fin_cases r <;> rfl
theorem parse_second (bits suffix output ar br a b result : List Bool) :
    Machine.run (step additionProgram) (3*bits.length+1)
      (arithConfig 5 (Encoding.frame bits++suffix) output ar br a b result) =
      some (arithConfig 10 suffix output ar (bits.reverse++br) a b result) := by
  induction bits generalizing br with
  | nil =>
      rw [show 3*([].length)+1=1 by rfl, Machine.run]
      change (step additionProgram (arithConfig 5 (false::suffix) output ar br a b result)).bind _ = _
      rw [parse_second_end, Option.bind_some]
      rfl
  | cons bit bits ih =>
      rw [List.length_cons, show 3*(bits.length+1)+1=3+(3*bits.length+1) by omega,
        Machine.run_add]
      simp only [Encoding.frame, List.cons_append]
      rw [parse_second_bit, Option.bind_some, ih]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
theorem restore_first_bit (bit : Bool) (input output ar br a b result : List Bool) :
    Machine.run (step additionProgram) 2 (arithConfig 10 input output (bit::ar) br a b result) =
      some (arithConfig 10 input output ar br (bit::a) b result) := by
  cases bit <;> apply congrArg some <;> apply congrArg (Config.mk _) <;>
    funext r <;> fin_cases r <;> rfl
theorem restore_first_end (input output br a b result : List Bool) :
    step additionProgram (arithConfig 10 input output [] br a b result) =
      some (arithConfig 14 input output [] br a b result) := by
  apply congrArg some
  apply congrArg (Config.mk _)
  funext r
  fin_cases r <;> rfl
theorem restore_first (input output ar br a b result : List Bool) :
    Machine.run (step additionProgram) (2*ar.length+1) (arithConfig 10 input output ar br a b result) =
      some (arithConfig 14 input output [] br (ar.reverse++a) b result) := by
  induction ar generalizing a with
  | nil =>
      rw [show 2*([].length)+1=1 by rfl, Machine.run, restore_first_end, Option.bind_some]
      rfl
  | cons bit ar ih =>
      rw [List.length_cons, show 2*(ar.length+1)+1=2+(2*ar.length+1) by omega,
        Machine.run_add, restore_first_bit, Option.bind_some, ih]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
theorem restore_second_bit (bit : Bool) (input output ar br a b result : List Bool) :
    Machine.run (step additionProgram) 2 (arithConfig 14 input output ar (bit::br) a b result) =
      some (arithConfig 14 input output ar br a (bit::b) result) := by
  cases bit <;> apply congrArg some <;> apply congrArg (Config.mk _) <;>
    funext r <;> fin_cases r <;> rfl
theorem restore_second_end (input output ar a b result : List Bool) :
    step additionProgram (arithConfig 14 input output ar [] a b result) =
      some (arithConfig 18 input output ar [] a b result) := by
  apply congrArg some
  apply congrArg (Config.mk _)
  funext r
  fin_cases r <;> rfl
theorem restore_second (input output ar br a b result : List Bool) :
    Machine.run (step additionProgram) (2*br.length+1) (arithConfig 14 input output ar br a b result) =
      some (arithConfig 18 input output ar [] a (br.reverse++b) result) := by
  induction br generalizing b with
  | nil =>
      rw [show 2*([].length)+1=1 by rfl, Machine.run, restore_second_end, Option.bind_some]
      rfl
  | cons bit br ih =>
      rw [List.length_cons, show 2*(br.length+1)+1=2+(2*br.length+1) by omega,
        Machine.run_add, restore_second_bit, Option.bind_some, ih]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
theorem parse_pair (first second suffix : List Bool) :
    Machine.run (step additionProgram) (5*(first.length+second.length)+4)
      (initial additionProgram (Encoding.frame first++Encoding.frame second++suffix)) =
      some (arithConfig 18 suffix [] [] [] first second []) := by
  have start : initial additionProgram (Encoding.frame first++Encoding.frame second++suffix) =
      arithConfig 0 (Encoding.frame first++(Encoding.frame second++suffix)) [] [] [] [] [] [] := by
    apply congrArg (Config.mk _)
    funext r
    fin_cases r <;> simp [List.append_assoc]
  have time : 5*(first.length+second.length)+4 =
      (3*first.length+1)+((3*second.length+1)+((2*first.length+1)+(2*second.length+1))) := by omega
  rw [start, time, Machine.run_add, parse_first, Option.bind_some, List.append_nil,
    Machine.run_add, parse_second, Option.bind_some, List.append_nil, Machine.run_add]
  have firstRun := restore_first (input := suffix) (output := []) (ar := first.reverse)
    (br := second.reverse) (a := []) (b := []) (result := [])
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at firstRun
  rw [firstRun, Option.bind_some]
  simpa only [List.length_reverse, List.reverse_reverse, List.append_nil] using
    restore_second suffix [] [] second.reverse first [] []
theorem arith_eq_addConfig (state : Control additionProgram)
    (input output ar br first second result : List Bool) :
    arithConfig state input output ar br first second result =
      addConfig state (arithConfig state input output ar br [] [] []).store first second result := by
  apply congrArg (Config.mk _)
  funext r
  fin_cases r <;> rfl
theorem carry_loop (input output ar br first second result : List Bool) :
    ∃ transitions ≤ 3*(first.length+second.length)+3,
      Machine.run (step additionProgram) transitions (arithConfig 18 input output ar br first second result) =
        some (arithConfig 34 input output ar br [] [] ((addBits false first second).reverse++result)) := by
  rw [arith_eq_addConfig]
  have proof := add_loop false first second result (arithConfig 18 input output ar br [] [] []).store
  have finish : arithConfig 34 input output ar br [] [] ((addBits false first second).reverse++result) =
      addConfig 34 (arithConfig 18 input output ar br [] [] []).store [] [] ((addBits false first second).reverse++result) := by
    rw [arith_eq_addConfig]
    rfl
  rw [finish]
  exact proof
end Counting.StackMachine.Arithmetic
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Arithmetic
def frameBody (bits : List Bool) : List Bool := bits.flatMap (fun bit => [true,bit])
theorem frame_eq_body (bits : List Bool) : Encoding.frame bits = frameBody bits++[false] := by
  induction bits with
  | nil => rfl
  | cons bit bits ih => simp only [Encoding.frame, ih, frameBody, List.flatMap_cons, List.cons_append, List.nil_append]
theorem frameBody_append (first second : List Bool) :
    frameBody (first++second) = frameBody first++frameBody second := List.flatMap_append
theorem normalize_append_false (bits : List Bool) : normalize (bits++[false]) = normalize bits := by
  induction bits with
  | nil => rfl
  | cons bit bits ih => simp only [List.cons_append, normalize, ih]
theorem normalize_append_true (bits : List Bool) : normalize (bits++[true]) = bits++[true] := by
  induction bits with
  | nil => rfl
  | cons bit bits ih =>
      simp only [List.cons_append, normalize, ih]
      rw [if_neg (by simp)]
theorem output_bit (bit : Bool) (input output ar br a b result : List Bool) :
    Machine.run (step additionProgram) 3 (arithConfig 39 input output ar br a b (bit::result)) =
      some (arithConfig 39 input (true::bit::output) ar br a b result) := by
  cases bit <;> apply congrArg some <;> apply congrArg (Config.mk _) <;>
    funext r <;> fin_cases r <;> rfl
theorem output_end (input output ar br a b : List Bool) :
    step additionProgram (arithConfig 39 input output ar br a b []) =
      some (arithConfig 41 input output ar br a b []) := by
  apply congrArg some
  apply congrArg (Config.mk _)
  funext r
  fin_cases r <;> rfl
theorem output_run (input output ar br a b result : List Bool) :
    Machine.run (step additionProgram) (3*result.length+1) (arithConfig 39 input output ar br a b result) =
      some (arithConfig 41 input (frameBody result.reverse++output) ar br a b []) := by
  induction result generalizing output with
  | nil =>
      rw [show 3*([].length)+1=1 by rfl, Machine.run, output_end, Option.bind_some]
      rfl
  | cons bit result ih =>
      rw [List.length_cons, show 3*(result.length+1)+1=3+(3*result.length+1) by omega,
        Machine.run_add, output_bit, Option.bind_some, ih]
      rw [List.reverse_cons, frameBody_append]
      simp only [frameBody, List.flatMap_cons, List.flatMap_nil, List.append_assoc,
        List.cons_append, List.nil_append]
theorem strip_false (input output ar br a b result : List Bool) :
    step additionProgram (arithConfig 35 input output ar br a b (false::result)) =
      some (arithConfig 35 input output ar br a b result) := by
  apply congrArg some
  apply congrArg (Config.mk _)
  funext r
  fin_cases r <;> rfl
theorem strip_true (input output ar br a b result : List Bool) :
    Machine.run (step additionProgram) 3 (arithConfig 35 input output ar br a b (true::result)) =
      some (arithConfig 39 input (true::true::output) ar br a b result) := by
  apply congrArg some
  apply congrArg (Config.mk _)
  funext r
  fin_cases r <;> rfl
theorem strip_end (input output ar br a b : List Bool) :
    step additionProgram (arithConfig 35 input output ar br a b []) =
      some (arithConfig 41 input output ar br a b []) := by
  apply congrArg some
  apply congrArg (Config.mk _)
  funext r
  fin_cases r <;> rfl
theorem strip_run (input ar br a b result : List Bool) :
    ∃ transitions ≤ 3*result.length+1,
      Machine.run (step additionProgram) transitions (arithConfig 35 input [false] ar br a b result) =
        some (arithConfig 41 input (Encoding.frame (normalize result.reverse)) ar br a b []) := by
  induction result with
  | nil =>
      refine ⟨1, le_rfl, ?_⟩
      rw [Machine.run, strip_end, Option.bind_some]
      rfl
  | cons bit result ih =>
      cases bit with
      | false =>
          obtain ⟨transitions, bounded, executed⟩ := ih
          refine ⟨transitions+1, by simp only [List.length_cons]; omega, ?_⟩
          rw [Machine.run, strip_false, Option.bind_some, executed,
            List.reverse_cons, normalize_append_false]
      | true =>
          refine ⟨3+(3*result.length+1), by simp only [List.length_cons]; omega, ?_⟩
          rw [Machine.run_add, strip_true, Option.bind_some, output_run,
            List.reverse_cons, normalize_append_true, frame_eq_body, frameBody_append]
          simp only [frameBody, List.flatMap_cons, List.flatMap_nil, List.append_assoc,
            List.cons_append, List.nil_append]
theorem format_run (input ar br a b result : List Bool) :
    ∃ transitions ≤ 3*result.length+2,
      Machine.run (step additionProgram) transitions (arithConfig 34 input [] ar br a b result) =
        some (arithConfig 41 input (Encoding.frame (normalize result.reverse)) ar br a b []) := by
  obtain ⟨transitions, bounded, executed⟩ := strip_run input ar br a b result
  refine ⟨transitions+1, by omega, ?_⟩
  have start : step additionProgram (arithConfig 34 input [] ar br a b result) =
      some (arithConfig 35 input [false] ar br a b result) := by
    apply congrArg some
    apply congrArg (Config.mk _)
    funext r
    fin_cases r <;> rfl
  rw [Machine.run, start, Option.bind_some, executed]
theorem addition_halted (input output ar br a b result : List Bool) :
    step additionProgram (arithConfig 41 input output ar br a b result) = none := rfl
theorem addition_frames (first second suffix : List Bool) :
    ∃ transitions ≤ 11*(first.length+second.length)+12,
      HaltsAt additionProgram (Encoding.frame first++Encoding.frame second++suffix) transitions
        (arithConfig 41 suffix (Encoding.natural.encode (Encoding.value first+Encoding.value second)) [] [] [] [] []) := by
  obtain ⟨carrySteps, carryBound, carryRun⟩ := carry_loop suffix [] [] [] first second []
  obtain ⟨outputSteps, outputBound, outputRun⟩ :=
    format_run suffix [] [] [] [] (addBits false first second).reverse
  simp only [List.length_reverse, List.reverse_reverse] at outputBound outputRun
  have sumLength := addBits_length false first second
  refine ⟨(5*(first.length+second.length)+4)+(carrySteps+outputSteps), by omega,
    ⟨?_, addition_halted _ _ _ _ _ _ _⟩⟩
  rw [Machine.run_add, parse_pair, Option.bind_some, Machine.run_add,
    carryRun, Option.bind_some, List.append_nil, outputRun]
  have encoded : Encoding.frame (normalize (addBits false first second)) =
      Encoding.natural.encode (Encoding.value first+Encoding.value second) := by
    rw [normalize_eq_bits, addBits_value]
    rfl
  rw [encoded]
theorem addition_naturals (first second : Nat) :
    ∃ transitions ≤ 11*(first.size+second.size)+12,
      HaltsAt additionProgram ((Encoding.product Encoding.natural Encoding.natural).encode (first,second)) transitions
        (arithConfig 41 [] (Encoding.natural.encode (first+second)) [] [] [] [] []) := by
  simpa only [Encoding.product, Encoding.natural, List.append_nil, Encoding.value_bits, Encoding.bits_length] using
    addition_frames first.bits second.bits []
end Counting.StackMachine.Arithmetic
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.EncodingPrograms
open ListPrograms Arithmetic
def frameReverseProgram (extra : Nat) (source target : Fin (extra+2)) : Program where
  extraRegisters := extra
  states := 5
  code state := match state.val with
    | 0 => .push target false 1
    | 1 => .pop source 5 2 3
    | 2 => .push target false 4
    | 3 => .push target true 4
    | 4 => .push target true 1
    | _ => .halt
def frameReverseConfig (extra : Nat) (source target : Fin (extra+2))
    (control : Control (frameReverseProgram extra source target))
    (base : Fin (extra+2) → List Bool) (input output : List Bool) :
    Config (frameReverseProgram extra source target) :=
  ⟨control, fun r => if r=source then input else if r=target then output else base r⟩
theorem frameReverse_bit (extra : Nat) (source target : Fin (extra+2)) (distinct : source ≠ target)
    (base : Fin (extra+2) → List Bool) (bit : Bool) (input output : List Bool) :
    Machine.run (step (frameReverseProgram extra source target)) 3
      (frameReverseConfig extra source target 1 base (bit::input) output) =
      some (frameReverseConfig extra source target 1 base input (true::bit::output)) := by
  cases bit <;> dsimp [Machine.run, step, frameReverseProgram, frameReverseConfig]
  all_goals
    simp [Ne.symm distinct]
    try refine ⟨rfl, ?_⟩
    funext r
    by_cases first : r=source
    · subst r; simp [distinct]
    · by_cases second : r=target
      · subst r; simp [Ne.symm distinct]
      · simp [first, second]
theorem frameReverse_empty (extra : Nat) (source target : Fin (extra+2))
    (base : Fin (extra+2) → List Bool) (output : List Bool) :
    step (frameReverseProgram extra source target)
      (frameReverseConfig extra source target 1 base [] output) =
      some (frameReverseConfig extra source target 5 base [] output) := by
  simp [step, frameReverseProgram, frameReverseConfig]
  try rfl
theorem frameReverse_loop (extra : Nat) (source target : Fin (extra+2)) (distinct : source ≠ target)
    (base : Fin (extra+2) → List Bool) (input output : List Bool) :
    Machine.run (step (frameReverseProgram extra source target)) (3*input.length+1)
      (frameReverseConfig extra source target 1 base input output) =
      some (frameReverseConfig extra source target 5 base [] (frameBody input.reverse++output)) := by
  induction input generalizing output with
  | nil =>
    rw [show 3*([].length)+1=1 by rfl, Machine.run, frameReverse_empty, Option.bind_some]
    rfl
  | cons bit input ih =>
    rw [List.length_cons, show 3*(input.length+1)+1=3+(3*input.length+1) by omega,
      Machine.run_add, frameReverse_bit extra source target distinct, Option.bind_some, ih,
      List.reverse_cons, frameBody_append]
    simp only [frameBody, List.flatMap_cons, List.flatMap_nil, List.append_assoc,
      List.cons_append, List.nil_append]
theorem frameReverse_start (extra : Nat) (source target : Fin (extra+2)) (distinct : source ≠ target)
    (base : Fin (extra+2) → List Bool) (input output : List Bool) :
    step (frameReverseProgram extra source target)
      (frameReverseConfig extra source target 0 base input output) =
      some (frameReverseConfig extra source target 1 base input (false::output)) := by
  simp only [step, frameReverseProgram, frameReverseConfig]
  simp [Ne.symm distinct]
  try refine ⟨rfl, ?_⟩
  funext r
  by_cases first : r=source
  · subst r; simp [distinct]
  · by_cases second : r=target
    · subst r; simp [Ne.symm distinct]
    · simp [first, second]
theorem frameReverse_run (extra : Nat) (source target : Fin (extra+2)) (distinct : source ≠ target)
    (base : Fin (extra+2) → List Bool) (input output : List Bool) :
    Machine.run (step (frameReverseProgram extra source target)) (3*input.length+2)
      (frameReverseConfig extra source target 0 base input output) =
      some (frameReverseConfig extra source target 5 base [] (Encoding.frame input.reverse++output)) := by
  rw [show 3*input.length+2=(3*input.length+1)+1 by omega, Machine.run,
    frameReverse_start extra source target distinct, Option.bind_some, frameReverse_loop extra source target distinct]
  rw [frame_eq_body, List.append_assoc]
  rfl
theorem frameReverse_halted (extra : Nat) (source target : Fin (extra+2))
    (base : Fin (extra+2) → List Bool) (input output : List Bool) :
    step (frameReverseProgram extra source target)
      (frameReverseConfig extra source target 5 base input output) = none := rfl
def frameRoutine (extra : Nat) (source target temporary : Fin (extra+3)) : Routine (extra+1) :=
  Routine.sequence (Routine.ofProgram (reverseProgram (extra+1) source temporary))
    (Routine.ofProgram (frameReverseProgram (extra+1) temporary target))
def frameResult (extra : Nat) (source target temporary : Fin (extra+3))
    (store : Fin (extra+3) → List Bool) : Fin (extra+3) → List Bool :=
  fun r => if r=source then [] else if r=target then Encoding.frame (store source)++store target
    else if r=temporary then [] else store r
theorem frame_executes (extra : Nat) (source target temporary : Fin (extra+3))
    (st : source ≠ target) (sw : source ≠ temporary) (tw : target ≠ temporary)
    (store : Fin (extra+3) → List Bool) (empty : store temporary = []) :
    Routine.Executes (frameRoutine extra source target temporary) store (5*(store source).length+4)
      (frameResult extra source target temporary store) := by
  let middle := reverseConfig (extra+1) source temporary 3 store [] (store source).reverse
  have start : (⟨0,store⟩ : Config (reverseProgram (extra+1) source temporary)) =
      reverseConfig (extra+1) source temporary 0 store (store source) [] := by
    apply congrArg (Config.mk _)
    change store = (fun r : Fin (extra+3) => if r=source then store source else if r=temporary then [] else store r)
    funext r
    by_cases first : r=source
    · subst r; simp
    · by_cases second : r=temporary
      · subst r; simp [first, empty]
      · simp [first, second]
  have firstRun : Routine.Executes (Routine.ofProgram (reverseProgram (extra+1) source temporary))
      store (2*(store source).length+1) middle.store := by
    refine ⟨middle, ?_, reverse_halted _ _ _ _ _ _, rfl⟩
    change Machine.run (step (reverseProgram (extra+1) source temporary)) _ ⟨0,store⟩ = some middle
    rw [start]
    simpa only [List.append_nil] using reverse_run (extra+1) source temporary sw store (store source) []
  have secondStart : (⟨0,middle.store⟩ : Config (frameReverseProgram (extra+1) temporary target)) =
      frameReverseConfig (extra+1) temporary target 0 middle.store (store source).reverse (store target) := by
    apply congrArg (Config.mk _)
    change (fun r : Fin (extra+3) => if r=source then [] else if r=temporary then (store source).reverse else store r) =
      (fun r : Fin (extra+3) => if r=temporary then (store source).reverse else if r=target then store target else
        if r=source then [] else if r=temporary then (store source).reverse else store r)
    funext r
    by_cases first : r=temporary
    · subst r; simp [Ne.symm sw]
    · by_cases second : r=target
      · subst r; simp [Ne.symm st, tw]
      · simp [first, second]
  let finish := frameReverseConfig (extra+1) temporary target 5 middle.store []
    (Encoding.frame (store source)++store target)
  have finalStore : finish.store = frameResult extra source target temporary store := by
    change (fun r : Fin (extra+3) => if r=temporary then [] else if r=target then
      Encoding.frame (store source)++store target else if r=source then [] else if r=temporary then
      (store source).reverse else store r) = (fun r : Fin (extra+3) => if r=source then [] else
      if r=target then Encoding.frame (store source)++store target else if r=temporary then [] else store r)
    funext r
    by_cases first : r=source
    · subst r; simp [st, sw]
    · by_cases second : r=target
      · subst r; simp [Ne.symm st, tw]
      · by_cases third : r=temporary
        · subst r; simp [Ne.symm sw, Ne.symm tw]
        · simp [first, second, third]
  have secondRun : Routine.Executes (Routine.ofProgram (frameReverseProgram (extra+1) temporary target))
      middle.store (3*(store source).length+2) (frameResult extra source target temporary store) := by
    refine ⟨finish, ?_, frameReverse_halted _ _ _ _ _ _, finalStore⟩
    change Machine.run (step (frameReverseProgram (extra+1) temporary target)) _ ⟨0,middle.store⟩ = some finish
    rw [secondStart]
    simpa only [List.length_reverse, List.reverse_reverse] using
      frameReverse_run (extra+1) temporary target (Ne.symm tw) middle.store (store source).reverse (store target)
  have combined := firstRun.sequence secondRun
  have time : (2*(store source).length+1)+1+(3*(store source).length+2)=5*(store source).length+4 := by omega
  rw [time] at combined
  exact combined
def frameProgram : Program := (frameRoutine 0 0 1 2).program
theorem frame_computes : ComputesIn frameProgram Encoding.frame (fun length => 5*length+4) := by
  intro input
  let store : Fin 3 → List Bool := fun r => if r=0 then input else []
  obtain ⟨finish, ran, halted, result⟩ := frame_executes 0 0 1 2 (by decide) (by decide) (by decide)
    store (by rfl)
  refine ⟨5*input.length+4, finish, le_rfl, ⟨ran, halted⟩, ?_⟩
  rw [result]
  simp [frameResult, store]
theorem frame_computesCleanIn : Complexity.ComputesCleanIn (Compiler.compile frameProgram) Encoding.frame
    (Complexity.polynomial (20*(5+1+5)^2) 4) := by
  apply Compiler.computesCleanIn_polynomial 5 1
  intro input
  obtain ⟨time, output, bound, halted, value⟩ := frame_computes input
  refine ⟨time, output, ?_, halted, value⟩
  simp only [Complexity.polynomial, pow_one]
  dsimp only at bound
  omega
end Counting.StackMachine.EncodingPrograms
end
section
namespace Counting.Machine
def frameProgram : Program where
  states := 2
  code state symbol := match state.val, symbol with
    | 0, .one => some (1, .move .right)
    | 0, .zero => some (2, .write .zero)
    | 1, .one | 1, .zero => some (0, .move .right)
    | _, _ => none
  accept state := state == 2
def frameStart (left : List Symbol) (input : List Bool) : Config frameProgram :=
  ⟨0, ⟨left, (input.map bitSymbol).headD .blank, (input.map bitSymbol).tail⟩⟩
def frameScan (left : List Symbol) : List Bool → Nat × Config frameProgram
  | [] => (0, frameStart left [])
  | false :: rest => (1, ⟨2, ⟨left, .zero, rest.map bitSymbol⟩⟩)
  | [true] => (1, ⟨1, ⟨.one :: left, .blank, []⟩⟩)
  | true :: bit :: rest =>
      let result := frameScan (bitSymbol bit :: .one :: left) rest
      (result.1 + 2, result.2)
theorem frameScan_run (left : List Symbol) (input : List Bool) :
    run (step frameProgram) (frameScan left input).1 (frameStart left input) =
      some (frameScan left input).2 := by
  induction input using List.twoStepInduction generalizing left with
  | nil => rfl
  | singleton bit => cases bit <;> rfl
  | cons_cons flag bit rest ih _ =>
      cases flag with
      | false => rfl
      | true =>
          change run (step frameProgram) ((frameScan (bitSymbol bit :: .one :: left) rest).1 + 2)
            (frameStart left (true :: bit :: rest)) = _
          rw [Nat.add_comm _ 2, run_add]
          have first : run (step frameProgram) 2 (frameStart left (true :: bit :: rest)) =
              some (frameStart (bitSymbol bit :: .one :: left) rest) := by cases bit <;> rfl
          rw [first, Option.bind_some, ih]
          rfl
theorem frameScan_halted (left : List Symbol) (input : List Bool) :
    step frameProgram (frameScan left input).2 = none := by
  induction input using List.twoStepInduction generalizing left with
  | nil => rfl
  | singleton bit => cases bit <;> rfl
  | cons_cons flag bit rest ih _ => cases flag with
    | false => rfl
    | true => exact ih (bitSymbol bit :: .one :: left)
theorem frameScan_steps (left : List Symbol) (input : List Bool) :
    (frameScan left input).1 ≤ input.length := by
  induction input using List.twoStepInduction generalizing left with
  | nil => rfl
  | singleton bit => cases bit <;> simp [frameScan, frameProgram]
  | cons_cons flag bit rest ih _ => cases flag with
    | false => simp only [frameScan, List.length_cons]; omega
    | true =>
        have := ih (bitSymbol bit :: .one :: left)
        simp only [frameScan, List.length_cons]
        omega
theorem frameScan_accepts (left : List Symbol) (input : List Bool) :
    frameProgram.accept (frameScan left input).2.control = true ↔
      (Encoding.unframe input).isSome = true := by
  induction input using List.twoStepInduction generalizing left with
  | nil => simp [frameScan, frameStart, frameProgram, Encoding.unframe]
  | singleton bit => cases bit <;> simp [frameScan, frameProgram, Encoding.unframe]
  | cons_cons flag bit rest ih _ => cases flag with
    | false => simp [frameScan, frameProgram, Encoding.unframe]
    | true =>
        simpa only [frameScan, Encoding.unframe, Option.isSome_map] using
          ih (bitSymbol bit :: .one :: left)
theorem frame_halts (input : List Bool) :
    HaltsAt frameProgram input (frameScan [] input).1 (frameScan [] input).2 :=
  ⟨frameScan_run [] input, frameScan_halted [] input⟩
theorem frame_prefix_linear : Complexity.DecidesIn frameProgram
    {input | (Encoding.unframe input).isSome = true} (fun length => length) := by
  constructor
  · intro input
    exact ⟨_, _, frameScan_steps [] input, frame_halts input⟩
  · intro input
    rw [accepts_iff_of_halts (frame_halts input)]
    exact frameScan_accepts [] input
theorem frame_prefix_in_P : Complexity.P {input | (Encoding.unframe input).isSome = true} := by
  refine ⟨frameProgram, 1, 1, ?_, frame_prefix_linear.2⟩
  intro input
  refine ⟨_, _, ?_, frame_halts input⟩
  have := frameScan_steps [] input
  simpa only [Complexity.polynomial, pow_one, Nat.one_mul] using this.trans (Nat.le_succ _)
end Counting.Machine
end
section
namespace Counting.Machine
def skipPairs : List Symbol → List Symbol
  | _ :: payload :: rest => payload :: skipPairs rest
  | _ => []
def Tape.unstride (tape : Tape) : Tape :=
  ⟨skipPairs tape.left, tape.head, skipPairs tape.right⟩
theorem Tape.unstride_write (tape : Tape) (symbol : Symbol) :
    (tape.write symbol).unstride = tape.unstride.write symbol := rfl
theorem Tape.unstride_move_twice (tape : Tape) (direction : Turing.Dir) :
    ((tape.move direction).move direction).unstride = tape.unstride.move direction := by
  rcases tape with ⟨left, head, right⟩
  cases direction with
  | left => cases left with
    | nil => rfl
    | cons first rest => cases rest <;> rfl
  | right => cases right with
    | nil => rfl
    | cons first rest => cases rest <;> rfl
def strideControl (program : Program) (phase : Fin 4) (control : Control program) :
    Fin (4 * (program.states + 1)) :=
  ⟨phase.val * (program.states + 1) + control.val, by have := phase.isLt; have := control.isLt; nlinarith⟩
def strideProgram (program : Program) : Program where
  states := 4 * program.states + 3
  code control symbol :=
    let original : Control program := ⟨control.val % (program.states + 1), Nat.mod_lt _ (by omega)⟩
    match control.val / (program.states + 1) with
    | 0 => (program.code original symbol).map (fun (next, action) =>
        match action with
        | .write value => (strideControl program 3 next, .write value)
        | .move .left => (strideControl program 1 next, .move .left)
        | .move .right => (strideControl program 2 next, .move .right))
    | 1 => some (strideControl program 0 original, .move .left)
    | 2 => some (strideControl program 0 original, .move .right)
    | _ => some (strideControl program 0 original, .write symbol)
  accept control :=
    control.val < program.states + 1 &&
      program.accept ⟨control.val % (program.states + 1), Nat.mod_lt _ (by omega)⟩
theorem strideControl_mod (program : Program) (phase : Fin 4) (control : Control program) :
    (strideControl program phase control).val % (program.states + 1) = control.val := by
  simp only [strideControl, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt control.isLt]
theorem strideControl_div (program : Program) (phase : Fin 4) (control : Control program) :
    (strideControl program phase control).val / (program.states + 1) = phase.val := by
  dsimp only [strideControl]
  rw [Nat.mul_comm phase.val, Nat.mul_add_div (by omega), Nat.div_eq_of_lt control.isLt, Nat.add_zero]
def strideConfig (program : Program) (control : Control program) (tape : Tape) :
    Config (strideProgram program) := ⟨strideControl program 0 control, tape⟩
theorem stride_step (program : Program) (control next : Control program) (tape : Tape)
    (action : Turing.TM0.Stmt Symbol)
    (instruction : program.code control tape.head = some (next, action)) :
    ∃ nextTape, run (step (strideProgram program)) 2 (strideConfig program control tape) =
        some (strideConfig program next nextTape) ∧
      nextTape.unstride = match action with
        | .write symbol => tape.unstride.write symbol
        | .move direction => tape.unstride.move direction := by
  cases action with
  | write symbol =>
      refine ⟨tape.write symbol, ?_, rfl⟩
      simp [run, step, strideConfig, strideProgram, strideControl_mod, strideControl_div,
        instruction, Tape.write]
  | move direction =>
      refine ⟨(tape.move direction).move direction, ?_, Tape.unstride_move_twice tape direction⟩
      cases direction <;>
        simp [run, step, strideConfig, strideProgram, strideControl_mod, strideControl_div, instruction]
theorem stride_halt (program : Program) (control : Control program) (tape : Tape)
    (halted : program.code control tape.head = none) :
    step (strideProgram program) (strideConfig program control tape) = none := by
  simp [step, strideConfig, strideProgram, strideControl_mod, strideControl_div, halted]
theorem stride_accept (program : Program) (control : Control program) (tape : Tape) :
    (strideProgram program).accept (strideConfig program control tape).control = program.accept control := by
  simp [strideConfig, strideProgram, strideControl, Nat.mod_eq_of_lt control.isLt, control.isLt]
theorem stride_step_simulates (program : Program) (control : Control program) (tape : Tape)
    (next : Config program) (success : step program ⟨control, tape.unstride⟩ = some next) :
    ∃ nextTape, run (step (strideProgram program)) 2 (strideConfig program control tape) =
        some (strideConfig program next.control nextTape) ∧ nextTape.unstride = next.tape := by
  obtain ⟨⟨nextControl, action⟩, instruction, equal⟩ := Option.map_eq_some_iff.mp success
  subst next
  cases action <;> exact stride_step program control nextControl tape _ instruction
theorem stride_run (program : Program) (steps : Nat) (start finish : Config program) (tape : Tape)
    (decoded : tape.unstride = start.tape)
    (success : run (step program) steps start = some finish) :
    ∃ finishTape,
      run (step (strideProgram program)) (2 * steps) (strideConfig program start.control tape) =
        some (strideConfig program finish.control finishTape) ∧ finishTape.unstride = finish.tape := by
  induction steps generalizing start tape with
  | zero =>
      have equal : start = finish := Option.some.inj success
      subst finish
      exact ⟨tape, rfl, decoded⟩
  | succ steps ih =>
      cases next : step program start with
      | none => simp only [run, next, Option.bind_none] at success; contradiction
      | some middle =>
          have nextDecoded : step program ⟨start.control, tape.unstride⟩ = some middle := by
            simpa only [decoded] using next
          obtain ⟨middleTape, first, middleDecoded⟩ := stride_step_simulates program start.control tape middle nextDecoded
          have rest : run (step program) steps middle = some finish := by
            simpa only [run, next, Option.bind_some] using success
          obtain ⟨finishTape, tail, finishDecoded⟩ := ih middle middleTape middleDecoded rest
          refine ⟨finishTape, ?_, finishDecoded⟩
          rw [show 2 * (steps + 1) = 2 + 2 * steps by omega, run_add, first, Option.bind_some, tail]
theorem stride_terminal (program : Program) (finish : Config program) (tape : Tape)
    (decoded : tape.unstride = finish.tape) (halted : step program finish = none) :
    step (strideProgram program) (strideConfig program finish.control tape) = none := by
  apply stride_halt
  have code := Option.map_eq_none_iff.mp halted
  have head := congrArg Tape.head decoded
  simpa only [Tape.unstride] using head ▸ code
end Counting.Machine
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Machine
def frameBoot : Program where
  states := 6
  code state symbol := match state.val, symbol with
    | 0, .one => some (1, .move .right)
    | 0, .zero => some (2, .write .zero)
    | 1, .one | 1, .zero => some (0, .move .right)
    | 2, _ => some (3, .move .right)
    | 3, .blank => some (4, .move .left)
    | 4, .blank => some (5, .move .right)
    | 4, _ => some (4, .move .left)
    | 5, _ => some (6, .move .right)
    | _, _ => none
  accept state := state == 6
def frameEmbedding (config : Config frameProgram) : Config frameBoot :=
  ⟨⟨config.control.val, by have := config.control.isLt; change config.control.val < 3 at this; change config.control.val < 7; omega⟩, config.tape⟩
theorem frameEmbedding_step (config next : Config frameProgram)
    (success : step frameProgram config = some next) :
    step frameBoot (frameEmbedding config) = some (frameEmbedding next) := by
  rcases config with ⟨control, ⟨left, head, right⟩⟩
  fin_cases control <;> cases head <;>
    simp_all [step, frameProgram, frameBoot, frameEmbedding] <;> subst next <;> exact ⟨rfl, rfl⟩
theorem frameEmbedding_run (steps : Nat) (config next : Config frameProgram)
    (success : run (step frameProgram) steps config = some next) :
    run (step frameBoot) steps (frameEmbedding config) = some (frameEmbedding next) := by
  induction steps generalizing config with
  | zero => exact congrArg some (congrArg frameEmbedding (Option.some.inj success))
  | succ steps ih =>
      cases first : step frameProgram config with
      | none => simp only [run, first, Option.bind_none] at success; contradiction
      | some middle =>
          have rest : run (step frameProgram) steps middle = some next := by
            simpa only [run, first, Option.bind_some] using success
          rw [run, frameEmbedding_step config middle first, Option.bind_some]
          exact ih middle rest
theorem frameEmbedding_reject (config : Config frameProgram)
    (halted : step frameProgram config = none) (rejected : frameProgram.accept config.control = false) :
    step frameBoot (frameEmbedding config) = none ∧ frameBoot.accept (frameEmbedding config).control = false := by
  rcases config with ⟨control, ⟨left, head, right⟩⟩
  fin_cases control <;> cases head <;>
    simp_all [step, frameProgram, frameBoot, frameEmbedding]
theorem frameBoot_malformed (input : List Bool) (malformed : Encoding.unframe input = none) :
    ∃ steps output, steps ≤ input.length ∧ HaltsAt frameBoot input steps output ∧
      frameBoot.accept output.control = false := by
  have rejected : frameProgram.accept (frameScan [] input).2.control = false := by
    apply Bool.eq_false_iff.mpr
    intro accepted
    have parsed := (frameScan_accepts [] input).mp accepted
    simp only [malformed, Option.isSome_none, Bool.false_eq_true] at parsed
  obtain ⟨halted, reject⟩ := frameEmbedding_reject _ (frameScan_halted [] input) rejected
  exact ⟨_, _, frameScan_steps [] input,
    ⟨frameEmbedding_run _ _ _ (frameScan_run [] input), halted⟩, reject⟩
def packed : List Bool → List Symbol
  | [] => []
  | bit :: rest => .one :: bitSymbol bit :: packed rest
theorem packed_length (input : List Bool) : (packed input).length = 2 * input.length := by
  induction input with
  | nil => rfl
  | cons bit rest ih => simp only [packed, List.length_cons, ih]; omega
theorem frame_symbols (input : List Bool) :
    (Encoding.frame input).map bitSymbol = packed input ++ [.zero] := by
  induction input with
  | nil => rfl
  | cons bit rest ih => simp only [Encoding.frame, List.map_cons, packed, List.cons_append, ih]; rfl
theorem packed_nonblank (input : List Bool) : ∀ symbol ∈ packed input, symbol ≠ .blank := by
  induction input with
  | nil => simp only [packed, List.not_mem_nil, false_implies, forall_const]
  | cons bit rest ih =>
      intro symbol present
      simp only [packed, List.mem_cons] at present
      rcases present with rfl | rfl | present
      · decide
      · exact bitSymbol_ne_blank bit
      · exact ih symbol present
theorem unframe_sound (input payload suffix : List Bool)
    (parsed : Encoding.unframe input = some (payload, suffix)) : input = Encoding.frame payload ++ suffix := by
  induction input using List.twoStepInduction generalizing payload with
  | nil => contradiction
  | singleton bit =>
      cases bit with
      | false => cases Option.some.inj parsed; rfl
      | true => contradiction
  | cons_cons flag bit rest ih _ =>
      cases flag with
      | false => cases Option.some.inj parsed; rfl
      | true =>
          obtain ⟨pair, decoded, equal⟩ := Option.map_eq_some_iff.mp parsed
          rcases pair with ⟨bits, remaining⟩
          obtain ⟨parts, suffixEqual⟩ := Prod.mk.inj equal
          subst payload remaining
          simpa only [Encoding.frame, List.cons_append] using congrArg (fun tail => true :: bit :: tail) (ih bits decoded)
theorem frameBoot_scan (left : List Symbol) (payload suffix : List Bool) :
    run (step frameBoot) (2 * payload.length + 1)
      ⟨0, ⟨left, ((Encoding.frame payload ++ suffix).map bitSymbol).headD .blank,
        ((Encoding.frame payload ++ suffix).map bitSymbol).tail⟩⟩ =
      some ⟨2, ⟨(packed payload).reverse ++ left, .zero, suffix.map bitSymbol⟩⟩ := by
  induction payload generalizing left with
  | nil => rfl
  | cons bit rest ih =>
      rw [show 2 * (bit :: rest).length + 1 = 2 + (2 * rest.length + 1) by simp; omega, run_add]
      have first : run (step frameBoot) 2
          ⟨0, ⟨left, ((Encoding.frame (bit :: rest) ++ suffix).map bitSymbol).headD .blank,
            ((Encoding.frame (bit :: rest) ++ suffix).map bitSymbol).tail⟩⟩ =
          some ⟨0, ⟨bitSymbol bit :: .one :: left,
            ((Encoding.frame rest ++ suffix).map bitSymbol).headD .blank,
            ((Encoding.frame rest ++ suffix).map bitSymbol).tail⟩⟩ := by cases bit <;> rfl
      rw [first, Option.bind_some, ih]
      simp only [packed, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
def bootOutput (payload : List Bool) : Tape :=
  ((⟨[], .blank, (Encoding.frame payload).map bitSymbol ++ [.blank]⟩ : Tape).move .right).move .right
theorem frameBoot_rewind (backwards right : List Symbol)
    (nonblank : ∀ symbol ∈ backwards, symbol ≠ .blank) :
    run (step frameBoot) backwards.length
      ⟨4, ⟨backwards.tail, backwards.headD .blank, right⟩⟩ =
      some ⟨4, ⟨[], .blank, backwards.reverse ++ right⟩⟩ := by
  induction backwards generalizing right with
  | nil => rfl
  | cons head rest ih =>
      have notBlank := nonblank head List.mem_cons_self
      have first : step frameBoot ⟨4, ⟨rest, head, right⟩⟩ =
          some ⟨4, ⟨rest.tail, rest.headD .blank, head :: right⟩⟩ := by
        cases head <;> simp_all [step, frameBoot, Tape.move]
      simp only [List.length_cons, List.tail_cons, List.headD_cons, run, first, Option.bind_some]
      rw [ih (head :: right) (fun symbol present => nonblank symbol (List.mem_cons_of_mem head present))]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
theorem frameBoot_frame (payload : List Bool) :
    HaltsAt frameBoot (Encoding.frame payload) (4 * payload.length + 6) ⟨6, bootOutput payload⟩ := by
  have scan := frameBoot_scan [] payload []
  simp only [List.append_nil, List.map_nil] at scan
  have rewind := frameBoot_rewind (.zero :: (packed payload).reverse) [.blank] (by
    intro symbol present
    simp only [List.mem_cons, List.mem_reverse] at present
    rcases present with rfl | present
    · decide
    · exact packed_nonblank payload symbol present)
  have backwardsLength : (.zero :: (packed payload).reverse).length = 2 * payload.length + 1 := by
    simp only [List.length_cons, List.length_reverse, packed_length]
  rw [backwardsLength] at rewind
  simp only [List.tail_cons, List.headD_cons] at rewind
  constructor
  · change run (step frameBoot) (4 * payload.length + 6)
      ⟨0, ⟨[], ((Encoding.frame payload).map bitSymbol).headD .blank,
        ((Encoding.frame payload).map bitSymbol).tail⟩⟩ = _
    rw [show 4 * payload.length + 6 = (2 * payload.length + 1) + (2 + ((2 * payload.length + 1) + 2)) by omega,
      run_add, scan, Option.bind_some, run_add]
    have check : run (step frameBoot) 2 ⟨2, ⟨(packed payload).reverse, .zero, []⟩⟩ =
        some ⟨4, ⟨(packed payload).reverse, .zero, [.blank]⟩⟩ := rfl
    rw [check, Option.bind_some, run_add, rewind, Option.bind_some]
    simp only [List.reverse_cons, List.reverse_reverse, ← frame_symbols]
    rfl
  · rfl
theorem frameBoot_suffix (payload : List Bool) (bit : Bool) (rest : List Bool) :
    ∃ output, HaltsAt frameBoot (Encoding.frame payload ++ bit :: rest) (2 * payload.length + 2) output ∧
      frameBoot.accept output.control = false := by
  let output : Config frameBoot := ⟨3, ⟨.zero :: (packed payload).reverse, bitSymbol bit, rest.map bitSymbol⟩⟩
  refine ⟨output, ⟨?_, ?_⟩, rfl⟩
  change run (step frameBoot) (2 * payload.length + 2)
    ⟨0, ⟨[], ((Encoding.frame payload ++ bit :: rest).map bitSymbol).headD .blank,
      ((Encoding.frame payload ++ bit :: rest).map bitSymbol).tail⟩⟩ = _
  rw [show 2 * payload.length + 2 = (2 * payload.length + 1) + 1 by omega, run_add]
  have scan := frameBoot_scan [] payload (bit :: rest)
  simp only [List.append_nil] at scan
  rw [scan, Option.bind_some]
  rfl
  cases bit <;> rfl
theorem frameBoot_total (input : List Bool) :
    ∃ steps output, steps ≤ 2 * input.length + 4 ∧ HaltsAt frameBoot input steps output ∧
      (frameBoot.accept output.control = true → ∃ payload, input = Encoding.frame payload ∧
        output = ⟨6, bootOutput payload⟩) := by
  cases parsed : Encoding.unframe input with
  | none =>
      obtain ⟨steps, output, cost, halted, rejected⟩ := frameBoot_malformed input parsed
      exact ⟨steps, output, by omega, halted, by simp only [rejected, Bool.false_eq_true, false_implies]⟩
  | some pair =>
      rcases pair with ⟨payload, suffix⟩
      have same := unframe_sound input payload suffix parsed
      subst input
      cases suffix with
      | nil =>
          simp only [List.append_nil]
          exact ⟨_, _, by rw [Encoding.frame_length]; omega, frameBoot_frame payload,
            fun _ => ⟨payload, rfl, rfl⟩⟩
      | cons bit rest =>
          obtain ⟨output, halted, rejected⟩ := frameBoot_suffix payload bit rest
          exact ⟨_, output, by simp only [List.length_append, Encoding.frame_length, List.length_cons]; omega,
            halted, by simp only [rejected, Bool.false_eq_true, false_implies]⟩
theorem listBlank_append_blank (symbols : List Symbol) :
    Turing.ListBlank.mk (symbols ++ [.blank]) = Turing.ListBlank.mk symbols := by
  symm
  apply Quotient.sound
  exact Or.inl ⟨1, rfl⟩
theorem listBlank_singleton_blank :
    Turing.ListBlank.mk ([.blank] : List Symbol) = Turing.ListBlank.mk [] :=
  listBlank_append_blank []
theorem skipPairs_packed (payload : List Bool) (suffix : List Symbol) :
    skipPairs (packed payload ++ suffix) = payload.map bitSymbol ++ skipPairs suffix := by
  induction payload with
  | nil => rfl
  | cons bit rest ih => simp only [packed, List.cons_append, skipPairs, List.map_cons, ih]
theorem bootOutput_decodes (payload : List Bool) :
    (bootOutput payload).unstride.denotes = Turing.Tape.mk₁ (payload.map bitSymbol) := by
  cases payload with
  | nil =>
      change (⟨.blank, Turing.ListBlank.mk [.blank], Turing.ListBlank.mk []⟩ : Turing.Tape Symbol) = _
      rw [listBlank_singleton_blank]
      rfl
  | cons bit rest =>
      unfold bootOutput
      rw [frame_symbols]
      simp only [packed, List.cons_append, List.append_assoc]
      change (⟨bitSymbol bit, Turing.ListBlank.mk [.blank],
        Turing.ListBlank.mk (skipPairs (packed rest ++ [.zero, .blank]))⟩ : Turing.Tape Symbol) = _
      rw [skipPairs_packed]
      change (⟨bitSymbol bit, Turing.ListBlank.mk [.blank],
        Turing.ListBlank.mk (rest.map bitSymbol ++ [.blank])⟩ : Turing.Tape Symbol) = _
      rw [listBlank_append_blank, listBlank_singleton_blank]
      rfl
end Counting.Machine
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.EncodingPrograms
open ListPrograms
def unframeProgram (extra : Nat) (source target temporary : Fin (extra+3)) : Program where
  extraRegisters := extra+1
  states := 8
  code state := match state.val with
    | 0 => .pop source 8 4 1
    | 1 => .pop source 8 2 3
    | 2 => .push temporary false 0
    | 3 => .push temporary true 0
    | 4 => .pop temporary 7 5 6
    | 5 => .push target false 4
    | 6 => .push target true 4
    | _ => .halt
def unframeConfig (extra : Nat) (source target temporary : Fin (extra+3))
    (control : Control (unframeProgram extra source target temporary))
    (base : Fin (extra+3) → List Bool) (input output work : List Bool) :
    Config (unframeProgram extra source target temporary) :=
  ⟨control, fun r => if r=source then input else if r=target then output
    else if r=temporary then work else base r⟩
def restoreControl (extra : Nat) (source target temporary : Fin (extra+3))
    (control : Control (reverseProgram (extra+1) temporary target)) :
    Control (unframeProgram extra source target temporary) := ⟨control.val+4, by have := control.isLt; change control.val < 4 at this; change control.val+4 < 9; omega⟩
def restoreEmbed (extra : Nat) (source target temporary : Fin (extra+3))
    (config : Config (reverseProgram (extra+1) temporary target)) :
    Config (unframeProgram extra source target temporary) :=
  ⟨restoreControl extra source target temporary config.control, config.store⟩
theorem restore_code (extra : Nat) (source target temporary : Fin (extra+3))
    (control : Control (reverseProgram (extra+1) temporary target)) :
    (unframeProgram extra source target temporary).code (restoreControl extra source target temporary control) =
      ((reverseProgram (extra+1) temporary target).code control).relabel
        (restoreControl extra source target temporary) := by
  fin_cases control <;> rfl
theorem restore_step (extra : Nat) (source target temporary : Fin (extra+3))
    (config : Config (reverseProgram (extra+1) temporary target)) :
    step (unframeProgram extra source target temporary) (restoreEmbed extra source target temporary config) =
      (step (reverseProgram (extra+1) temporary target) config).map (restoreEmbed extra source target temporary) := by
  unfold step
  dsimp only [restoreEmbed]
  rw [restore_code]
  cases instruction : (reverseProgram (extra+1) temporary target).code config.control <;>
    simp only [Instruction.relabel, restoreEmbed, Option.map_none, Option.map_some] <;> try rfl
  split <;> simp only [Option.map_some, restoreEmbed]
  split <;> rfl
theorem restore_run (extra : Nat) (source target temporary : Fin (extra+3))
    (time : Nat) (config : Config (reverseProgram (extra+1) temporary target)) :
    Machine.run (step (unframeProgram extra source target temporary)) time
      (restoreEmbed extra source target temporary config) =
      (Machine.run (step (reverseProgram (extra+1) temporary target)) time config).map
        (restoreEmbed extra source target temporary) :=
  (Machine.run_simulation _ _ _ (fun config => (restore_step extra source target temporary config).symm) time config).symm
theorem unframe_bit (extra : Nat) (source target temporary : Fin (extra+3))
    (sw : source ≠ temporary) (tw : target ≠ temporary)
    (base : Fin (extra+3) → List Bool) (bit : Bool) (input output work : List Bool) :
    Machine.run (step (unframeProgram extra source target temporary)) 3
      (unframeConfig extra source target temporary 0 base (true::bit::input) output work) =
      some (unframeConfig extra source target temporary 0 base input output (bit::work)) := by
  cases bit <;> dsimp [Machine.run, step, unframeProgram, unframeConfig]
  all_goals
    simp [Ne.symm sw, Ne.symm tw]
    try refine ⟨rfl, ?_⟩
    funext r
    by_cases first : r=source
    · subst r; simp [sw]
    · by_cases second : r=target
      · subst r; simp [tw, first]
      · by_cases third : r=temporary
        · subst r; simp [Ne.symm sw, Ne.symm tw]
        · simp [first, second, third]
theorem unframe_end (extra : Nat) (source target temporary : Fin (extra+3))
    (base : Fin (extra+3) → List Bool) (input output work : List Bool) :
    step (unframeProgram extra source target temporary)
      (unframeConfig extra source target temporary 0 base (false::input) output work) =
      some (unframeConfig extra source target temporary 4 base input output work) := by
  dsimp [step, unframeProgram, unframeConfig]
  simp
  try refine ⟨rfl, ?_⟩
  funext r
  by_cases same : r=source
  · subst r; simp
  · simp [same]
theorem unframe_prefix (extra : Nat) (source target temporary : Fin (extra+3))
    (sw : source ≠ temporary) (tw : target ≠ temporary)
    (base : Fin (extra+3) → List Bool) (payload suffix output work : List Bool) :
    Machine.run (step (unframeProgram extra source target temporary)) (3*payload.length+1)
      (unframeConfig extra source target temporary 0 base (Encoding.frame payload++suffix) output work) =
      some (unframeConfig extra source target temporary 4 base suffix output (payload.reverse++work)) := by
  induction payload generalizing work with
  | nil =>
    rw [show 3*([].length)+1=1 by rfl, Machine.run]
    change (step (unframeProgram extra source target temporary)
      (unframeConfig extra source target temporary 0 base (false::suffix) output work)).bind _ = _
    rw [unframe_end, Option.bind_some]
    rfl
  | cons bit payload ih =>
    rw [List.length_cons, show 3*(payload.length+1)+1=3+(3*payload.length+1) by omega,
      Machine.run_add]
    simp only [Encoding.frame, List.cons_append]
    rw [unframe_bit extra source target temporary sw tw, Option.bind_some, ih]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
theorem unframe_restore (extra : Nat) (source target temporary : Fin (extra+3))
    (st : source ≠ target) (sw : source ≠ temporary) (tw : target ≠ temporary)
    (base : Fin (extra+3) → List Bool) (input output work : List Bool) :
    Machine.run (step (unframeProgram extra source target temporary)) (2*work.length+1)
      (unframeConfig extra source target temporary 4 base input output work) =
      some (unframeConfig extra source target temporary 7 base input (work.reverse++output) []) := by
  let store := (unframeConfig extra source target temporary 4 base input output work).store
  have start : unframeConfig extra source target temporary 4 base input output work =
      restoreEmbed extra source target temporary
        (reverseConfig (extra+1) temporary target 0 store work output) := by
    apply congrArg (Config.mk _)
    change (fun r : Fin (extra+3) => if r=source then input else if r=target then output else
      if r=temporary then work else base r) = (fun r : Fin (extra+3) => if r=temporary then work else
      if r=target then output else if r=source then input else if r=target then output else if r=temporary then work else base r)
    funext r
    by_cases a : r=source
    · subst r; simp [st, sw]
    · by_cases b : r=target
      · subst r; simp [Ne.symm st, tw]
      · by_cases c : r=temporary
        · subst r; simp [Ne.symm sw, Ne.symm tw]
        · simp [a, b, c]
  rw [start, restore_run, reverse_run (extra+1) temporary target (Ne.symm tw), Option.map_some]
  apply congrArg some
  apply congrArg (Config.mk _)
  change (fun r : Fin (extra+3) => if r=temporary then [] else if r=target then work.reverse++output
    else if r=source then input else if r=target then output else if r=temporary then work else base r) =
    (fun r : Fin (extra+3) => if r=source then input else if r=target then work.reverse++output else
      if r=temporary then [] else base r)
  funext r
  by_cases a : r=source
  · subst r; simp [st, sw]
  · by_cases b : r=target
    · subst r; simp [Ne.symm st, tw]
    · by_cases c : r=temporary
      · subst r; simp [Ne.symm sw, Ne.symm tw]
      · simp [a, b, c]
theorem unframe_frames (extra : Nat) (source target temporary : Fin (extra+3))
    (st : source ≠ target) (sw : source ≠ temporary) (tw : target ≠ temporary)
    (base : Fin (extra+3) → List Bool) (payload suffix output : List Bool) :
    Machine.run (step (unframeProgram extra source target temporary)) (5*payload.length+2)
      (unframeConfig extra source target temporary 0 base (Encoding.frame payload++suffix) output []) =
      some (unframeConfig extra source target temporary 7 base suffix (payload++output) []) := by
  rw [show 5*payload.length+2=(3*payload.length+1)+(2*payload.length+1) by omega,
    Machine.run_add, unframe_prefix extra source target temporary sw tw, Option.bind_some, List.append_nil]
  simpa only [List.length_reverse, List.reverse_reverse] using
    unframe_restore extra source target temporary st sw tw base suffix output payload.reverse
theorem unframe_halted (extra : Nat) (source target temporary : Fin (extra+3))
    (base : Fin (extra+3) → List Bool) (input output work : List Bool) :
    step (unframeProgram extra source target temporary)
      (unframeConfig extra source target temporary 7 base input output work) = none ∧
    step (unframeProgram extra source target temporary)
      (unframeConfig extra source target temporary 8 base input output work) = none := ⟨rfl,rfl⟩
end Counting.StackMachine.EncodingPrograms
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.EncodingPrograms
theorem unframe_empty_failure (extra : Nat) (source target temporary : Fin (extra+3))
    (base : Fin (extra+3) → List Bool) (output work : List Bool) :
    Machine.run (step (unframeProgram extra source target temporary)) 1
      (unframeConfig extra source target temporary 0 base [] output work) =
      some (unframeConfig extra source target temporary 8 base [] output work) := by
  simp [Machine.run, step, unframeProgram, unframeConfig]
  try rfl
theorem unframe_flag_failure (extra : Nat) (source target temporary : Fin (extra+3))
    (base : Fin (extra+3) → List Bool) (output work : List Bool) :
    Machine.run (step (unframeProgram extra source target temporary)) 2
      (unframeConfig extra source target temporary 0 base [true] output work) =
      some (unframeConfig extra source target temporary 8 base [] output work) := by
  dsimp [Machine.run, step, unframeProgram, unframeConfig]
  simp
  try refine ⟨rfl, ?_⟩
  funext r
  by_cases same : r=source
  · subst r; simp
  · simp [same]
theorem unframe_malformed (extra : Nat) (source target temporary : Fin (extra+3))
    (sw : source ≠ temporary) (tw : target ≠ temporary)
    (base : Fin (extra+3) → List Bool) (input output work : List Bool)
    (invalid : Encoding.unframe input = none) :
    ∃ time ≤ 2*input.length+2, ∃ changed,
      Machine.run (step (unframeProgram extra source target temporary)) time
        (unframeConfig extra source target temporary 0 base input output work) =
        some (unframeConfig extra source target temporary 8 base [] output changed) := by
  induction input using Encoding.unframe.induct generalizing work with
  | case1 rest => simp [Encoding.unframe] at invalid
  | case2 bit input ih =>
    have invalidTail : Encoding.unframe input = none := by
      cases parsed : Encoding.unframe input with
      | none => rfl
      | some value => simp [Encoding.unframe, parsed] at invalid
    obtain ⟨time, bounded, changed, executed⟩ := ih (bit::work) invalidTail
    refine ⟨3+time, by simp only [List.length_cons]; omega, changed, ?_⟩
    rw [Machine.run_add, unframe_bit extra source target temporary sw tw, Option.bind_some, executed]
  | case3 input nofalse notwo =>
    cases input with
    | nil => exact ⟨1, by simp, work, unframe_empty_failure _ _ _ _ _ _ _⟩
    | cons bit rest =>
      cases bit with
      | false => exact (nofalse rest rfl).elim
      | true =>
        cases rest with
        | nil => exact ⟨2, by simp, work, unframe_flag_failure _ _ _ _ _ _ _⟩
        | cons bit rest => exact (notwo bit rest rfl).elim
def unframePayload (input : List Bool) : List Bool :=
  ((Encoding.unframe input).map Prod.fst).getD []
theorem initial_eq_unframe (input : List Bool) :
    initial (unframeProgram 0 0 1 2) input = unframeConfig 0 0 1 2 0 (fun _ => []) input [] [] := by
  apply congrArg (Config.mk _)
  funext r
  fin_cases r <;> rfl
theorem unframe_computes : ComputesIn (unframeProgram 0 0 1 2) unframePayload
    (fun length => 3*length+2) := by
  intro input
  cases parsed : Encoding.unframe input with
  | none =>
    obtain ⟨time, bounded, changed, executed⟩ :=
      unframe_malformed 0 0 1 2 (by decide) (by decide) (fun _ => []) input [] [] parsed
    refine ⟨time, unframeConfig 0 0 1 2 8 (fun _ => []) [] [] changed, by dsimp; omega,
      ⟨?_, (unframe_halted _ _ _ _ _ _ _ _).2⟩, ?_⟩
    · rw [initial_eq_unframe]
      exact executed
    · simp only [unframePayload, parsed]
      rfl
  | some pair =>
    obtain ⟨payload, suffix⟩ := pair
    have split := Machine.unframe_sound input payload suffix parsed
    have length : input.length = 2*payload.length+1+suffix.length := by
      rw [split, List.length_append, Encoding.frame_length]
    refine ⟨5*payload.length+2, unframeConfig 0 0 1 2 7 (fun _ => []) suffix payload [],
      by dsimp; omega, ⟨?_, (unframe_halted _ _ _ _ _ _ _ _).1⟩, ?_⟩
    · rw [initial_eq_unframe, split]
      simpa only [List.append_nil] using
        unframe_frames 0 0 1 2 (by decide) (by decide) (by decide) (fun _ => []) payload suffix []
    · simp only [unframePayload, parsed]
      rfl
theorem unframe_computesCleanIn :
    Complexity.ComputesCleanIn (Compiler.compile (unframeProgram 0 0 1 2)) unframePayload
      (Complexity.polynomial (20*(3+1+5)^2) 4) := by
  apply Compiler.computesCleanIn_polynomial 3 1
  intro input
  obtain ⟨time, output, bound, halted, value⟩ := unframe_computes input
  refine ⟨time, output, ?_, halted, value⟩
  simp only [Complexity.polynomial, pow_one]
  dsimp only at bound
  omega
end Counting.StackMachine.EncodingPrograms
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.EncodingPrograms
def lastPayloadBit : Bool → List Bool → Bool
  | last, [] => last
  | _, bit::bits => lastPayloadBit bit bits
def canonicalPayload (bits : List Bool) : Bool := lastPayloadBit true bits
theorem lastPayloadBit_append (last : Bool) (first second : List Bool) :
    lastPayloadBit last (first++second) = lastPayloadBit (lastPayloadBit last first) second := by
  induction first generalizing last with
  | nil => rfl
  | cons bit first ih => exact ih bit
theorem canonicalPayload_append (bits : List Bool) (bit : Bool) :
    canonicalPayload (bits++[bit]) = bit := by
  rw [canonicalPayload, lastPayloadBit_append]
  rfl
theorem normalize_length_le (bits : List Bool) :
    (Arithmetic.normalize bits).length ≤ bits.length := by
  induction bits with
  | nil => rfl
  | cons bit bits ih =>
    simp only [Arithmetic.normalize]
    split_ifs
    · simp
    · simp only [List.length_cons]
      omega
theorem canonicalPayload_iff (bits : List Bool) :
    canonicalPayload bits = true ↔ bits = (Encoding.value bits).bits := by
  rw [← Arithmetic.normalize_eq_bits]
  induction bits using List.reverseRecOn with
  | nil => simp [canonicalPayload, lastPayloadBit, Arithmetic.normalize]
  | append_singleton bits bit ih =>
    cases bit with
    | false =>
      rw [canonicalPayload_append, Arithmetic.normalize_append_false]
      have shorter := normalize_length_le bits
      have distinct : bits++[false] ≠ Arithmetic.normalize bits := by
        intro equal
        have lengths := congrArg List.length equal
        simp only [List.length_append, List.length_singleton] at lengths
        omega
      simp [distinct]
    | true => simp only [canonicalPayload_append, Arithmetic.normalize_append_true]
def canonicalProgram (extra : Nat) (source target : Fin (extra+2)) : Program where
  extraRegisters := extra
  states := 4
  code control := match control.val with
    | 0 => .pop source 2 1 0
    | 1 => .pop source 3 1 0
    | 2 => .push target true 4
    | 3 => .push target false 4
    | _ => .halt
def canonicalControl (extra : Nat) (source target : Fin (extra+2)) (last : Bool) :
    Control (canonicalProgram extra source target) := if last then 0 else 1
def canonicalConfig (extra : Nat) (source target : Fin (extra+2))
    (control : Control (canonicalProgram extra source target))
    (base : Fin (extra+2) → List Bool) (input output : List Bool) :
    Config (canonicalProgram extra source target) :=
  ⟨control, fun r => if r=source then input else if r=target then output else base r⟩
theorem canonical_bit (extra : Nat) (source target : Fin (extra+2))
    (base : Fin (extra+2) → List Bool) (input output : List Bool) (last bit : Bool) :
    Machine.run (step (canonicalProgram extra source target)) 1
      (canonicalConfig extra source target (canonicalControl extra source target last)
        base (bit::input) output) =
      some (canonicalConfig extra source target (canonicalControl extra source target bit)
        base input output) := by
  cases last <;> cases bit <;>
    dsimp [Machine.run, step, canonicalProgram, canonicalControl, canonicalConfig] <;> simp
  all_goals
    try refine ⟨rfl, ?_⟩
    funext r
    by_cases same : r=source <;> simp [same]
theorem canonical_empty (extra : Nat) (source target : Fin (extra+2))
    (distinct : source ≠ target) (base : Fin (extra+2) → List Bool)
    (output : List Bool) (last : Bool) :
    Machine.run (step (canonicalProgram extra source target)) 2
      (canonicalConfig extra source target (canonicalControl extra source target last) base [] output) =
      some (canonicalConfig extra source target 4 base [] (last::output)) := by
  cases last <;>
    dsimp [Machine.run, step, canonicalProgram, canonicalControl, canonicalConfig] <;>
    simp [Ne.symm distinct]
  all_goals
    try refine ⟨rfl, ?_⟩
    funext r
    by_cases first : r=source
    · subst r; simp [distinct]
    · by_cases second : r=target <;> simp [first, second, Ne.symm distinct]
theorem canonical_run (extra : Nat) (source target : Fin (extra+2))
    (distinct : source ≠ target) (base : Fin (extra+2) → List Bool)
    (input output : List Bool) (last : Bool) :
    Machine.run (step (canonicalProgram extra source target)) (input.length+2)
      (canonicalConfig extra source target (canonicalControl extra source target last) base input output) =
      some (canonicalConfig extra source target 4 base [] (lastPayloadBit last input::output)) := by
  induction input generalizing last with
  | nil => exact canonical_empty extra source target distinct base output last
  | cons bit input ih =>
    have time : (bit::input).length+2 = 1+(input.length+2) := by simp; omega
    rw [time, Machine.run_add, canonical_bit, Option.bind_some]
    exact ih bit
theorem canonical_halted (extra : Nat) (source target : Fin (extra+2))
    (base : Fin (extra+2) → List Bool) (input output : List Bool) :
    step (canonicalProgram extra source target) (canonicalConfig extra source target 4 base input output) = none := rfl
theorem canonical_computes : ComputesIn (canonicalProgram 0 0 1)
    (fun input => [canonicalPayload input]) (fun length => length+2) := by
  intro input
  refine ⟨input.length+2, canonicalConfig 0 0 1 4 (fun _ => []) [] [canonicalPayload input], le_rfl,
    ⟨?_, canonical_halted _ _ _ _ _ _⟩, rfl⟩
  have start : initial (canonicalProgram 0 0 1) input =
      canonicalConfig 0 0 1 (canonicalControl 0 0 1 true) (fun _ => []) input [] := by
    apply congrArg (Config.mk _)
    funext r
    fin_cases r <;> rfl
  rw [start]
  exact canonical_run 0 0 1 (by decide) (fun _ => []) input [] true
theorem canonical_computesCleanIn :
    Complexity.ComputesCleanIn (Compiler.compile (canonicalProgram 0 0 1))
      (fun input => [canonicalPayload input]) (Complexity.polynomial (20*(3+0+5)^2) 4) := by
  apply Compiler.computesCleanIn_polynomial 3 1
  intro input
  obtain ⟨time, output, bound, halted, value⟩ := canonical_computes input
  refine ⟨time, output, ?_, halted, value⟩
  simp only [Complexity.polynomial, pow_one]
  dsimp only at bound
  omega
end Counting.StackMachine.EncodingPrograms
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.EncodingPrograms
def naturalCheck : Bool → List Bool → Bool
  | last, false::rest => last && rest.isEmpty
  | _, true::bit::rest => naturalCheck bit rest
  | _, _ => false
theorem naturalCheck_frame (last : Bool) (payload suffix : List Bool) :
    naturalCheck last (Encoding.frame payload++suffix) =
      (lastPayloadBit last payload && suffix.isEmpty) := by
  induction payload generalizing last with
  | nil => rfl
  | cons bit payload ih => exact ih bit
theorem naturalCheck_malformed (last : Bool) (input : List Bool)
    (invalid : Encoding.unframe input = none) : naturalCheck last input = false := by
  induction input using Encoding.unframe.induct generalizing last with
  | case1 rest => simp [Encoding.unframe] at invalid
  | case2 bit input ih =>
    cases parsed : Encoding.unframe input with
    | none => exact ih bit parsed
    | some value => simp [Encoding.unframe, parsed] at invalid
  | case3 input nofalse notwo =>
    cases input with
    | nil => rfl
    | cons bit rest =>
      cases bit with
      | false => exact (nofalse rest rfl).elim
      | true =>
        cases rest with
        | nil => rfl
        | cons bit rest => exact (notwo bit rest rfl).elim
theorem naturalCheck_encode (value : Nat) :
    naturalCheck true (Encoding.natural.encode value) = true := by
  change naturalCheck true (Encoding.frame value.bits) = true
  have check := naturalCheck_frame true value.bits []
  simp only [List.append_nil, List.isEmpty_nil, Bool.and_true] at check
  rw [check]
  apply (canonicalPayload_iff value.bits).2
  rw [Encoding.value_bits]
theorem naturalCheck_iff (input : List Bool) :
    naturalCheck true input = true ↔ ∃ value, Encoding.natural.encode value = input := by
  constructor
  · intro accepted
    cases parsed : Encoding.unframe input with
    | none => rw [naturalCheck_malformed true input parsed] at accepted; contradiction
    | some pair =>
      obtain ⟨payload, suffix⟩ := pair
      have split := Machine.unframe_sound input payload suffix parsed
      rw [split, naturalCheck_frame, Bool.and_eq_true] at accepted
      have empty : suffix=[] := List.isEmpty_iff.mp accepted.2
      have canonical := (canonicalPayload_iff payload).1 accepted.1
      refine ⟨Encoding.value payload, ?_⟩
      change Encoding.frame (Encoding.value payload).bits = input
      rw [← canonical, split, empty, List.append_nil]
  · rintro ⟨value, rfl⟩
    exact naturalCheck_encode value
theorem naturalCheck_decodeExact (input : List Bool) :
    naturalCheck true input = (Encoding.natural.decodeExact input).isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [naturalCheck_iff, Option.isSome_iff_exists]
  exact exists_congr fun value => (Encoding.natural.decodeExact_iff input value).symm
def naturalProgram (extra : Nat) (source target : Fin (extra+2)) : Program where
  extraRegisters := extra
  states := 6
  code control := match control.val with
    | 0 => .pop source 5 2 3
    | 1 => .pop source 5 5 3
    | 2 => .pop source 4 5 5
    | 3 => .pop source 5 1 0
    | 4 => .push target true 6
    | 5 => .push target false 6
    | _ => .halt
def naturalControl (extra : Nat) (source target : Fin (extra+2)) (last : Bool) :
    Control (naturalProgram extra source target) := if last then 0 else 1
def naturalConfig (extra : Nat) (source target : Fin (extra+2))
    (control : Control (naturalProgram extra source target))
    (base : Fin (extra+2) → List Bool) (input output : List Bool) :
    Config (naturalProgram extra source target) :=
  ⟨control, fun r => if r=source then input else if r=target then output else base r⟩
theorem natural_bit (extra : Nat) (source target : Fin (extra+2))
    (base : Fin (extra+2) → List Bool) (input output : List Bool) (last bit : Bool) :
    Machine.run (step (naturalProgram extra source target)) 2
      (naturalConfig extra source target (naturalControl extra source target last)
        base (true::bit::input) output) =
      some (naturalConfig extra source target (naturalControl extra source target bit) base input output) := by
  cases last <;> cases bit <;>
    dsimp [Machine.run, step, naturalProgram, naturalControl, naturalConfig] <;> simp
  all_goals
    try refine ⟨rfl, ?_⟩
    funext r
    by_cases same : r=source <;> simp [same]
theorem natural_emit (extra : Nat) (source target : Fin (extra+2))
    (distinct : source ≠ target) (base : Fin (extra+2) → List Bool)
    (input output : List Bool) (result : Bool) :
    Machine.run (step (naturalProgram extra source target)) 1
      (naturalConfig extra source target (if result then 4 else 5) base input output) =
      some (naturalConfig extra source target 6 base input (result::output)) := by
  cases result <;>
    dsimp [Machine.run, step, naturalProgram, naturalConfig] <;> simp [Ne.symm distinct]
  all_goals
    try refine ⟨rfl, ?_⟩
    funext r
    by_cases first : r=source
    · subst r; simp [distinct]
    · by_cases second : r=target <;> simp [first, second, Ne.symm distinct]
theorem natural_empty (extra : Nat) (source target : Fin (extra+2))
    (distinct : source ≠ target) (base : Fin (extra+2) → List Bool)
    (output : List Bool) (last : Bool) :
    Machine.run (step (naturalProgram extra source target)) 2
      (naturalConfig extra source target (naturalControl extra source target last) base [] output) =
      some (naturalConfig extra source target 6 base [] (false::output)) := by
  have first : Machine.run (step (naturalProgram extra source target)) 1
      (naturalConfig extra source target (naturalControl extra source target last) base [] output) =
      some (naturalConfig extra source target 5 base [] output) := by
    cases last <;> simp [Machine.run, step, naturalProgram, naturalControl, naturalConfig] <;> rfl
  rw [show 2=1+1 from rfl, Machine.run_add, first, Option.bind_some]
  exact natural_emit extra source target distinct base [] output false
theorem natural_flag (extra : Nat) (source target : Fin (extra+2))
    (distinct : source ≠ target) (base : Fin (extra+2) → List Bool)
    (output : List Bool) (last : Bool) :
    Machine.run (step (naturalProgram extra source target)) 3
      (naturalConfig extra source target (naturalControl extra source target last) base [true] output) =
      some (naturalConfig extra source target 6 base [] (false::output)) := by
  have first : Machine.run (step (naturalProgram extra source target)) 2
      (naturalConfig extra source target (naturalControl extra source target last) base [true] output) =
      some (naturalConfig extra source target 5 base [] output) := by
    cases last <;>
      dsimp [Machine.run, step, naturalProgram, naturalControl, naturalConfig] <;> simp
    all_goals
      try refine ⟨rfl, ?_⟩
      funext r
      by_cases same : r=source <;> simp [same]
  rw [show 3=2+1 from rfl, Machine.run_add, first, Option.bind_some]
  exact natural_emit extra source target distinct base [] output false
theorem natural_terminator (extra : Nat) (source target : Fin (extra+2))
    (distinct : source ≠ target) (base : Fin (extra+2) → List Bool)
    (rest output : List Bool) (last : Bool) :
    ∃ time ≤ 3, ∃ suffix,
      Machine.run (step (naturalProgram extra source target)) time
        (naturalConfig extra source target (naturalControl extra source target last) base (false::rest) output) =
        some (naturalConfig extra source target 6 base suffix ((last && rest.isEmpty)::output)) := by
  cases last with
  | false =>
    refine ⟨2, by decide, rest, ?_⟩
    have first : Machine.run (step (naturalProgram extra source target)) 1
        (naturalConfig extra source target (naturalControl extra source target false) base (false::rest) output) =
        some (naturalConfig extra source target 5 base rest output) := by
      dsimp [Machine.run, step, naturalProgram, naturalControl, naturalConfig]
      simp
      try refine ⟨rfl, ?_⟩
      funext r
      by_cases same : r=source <;> simp [same]
    rw [show 2=1+1 from rfl, Machine.run_add, first, Option.bind_some]
    exact natural_emit extra source target distinct base rest output false
  | true =>
    have first : Machine.run (step (naturalProgram extra source target)) 2
        (naturalConfig extra source target (naturalControl extra source target true) base (false::rest) output) =
        some (naturalConfig extra source target (if rest.isEmpty then 4 else 5) base rest.tail output) := by
      cases rest with
      | nil =>
        dsimp [Machine.run, step, naturalProgram, naturalControl, naturalConfig]
        simp
        try refine ⟨rfl, ?_⟩
        funext r
        by_cases same : r=source <;> simp [same]
      | cons bit rest =>
        cases bit <;>
          dsimp [Machine.run, step, naturalProgram, naturalControl, naturalConfig] <;> simp
        all_goals
          try refine ⟨rfl, ?_⟩
          funext r
          by_cases same : r=source <;> simp [same]
    refine ⟨3, le_rfl, rest.tail, ?_⟩
    rw [show 3=2+1 from rfl, Machine.run_add, first, Option.bind_some]
    exact natural_emit extra source target distinct base rest.tail output rest.isEmpty
theorem natural_run (extra : Nat) (source target : Fin (extra+2))
    (distinct : source ≠ target) (base : Fin (extra+2) → List Bool)
    (input output : List Bool) (last : Bool) :
    ∃ time ≤ input.length+2, ∃ suffix,
      Machine.run (step (naturalProgram extra source target)) time
        (naturalConfig extra source target (naturalControl extra source target last) base input output) =
        some (naturalConfig extra source target 6 base suffix (naturalCheck last input::output)) := by
  induction input using Encoding.unframe.induct generalizing last with
  | case1 rest =>
    obtain ⟨time, bounded, suffix, executed⟩ := natural_terminator extra source target distinct base rest output last
    exact ⟨time, by simp only [List.length_cons]; omega, suffix, executed⟩
  | case2 bit input ih =>
    obtain ⟨time, bounded, suffix, executed⟩ := ih bit
    refine ⟨2+time, by simp only [List.length_cons]; omega, suffix, ?_⟩
    rw [Machine.run_add, natural_bit, Option.bind_some]
    exact executed
  | case3 input nofalse notwo =>
    cases input with
    | nil => exact ⟨2, le_rfl, [], natural_empty extra source target distinct base output last⟩
    | cons bit rest =>
      cases bit with
      | false => exact (nofalse rest rfl).elim
      | true =>
        cases rest with
        | nil => exact ⟨3, le_rfl, [], natural_flag extra source target distinct base output last⟩
        | cons bit rest => exact (notwo bit rest rfl).elim
theorem natural_halted (extra : Nat) (source target : Fin (extra+2))
    (base : Fin (extra+2) → List Bool) (input output : List Bool) :
    step (naturalProgram extra source target) (naturalConfig extra source target 6 base input output) = none := rfl
theorem natural_computes : ComputesIn (naturalProgram 0 0 1)
    (fun input => [(Encoding.natural.decodeExact input).isSome]) (fun length => length+2) := by
  intro input
  obtain ⟨time, bounded, suffix, executed⟩ := natural_run 0 0 1 (by decide) (fun _ => []) input [] true
  refine ⟨time, naturalConfig 0 0 1 6 (fun _ => []) suffix [naturalCheck true input], bounded,
    ⟨?_, natural_halted _ _ _ _ _ _⟩, ?_⟩
  · have start : initial (naturalProgram 0 0 1) input =
        naturalConfig 0 0 1 (naturalControl 0 0 1 true) (fun _ => []) input [] := by
      apply congrArg (Config.mk _)
      funext r
      fin_cases r <;> rfl
    rw [start]
    exact executed
  · change [naturalCheck true input] = _
    rw [naturalCheck_decodeExact]
theorem natural_computesCleanIn :
    Complexity.ComputesCleanIn (Compiler.compile (naturalProgram 0 0 1))
      (fun input => [(Encoding.natural.decodeExact input).isSome])
      (Complexity.polynomial (20*(3+0+5)^2) 4) := by
  apply Compiler.computesCleanIn_polynomial 3 1
  intro input
  obtain ⟨time, output, bound, halted, value⟩ := natural_computes input
  refine ⟨time, output, ?_, halted, value⟩
  simp only [Complexity.polynomial, pow_one]
  dsimp only at bound
  omega
end Counting.StackMachine.EncodingPrograms
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.EncodingPrograms
def flaggedProgram (extra : Nat) (source target temporary flag : Fin (extra+4)) : Program where
  extraRegisters := extra+2
  states := 10
  code control := match control.val with
    | 0 => .pop source 8 4 1
    | 1 => .pop source 8 2 3
    | 2 => .push temporary false 0
    | 3 => .push temporary true 0
    | 4 => .pop temporary 7 5 6
    | 5 => .push target false 4
    | 6 => .push target true 4
    | 7 => .push flag true 10
    | 8 => .pop temporary 9 8 8
    | 9 => .push flag false 10
    | _ => .halt
def flaggedControl (extra : Nat) (source target temporary flag : Fin (extra+4))
    (control : Control (unframeProgram (extra+1) source target temporary)) :
    Control (flaggedProgram extra source target temporary flag) := ⟨control.val, by have:=control.isLt; change control.val<9 at this; change control.val<11; omega⟩
def flaggedEmbed (extra : Nat) (source target temporary flag : Fin (extra+4))
    (config : Config (unframeProgram (extra+1) source target temporary)) :
    Config (flaggedProgram extra source target temporary flag) :=
  ⟨flaggedControl extra source target temporary flag config.control, config.store⟩
theorem flagged_step (extra : Nat) (source target temporary flag : Fin (extra+4))
    (config next : Config (unframeProgram (extra+1) source target temporary))
    (success : step (unframeProgram (extra+1) source target temporary) config = some next) :
    step (flaggedProgram extra source target temporary flag) (flaggedEmbed extra source target temporary flag config) =
      some (flaggedEmbed extra source target temporary flag next) := by
  have code : (flaggedProgram extra source target temporary flag).code
      (flaggedControl extra source target temporary flag config.control) =
      ((unframeProgram (extra+1) source target temporary).code config.control).relabel
        (flaggedControl extra source target temporary flag) := by
    have nonhalt : (unframeProgram (extra+1) source target temporary).code config.control ≠ .halt := by
      intro equal
      simp only [step, equal] at success
      contradiction
    generalize equal : config.control = ctrl at nonhalt ⊢
    fin_cases ctrl <;> simp_all [unframeProgram] <;> rfl
  unfold step at success ⊢
  dsimp only [flaggedEmbed]
  rw [code]
  cases instruction : (unframeProgram (extra+1) source target temporary).code config.control with
  | halt => simp [instruction] at success
  | jump label =>
    simp only [instruction, Option.some.injEq] at success
    subst next
    rfl
  | push register bit label =>
    simp only [instruction, Option.some.injEq] at success
    subst next
    rfl
  | pop register empty zero one =>
    cases contents : config.store register with
    | nil =>
      simp only [instruction, contents, Option.some.injEq] at success
      subst next
      simp only [Instruction.relabel, contents]
    | cons bit rest =>
      simp only [instruction, contents, Option.some.injEq] at success
      subst next
      cases bit <;> simp only [Instruction.relabel, contents, ite_true, Bool.false_eq_true, if_false] <;> rfl
theorem flagged_lift_run (extra : Nat) (source target temporary flag : Fin (extra+4))
    (time : Nat) (start finish : Config (unframeProgram (extra+1) source target temporary))
    (executed : Machine.run (step (unframeProgram (extra+1) source target temporary)) time start = some finish) :
    Machine.run (step (flaggedProgram extra source target temporary flag)) time
      (flaggedEmbed extra source target temporary flag start) =
      some (flaggedEmbed extra source target temporary flag finish) := by
  induction time generalizing start with
  | zero => have equal:=Option.some.inj executed; subst finish; rfl
  | succ time ih =>
    cases next : step (unframeProgram (extra+1) source target temporary) start with
    | none => simp only [Machine.run, next, Option.bind_none] at executed; contradiction
    | some middle =>
      have tail : Machine.run (step (unframeProgram (extra+1) source target temporary)) time middle = some finish := by
        simpa only [Machine.run, next, Option.bind_some] using executed
      rw [Machine.run, flagged_step extra source target temporary flag start middle next, Option.bind_some]
      exact ih middle tail
def parserStore (extra : Nat) (source target temporary : Fin (extra+4))
    (store : Fin (extra+4) → List Bool) (input output work : List Bool) : Fin (extra+4) → List Bool :=
  fun r => if r=source then input else if r=target then output else if r=temporary then work else store r
theorem parserStore_initial (extra : Nat) (source target temporary : Fin (extra+4))
    (store : Fin (extra+4) → List Bool) :
    parserStore extra source target temporary store (store source) (store target) (store temporary) = store := by
  funext r
  simp only [parserStore]
  split_ifs with first second third
  · subst r; rfl
  · subst r; rfl
  · subst r; rfl
  · rfl
theorem parserStore_other (extra : Nat) (source target temporary r : Fin (extra+4))
    (rs : r≠source) (rt : r≠target) (rw : r≠temporary)
    (store : Fin (extra+4) → List Bool) (input output work : List Bool) :
    parserStore extra source target temporary store input output work r = store r := by
  simp only [parserStore, if_neg rs, if_neg rt, if_neg rw]
theorem flagged_emit (extra : Nat) (source target temporary flag : Fin (extra+4))
    (store : Fin (extra+4) → List Bool) (result : Bool) :
    Machine.run (step (flaggedProgram extra source target temporary flag)) 1
      ⟨if result then 7 else 9, store⟩ =
      some ⟨10, Function.update store flag (result::store flag)⟩ := by
  cases result <;> rfl
theorem flagged_clear (extra : Nat) (source target temporary flag : Fin (extra+4))
    (store : Fin (extra+4) → List Bool) (work : List Bool) :
    Machine.run (step (flaggedProgram extra source target temporary flag)) (work.length+1)
      ⟨8, Function.update store temporary work⟩ =
      some ⟨9, Function.update store temporary []⟩ := by
  induction work with
  | nil => simp [Machine.run, step, flaggedProgram] <;> try rfl
  | cons bit work ih =>
    rw [List.length_cons, show work.length+1+1=1+(work.length+1) by omega, Machine.run_add]
    have first : Machine.run (step (flaggedProgram extra source target temporary flag)) 1
        ⟨8, Function.update store temporary (bit::work)⟩ =
        some ⟨8, Function.update store temporary work⟩ := by
      cases bit <;> simp [Machine.run, step, flaggedProgram, Function.update_idem] <;> rfl
    rw [first, Option.bind_some]
    exact ih
theorem unframe_malformed_bounded (extra : Nat) (source target temporary : Fin (extra+3))
    (sw : source ≠ temporary) (tw : target ≠ temporary)
    (base : Fin (extra+3) → List Bool) (input output work : List Bool)
    (invalid : Encoding.unframe input = none) :
    ∃ time ≤ 2*input.length+2, ∃ changed, changed.length ≤ input.length+work.length ∧
      Machine.run (step (unframeProgram extra source target temporary)) time
        (unframeConfig extra source target temporary 0 base input output work) =
        some (unframeConfig extra source target temporary 8 base [] output changed) := by
  induction input using Encoding.unframe.induct generalizing work with
  | case1 rest => simp [Encoding.unframe] at invalid
  | case2 bit input ih =>
    have invalidTail : Encoding.unframe input = none := by
      cases parsed : Encoding.unframe input with
      | none => rfl
      | some value => simp [Encoding.unframe, parsed] at invalid
    obtain ⟨time, bounded, changed, size, executed⟩ := ih (bit::work) invalidTail
    refine ⟨3+time, by simp only [List.length_cons]; omega, changed, ?_, ?_⟩
    · simp only [List.length_cons] at *; omega
    · rw [Machine.run_add, unframe_bit extra source target temporary sw tw, Option.bind_some, executed]
  | case3 input nofalse notwo =>
    cases input with
    | nil => exact ⟨1, by simp, work, by simp, unframe_empty_failure _ _ _ _ _ _ _⟩
    | cons bit rest =>
      cases bit with
      | false => exact (nofalse rest rfl).elim
      | true =>
        cases rest with
        | nil => exact ⟨2, by simp, work, by simp, unframe_flag_failure _ _ _ _ _ _ _⟩
        | cons bit rest => exact (notwo bit rest rfl).elim
end Counting.StackMachine.EncodingPrograms
end
section
namespace Counting.StackMachine.EncodingPrograms
def flaggedResult (extra : Nat) (source target temporary flag : Fin (extra+4))
    (store : Fin (extra+4) → List Bool) : Fin (extra+4) → List Bool :=
  match Encoding.unframe (store source) with
  | none => Function.update (parserStore extra source target temporary store [] (store target) []) flag (false::store flag)
  | some (payload,suffix) => Function.update
      (parserStore extra source target temporary store suffix (payload++store target) []) flag (true::store flag)
theorem parserStore_update_work (extra : Nat) (source target temporary : Fin (extra+4))
    (sw : source≠temporary) (tw : target≠temporary)
    (store : Fin (extra+4) → List Bool) (input output old work : List Bool) :
    Function.update (parserStore extra source target temporary store input output old) temporary work =
      parserStore extra source target temporary store input output work := by
  funext r
  by_cases same : r=temporary
  · subst r; simp [parserStore, Ne.symm sw, Ne.symm tw]
  · simp only [Function.update_of_ne same, parserStore]
    split_ifs <;> simp_all
set_option backward.isDefEq.respectTransparency false in
theorem flagged_run (extra : Nat) (source target temporary flag : Fin (extra+4))
    (st : source≠target) (sw : source≠temporary) (tw : target≠temporary)
    (fs : flag≠source) (ft : flag≠target) (fw : flag≠temporary)
    (store : Fin (extra+4) → List Bool) (empty : store temporary=[]) :
    ∃ time ≤ 3*(store source).length+4,
      Machine.run (step (flaggedProgram extra source target temporary flag)) time ⟨0,store⟩ =
        some ⟨10,flaggedResult extra source target temporary flag store⟩ := by
  have start : flaggedEmbed extra source target temporary flag
      (unframeConfig (extra+1) source target temporary 0 store (store source) (store target) []) =
      (⟨0,store⟩ : Config (flaggedProgram extra source target temporary flag)) := by
    apply congrArg (Config.mk _)
    change parserStore extra source target temporary store (store source) (store target) [] = store
    rw [← empty, parserStore_initial]
  cases parsed : Encoding.unframe (store source) with
  | some pair =>
    obtain ⟨payload,suffix⟩ := pair
    have split := Machine.unframe_sound (store source) payload suffix parsed
    have executed := unframe_frames (extra+1) source target temporary st sw tw store payload suffix (store target)
    rw [← split] at executed
    have lifted := flagged_lift_run extra source target temporary flag _ _ _ executed
    rw [start] at lifted
    have flagvalue : parserStore extra source target temporary store suffix (payload++store target) [] flag = store flag :=
      parserStore_other extra source target temporary flag fs ft fw _ _ _ _
    refine ⟨5*payload.length+3, ?_, ?_⟩
    · rw [split, List.length_append, Encoding.frame_length]
      omega
    · rw [show 5*payload.length+3=(5*payload.length+2)+1 by omega, Machine.run_add, lifted, Option.bind_some]
      change Machine.run (step (flaggedProgram extra source target temporary flag)) 1
        ⟨7,parserStore extra source target temporary store suffix (payload++store target) []⟩ = _
      have emit := flagged_emit extra source target temporary flag
        (parserStore extra source target temporary store suffix (payload++store target) []) true
      simpa only [ite_true, flagvalue, flaggedResult, parsed] using emit
  | none =>
    obtain ⟨time,bounded,changed,size,executed⟩ := unframe_malformed_bounded (extra+1) source target temporary sw tw
      store (store source) (store target) [] parsed
    have lifted := flagged_lift_run extra source target temporary flag _ _ _ executed
    rw [start] at lifted
    let clean := parserStore extra source target temporary store [] (store target) []
    have clear := flagged_clear extra source target temporary flag clean changed
    dsimp only [clean] at clear
    rw [parserStore_update_work extra source target temporary sw tw] at clear
    rw [parserStore_update_work extra source target temporary sw tw] at clear
    have flagvalue : clean flag = store flag := parserStore_other extra source target temporary flag fs ft fw _ _ _ _
    refine ⟨time+(changed.length+1)+1, by simp only [List.length_nil, Nat.add_zero] at size; omega, ?_⟩
    rw [Machine.run_add, Machine.run_add, lifted, Option.bind_some]
    change (Machine.run (step (flaggedProgram extra source target temporary flag)) (changed.length+1)
      ⟨8,parserStore extra source target temporary store [] (store target) changed⟩).bind _ = _
    rw [clear, Option.bind_some]
    have emit := flagged_emit extra source target temporary flag clean false
    simpa only [Bool.false_eq_true, if_false, flagvalue, flaggedResult, parsed, clean] using emit
theorem flagged_halted (extra : Nat) (source target temporary flag : Fin (extra+4))
    (store : Fin (extra+4) → List Bool) :
    step (flaggedProgram extra source target temporary flag) ⟨10,store⟩ = none := rfl
theorem flagged_executes (extra : Nat) (source target temporary flag : Fin (extra+4))
    (st : source≠target) (sw : source≠temporary) (tw : target≠temporary)
    (fs : flag≠source) (ft : flag≠target) (fw : flag≠temporary)
    (store : Fin (extra+4) → List Bool) (empty : store temporary=[]) :
    ∃ time ≤ 3*(store source).length+4,
      Routine.Executes (Routine.ofProgram (flaggedProgram extra source target temporary flag)) store time
        (flaggedResult extra source target temporary flag store) := by
  obtain ⟨time,bounded,executed⟩ := flagged_run extra source target temporary flag st sw tw fs ft fw store empty
  exact ⟨time,bounded,⟨_,executed,flagged_halted _ _ _ _ _ _,rfl⟩⟩
theorem flagged_result_flag (extra : Nat) (source target temporary flag : Fin (extra+4))
    (store : Fin (extra+4) → List Bool) :
    flaggedResult extra source target temporary flag store flag =
      (Encoding.unframe (store source)).isSome::store flag := by
  unfold flaggedResult
  cases parsed : Encoding.unframe (store source) with
  | none => simp
  | some pair => obtain ⟨payload,suffix⟩:=pair; simp
theorem flagged_result_scratch (extra : Nat) (source target temporary flag : Fin (extra+4))
    (sw : source≠temporary) (tw : target≠temporary) (fw : flag≠temporary)
    (store : Fin (extra+4) → List Bool) :
    flaggedResult extra source target temporary flag store temporary = [] := by
  unfold flaggedResult
  cases parsed : Encoding.unframe (store source) with
  | none => simp [parserStore, Ne.symm sw, Ne.symm tw, Ne.symm fw]
  | some pair => obtain ⟨payload,suffix⟩:=pair; simp [parserStore, Ne.symm sw, Ne.symm tw, Ne.symm fw]
end Counting.StackMachine.EncodingPrograms
end
section
namespace Counting.StackMachine.EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def unframeSuffix (input : List Bool) : List Bool :=
  ((Encoding.unframe input).map Prod.snd).getD []
theorem unframe_payload_length (input : List Bool) : (unframePayload input).length≤ input.length := by
  cases parsed : Encoding.unframe input with
  | none => simp [unframePayload,parsed]
  | some pair =>
    obtain ⟨payload,suffix⟩:=pair
    have split:=Machine.unframe_sound input payload suffix parsed
    simp only [unframePayload,parsed,Option.map_some,Option.getD_some]
    rw [split,List.length_append,Encoding.frame_length]
    omega
theorem flagged_result_updates (extra : Nat) (source target temporary flag : Fin (extra+4))
    (st : source≠target) (sw : source≠temporary) (tw : target≠temporary)
    (fs : flag≠source) (ft : flag≠target) (fw : flag≠temporary)
    (store : Fin (extra+4) → List Bool) (empty : store temporary=[]) :
    flaggedResult extra source target temporary flag store =
      Function.update
        (Function.update (Function.update store source (unframeSuffix (store source))) target
          (unframePayload (store source)++store target)) flag
        ((Encoding.unframe (store source)).isSome::store flag) := by
  funext r
  by_cases a : r=source
  · subst r
    unfold flaggedResult
    cases parsed : Encoding.unframe (store source) with
    | none => simp [parserStore,unframeSuffix,unframePayload,parsed,st,Ne.symm fs]
    | some pair => obtain ⟨payload,suffix⟩:=pair; simp [parserStore,unframeSuffix,unframePayload,parsed,st,Ne.symm fs]
  · by_cases b : r=target
    · subst r
      unfold flaggedResult
      cases parsed : Encoding.unframe (store source) with
      | none => simp [parserStore,unframeSuffix,unframePayload,parsed,Ne.symm st,Ne.symm ft]
      | some pair => obtain ⟨payload,suffix⟩:=pair; simp [parserStore,unframeSuffix,unframePayload,parsed,Ne.symm st,Ne.symm ft]
    · by_cases c : r=flag
      · subst r
        unfold flaggedResult
        cases parsed : Encoding.unframe (store source) with
        | none => simp
        | some pair => obtain ⟨payload,suffix⟩:=pair; simp
      · by_cases d : r=temporary
        · subst r
          unfold flaggedResult
          cases parsed : Encoding.unframe (store source) with
          | none => simp [parserStore,Ne.symm sw,Ne.symm tw,Ne.symm fw,empty]
          | some pair => obtain ⟨payload,suffix⟩:=pair; simp [parserStore,Ne.symm sw,Ne.symm tw,Ne.symm fw,empty]
        · unfold flaggedResult
          cases parsed : Encoding.unframe (store source) with
          | none => simp [parserStore,a,b,c,d]
          | some pair => obtain ⟨payload,suffix⟩:=pair; simp [parserStore,a,b,c,d]
theorem canonical_executes (extra : Nat) (source target : Fin (extra+2))
    (distinct : source≠target) (store : Fin (extra+2) → List Bool) :
    Routine.Executes (Routine.ofProgram (canonicalProgram extra source target)) store
      ((store source).length+2)
      (Function.update (Function.update store source []) target (canonicalPayload (store source)::store target)) := by
  have start : canonicalConfig extra source target (canonicalControl extra source target true) store (store source) (store target) =
      (⟨0,store⟩ : Config (canonicalProgram extra source target)) := by
    apply congrArg (Config.mk _)
    funext r
    by_cases a : r=source
    · subst r; simp
    · by_cases b : r=target
      · subst r; simp [a]
      · simp [a,b]
  refine ⟨canonicalConfig extra source target 4 store [] (canonicalPayload (store source)::store target),
    ?_,canonical_halted _ _ _ _ _ _,?_⟩
  · rw [←start]
    exact canonical_run extra source target distinct store (store source) (store target) true
  · funext r
    by_cases a : r=source
    · subst r; simp [canonicalConfig,distinct]
    · by_cases b : r=target
      · subst r; simp [canonicalConfig,Ne.symm distinct]
      · simp [canonicalConfig,a,b]
end Counting.StackMachine.EncodingPrograms
end
section
namespace Counting.StackMachine.EncodingPrograms
set_option backward.isDefEq.respectTransparency false
theorem frameResult_updates (extra : Nat) (source target temporary : Fin (extra+3))
    (st : source≠target) (sw : source≠temporary) (tw : target≠temporary)
    (store : Fin (extra+3) → List Bool) (empty : store temporary=[]) :
    frameResult extra source target temporary store =
      Function.update (Function.update store source []) target (Encoding.frame (store source)++store target) := by
  funext r
  by_cases a : r=source
  · subst r; simp [frameResult,st]
  · by_cases b : r=target
    · subst r; simp [frameResult,Ne.symm st]
    · by_cases c : r=temporary
      · subst r; simp [frameResult,Ne.symm sw,Ne.symm tw,empty]
      · simp [frameResult,a,b,c]
theorem frame_executes_updates (extra : Nat) (source target temporary : Fin (extra+3))
    (st : source≠target) (sw : source≠temporary) (tw : target≠temporary)
    (store : Fin (extra+3) → List Bool) (empty : store temporary=[]) :
    Routine.Executes (frameRoutine extra source target temporary) store (5*(store source).length+4)
      (Function.update (Function.update store source []) target (Encoding.frame (store source)++store target)) := by
  rw [← frameResult_updates extra source target temporary st sw tw store empty]
  exact frame_executes extra source target temporary st sw tw store empty
end Counting.StackMachine.EncodingPrograms
end
section
namespace Counting.StackMachine.EncodingPrograms
set_option backward.isDefEq.respectTransparency false
theorem unframe_canonical_executes (extra : Nat) (source target scratch : Fin (extra+3))
    (st : source≠target) (ss : source≠scratch) (ts : target≠scratch)
    (store : Fin (extra+3) → List Bool) (payload suffix : List Bool)
    (input : store source=Encoding.frame payload++suffix) (empty : store scratch=[]) :
    Routine.Executes (Routine.ofProgram (unframeProgram extra source target scratch)) store
      (5*payload.length+2)
      (Function.update (Function.update store source suffix) target (payload++store target)) := by
  have start : unframeConfig extra source target scratch 0 store (Encoding.frame payload++suffix) (store target) []=
      (⟨0,store⟩ : Config (unframeProgram extra source target scratch)) := by
    apply congrArg (Config.mk _)
    change (fun r : Fin (extra+3) => _) = store
    funext r
    by_cases a : r=source
    · subst r; simp only [ite_true,input]
    · by_cases b : r=target
      · subst r; simp only [a,if_false,ite_true]
      · by_cases c : r=scratch
        · subst r; simp only [a,b,if_false,ite_true,empty]
        · simp only [a,b,c,if_false]
  have ran := unframe_frames extra source target scratch st ss ts store payload suffix (store target)
  rw [start] at ran
  refine ⟨unframeConfig extra source target scratch 7 store suffix (payload++store target) [],ran,
    (unframe_halted _ _ _ _ _ _ _ _).1,?_⟩
  dsimp only [unframeConfig]
  funext r
  by_cases a : r=source
  · subst r; simp only [ite_true,Function.update_of_ne st,Function.update_self]
  · by_cases b : r=target
    · subst r; simp only [a,if_false,ite_true,Function.update_self]
    · by_cases c : r=scratch
      · subst r; simp only [a,b,if_false,ite_true,Function.update_of_ne a,Function.update_of_ne b,empty]
      · simp only [a,b,c,if_false,Function.update_of_ne a,Function.update_of_ne b]
end Counting.StackMachine.EncodingPrograms
end
section
namespace Counting.Encoding
def signedValue (negative : Bool) (magnitude : Nat) : Int :=
  if negative then -(magnitude : Int) else (magnitude : Int)
def negative (value : Int) : Bool := decide (value < 0)
@[simp] theorem signedValue_negative_natAbs (value : Int) :
    signedValue (negative value) value.natAbs = value := by
  by_cases below : value < 0
  · simp only [signedValue,negative,decide_eq_true below,ite_true]
    rw [Int.ofNat_natAbs_of_nonpos (le_of_lt below),neg_neg]
  · simp only [signedValue,negative,decide_eq_false below,Bool.false_eq_true,ite_false]
    exact Int.natAbs_of_nonneg (le_of_not_gt below)
def integer : Codec Int := transport (product boolean natural)
  (fun value => (negative value,value.natAbs))
  (fun pair => signedValue pair.1 pair.2) signedValue_negative_natAbs
theorem integer_encode (value : Int) :
    integer.encode value = negative value :: natural.encode value.natAbs := rfl
@[simp] theorem integer_length (value : Int) :
    (integer.encode value).length = 2*value.natAbs.size+2 := by
  rw [integer_encode,List.length_cons,natural_length]
def rational : Codec Rat := transport (product integer natural)
  (fun value => (value.num,value.den))
  (fun pair => mkRat pair.1 pair.2) Rat.mkRat_self
theorem rational_encode (value : Rat) :
    rational.encode value = integer.encode value.num ++ natural.encode value.den := rfl
@[simp] theorem rational_length (value : Rat) :
    (rational.encode value).length = 2*(value.num.natAbs.size+value.den.size)+3 := by
  rw [rational_encode,List.length_append,integer_length,natural_length]
  omega
theorem integer_injective : Function.Injective integer.encode := integer.injective
theorem rational_injective : Function.Injective rational.encode := rational.injective
end Counting.Encoding
end
section
namespace Counting.Encoding
def framed {α : Type} (codec : Codec α) : Codec α where
  encode value := frame (codec.encode value)
  decode input := do
    let (payload,suffix) ← unframe input
    let value ← codec.decodeExact payload
    pure (value,suffix)
  roundtrip value suffix := by
    simp only [unframe_frame,bind,Option.bind_some,
      (codec.decodeExact_iff _ _).mpr rfl,pure]
@[simp] theorem framed_length {α : Type} (codec : Codec α) (value : α) :
    ((framed codec).encode value).length = 2*(codec.encode value).length+1 :=
  frame_length _
def rationalRow : Codec (List Rat) := list (framed rational)
def rationalMatrix : Codec (List (List Rat)) := list (framed rationalRow)
theorem rational_field_length_pos (value : Rat) : 0<(rational.encode value).length := by
  rw [rational_length]
  omega
theorem framed_sequence_length_le {α : Type} (codec : Codec α)
    (positive : ∀ value,0<(codec.encode value).length) (values : List α) :
    (sequence (framed codec) values).length ≤ 3*(sequence codec values).length := by
  induction values with
  | nil => simp [sequence]
  | cons value rest ih =>
    simp only [sequence,List.length_append,framed_length]
    have nonempty := positive value
    omega
theorem rationalRow_length_le (row : List Rat) :
    (rationalRow.encode row).length ≤ 3*((list rational).encode row).length := by
  change (natural.encode row.length++sequence (framed rational) row).length ≤
    3*(natural.encode row.length++sequence rational row).length
  simp only [List.length_append]
  have bounded := framed_sequence_length_le rational rational_field_length_pos row
  omega
theorem rationalRow_roundtrip (row : List Rat) (suffix : List Bool) :
    rationalRow.decode (rationalRow.encode row++suffix) = some (row,suffix) := rationalRow.roundtrip row suffix
theorem rationalRow_injective : Function.Injective rationalRow.encode := rationalRow.injective
end Counting.Encoding
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
open DirectedCounting.VerifiedGaussianAnchorSolver
open DirectedCounting.GaussianGeneratorCompleteness
open scoped Matrix BigOperators
def rowMatrix (width : Nat) (rows : List Equation) :
    Matrix (Fin rows.length) (Fin width) ℚ :=
  fun i j => (rows.get i).1[j.val]?.getD 0
def rowRhs (rows : List Equation) : Fin rows.length → ℚ :=
  fun i => (rows.get i).2
def RowsSatisfied (width : Nat) (rows : List Equation) (x : Fin width → ℚ) : Prop :=
  ∀ row ∈ rows, (∑ i : Fin width, (row.1[i.val]?.getD 0) * x i) = row.2
def RowsSized (width : Nat) (rows : List Equation) : Prop :=
  ∀ row ∈ rows, row.1.size = width
def vectorArray {width : Nat} (x : Fin width → ℚ) : Array ℚ :=
  ((List.finRange width).map x).toArray
def arrayVector (width : Nat) (x : Array ℚ) : Fin width → ℚ :=
  fun i => x[i.val]?.getD 0
theorem arrayVector_vectorArray {width : Nat} (x : Fin width → ℚ) :
    arrayVector width (vectorArray x) = x := by
  funext i
  simp [arrayVector, vectorArray, ← List.ofFn_eq_map]
theorem vectorArray_size {width : Nat} (x : Fin width → ℚ) :
    (vectorArray x).size = width := by simp [vectorArray]
private theorem sum_map_eq_sum_get {α : Type} (rows : List α) (f : α → ℚ) :
    (rows.map f).sum = ∑ i : Fin rows.length, f (rows.get i) := by
  calc
    (rows.map f).sum = (List.ofFn (fun i => f (rows.get i))).sum := by
      change (rows.map f).sum = (List.ofFn (f ∘ rows.get)).sum
      rw [← List.map_ofFn, List.ofFn_get]
    _ = _ := Fin.sum_ofFn _
theorem normalSystem_coeff (width : Nat) (rows : List Equation) :
    (normalSystem width rows).coeff = (rowMatrix width rows)ᵀ * rowMatrix width rows := by
  funext i j
  simp only [normalSystem, Matrix.mul_apply, Matrix.transpose_apply, rowMatrix]
  exact sum_map_eq_sum_get _ _
theorem normalSystem_rhs (width : Nat) (rows : List Equation) :
    (normalSystem width rows).rhs = (rowMatrix width rows)ᵀ *ᵥ rowRhs rows := by
  funext i
  simp only [normalSystem, Matrix.mulVec, dotProduct, Matrix.transpose_apply, rowMatrix, rowRhs]
  exact sum_map_eq_sum_get _ _
theorem rowsSatisfied_iff (width : Nat) (rows : List Equation) (x : Fin width → ℚ) :
    RowsSatisfied width rows x ↔ rowMatrix width rows *ᵥ x = rowRhs rows := by
  constructor
  · intro h
    funext i
    exact h (rows.get i) (List.get_mem rows i)
  · intro h row hrow
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hrow
    subst row
    exact congrFun h i
private theorem rows_check_iff (width : Nat) (rows : List Equation) (x : Fin width → ℚ) :
    (rows.all (fun row =>
      ((List.finRange width).map (fun i => (row.1[i.val]?.getD 0) * x i)).sum == row.2))
      = true ↔ RowsSatisfied width rows x := by
  simp [RowsSatisfied, List.all_eq_true, ← Fin.sum_univ_def]
private theorem sizes_check_iff (width : Nat) (rows : List Equation) :
    (rows.all (fun row => row.1.size == width)) = true ↔ RowsSized width rows := by
  simp [RowsSized, List.all_eq_true]
theorem verifyTranscript_unique {q : Nat} (system : RationalSystem q)
    (ops : List (RationalSystem.RowOp q)) (x y : Fin q → ℚ)
    (accepted : system.verifyTranscript ops = some x)
    (hy : system.Satisfies y) : y = x := by
  unfold RationalSystem.verifyTranscript at accepted
  dsimp only at accepted
  split at accepted
  next hcheck =>
    have hfinal := (system.replay_satisfies_iff ops hcheck.1 y).mpr hy
    unfold RationalSystem.Satisfies at hfinal
    rw [hcheck.2, Matrix.one_mulVec] at hfinal
    exact hfinal.trans (Option.some.inj accepted)
  next => contradiction
theorem gaussian_unique {q : Nat} (system : RationalSystem q)
    (x y : Fin q → ℚ) (accepted : system.solve? = some x)
    (hy : system.Satisfies y) : y = x := by
  let output := RationalSystem.generate system
  change (if output.generatorSucceeded = true then
    system.verifyTranscript output.transcript else none) = some x at accepted
  split at accepted
  next => exact verifyTranscript_unique system output.transcript x y accepted hy
  next => contradiction
theorem normal_satisfies (width : Nat) (rows : List Equation) (x : Fin width → ℚ)
    (hx : RowsSatisfied width rows x) :
    (normalSystem width rows).Satisfies x := by
  unfold RationalSystem.Satisfies
  rw [normalSystem_coeff, normalSystem_rhs, ← Matrix.mulVec_mulVec,
    (rowsSatisfied_iff width rows x).mp hx]
theorem solveLinear_extract (width : Nat) (rows : List Equation) (result : Array ℚ)
    (accepted : solveLinear? width rows = some result) :
    RowsSized width rows ∧ ∃ x : Fin width → ℚ,
      (normalSystem width rows).solve? = some x ∧
      RowsSatisfied width rows x ∧ result = vectorArray x := by
  unfold solveLinear? at accepted
  simp only [Counting.StoredGaussian.solve_eq] at accepted
  split at accepted
  next hbad => contradiction
  next hsize =>
    have hs : RowsSized width rows := (sizes_check_iff width rows).mp (by simpa using hsize)
    cases hsolve : (normalSystem width rows).solve? with
    | none => simp [hsolve] at accepted
    | some x =>
      simp only [hsolve] at accepted
      dsimp only [bind, pure] at accepted
      rw [Option.bind_some] at accepted
      split at accepted
      next hrows =>
        refine ⟨hs, x, rfl, (rows_check_iff width rows x).mp hrows, ?_⟩
        exact (Option.some.inj accepted).symm
      next => contradiction
theorem solveLinear_sound (width : Nat) (rows : List Equation) (result : Array ℚ)
    (accepted : solveLinear? width rows = some result) :
    RowsSized width rows ∧ result.size = width ∧
      RowsSatisfied width rows (arrayVector width result) := by
  obtain ⟨hs, x, _, hx, rfl⟩ := solveLinear_extract width rows result accepted
  exact ⟨hs, vectorArray_size x, by simpa only [arrayVector_vectorArray] using hx⟩
theorem solveLinear_unique (width : Nat) (rows : List Equation) (result : Array ℚ)
    (accepted : solveLinear? width rows = some result)
    (y : Fin width → ℚ) (hy : RowsSatisfied width rows y) :
    y = arrayVector width result := by
  obtain ⟨_, x, hsolve, _, rfl⟩ := solveLinear_extract width rows result accepted
  rw [arrayVector_vectorArray]
  exact gaussian_unique _ x y hsolve (normal_satisfies width rows y hy)
theorem solveLinear_complete (width : Nat) (rows : List Equation)
    (hs : RowsSized width rows) (x : Fin width → ℚ)
    (hx : RowsSatisfied width rows x)
    (hinj : Function.Injective (rowMatrix width rows).mulVec) :
    solveLinear? width rows = some (vectorArray x) := by
  have gramInj : Function.Injective (normalSystem width rows).coeff.mulVec := by
    rw [normalSystem_coeff]
    exact (gram_injective_iff _).mpr hinj
  obtain ⟨y, hy⟩ := generatorCompleteFor_of_coeff_mulVec_injective
    (normalSystem width rows) gramInj
  have equal : x = y := gaussian_unique _ y x hy (normal_satisfies width rows x hx)
  subst y
  have hsize := (sizes_check_iff width rows).mpr hs
  have hrows := (rows_check_iff width rows x).mpr hx
  simp [solveLinear?, hsize, hy, hrows, vectorArray]
theorem rowMatrix_injective_of_unique (width : Nat) (rows : List Equation)
    (x : Fin width → ℚ) (hx : RowsSatisfied width rows x)
    (unique : ∀ y, RowsSatisfied width rows y → y = x) :
    Function.Injective (rowMatrix width rows).mulVec := by
  intro y z hyz
  have hzero : rowMatrix width rows *ᵥ (y-z) = 0 := by
    rw [Matrix.mulVec_sub, hyz, sub_self]
  have hshift : RowsSatisfied width rows (x + (y-z)) := by
    apply (rowsSatisfied_iff width rows _).mpr
    rw [Matrix.mulVec_add, hzero, add_zero]
    exact (rowsSatisfied_iff width rows x).mp hx
  have heq := unique _ hshift
  have hz : y-z = 0 := add_left_cancel (heq.trans (add_zero x).symm)
  exact sub_eq_zero.mp hz
theorem solveLinear_complete_of_unique (width : Nat) (rows : List Equation)
    (hs : RowsSized width rows) (x : Fin width → ℚ)
    (hx : RowsSatisfied width rows x)
    (unique : ∀ y, RowsSatisfied width rows y → y = x) :
    solveLinear? width rows = some (vectorArray x) :=
  solveLinear_complete width rows hs x hx
    (rowMatrix_injective_of_unique width rows x hx unique)
theorem solveLinear_none_iff (width : Nat) (rows : List Equation)
    (hs : RowsSized width rows) :
    solveLinear? width rows = none ↔ ¬ ∃! x, RowsSatisfied width rows x := by
  constructor
  · intro rejected existsUnique
    obtain ⟨x, hx, unique⟩ := existsUnique
    have accepted := solveLinear_complete_of_unique width rows hs x hx unique
    rw [rejected] at accepted
    contradiction
  · intro notUnique
    cases accepted : solveLinear? width rows with
    | none => rfl
    | some result =>
      have correct := solveLinear_sound width rows result accepted
      exact False.elim (notUnique ⟨arrayVector width result, correct.2.2,
        fun y hy => solveLinear_unique width rows result accepted y hy⟩)
private theorem positive_rat_cast (x : ℚ) (hd : x.den = 1) (hp : 0 < x.num) :
    0 < x.num.toNat ∧ (x.num.toNat : ℚ) = x := by
  constructor
  · omega
  · have castInt : (x.num.toNat : ℤ) = x.num := Int.toNat_of_nonneg (by omega)
    have hcast : (x.num.toNat : ℚ) = (x.num : ℚ) := by exact_mod_cast castInt
    exact hcast.trans (Rat.coe_int_num_of_den_eq_one hd)
theorem positiveNaturals_sound (vector : Array ℚ) (result : Array Nat)
    (accepted : positiveNaturals? vector = some result) :
    result.size = vector.size ∧
      ∀ i : Fin vector.size,
        0 < result[i.val]?.getD 0 ∧ ((result[i.val]?.getD 0 : Nat) : ℚ) = vector[i.val] := by
  unfold positiveNaturals? at accepted
  split at accepted
  next hcheck =>
    have hr := (Option.some.inj accepted).symm
    subst result
    refine ⟨by simp, ?_⟩
    intro i
    have hi := (Array.all_eq_true.mp hcheck) i.val i.isLt
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hi
    simpa [Array.getElem?_eq_getElem, i.isLt] using
      positive_rat_cast vector[i.val] hi.1 hi.2
  next => contradiction
theorem positiveNaturals_complete (values : Array Nat)
    (positive : ∀ i : Fin values.size, 0 < values[i.val]) :
    positiveNaturals? (values.map (fun n : Nat => (n : ℚ))) = some values := by
  have check : (values.map (fun n : Nat => (n : ℚ))).all
      (fun x => x.den == 1 && x.num > 0) = true := by
    apply Array.all_eq_true.mpr
    intro i hi
    have hip : i < values.size := by simpa using hi
    simpa [hip] using positive ⟨i, hip⟩
  unfold positiveNaturals?
  rw [if_pos check]
  congr 1
  simp [Array.map_map, Function.comp_def]
theorem positiveNaturals_iff (vector : Array ℚ) (result : Array Nat) :
    positiveNaturals? vector = some result ↔
      result.map (fun n : Nat => (n : ℚ)) = vector ∧
        ∀ i : Fin result.size, 0 < result[i.val] := by
  constructor
  · intro accepted
    obtain ⟨hsize, hcoord⟩ := positiveNaturals_sound vector result accepted
    constructor
    · apply Array.ext
      · simpa using hsize
      · intro i hi hv
        have hir : i < result.size := by simpa using hi
        simpa [hir] using (hcoord ⟨i, hv⟩).2
    · intro i
      have hiv : i.val < vector.size := hsize ▸ i.isLt
      simpa [i.isLt] using (hcoord ⟨i.val, hiv⟩).1
  · rintro ⟨hcast, hp⟩
    rw [← hcast]
    exact positiveNaturals_complete result hp
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine
def Instruction.relocate {registers targets states : Nat}
    (address : Fin registers → Fin targets) :
    Instruction registers states → Instruction targets states
  | .halt => .halt
  | .jump next => .jump next
  | .push register bit next => .push (address register) bit next
  | .pop register empty zero one => .pop (address register) empty zero one
namespace Routine
def relocate {registers targets : Nat} (routine : Routine registers)
    (address : Fin (registers+2) ↪ Fin (targets+2)) : Routine targets :=
  ⟨routine.states, fun control => (routine.code control).relocate address⟩
noncomputable def relocatedStore {registers targets : Nat}
    (address : Fin registers ↪ Fin targets) (base : Fin targets → List Bool)
    (localStore : Fin registers → List Bool) : Fin targets → List Bool :=
  fun target => if member : ∃ source, address source = target then
    localStore member.choose else base target
@[simp] theorem relocatedStore_at {registers targets : Nat}
    (address : Fin registers ↪ Fin targets) (base : Fin targets → List Bool)
    (localStore : Fin registers → List Bool) (source : Fin registers) :
    relocatedStore address base localStore (address source) = localStore source := by
  unfold relocatedStore
  split_ifs with member
  · have equal := address.injective member.choose_spec
    rw [equal]
  · exact False.elim (member ⟨source,rfl⟩)
theorem relocatedStore_outside {registers targets : Nat}
    (address : Fin registers ↪ Fin targets) (base : Fin targets → List Bool)
    (localStore : Fin registers → List Bool) (target : Fin targets)
    (outside : ∀ source, address source ≠ target) :
    relocatedStore address base localStore target = base target := by
  simp [relocatedStore,not_exists.mpr outside]
theorem relocatedStore_original {registers targets : Nat}
    (address : Fin registers ↪ Fin targets) (base : Fin targets → List Bool) :
    relocatedStore address base (base ∘ address) = base := by
  funext target
  by_cases member : ∃ source, address source = target
  · obtain ⟨source,rfl⟩ := member
    simp
  · simp [relocatedStore,member]
theorem relocatedStore_update {registers targets : Nat}
    (address : Fin registers ↪ Fin targets) (base : Fin targets → List Bool)
    (localStore : Fin registers → List Bool) (source : Fin registers) (value : List Bool) :
    relocatedStore address base (Function.update localStore source value) =
      Function.update (relocatedStore address base localStore) (address source) value := by
  funext target
  by_cases member : ∃ index, address index = target
  · obtain ⟨index,rfl⟩ := member
    simp only [relocatedStore_at]
    by_cases same : index = source
    · subst index; simp
    · have different : address index ≠ address source := fun equal => same (address.injective equal)
      simp [Function.update,same,different]
  · have outside : ∀ index, address index ≠ target := not_exists.mp member
    rw [relocatedStore_outside address base _ target outside,
      Function.update_of_ne (outside source).symm,
      relocatedStore_outside address base _ target outside]
noncomputable def relocatedConfig {registers targets : Nat} (routine : Routine registers)
    (address : Fin (registers+2) ↪ Fin (targets+2))
    (base : Fin (targets+2) → List Bool) (config : Config routine.program) :
    Config (relocate routine address).program :=
  ⟨config.control,relocatedStore address base config.store⟩
theorem relocate_step {registers targets : Nat} (routine : Routine registers)
    (address : Fin (registers+2) ↪ Fin (targets+2))
    (base : Fin (targets+2) → List Bool) (config : Config routine.program) :
    step (relocate routine address).program (relocatedConfig routine address base config) =
      (step routine.program config).map (relocatedConfig routine address base) := by
  unfold step
  dsimp only [relocate,program,relocatedConfig]
  cases instruction : routine.code config.control with
  | halt => rfl
  | jump next => rfl
  | push source bit next =>
      simp only [Instruction.relocate,relocatedStore_at,Option.map_some,relocatedConfig,
        relocatedStore_update]
      try rfl
  | pop source empty zero one =>
      simp only [Instruction.relocate,relocatedStore_at]
      cases contents : config.store source with
      | nil => rfl
      | cons bit rest =>
          simp only [Option.map_some,relocatedConfig,relocatedStore_update]
          try rfl
theorem relocate_executes {registers targets : Nat} (routine : Routine registers)
    (address : Fin (registers+2) ↪ Fin (targets+2))
    (store : Fin (targets+2) → List Bool) (transitions : Nat)
    (output : Fin (registers+2) → List Bool)
    (executed : Executes routine (store ∘ address) transitions output) :
    Executes (relocate routine address) store transitions
      (relocatedStore address store output) := by
  obtain ⟨finish,run,halted,values⟩ := executed
  refine ⟨relocatedConfig routine address store finish,?_,?_,?_⟩
  · have simulation := (Machine.run_simulation _ _ _
      (fun config => (relocate_step routine address store config).symm) transitions
      (⟨0,store ∘ address⟩ : Config routine.program)).symm
    rw [run,Option.map_some] at simulation
    simp only [relocatedConfig,relocatedStore_original] at simulation
    exact simulation
  · rw [relocate_step,halted,Option.map_none]
  · change relocatedStore address store finish.store = _
    rw [values]
theorem relocate_computes {registers targets : Nat} (routine : Routine registers)
    (address : Fin (registers+2) ↪ Fin (targets+2))
    (inputAddress : address 0 = 0) (outputAddress : address 1 = 1)
    (function : List Bool → List Bool) (bound : Nat → Nat)
    (computes : ComputesIn routine.program function bound) :
    ComputesIn (relocate routine address).program function bound := by
  intro input
  obtain ⟨time,finish,bounded,⟨ran,halted⟩,result⟩ := computes input
  let base := (initial (relocate routine address).program input).store
  have restricted : base ∘ address = (initial routine.program input).store := by
    funext r
    change (if address r=0 then input else []) = (if r=0 then input else [])
    have equal : address r=0 ↔ r=0 := by rw [← inputAddress]; exact address.injective.eq_iff
    simp only [equal]
  have executed : Executes routine (base ∘ address) time finish.store := by
    rw [restricted]
    exact ⟨finish,ran,halted,rfl⟩
  obtain ⟨output,outputRun,outputHalt,outputStore⟩ := relocate_executes routine address base time finish.store executed
  refine ⟨time,output,bounded,⟨outputRun,outputHalt⟩,?_⟩
  rw [outputStore,← outputAddress,relocatedStore_at,result]
end Routine
end Counting.StackMachine
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Routine
def clearRegisters {registers : Nat} : List (Fin (registers+2)) → Routine registers
  | [] => skip registers
  | register::rest => sequence (clear register) (clearRegisters rest)
def clearedStore {registers : Nat} (selected : List (Fin (registers+2)))
    (store : Store registers) : Store registers :=
  fun register => if register ∈ selected then [] else store register
theorem clearRegisters_executes {registers : Nat} (selected : List (Fin (registers+2)))
    (store : Store registers) (bound : Nat) (bounded : ∀ register, (store register).length ≤ bound) :
    ∃ time ≤ selected.length*(bound+2),
      Executes (clearRegisters selected) store time (clearedStore selected store) := by
  induction selected generalizing store with
  | nil => exact ⟨0,by simp,skip_executes store⟩
  | cons register rest ih =>
      have cleared := clear_executes register store
      have nextBound : ∀ target, ((Function.update store register []) target).length ≤ bound := by
        intro target
        by_cases equal : target = register
        · subst target; simp
        · simpa only [Function.update_of_ne equal] using bounded target
      obtain ⟨time,timeBound,tail⟩ := ih (Function.update store register []) nextBound
      have result : clearedStore rest (Function.update store register []) = clearedStore (register::rest) store := by
        funext target
        by_cases same : target=register <;> by_cases member : target∈rest <;>
          simp [clearedStore,Function.update,same,member]
      rw [result] at tail
      refine ⟨_,?_,cleared.sequence tail⟩
      have headBound := bounded register
      simp only [List.length_cons]
      nlinarith
def workRegisters (registers : Nat) : List (Fin (registers+2)) :=
  (List.finRange (registers+2)).filter (· ≠ 1)
def isolate {registers : Nat} (routine : Routine registers) : Routine registers :=
  sequence routine (clearRegisters (workRegisters registers))
def inputStore (registers : Nat) (input : List Bool) : Store registers :=
  fun register => if register=0 then input else []
def outputStore (registers : Nat) (output : List Bool) : Store registers :=
  fun register => if register=1 then output else []
theorem computed_length_le {registers : Nat} (routine : Routine registers)
    (function : List Bool → List Bool) (bound : Nat → Nat)
    (computes : ComputesIn routine.program function bound) (input : List Bool) :
    (function input).length ≤ input.length+bound input.length := by
  obtain ⟨time,finish,timeBound,⟨ran,_⟩,result⟩ := computes input
  have dataBound := run_dataLength (initial routine.program input) finish time ran
  rw [initial_dataLength] at dataBound
  have outputBound : (finish.store 1).length ≤ finish.dataLength :=
    Finset.single_le_sum (f := fun register => (finish.store register).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ 1)
  rw [result] at outputBound
  omega
theorem isolate_executes {registers : Nat} (routine : Routine registers)
    (function : List Bool → List Bool) (bound : Nat → Nat)
    (computes : ComputesIn routine.program function bound) (input : List Bool) :
    ∃ time ≤ (registers+3)*(bound input.length+input.length+3),
      Executes (isolate routine) (inputStore registers input) time
        (outputStore registers (function input)) := by
  obtain ⟨time,finish,timeBound,⟨ran,halted⟩,result⟩ := computes input
  have dataBound := run_dataLength (initial routine.program input) finish time ran
  rw [initial_dataLength] at dataBound
  have registerBound (register : Fin (registers+2)) : (finish.store register).length ≤ input.length+time := by
    have bounded : (finish.store register).length ≤ finish.dataLength :=
      Finset.single_le_sum (f := fun register => (finish.store register).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ register)
    exact bounded.trans dataBound
  obtain ⟨clearTime,clearBound,cleared⟩ := clearRegisters_executes (workRegisters registers)
    finish.store (input.length+time) registerBound
  have finalStore : clearedStore (workRegisters registers) finish.store = outputStore registers (function input) := by
    funext register
    by_cases output : register=1
    · subst register; simpa [clearedStore,workRegisters,outputStore] using result
    · simp [clearedStore,workRegisters,outputStore,output]
  rw [finalStore] at cleared
  have executed : Executes routine (inputStore registers input) time finish.store :=
    ⟨finish,ran,halted,rfl⟩
  refine ⟨_,?_,executed.sequence cleared⟩
  have selectedLength : (workRegisters registers).length ≤ registers+2 := by
    exact (List.length_filter_le _ _).trans_eq (by simp)
  have boundClear := Nat.mul_le_mul_right (input.length+time+2) selectedLength
  have total := Nat.mul_le_mul_left (registers+3) timeBound
  nlinarith
end Counting.StackMachine.Routine
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Normalize
open Arithmetic
def reversedProgram (extra : Nat) (source target : Fin (extra+2)) : Program where
  extraRegisters := extra
  states := 7
  code control := match control.val with
    | 0 => .push target false 1
    | 1 => .pop source 7 1 2
    | 2 => .push target true 4
    | 3 => .push target false 4
    | 4 => .push target true 5
    | 5 => .pop source 7 3 2
    | _ => .halt
def reversedConfig (extra : Nat) (source target : Fin (extra+2))
    (control : Control (reversedProgram extra source target))
    (base : Fin (extra+2) → List Bool) (input output : List Bool) :
    Config (reversedProgram extra source target) :=
  ⟨control, fun r => if r=source then input else if r=target then output else base r⟩
theorem emit_bit (extra : Nat) (source target : Fin (extra+2)) (distinct : source ≠ target)
    (base : Fin (extra+2) → List Bool) (bit : Bool) (input output : List Bool) :
    Machine.run (step (reversedProgram extra source target)) 3
      (reversedConfig extra source target 5 base (bit::input) output) =
      some (reversedConfig extra source target 5 base input (true::bit::output)) := by
  cases bit <;> simp [Machine.run,step,reversedProgram,reversedConfig,Ne.symm distinct]
  all_goals
    try refine ⟨rfl, ?_⟩
    try funext r
    try by_cases a : r=source
    · subst r; simp [distinct]
    · by_cases b : r=target
      · subst r; simp [Ne.symm distinct]
      · simp [a,b]
theorem emit_end (extra : Nat) (source target : Fin (extra+2))
    (base : Fin (extra+2) → List Bool) (output : List Bool) :
    step (reversedProgram extra source target) (reversedConfig extra source target 5 base [] output) =
      some (reversedConfig extra source target 7 base [] output) := by
  simp [step,reversedProgram,reversedConfig]
  try rfl
theorem emit_run (extra : Nat) (source target : Fin (extra+2)) (distinct : source ≠ target)
    (base : Fin (extra+2) → List Bool) (input output : List Bool) :
    Machine.run (step (reversedProgram extra source target)) (3*input.length+1)
      (reversedConfig extra source target 5 base input output) =
      some (reversedConfig extra source target 7 base [] (frameBody input.reverse++output)) := by
  induction input generalizing output with
  | nil => rw [show 3*([].length)+1=1 by rfl,Machine.run,emit_end,Option.bind_some]; rfl
  | cons bit input ih =>
      rw [List.length_cons,show 3*(input.length+1)+1=3+(3*input.length+1) by omega,
        Machine.run_add,emit_bit extra source target distinct,Option.bind_some,ih,
        List.reverse_cons,frameBody_append]
      simp only [frameBody,List.flatMap_cons,List.flatMap_nil,List.append_assoc,
        List.cons_append,List.nil_append]
theorem strip_zero (extra : Nat) (source target : Fin (extra+2))
    (base : Fin (extra+2) → List Bool) (input output : List Bool) :
    step (reversedProgram extra source target) (reversedConfig extra source target 1 base (false::input) output) =
      some (reversedConfig extra source target 1 base input output) := by
  simp [step,reversedProgram,reversedConfig]
  try refine ⟨rfl, ?_⟩
  try funext r
  try by_cases same : r=source <;> simp [same]
theorem strip_one (extra : Nat) (source target : Fin (extra+2)) (distinct : source ≠ target)
    (base : Fin (extra+2) → List Bool) (input output : List Bool) :
    Machine.run (step (reversedProgram extra source target)) 3
      (reversedConfig extra source target 1 base (true::input) output) =
      some (reversedConfig extra source target 5 base input (true::true::output)) := by
  simp [Machine.run,step,reversedProgram,reversedConfig,Ne.symm distinct]
  try refine ⟨rfl, ?_⟩
  try funext r
  try by_cases a : r=source
  · subst r; simp [distinct]
  · by_cases b : r=target
    · subst r; simp [Ne.symm distinct]
    · simp [a,b]
theorem strip_end (extra : Nat) (source target : Fin (extra+2))
    (base : Fin (extra+2) → List Bool) (output : List Bool) :
    step (reversedProgram extra source target) (reversedConfig extra source target 1 base [] output) =
      some (reversedConfig extra source target 7 base [] output) := by
  simp [step,reversedProgram,reversedConfig]
  try rfl
def stripCost : List Bool → Nat
  | [] => 1
  | false::bits => stripCost bits+1
  | true::bits => 3+(3*bits.length+1)
theorem stripCost_le (bits : List Bool) : stripCost bits ≤ 3*bits.length+1 := by
  induction bits with
  | nil => rfl
  | cons bit bits ih => cases bit <;> simp only [stripCost,List.length_cons] <;> omega
theorem strip_run (extra : Nat) (source target : Fin (extra+2)) (distinct : source ≠ target)
    (base : Fin (extra+2) → List Bool) (input suffix : List Bool) :
    Machine.run (step (reversedProgram extra source target)) (stripCost input)
      (reversedConfig extra source target 1 base input (false::suffix)) =
      some (reversedConfig extra source target 7 base [] (Encoding.frame (normalize input.reverse)++suffix)) := by
  induction input with
  | nil => rw [stripCost,Machine.run,strip_end,Option.bind_some]; rfl
  | cons bit input ih =>
      cases bit with
      | false =>
          rw [stripCost,Machine.run,strip_zero,Option.bind_some,ih,List.reverse_cons,normalize_append_false]
      | true =>
          rw [stripCost,Machine.run_add,strip_one extra source target distinct,Option.bind_some,
            emit_run extra source target distinct,List.reverse_cons,normalize_append_true,
            frame_eq_body,frameBody_append]
          simp only [frameBody,List.flatMap_cons,List.flatMap_nil,List.append_assoc,List.cons_append,List.nil_append]
theorem reversed_run (extra : Nat) (source target : Fin (extra+2)) (distinct : source ≠ target)
    (base : Fin (extra+2) → List Bool) (input suffix : List Bool) :
    Machine.run (step (reversedProgram extra source target)) (stripCost input+1)
      (reversedConfig extra source target 0 base input suffix) =
      some (reversedConfig extra source target 7 base [] (Encoding.frame (normalize input.reverse)++suffix)) := by
  have first : step (reversedProgram extra source target) (reversedConfig extra source target 0 base input suffix) =
      some (reversedConfig extra source target 1 base input (false::suffix)) := by
    simp [step,reversedProgram,reversedConfig,Ne.symm distinct]
    try refine ⟨rfl, ?_⟩
    try funext r
    try by_cases a : r=source
    · subst r; simp [distinct]
    · by_cases b : r=target
      · subst r; simp [Ne.symm distinct]
      · simp [a,b]
  rw [Machine.run,first,Option.bind_some,strip_run extra source target distinct]
theorem reversed_executes (extra : Nat) (source target : Fin (extra+2)) (distinct : source ≠ target)
    (store : Fin (extra+2) → List Bool) :
    Routine.Executes (Routine.ofProgram (reversedProgram extra source target)) store
      (stripCost (store source)+1)
      (Function.update (Function.update store source []) target
        (Encoding.frame (normalize (store source).reverse)++store target)) := by
  have start : reversedConfig extra source target 0 store (store source) (store target) =
      (⟨0,store⟩ : Config (reversedProgram extra source target)) := by
    apply congrArg (Config.mk _)
    funext r
    split_ifs <;> simp_all
  refine ⟨reversedConfig extra source target 7 store []
    (Encoding.frame (normalize (store source).reverse)++store target),?_,rfl,?_⟩
  · rw [← start]
    exact reversed_run extra source target distinct store (store source) (store target)
  · funext r
    dsimp only [reversedConfig]
    split_ifs <;> simp_all [Function.update]
    all_goals (intro equal; exact (distinct equal).elim)
def formatRoutine (extra : Nat) (source target temporary : Fin (extra+3)) : Routine (extra+1) :=
  Routine.sequence
    (Routine.ofProgram (ListPrograms.reverseProgram (extra+1) source temporary))
    (Routine.ofProgram (reversedProgram (extra+1) temporary target))
def formatCost (bits : List Bool) : Nat := (2*bits.length+1)+1+(stripCost bits.reverse+1)
theorem formatCost_le (bits : List Bool) : formatCost bits ≤ 5*bits.length+4 := by
  have bound := stripCost_le bits.reverse
  simp only [List.length_reverse] at bound
  dsimp only [formatCost]
  omega
theorem format_executes (extra : Nat) (source target temporary : Fin (extra+3))
    (st : source ≠ target) (sw : source ≠ temporary) (tw : target ≠ temporary)
    (store : Fin (extra+3) → List Bool) (empty : store temporary = []) :
    Routine.Executes (formatRoutine extra source target temporary) store (formatCost (store source))
      (Function.update (Function.update store source []) target
        (Encoding.natural.encode (Encoding.value (store source))++store target)) := by
  let middle := Function.update (Function.update store source []) temporary (store source).reverse
  have reversed : Routine.Executes
      (Routine.ofProgram (ListPrograms.reverseProgram (extra+1) source temporary)) store
      (2*(store source).length+1) middle := by
    simpa +instances only [ListPrograms.reverseProgram,middle,empty,List.append_nil] using
      Routine.reverse_executes (extra+1) source temporary sw store
  have atSource : middle temporary = (store source).reverse := by simp only [middle,Function.update_self]
  have atTarget : middle target = store target := by
    simp only [middle,Function.update_of_ne tw,Function.update_of_ne (Ne.symm st)]
  have normalized := reversed_executes (extra+1) temporary target (Ne.symm tw) middle
  simp +instances only [reversedProgram] at normalized
  rw [atSource,atTarget,List.reverse_reverse,normalize_eq_bits] at normalized
  change Routine.Executes _ middle (stripCost (store source).reverse+1)
    (Function.update (Function.update middle temporary []) target
      (Encoding.natural.encode (Encoding.value (store source))++store target)) at normalized
  have restored : Function.update middle temporary [] = Function.update store source [] := by
    dsimp only [middle]
    rw [Function.update_idem]
    have unchanged : (Function.update store source []) temporary = [] := by
      rw [Function.update_of_ne (Ne.symm sw),empty]
    calc
      _ = Function.update (Function.update store source []) temporary
          ((Function.update store source []) temporary) :=
        congrArg (Function.update (Function.update store source []) temporary) unchanged.symm
      _ = _ := Function.update_eq_self _ _
  rw [restored] at normalized
  exact reversed.sequence normalized
end Counting.StackMachine.Normalize
end
section
namespace Counting.StackMachine.NaturalCall
open Routine
set_option backward.isDefEq.respectTransparency false
def file (first second output input encoded work temp : List Bool) : Fin 13 → List Bool :=
  ![first,second,output,input,encoded,work,temp,[],[],[],[],[],[]]
def sourceIndex (second : Bool) : Fin 13 := if second then 1 else 0
abbrev prependMagnitude (second : Bool) : Routine 11 := sequence
  (ofProgram (ListPrograms.copyProgram 10 (sourceIndex second) 5 6))
  (Normalize.formatRoutine 10 5 3 6)
abbrev prepare : Routine 11 := sequence (prependMagnitude true) (prependMagnitude false)
def addresses : Fin 10 ↪ Fin 13 := ⟨fun index => ⟨index.val+3,by omega⟩,
  by intro a b equal; apply Fin.ext; have := congrArg (fun index : Fin 13 => index.val) equal; dsimp at this; omega⟩
abbrev decodeOutput : Routine 11 := ofProgram (EncodingPrograms.unframeProgram 10 4 2 5)
abbrev callNatural (routine : Routine 8) : Routine 11 :=
  sequence prepare (sequence (relocate (isolate routine) addresses) decodeOutput)
theorem prepend_executes (chooseSecond : Bool) (first second suffix : List Bool) :
    ∃ time ≤ 10*(if chooseSecond then second else first).length+7,
      Executes (prependMagnitude chooseSecond) (file first second [] suffix [] [] []) time
        (file first second []
          (Encoding.natural.encode (Encoding.value (if chooseSecond then second else first))++suffix) [] [] []) := by
  have sourceWork : sourceIndex chooseSecond ≠ 5 := by cases chooseSecond <;> decide
  have sourceTemp : sourceIndex chooseSecond ≠ 6 := by cases chooseSecond <;> decide
  let operand := if chooseSecond then second else first
  have sourceAt : file first second [] suffix [] [] [] (sourceIndex chooseSecond) = operand := by cases chooseSecond <;> rfl
  have copied := copy_executes 10 (sourceIndex chooseSecond) 5 6 sourceWork sourceTemp (by decide)
    (file first second [] suffix [] [] []) rfl
  change Executes (ofProgram (ListPrograms.copyProgram 10 (sourceIndex chooseSecond) 5 6))
    (file first second [] suffix [] [] []) (5*(file first second [] suffix [] [] [] (sourceIndex chooseSecond)).length+2)
    (Function.update (file first second [] suffix [] [] []) 5
      (file first second [] suffix [] [] [] (sourceIndex chooseSecond)++[])) at copied
  rw [sourceAt] at copied
  have copyStore : Function.update (file first second [] suffix [] [] []) 5 (operand++[]) =
      file first second [] suffix [] operand [] := by
    funext r; fin_cases r <;> simp [file]
  simp +instances only [ListPrograms.copyProgram] at copied
  rw [copyStore] at copied
  have formatted := Normalize.format_executes 10 5 3 6 (by decide) (by decide) (by decide)
    (file first second [] suffix [] operand []) rfl
  change Executes (Normalize.formatRoutine 10 5 3 6) (file first second [] suffix [] operand [])
    (Normalize.formatCost operand)
    (Function.update (Function.update (file first second [] suffix [] operand []) 5 []) 3
      (Encoding.natural.encode (Encoding.value operand)++suffix)) at formatted
  have formatStore : Function.update (Function.update (file first second [] suffix [] operand []) 5 []) 3
      (Encoding.natural.encode (Encoding.value operand)++suffix) =
      file first second [] (Encoding.natural.encode (Encoding.value operand)++suffix) [] [] [] := by
    funext r; fin_cases r <;> rfl
  rw [formatStore] at formatted
  refine ⟨_,?_,copied.sequence formatted⟩
  have bound := Normalize.formatCost_le operand
  change _ ≤ 10*operand.length+7
  omega
def arguments (first second : List Bool) : List Bool :=
  (Encoding.product Encoding.natural Encoding.natural).encode (Encoding.value first,Encoding.value second)
theorem prepare_executes (first second : List Bool) :
    ∃ time ≤ 10*(first.length+second.length)+15,
      Executes prepare (file first second [] [] [] [] []) time
        (file first second [] (arguments first second) [] [] []) := by
  obtain ⟨secondTime,secondBound,secondRan⟩ := prepend_executes true first second []
  obtain ⟨firstTime,firstBound,firstRan⟩ := prepend_executes false first second
    (Encoding.natural.encode (Encoding.value second))
  simp only [ite_true,List.append_nil] at secondRan secondBound
  simp only [Bool.false_eq_true,ite_false] at firstRan firstBound
  exact ⟨_,by omega,secondRan.sequence firstRan⟩
theorem decode_executes (first second : List Bool) (result : Nat) :
    Executes decodeOutput (file first second [] [] (Encoding.natural.encode result) [] [])
      (5*result.bits.length+2) (file first second result.bits [] [] [] []) := by
  let base := file first second [] [] (Encoding.natural.encode result) [] []
  have start : EncodingPrograms.unframeConfig 10 4 2 5 0 base (Encoding.frame result.bits++[]) [] [] =
      (⟨0,base⟩ : Config (EncodingPrograms.unframeProgram 10 4 2 5)) := by
    apply congrArg (Config.mk _)
    change (fun r : Fin 13 => _) = base
    funext r; fin_cases r <;> simp [base,file,Encoding.natural]
  have ran := EncodingPrograms.unframe_frames 10 4 2 5 (by decide) (by decide) (by decide)
    base result.bits [] []
  rw [start] at ran
  refine ⟨EncodingPrograms.unframeConfig 10 4 2 5 7 base [] (result.bits++[]) [],ran,
    (EncodingPrograms.unframe_halted _ _ _ _ _ _ _ _).1,?_⟩
  change (fun r : Fin 13 => _) = _
  funext r; fin_cases r <;> simp [EncodingPrograms.unframeConfig,base,file]
theorem call_executes (routine : Routine 8) (function : List Bool → List Bool)
    (bound : Nat → Nat) (computes : ComputesIn routine.program function bound)
    (operation : Nat → Nat → Nat)
    (correct : ∀ first second, function ((Encoding.product Encoding.natural Encoding.natural).encode (first,second)) =
      Encoding.natural.encode (operation first second)) (first second : List Bool) :
    ∃ time ≤ 30*(bound (arguments first second).length+(arguments first second).length+first.length+second.length+10),
      Executes (callNatural routine) (file first second [] [] [] [] []) time
        (file first second (operation (Encoding.value first) (Encoding.value second)).bits [] [] [] []) := by
  obtain ⟨prepareTime,prepareBound,prepared⟩ := prepare_executes first second
  obtain ⟨callTime,callBound,called⟩ := isolate_executes routine function bound computes (arguments first second)
  have functionResult : function (arguments first second) = Encoding.natural.encode (operation (Encoding.value first) (Encoding.value second)) := correct _ _
  rw [functionResult] at called
  let result := operation (Encoding.value first) (Encoding.value second)
  have restricted : (file first second [] (arguments first second) [] [] []) ∘ addresses =
      inputStore 8 (arguments first second) := by
    funext r; fin_cases r <;> rfl
  have executed := relocate_executes (isolate routine) addresses
    (file first second [] (arguments first second) [] [] []) callTime
    (outputStore 8 (Encoding.natural.encode result)) (by rw [restricted]; exact called)
  have resultingStore : relocatedStore addresses (file first second [] (arguments first second) [] [] [])
      (outputStore 8 (Encoding.natural.encode result)) =
      file first second [] [] (Encoding.natural.encode result) [] [] := by
    funext r
    fin_cases r
    all_goals first
    | apply relocatedStore_outside; intro source; apply Fin.ne_of_val_ne; dsimp [addresses]; omega
    | exact relocatedStore_at addresses _ _ ⟨0,by decide⟩
    | exact relocatedStore_at addresses _ _ ⟨1,by decide⟩
    | exact relocatedStore_at addresses _ _ ⟨2,by decide⟩
    | exact relocatedStore_at addresses _ _ ⟨3,by decide⟩
    | exact relocatedStore_at addresses _ _ ⟨4,by decide⟩
    | exact relocatedStore_at addresses _ _ ⟨5,by decide⟩
    | exact relocatedStore_at addresses _ _ ⟨6,by decide⟩
    | exact relocatedStore_at addresses _ _ ⟨7,by decide⟩
    | exact relocatedStore_at addresses _ _ ⟨8,by decide⟩
    | exact relocatedStore_at addresses _ _ ⟨9,by decide⟩
  rw [resultingStore] at executed
  have decoded := decode_executes first second result
  refine ⟨_,?_,prepared.sequence (executed.sequence decoded)⟩
  have outputBound := computed_length_le routine function bound computes (arguments first second)
  rw [functionResult] at outputBound
  change (Encoding.natural.encode result).length ≤ _ at outputBound
  rw [Encoding.natural_length,← Encoding.bits_length] at outputBound
  omega
end Counting.StackMachine.NaturalCall
end
section
namespace Counting.StackMachine.Binary
def differenceBit (borrow a b : Bool) : Bool := xor (xor a b) borrow
def borrowBit (borrow a b : Bool) : Bool := (!a && (b || borrow)) || (b && borrow)
theorem fullSubtractor (borrow a b : Bool) :
    (if a then 1 else 0) + 2*(if borrowBit borrow a b then 1 else 0) =
      (if b then 1 else 0) + (if borrow then 1 else 0) + (if differenceBit borrow a b then 1 else 0) := by
  cases borrow <;> cases a <;> cases b <;> decide
def subtractBits (borrow : Bool) : List Bool → List Bool → List Bool × Bool
  | [], [] => ([],borrow)
  | a::as, [] =>
      let tail := subtractBits (borrowBit borrow a false) as []
      (differenceBit borrow a false::tail.1,tail.2)
  | [], b::bs =>
      let tail := subtractBits (borrowBit borrow false b) [] bs
      (differenceBit borrow false b::tail.1,tail.2)
  | a::as, b::bs =>
      let tail := subtractBits (borrowBit borrow a b) as bs
      (differenceBit borrow a b::tail.1,tail.2)
theorem subtractBits_length (borrow : Bool) (a b : List Bool) :
    (subtractBits borrow a b).1.length = max a.length b.length := by
  induction a generalizing borrow b with
  | nil =>
      induction b generalizing borrow with
      | nil => simp [subtractBits]
      | cons b bs ih => simp only [subtractBits,List.length_cons,ih,List.length_nil,Nat.zero_max]
  | cons a as ih =>
      cases b with
      | nil => simp only [subtractBits,List.length_cons,ih,List.length_nil,Nat.max_zero]
      | cons b bs =>
          simp only [subtractBits,List.length_cons,ih]
          omega
theorem value_lt_pow_length (bits : List Bool) : Encoding.value bits < 2^bits.length := by
  induction bits with
  | nil => simp [Encoding.value]
  | cons bit bits ih =>
      cases bit <;> simp [Encoding.value,Nat.bit_val,List.length_cons,Nat.pow_succ] <;> omega
theorem subtractBits_value (borrow : Bool) (a b : List Bool) :
    Encoding.value a + 2^(max a.length b.length)*(if (subtractBits borrow a b).2 then 1 else 0) =
      Encoding.value b + (if borrow then 1 else 0) + Encoding.value (subtractBits borrow a b).1 := by
  induction a generalizing borrow b with
  | nil =>
      induction b generalizing borrow with
      | nil => simp [subtractBits,Encoding.value]
      | cons b bs ih =>
          have tail := ih (borrowBit borrow false b)
          simp only [subtractBits,List.length_cons,List.length_nil,Nat.zero_max,Encoding.value,Nat.bit_val,Nat.pow_succ] at tail ⊢
          cases borrow <;> cases b <;> simp [borrowBit,differenceBit] at tail ⊢ <;> split_ifs at tail ⊢ <;> omega
  | cons a as ih =>
      cases b with
      | nil =>
          have tail := ih (borrowBit borrow a false) []
          simp only [subtractBits,List.length_cons,List.length_nil,Nat.max_zero,Encoding.value,Nat.bit_val,Nat.pow_succ] at tail ⊢
          cases borrow <;> cases a <;> simp [borrowBit,differenceBit] at tail ⊢ <;> split_ifs at tail ⊢ <;> omega
      | cons b bs =>
          have tail := ih (borrowBit borrow a b) bs
          have width : max (a::as).length (b::bs).length = max as.length bs.length+1 := by
            simp only [List.length_cons]
            omega
          rw [width,Nat.pow_succ]
          simp only [subtractBits,Encoding.value,Nat.bit_val] at tail ⊢
          cases borrow <;> cases a <;> cases b <;> simp [borrowBit,differenceBit] at tail ⊢ <;> split_ifs at tail ⊢ <;> omega
theorem subtractBits_borrow (borrow : Bool) (a b : List Bool) :
    (subtractBits borrow a b).2 = true ↔
      Encoding.value a < Encoding.value b + (if borrow then 1 else 0) := by
  have equation := subtractBits_value borrow a b
  have smaller := value_lt_pow_length (subtractBits borrow a b).1
  rw [subtractBits_length] at smaller
  constructor
  · intro overflow
    rw [overflow] at equation
    simp only [ite_true,Nat.mul_one] at equation
    omega
  · intro underflow
    cases overflow : (subtractBits borrow a b).2 with
    | true => rfl
    | false =>
        rw [overflow] at equation
        simp only [Bool.false_eq_true,ite_false,Nat.mul_zero,Nat.add_zero] at equation
        omega
theorem subtractBits_of_le (borrow : Bool) (a b : List Bool)
    (ordered : Encoding.value b + (if borrow then 1 else 0) ≤ Encoding.value a) :
    Encoding.value (subtractBits borrow a b).1 =
      Encoding.value a - (Encoding.value b + (if borrow then 1 else 0)) := by
  have noBorrow : (subtractBits borrow a b).2 = false := by
    have spec := subtractBits_borrow borrow a b
    cases outcome : (subtractBits borrow a b).2 <;> simp_all
    omega
  have equation := subtractBits_value borrow a b
  rw [noBorrow] at equation
  simp only [Bool.false_eq_true,ite_false,Nat.mul_zero,Nat.add_zero] at equation
  omega
def saturatedDifference (a b : List Bool) : List Bool :=
  let result := subtractBits false a b
  if result.2 then [] else result.1
theorem saturatedDifference_value (a b : List Bool) :
    Encoding.value (saturatedDifference a b) = Encoding.value a - Encoding.value b := by
  have spec := subtractBits_borrow false a b
  simp only [Bool.false_eq_true,ite_false,Nat.add_zero] at spec
  unfold saturatedDifference
  by_cases underflow : (subtractBits false a b).2 = true
  · rw [if_pos underflow]
    have less := spec.mp underflow
    simp only [Encoding.value]
    omega
  · rw [if_neg underflow]
    have ordered : Encoding.value b + (if false then 1 else 0) ≤ Encoding.value a := by
      simp only [Bool.false_eq_true,ite_false,Nat.add_zero]
      exact Nat.le_of_not_gt (fun less => underflow (spec.mpr less))
    exact subtractBits_of_le false a b ordered
end Counting.StackMachine.Binary
end
section
namespace Counting.StackMachine.Binary
def divisionFlag (bit : Bool) (divisor remainder : List Bool) : Bool :=
  compareBits true divisor (bit::remainder)
def divisionRemainder (bit : Bool) (divisor remainder : List Bool) : List Bool :=
  if divisionFlag bit divisor remainder then (subtractBits false (bit::remainder) divisor).1 else bit::remainder
def divideAcc : List Bool → List Bool → List Bool → List Bool → List Bool × List Bool
  | [], _, remainder, quotient => (quotient,remainder)
  | bit::rest, divisor, remainder, quotient =>
      divideAcc rest divisor (divisionRemainder bit divisor remainder) (divisionFlag bit divisor remainder::quotient)
def divideBits (dividend divisor : List Bool) : List Bool × List Bool :=
  divideAcc dividend.reverse divisor [] []
theorem divisionRemainder_length (bit : Bool) (divisor remainder : List Bool) :
    (divisionRemainder bit divisor remainder).length ≤ max divisor.length (remainder.length+1) := by
  unfold divisionRemainder
  split_ifs
  · rw [subtractBits_length,List.length_cons]
    omega
  · simp only [List.length_cons]
    omega
theorem divideAcc_quotient_length (input divisor remainder quotient : List Bool) :
    (divideAcc input divisor remainder quotient).1.length = input.length+quotient.length := by
  induction input generalizing remainder quotient with
  | nil => simp [divideAcc]
  | cons bit rest ih => rw [divideAcc,ih]; simp only [List.length_cons]; omega
theorem divideAcc_remainder_length (input divisor remainder quotient : List Bool) :
    (divideAcc input divisor remainder quotient).2.length ≤ max divisor.length remainder.length+input.length := by
  induction input generalizing remainder quotient with
  | nil => simp only [divideAcc,List.length_nil,Nat.add_zero]; omega
  | cons bit rest ih =>
      rw [divideAcc]
      have tail := ih (divisionRemainder bit divisor remainder) (divisionFlag bit divisor remainder::quotient)
      have next := divisionRemainder_length bit divisor remainder
      simp only [List.length_cons]
      omega
theorem division_column (bit : Bool) (divisor remainder : List Bool)
    (bounded : Encoding.value remainder < Encoding.value divisor) :
    Encoding.value (divisionRemainder bit divisor remainder) < Encoding.value divisor ∧
      Encoding.value (divisionRemainder bit divisor remainder) + Encoding.value divisor *
          (if divisionFlag bit divisor remainder then 1 else 0) =
        2*Encoding.value remainder+bit.toNat := by
  have compare := compareBits_le divisor (bit::remainder)
  change divisionFlag bit divisor remainder = true ↔ _ at compare
  have grown : Encoding.value (bit::remainder)=2*Encoding.value remainder+bit.toNat := by
    simp only [Encoding.value,Nat.bit_val]
  have small : bit.toNat ≤ 1 := by cases bit <;> decide
  by_cases enough : divisionFlag bit divisor remainder = true
  · have ordered := compare.mp enough
    have difference := subtractBits_of_le false (bit::remainder) divisor (by simpa using ordered)
    simp only [Bool.false_eq_true,ite_false,Nat.add_zero] at difference
    rw [divisionRemainder,if_pos enough,difference]
    simp only [enough,ite_true,Nat.mul_one]
    rw [grown] at ordered ⊢
    omega
  · have smaller : Encoding.value (bit::remainder) < Encoding.value divisor := by
      exact Nat.lt_of_not_ge (fun h => enough (compare.mpr h))
    rw [divisionRemainder,if_neg enough]
    simp only [enough]
    exact ⟨smaller,grown⟩
def bigValue : List Bool → Nat
  | [] => 0
  | bit::rest => bit.toNat*2^rest.length+bigValue rest
theorem bigValue_reverse (input : List Bool) : bigValue input.reverse = Encoding.value input := by
  have appendBit (bits : List Bool) (bit : Bool) : bigValue (bits++[bit])=2*bigValue bits+bit.toNat := by
    induction bits with
    | nil => simp [bigValue]
    | cons first rest ih => simp only [List.cons_append,bigValue,List.length_append,List.length_singleton,Nat.pow_succ,ih]; ring
  induction input with
  | nil => rfl
  | cons bit rest ih => rw [List.reverse_cons,appendBit,ih]; simp only [Encoding.value,Nat.bit_val]
theorem divideAcc_correct (input divisor remainder quotient : List Bool)
    (bounded : Encoding.value remainder < Encoding.value divisor) :
    Encoding.value (divideAcc input divisor remainder quotient).2 < Encoding.value divisor ∧
      Encoding.value divisor * Encoding.value (divideAcc input divisor remainder quotient).1 +
          Encoding.value (divideAcc input divisor remainder quotient).2 =
        2^input.length*(Encoding.value divisor*Encoding.value quotient+Encoding.value remainder)+bigValue input := by
  induction input generalizing remainder quotient with
  | nil => simpa only [divideAcc,List.length_nil,pow_zero,one_mul,bigValue,Nat.add_zero] using
      And.intro bounded (rfl : Encoding.value divisor*Encoding.value quotient+Encoding.value remainder = _)
  | cons bit rest ih =>
      have column := division_column bit divisor remainder bounded
      have tail := ih (divisionRemainder bit divisor remainder) (divisionFlag bit divisor remainder::quotient) column.1
      rw [divideAcc]
      refine ⟨tail.1,?_⟩
      rw [tail.2]
      simp only [Encoding.value,Nat.bit_val,List.length_cons,Nat.pow_succ,bigValue]
      have flagNat : (divisionFlag bit divisor remainder).toNat =
          (if divisionFlag bit divisor remainder then 1 else 0) := by cases divisionFlag bit divisor remainder <;> rfl
      rw [flagNat]
      have scaled := congrArg (fun value : Nat => 2^rest.length*value) column.2
      nlinarith only [scaled]
theorem divideBits_correct (dividend divisor : List Bool) (positive : 0 < Encoding.value divisor) :
    Encoding.value (divideBits dividend divisor).1 = Encoding.value dividend / Encoding.value divisor ∧
      Encoding.value (divideBits dividend divisor).2 = Encoding.value dividend % Encoding.value divisor := by
  have spec := divideAcc_correct dividend.reverse divisor [] [] (by simpa only [Encoding.value] using positive)
  simp only [Encoding.value,Nat.mul_zero,Nat.add_zero,Nat.zero_add,bigValue_reverse] at spec
  change Encoding.value (divideBits dividend divisor).2 < Encoding.value divisor ∧
    Encoding.value divisor*Encoding.value (divideBits dividend divisor).1+
      Encoding.value (divideBits dividend divisor).2=Encoding.value dividend at spec
  constructor
  · exact (Nat.div_eq_of_lt_le (by nlinarith [spec.2]) (by nlinarith [spec.2])).symm
  · rw [← spec.2]
    simp [Nat.add_mod,Nat.mod_eq_of_lt spec.1]
end Counting.StackMachine.Binary
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Binary
def subtractProgram (extra : Nat) (first second output : Fin (extra+3)) : Program where
  extraRegisters := extra+1
  states := 13
  code state := match state.val with
    | 0 => .pop first 2 3 4
    | 1 => .pop first 5 6 7
    | 2 => .pop second 12 8 11
    | 3 => .pop second 8 8 11
    | 4 => .pop second 9 9 8
    | 5 => .pop second 13 11 10
    | 6 => .pop second 11 11 10
    | 7 => .pop second 8 8 11
    | 8 => .push output false 0
    | 9 => .push output true 0
    | 10 => .push output false 1
    | 11 => .push output true 1
    | _ => .halt
def subtractControl (extra : Nat) (first second output : Fin (extra+3)) (borrow : Bool) :
    Control (subtractProgram extra first second output) := if borrow then 1 else 0
def subtractEnd (extra : Nat) (first second output : Fin (extra+3)) (borrow : Bool) :
    Control (subtractProgram extra first second output) := if borrow then 13 else 12
def subtractConfig (extra : Nat) (first second output : Fin (extra+3))
    (state : Control (subtractProgram extra first second output))
    (base : Fin (extra+3) → List Bool) (a b result : List Bool) :
    Config (subtractProgram extra first second output) :=
  ⟨state, fun r => if r=first then a else if r=second then b else if r=output then result else base r⟩
theorem subtract_pair (extra : Nat) (first second output : Fin (extra+3))
    (fs : first ≠ second) (fo : first ≠ output) (so : second ≠ output)
    (base : Fin (extra+3) → List Bool) (borrow a b : Bool) (as bs result : List Bool) :
    Machine.run (step (subtractProgram extra first second output)) 3
      (subtractConfig extra first second output (subtractControl extra first second output borrow) base (a::as) (b::bs) result) =
      some (subtractConfig extra first second output (subtractControl extra first second output (borrowBit borrow a b))
        base as bs (differenceBit borrow a b::result)) := by
  have sf := Ne.symm fs
  have ofirst := Ne.symm fo
  have os := Ne.symm so
  cases borrow <;> cases a <;> cases b <;>
    dsimp [Machine.run, step, subtractProgram, subtractConfig, subtractControl, borrowBit, differenceBit]
  all_goals
    simp_all
    try refine ⟨rfl, ?_⟩
    funext r
    by_cases a : r=first
    · subst r; simp_all
    · by_cases b : r=second
      · subst r; simp_all
      · by_cases c : r=output
        · subst r; simp_all
        · simp_all
theorem subtract_left (extra : Nat) (first second output : Fin (extra+3))
    (fs : first ≠ second) (fo : first ≠ output) (so : second ≠ output)
    (base : Fin (extra+3) → List Bool) (borrow a : Bool) (as result : List Bool) :
    Machine.run (step (subtractProgram extra first second output)) 3
      (subtractConfig extra first second output (subtractControl extra first second output borrow) base (a::as) [] result) =
      some (subtractConfig extra first second output (subtractControl extra first second output (borrowBit borrow a false))
        base as [] (differenceBit borrow a false::result)) := by
  have sf := Ne.symm fs
  have ofirst := Ne.symm fo
  have os := Ne.symm so
  cases borrow <;> cases a <;>
    dsimp [Machine.run, step, subtractProgram, subtractConfig, subtractControl, borrowBit, differenceBit]
  all_goals
    simp_all
    try refine ⟨rfl, ?_⟩
    funext r
    by_cases a : r=first
    · subst r; simp_all
    · by_cases b : r=second
      · subst r; simp_all
      · by_cases c : r=output
        · subst r; simp_all
        · simp_all
theorem subtract_right (extra : Nat) (first second output : Fin (extra+3))
    (fs : first ≠ second) (fo : first ≠ output) (so : second ≠ output)
    (base : Fin (extra+3) → List Bool) (borrow b : Bool) (bs result : List Bool) :
    Machine.run (step (subtractProgram extra first second output)) 3
      (subtractConfig extra first second output (subtractControl extra first second output borrow) base [] (b::bs) result) =
      some (subtractConfig extra first second output (subtractControl extra first second output (borrowBit borrow false b))
        base [] bs (differenceBit borrow false b::result)) := by
  have sf := Ne.symm fs
  have ofirst := Ne.symm fo
  have os := Ne.symm so
  cases borrow <;> cases b <;>
    dsimp [Machine.run, step, subtractProgram, subtractConfig, subtractControl, borrowBit, differenceBit]
  all_goals
    simp_all
    try refine ⟨rfl, ?_⟩
    funext r
    by_cases a : r=first
    · subst r; simp_all
    · by_cases b : r=second
      · subst r; simp_all
      · by_cases c : r=output
        · subst r; simp_all
        · simp_all
theorem subtract_empty (extra : Nat) (first second output : Fin (extra+3))
    (fs : first ≠ second)
    (base : Fin (extra+3) → List Bool) (borrow : Bool) (result : List Bool) :
    Machine.run (step (subtractProgram extra first second output)) 2
      (subtractConfig extra first second output (subtractControl extra first second output borrow) base [] [] result) =
      some (subtractConfig extra first second output (subtractEnd extra first second output borrow) base [] [] result) := by
  cases borrow <;> simp [Machine.run,step,subtractProgram,subtractConfig,subtractControl,subtractEnd,Ne.symm fs] <;> rfl
theorem subtract_run (extra : Nat) (first second output : Fin (extra+3))
    (fs : first ≠ second) (fo : first ≠ output) (so : second ≠ output)
    (base : Fin (extra+3) → List Bool) (borrow : Bool) (a b result : List Bool) :
    Machine.run (step (subtractProgram extra first second output)) (3*max a.length b.length+2)
      (subtractConfig extra first second output (subtractControl extra first second output borrow) base a b result) =
      some (subtractConfig extra first second output (subtractEnd extra first second output (subtractBits borrow a b).2)
        base [] [] ((subtractBits borrow a b).1.reverse++result)) := by
  induction a generalizing borrow b result with
  | nil =>
      induction b generalizing borrow result with
      | nil => simpa only [List.length_nil,Nat.zero_max,Nat.mul_zero,Nat.zero_add,subtractBits,List.reverse_nil,List.nil_append] using
          subtract_empty _ _ _ _ fs base borrow result
      | cons b bs ih =>
          have time : 3*max (([] : List Bool).length) (b::bs).length+2 = 3+(3*max (([] : List Bool).length) bs.length+2) := by simp; omega
          rw [time,Machine.run_add,subtract_right _ _ _ _ fs fo so,Option.bind_some,ih]
          simp only [subtractBits,List.reverse_cons,List.append_assoc,List.singleton_append]
  | cons a as ih =>
      cases b with
      | nil =>
          have time : 3*max (a::as).length (([] : List Bool).length)+2 = 3+(3*max as.length (([] : List Bool).length)+2) := by simp; omega
          rw [time,Machine.run_add,subtract_left _ _ _ _ fs fo so,Option.bind_some,ih]
          simp only [subtractBits,List.reverse_cons,List.append_assoc,List.singleton_append]
      | cons b bs =>
          have time : 3*max (a::as).length (b::bs).length+2 = 3+(3*max as.length bs.length+2) := by
            simp only [List.length_cons]
            omega
          rw [time,Machine.run_add,subtract_pair _ _ _ _ fs fo so,Option.bind_some,ih]
          simp only [subtractBits,List.reverse_cons,List.append_assoc,List.singleton_append]
theorem subtract_halted (extra : Nat) (first second output : Fin (extra+3))
    (base : Fin (extra+3) → List Bool) (borrow : Bool) (a b result : List Bool) :
    step (subtractProgram extra first second output)
      (subtractConfig extra first second output (subtractEnd extra first second output borrow) base a b result) = none := by
  cases borrow <;> rfl
end Counting.StackMachine.Binary
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Routine
open Binary
theorem binary_subtract_executes (extra : Nat) (first second output : Fin (extra+3))
    (fs : first ≠ second) (fo : first ≠ output) (so : second ≠ output)
    (store : Fin (extra+3) → List Bool) :
    Executes (ofProgram (Binary.subtractProgram extra first second output)) store (3*max (store first).length (store second).length+2)
        (Function.update (Function.update (Function.update store first []) second []) output
          ((subtractBits false (store first) (store second)).1.reverse++store output)) := by
  have start : Binary.subtractConfig extra first second output 0 store (store first) (store second) (store output) =
      (⟨0,store⟩ : Config (Binary.subtractProgram extra first second output)) := by
    apply congrArg (Config.mk _)
    funext register
    by_cases a : register=first
    · subst register; simp
    · by_cases b : register=second
      · subst register; simp [a]
      · by_cases c : register=output
        · subst register; simp [a,b]
        · simp [a,b,c]
  have executed := Binary.subtract_run extra first second output fs fo so store false
    (store first) (store second) (store output)
  refine ⟨Binary.subtractConfig extra first second output (Binary.subtractEnd extra first second output (subtractBits false (store first) (store second)).2) store [] []
      ((subtractBits false (store first) (store second)).1.reverse++store output),?_,
    Binary.subtract_halted _ _ _ _ _ _ _ _ _,?_⟩
  · rw [← start]
    exact executed
  · funext register
    dsimp only [Binary.subtractConfig]
    by_cases a : register=first
    · subst register
      simp [Function.update]
      intro equal
      exact False.elim (fo equal)
    · by_cases b : register=second
      · subst register
        simp [Function.update,a]
        intro equal
        exact False.elim (so equal)
      · by_cases c : register=output
        · subst register; simp [Function.update,a,b]
        · simp [Function.update,a,b,c]
end Counting.StackMachine.Routine
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Routine
def forBits {registers : Nat} (counter : Fin (registers+2)) (body : Routine registers)
    (zero one : Control body.program) : Routine registers where
  states := body.states+2
  code control :=
    if control.val = 0 then .pop counter 1 (loopControl body zero) (loopControl body one)
    else if control.val = 1 then .halt
    else match body.code ⟨control.val-2,by have := control.isLt; omega⟩ with
      | .halt => .jump 0
      | instruction => instruction.relabel (loopControl body)
def bitsConfig {registers : Nat} (counter : Fin (registers+2)) (body : Routine registers)
    (zero one : Control body.program) (config : Config body.program) : Config (forBits counter body zero one).program :=
  ⟨loopControl body config.control,config.store⟩
theorem bits_body_code {registers : Nat} (counter : Fin (registers+2)) (body : Routine registers)
    (zero one : Control body.program) (control : Control body.program) :
    (forBits counter body zero one).code (loopControl body control) =
      match body.code control with
      | .halt => .jump 0
      | instruction => instruction.relabel (loopControl body) := by
  have notZero : ¬control.val+2 = 0 := by omega
  have notOne : ¬control.val+2 = 1 := by omega
  simp only [forBits,loopControl,notZero,notOne,if_false,Nat.add_sub_cancel]
  try rfl
theorem bits_step {registers : Nat} (counter : Fin (registers+2)) (body : Routine registers)
    (zero one : Control body.program) (config next : Config body.program)
    (success : step body.program config = some next) :
    step (forBits counter body zero one).program (bitsConfig counter body zero one config) =
      some (bitsConfig counter body zero one next) := by
  unfold step at success ⊢
  dsimp only [bitsConfig,program] at success ⊢
  rw [bits_body_code]
  cases instruction : body.code config.control with
  | halt => simp [instruction] at success
  | jump target =>
      simp only [instruction,Option.some.injEq] at success
      subst next
      rfl
  | push register bit target =>
      simp only [instruction,Option.some.injEq] at success
      subst next
      rfl
  | pop register empty falseTarget trueTarget =>
      cases contents : config.store register with
      | nil =>
          simp only [instruction,contents,Option.some.injEq] at success
          subst next
          simp only [Instruction.relabel,contents]
      | cons bit rest =>
          simp only [instruction,contents,Option.some.injEq] at success
          subst next
          cases bit <;> simp only [Instruction.relabel,contents,ite_true,Bool.false_eq_true,if_false]
theorem bits_halt {registers : Nat} (counter : Fin (registers+2)) (body : Routine registers)
    (zero one : Control body.program) (config : Config body.program) (halted : step body.program config = none) :
    step (forBits counter body zero one).program (bitsConfig counter body zero one config) =
      some ⟨0,config.store⟩ := by
  have stop : body.code config.control = .halt := by
    cases instruction : body.code config.control <;> simp_all [step,program]
    split at halted <;> contradiction
  unfold step
  dsimp only [bitsConfig,program]
  rw [bits_body_code,stop]
theorem bits_run {registers : Nat} (counter : Fin (registers+2)) (body : Routine registers)
    (zero one : Control body.program) (steps : Nat)
    {start finish : Config body.program} (success : Machine.run (step body.program) steps start = some finish) :
    Machine.run (step (forBits counter body zero one).program) steps (bitsConfig counter body zero one start) =
      some (bitsConfig counter body zero one finish) := by
  induction steps generalizing start with
  | zero => have equal := Option.some.inj success; subst finish; rfl
  | succ steps ih =>
      cases next : step body.program start with
      | none => simp only [Machine.run,next,Option.bind_none] at success; contradiction
      | some middle =>
          have tail : Machine.run (step body.program) steps middle = some finish := by
            simpa only [Machine.run,next,Option.bind_some] using success
          rw [Machine.run,bits_step counter body zero one start middle next,Option.bind_some]
          exact ih tail
theorem bits_empty {registers : Nat} (counter : Fin (registers+2)) (body : Routine registers)
    (zero one : Control body.program) (store : Store registers) (empty : store counter = []) :
    Machine.run (step (forBits counter body zero one).program) 1 ⟨0,store⟩ = some ⟨1,store⟩ ∧
      step (forBits counter body zero one).program ⟨1,store⟩ = none := by
  constructor
  · simp [Machine.run,step,program,forBits,empty]
    try rfl
  · simp [step,program,forBits]
theorem bits_iteration {registers : Nat} (counter : Fin (registers+2)) (body : Routine registers)
    (zero one : Control body.program) (store : Store registers) (bit : Bool) (rest : List Bool)
    (contents : store counter = bit::rest) (steps : Nat) (finish : Config body.program)
    (executed : Machine.run (step body.program) steps
      ⟨if bit then one else zero,Function.update store counter rest⟩ = some finish)
    (halted : step body.program finish = none) :
    Machine.run (step (forBits counter body zero one).program) (steps+2) ⟨0,store⟩ = some ⟨0,finish.store⟩ := by
  have first : step (forBits counter body zero one).program
      (⟨0,store⟩ : Config (forBits counter body zero one).program) =
      some (bitsConfig counter body zero one ⟨if bit then one else zero,Function.update store counter rest⟩) := by
    cases bit <;> simp [step,program,forBits,contents,bitsConfig]
  rw [show steps+2 = (steps+1)+1 by omega,Machine.run,first,Option.bind_some,
    Machine.run_add,bits_run counter body zero one steps executed,Option.bind_some]
  rw [Machine.run,bits_halt counter body zero one finish halted,Option.bind_some]
  rfl
end Counting.StackMachine.Routine
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Binary.Division
open Routine
def file (input quotient divisor remainder counter flag left right scratch reversed : List Bool) : Fin 10 → List Bool :=
  fun r => match r.val with
    | 0 => input | 1 => quotient | 2 => divisor | 3 => remainder | 4 => counter
    | 5 => flag | 6 => left | 7 => right | 8 => scratch | _ => reversed
def roles : Fin 6 ↪ Fin 10 where
  toFun := ![2,3,5,6,7,8]
  inj' := by decide
abbrev comparePart : Routine 8 := preservingComparison 4 roles
abbrev copyPart : Routine 8 := ofProgram (ListPrograms.copyProgram 7 2 6 8)
abbrev subtractPart : Routine 8 := ofProgram (subtractProgram 7 3 6 9)
abbrev reversePart : Routine 8 := ofProgram (ListPrograms.reverseProgram 8 9 3)
def emitPart (bit : Bool) : Routine 8 where
  states := 1
  code state := if state = 0 then .push 1 bit 1 else .halt
abbrev differencePart : Routine 8 := sequence copyPart (sequence subtractPart reversePart)
abbrev yesPart : Routine 8 := sequence differencePart (emitPart true)
abbrev noPart : Routine 8 := emitPart false
abbrev choosePart : Routine 8 := EncodingPrograms.branchRoutine 5 yesPart noPart
abbrev corePart : Routine 8 := sequence comparePart choosePart
def shiftPart : Routine 8 where
  states := 2
  code state := match state.val with
    | 0 => .push 3 false 2
    | 1 => .push 3 true 2
    | _ => .halt
abbrev body : Routine 8 := sequence shiftPart corePart
abbrev routine : Routine 8 := forBits 4 body (leftControl shiftPart corePart 0) (leftControl shiftPart corePart 1)
theorem emit_executes (bit : Bool) (input quotient divisor remainder counter : List Bool) :
    Executes (emitPart bit) (file input quotient divisor remainder counter [] [] [] [] []) 1
      (file input (bit::quotient) divisor remainder counter [] [] [] [] []) := by
  refine ⟨⟨1,file input (bit::quotient) divisor remainder counter [] [] [] [] []⟩,?_,rfl,rfl⟩
  apply congrArg some
  apply congrArg (Config.mk _)
  funext r
  fin_cases r <;> rfl
theorem compare_executes (input quotient divisor remainder counter : List Bool) :
    Executes comparePart (file input quotient divisor remainder counter [] [] [] [] [])
      (preservingCompareCost divisor remainder)
      (file input quotient divisor remainder counter [compareBits true divisor remainder] [] [] [] []) := by
  have executed := preservingComparison_executes 4 roles
    (file input quotient divisor remainder counter [] [] [] [] []) rfl rfl rfl
  change Executes comparePart (file input quotient divisor remainder counter [] [] [] [] [])
    (preservingCompareCost divisor remainder)
    (Function.update (file input quotient divisor remainder counter [] [] [] [] []) 5 [compareBits true divisor remainder]) at executed
  have finish : Function.update (file input quotient divisor remainder counter [] [] [] [] []) 5 [compareBits true divisor remainder] =
      file input quotient divisor remainder counter [compareBits true divisor remainder] [] [] [] [] := by
    funext r
    fin_cases r <;> rfl
  rw [finish] at executed
  exact executed
theorem difference_executes (input quotient divisor remainder counter : List Bool) :
    Executes differencePart (file input quotient divisor remainder counter [] [] [] [] [])
      ((5*divisor.length+2)+1+((3*max remainder.length divisor.length+2)+1+(2*max remainder.length divisor.length+1)))
      (file input quotient divisor (subtractBits false remainder divisor).1 counter [] [] [] [] []) := by
  have copied := copy_executes 7 2 6 8 (by decide) (by decide) (by decide)
    (file input quotient divisor remainder counter [] [] [] [] []) rfl
  change Executes copyPart (file input quotient divisor remainder counter [] [] [] [] []) (5*divisor.length+2)
    (Function.update (file input quotient divisor remainder counter [] [] [] [] []) 6 (divisor++[])) at copied
  have copyFinish : Function.update (file input quotient divisor remainder counter [] [] [] [] []) 6 (divisor++[]) =
      file input quotient divisor remainder counter [] divisor [] [] [] := by
    funext r
    fin_cases r <;> simp [file]
  rw [copyFinish] at copied
  have subtracted := binary_subtract_executes 7 3 6 9 (by decide) (by decide) (by decide)
    (file input quotient divisor remainder counter [] divisor [] [] [])
  change Executes subtractPart (file input quotient divisor remainder counter [] divisor [] [] [])
    (3*max remainder.length divisor.length+2)
    (Function.update (Function.update (Function.update (file input quotient divisor remainder counter [] divisor [] [] []) 3 []) 6 []) 9
      ((subtractBits false remainder divisor).1.reverse++[])) at subtracted
  have subFinish : Function.update (Function.update (Function.update (file input quotient divisor remainder counter [] divisor [] [] []) 3 []) 6 []) 9
      ((subtractBits false remainder divisor).1.reverse++[]) =
      file input quotient divisor [] counter [] [] [] [] (subtractBits false remainder divisor).1.reverse := by
    funext r
    fin_cases r <;> simp [file]
  rw [subFinish] at subtracted
  have reversed := reverse_executes 8 9 3 (by decide)
    (file input quotient divisor [] counter [] [] [] [] (subtractBits false remainder divisor).1.reverse)
  change Executes reversePart (file input quotient divisor [] counter [] [] [] [] (subtractBits false remainder divisor).1.reverse)
    (2*(subtractBits false remainder divisor).1.reverse.length+1)
    (Function.update (Function.update (file input quotient divisor [] counter [] [] [] [] (subtractBits false remainder divisor).1.reverse) 9 []) 3
      ((subtractBits false remainder divisor).1.reverse.reverse++[])) at reversed
  have reverseFinish : Function.update (Function.update (file input quotient divisor [] counter [] [] [] [] (subtractBits false remainder divisor).1.reverse) 9 []) 3
      ((subtractBits false remainder divisor).1.reverse.reverse++[]) =
      file input quotient divisor (subtractBits false remainder divisor).1 counter [] [] [] [] [] := by
    funext r
    fin_cases r <;> simp [file]
  rw [reverseFinish,List.length_reverse,subtractBits_length] at reversed
  exact copied.sequence (subtracted.sequence reversed)
theorem core_executes (bit : Bool) (input quotient divisor remainder counter : List Bool) :
    ∃ transitions ≤ 30*(divisor.length+remainder.length+2),
      Executes corePart (file input quotient divisor (bit::remainder) counter [] [] [] [] []) transitions
        (file input (divisionFlag bit divisor remainder::quotient) divisor
          (divisionRemainder bit divisor remainder) counter [] [] [] [] []) := by
  have compared := compare_executes input quotient divisor (bit::remainder) counter
  have cleaned (flag : Bool) : Function.update
      (file input quotient divisor (bit::remainder) counter [flag] [] [] [] []) 5 [] =
      file input quotient divisor (bit::remainder) counter [] [] [] [] [] := by
    funext r
    fin_cases r <;> rfl
  have compareBound := preservingCompareCost_le divisor (bit::remainder)
  by_cases enough : divisionFlag bit divisor remainder = true
  · have difference := difference_executes input quotient divisor (bit::remainder) counter
    have emitted := emit_executes true input quotient divisor (subtractBits false (bit::remainder) divisor).1 counter
    have chosen := EncodingPrograms.branch_executes_true 5 yesPart noPart
      (file input quotient divisor (bit::remainder) counter [true] [] [] [] [])
      (file input (true::quotient) divisor (subtractBits false (bit::remainder) divisor).1 counter [] [] [] [] []) []
      _ rfl (by rw [cleaned]; exact difference.sequence emitted)
    change compareBits true divisor (bit::remainder) = true at enough
    rw [enough] at compared
    refine ⟨_,?_,by simpa only [divisionRemainder,divisionFlag,enough,ite_true] using compared.sequence chosen⟩
    simp only [List.length_cons] at compareBound ⊢
    omega
  · have absent : compareBits true divisor (bit::remainder) = false := by
      change ¬compareBits true divisor (bit::remainder) = true at enough
      exact Bool.eq_false_iff.mpr enough
    have chosen := EncodingPrograms.branch_executes_false 5 yesPart noPart
      (file input quotient divisor (bit::remainder) counter [false] [] [] [] [])
      (file input (false::quotient) divisor (bit::remainder) counter [] [] [] [] []) [] 1 rfl
      (by rw [cleaned]; exact emit_executes false input quotient divisor (bit::remainder) counter)
    rw [absent] at compared
    refine ⟨_,?_,by simpa only [divisionRemainder,divisionFlag,absent,Bool.false_eq_true,ite_false] using compared.sequence chosen⟩
    simp only [List.length_cons] at compareBound
    omega
theorem body_executes (bit : Bool) (input quotient divisor remainder counter : List Bool) :
    ∃ transitions ≤ 32*(divisor.length+remainder.length+2), ∃ finish : Config body.program,
      Machine.run (step body.program) transitions
        ⟨if bit then leftControl shiftPart corePart 1 else leftControl shiftPart corePart 0,
          file input quotient divisor remainder counter [] [] [] [] []⟩ = some finish ∧
      step body.program finish = none ∧
      finish.store = file input (divisionFlag bit divisor remainder::quotient) divisor
        (divisionRemainder bit divisor remainder) counter [] [] [] [] [] := by
  obtain ⟨coreTime,coreBound,finish,executed,halted,stored⟩ := core_executes bit input quotient divisor remainder counter
  have shifted : step shiftPart.program
      (⟨if bit then 1 else 0,file input quotient divisor remainder counter [] [] [] [] []⟩ : Config shiftPart.program) =
      some ⟨2,file input quotient divisor (bit::remainder) counter [] [] [] [] []⟩ := by
    cases bit <;> apply congrArg some <;> apply congrArg (Config.mk _) <;> funext r <;> fin_cases r <;> rfl
  have transfer : Machine.run (step body.program) 2
      (leftConfig shiftPart corePart ⟨if bit then 1 else 0,file input quotient divisor remainder counter [] [] [] [] []⟩) =
      some (rightConfig shiftPart corePart ⟨0,file input quotient divisor (bit::remainder) counter [] [] [] [] []⟩) := by
    rw [Machine.run,left_step shiftPart corePart _ _ shifted,Option.bind_some,Machine.run,
      left_halt shiftPart corePart _ (by rfl),Option.bind_some]
    rfl
  refine ⟨2+coreTime,by omega,rightConfig shiftPart corePart finish,?_,?_,stored⟩
  · have start : (⟨if bit then leftControl shiftPart corePart 1 else leftControl shiftPart corePart 0,
          file input quotient divisor remainder counter [] [] [] [] []⟩ : Config body.program) =
        leftConfig shiftPart corePart ⟨if bit then 1 else 0,file input quotient divisor remainder counter [] [] [] [] []⟩ := by
      cases bit <;> rfl
    rw [start,Machine.run_add,transfer,Option.bind_some,right_run,executed]
    rfl
  · rw [right_step,halted]
    rfl
end Counting.StackMachine.Binary.Division
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Binary.Division
open Routine
def potential (divisor remainder count : Nat) : Nat := divisor+max divisor remainder+count+2
theorem potential_decreases (bit : Bool) (divisor remainder : List Bool) (count : Nat) :
    potential divisor.length (divisionRemainder bit divisor remainder).length count ≤
      potential divisor.length remainder.length (count+1) := by
  have next := divisionRemainder_length bit divisor remainder
  dsimp only [potential]
  omega
theorem divide_executes (input counter divisor remainder quotient : List Bool) :
    ∃ transitions ≤ 34*counter.length*potential divisor.length remainder.length counter.length+1,
      Executes routine (file input quotient divisor remainder counter [] [] [] [] []) transitions
        (file input (divideAcc counter divisor remainder quotient).1 divisor
          (divideAcc counter divisor remainder quotient).2 [] [] [] [] [] []) := by
  induction counter generalizing remainder quotient with
  | nil =>
      obtain ⟨executed,halted⟩ := bits_empty 4 body (leftControl shiftPart corePart 0) (leftControl shiftPart corePart 1)
        (file input quotient divisor remainder [] [] [] [] [] []) rfl
      exact ⟨1,by simp,⟨1,file input quotient divisor remainder [] [] [] [] [] []⟩,executed,halted,rfl⟩
  | cons bit rest ih =>
      obtain ⟨bodyTime,bodyBound,middle,bodyRun,bodyHalt,bodyStore⟩ := body_executes bit input quotient divisor remainder rest
      have consumed : Function.update (file input quotient divisor remainder (bit::rest) [] [] [] [] []) 4 rest =
          file input quotient divisor remainder rest [] [] [] [] [] := by
        funext r
        fin_cases r <;> rfl
      have firstRun := bits_iteration 4 body (leftControl shiftPart corePart 0) (leftControl shiftPart corePart 1)
        (file input quotient divisor remainder (bit::rest) [] [] [] [] []) bit rest rfl bodyTime middle
        (by simpa only [consumed] using bodyRun) bodyHalt
      obtain ⟨tailTime,tailBound,finish,tailRun,tailHalt,tailStore⟩ := ih
        (divisionRemainder bit divisor remainder) (divisionFlag bit divisor remainder::quotient)
      have decreasing := potential_decreases bit divisor remainder rest.length
      have bodyCost : bodyTime+2 ≤ 34*potential divisor.length remainder.length (rest.length+1) := by
        dsimp only [potential]
        omega
      refine ⟨bodyTime+2+tailTime,?_,finish,?_,tailHalt,?_⟩
      · have tail := Nat.mul_le_mul_left (34*rest.length) decreasing
        simp only [List.length_cons]
        nlinarith
      · rw [Machine.run_add,firstRun,Option.bind_some,bodyStore]
        exact tailRun
      · rw [tailStore]
        simp only [divideAcc]
theorem divide_payloads (input dividend divisor : List Bool) :
    ∃ transitions ≤ 34*dividend.length*(2*divisor.length+dividend.length+2)+1,
      Executes routine (file input [] divisor [] dividend.reverse [] [] [] [] []) transitions
        (file input (divideBits dividend divisor).1 divisor (divideBits dividend divisor).2 [] [] [] [] [] []) := by
  simpa only [potential,List.length_nil,List.length_reverse,Nat.max_zero,divideBits,two_mul] using
    divide_executes input dividend.reverse divisor [] []
end Counting.StackMachine.Binary.Division
end
section
namespace Counting.StackMachine.EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def combineFlagsProgram (extra : Nat) (flag : Fin (extra+2)) : Program where
  extraRegisters := extra
  states := 5
  code control := match control.val with
    | 0 => .pop flag 3 1 2
    | 1 => .pop flag 3 3 3
    | 2 => .pop flag 3 3 4
    | 3 => .push flag false 5
    | 4 => .push flag true 5
    | _ => .halt
theorem combineFlags_run (extra : Nat) (flag : Fin (extra+2))
    (store : Fin (extra+2) → List Bool) (first second : Bool) (tail : List Bool) :
    Machine.run (step (combineFlagsProgram extra flag)) 3
      ⟨0,Function.update store flag (second::first::tail)⟩ =
      some ⟨5,Function.update store flag ((first && second)::tail)⟩ := by
  cases first <;> cases second <;>
    dsimp [Machine.run, step, combineFlagsProgram] <;>
    simp [Function.update_idem]
theorem combineFlags_executes (extra : Nat) (flag : Fin (extra+2))
    (store : Fin (extra+2) → List Bool) (first second : Bool) (tail : List Bool)
    (status : store flag = second::first::tail) :
    Routine.Executes (Routine.ofProgram (combineFlagsProgram extra flag)) store 3
      (Function.update store flag ((first && second)::tail)) := by
  have start : Function.update store flag (second::first::tail) = store := by
    rw [←status, Function.update_eq_self]
  refine ⟨⟨5,_⟩,?_,rfl,rfl⟩
  have executed := combineFlags_run extra flag store first second tail
  rw [start] at executed
  exact executed
def pairFirst (extra : Nat) (regs : Fin 5 → Fin (extra+5))
    (store : Fin (extra+5) → List Bool) : Fin (extra+5) → List Bool :=
  flaggedResult (extra+1) (regs 0) (regs 1) (regs 3) (regs 4) store
def pairSecond (extra : Nat) (regs : Fin 5 → Fin (extra+5))
    (store : Fin (extra+5) → List Bool) : Fin (extra+5) → List Bool :=
  flaggedResult (extra+1) (regs 0) (regs 2) (regs 3) (regs 4) (pairFirst extra regs store)
def pairResult (extra : Nat) (regs : Fin 5 → Fin (extra+5))
    (store : Fin (extra+5) → List Bool) : Fin (extra+5) → List Bool :=
  Function.update (pairSecond extra regs store) (regs 4)
    (((Encoding.unframe (store (regs 0))).isSome &&
      (Encoding.unframe (pairFirst extra regs store (regs 0))).isSome)::store (regs 4))
def pairRoutine (extra : Nat) (regs : Fin 5 → Fin (extra+5)) : Routine (extra+3) :=
  Routine.sequence
    (Routine.sequence
      (Routine.ofProgram (flaggedProgram (extra+1) (regs 0) (regs 1) (regs 3) (regs 4)))
      (Routine.ofProgram (flaggedProgram (extra+1) (regs 0) (regs 2) (regs 3) (regs 4))))
    (Routine.ofProgram (combineFlagsProgram (extra+3) (regs 4)))
theorem flagged_result_source_length (extra : Nat) (source target temporary flag : Fin (extra+4))
    (fs : flag≠source) (store : Fin (extra+4) → List Bool) :
    (flaggedResult extra source target temporary flag store source).length ≤ (store source).length := by
  unfold flaggedResult
  cases parsed : Encoding.unframe (store source) with
  | none => simp [parserStore, Ne.symm fs]
  | some pair =>
    obtain ⟨payload,suffix⟩:=pair
    have split := Machine.unframe_sound (store source) payload suffix parsed
    simp only [Function.update_of_ne (Ne.symm fs), parserStore, ite_true]
    rw [split, List.length_append]
    omega
theorem pair_executes (extra : Nat) (regs : Fin 5 → Fin (extra+5))
    (distinct : Function.Injective regs) (store : Fin (extra+5) → List Bool)
    (scratch : store (regs 3)=[]) :
    ∃ time ≤ 6*(store (regs 0)).length+13,
      Routine.Executes (pairRoutine extra regs) store time (pairResult extra regs store) := by
  have ne : ∀ i j : Fin 5, i≠j → regs i≠regs j := fun i j neq same => neq (distinct same)
  obtain ⟨firstTime,firstBound,firstRun⟩ := flagged_executes (extra+1) (regs 0) (regs 1) (regs 3) (regs 4)
    (ne 0 1 (by decide)) (ne 0 3 (by decide)) (ne 1 3 (by decide))
    (ne 4 0 (by decide)) (ne 4 1 (by decide)) (ne 4 3 (by decide)) store scratch
  have firstScratch : pairFirst extra regs store (regs 3)=[] := flagged_result_scratch (extra+1)
    (regs 0) (regs 1) (regs 3) (regs 4) (ne 0 3 (by decide)) (ne 1 3 (by decide)) (ne 4 3 (by decide)) store
  obtain ⟨secondTime,secondBound,secondRun⟩ := flagged_executes (extra+1) (regs 0) (regs 2) (regs 3) (regs 4)
    (ne 0 2 (by decide)) (ne 0 3 (by decide)) (ne 2 3 (by decide))
    (ne 4 0 (by decide)) (ne 4 2 (by decide)) (ne 4 3 (by decide)) (pairFirst extra regs store) firstScratch
  have sourceBound : (pairFirst extra regs store (regs 0)).length ≤ (store (regs 0)).length :=
    flagged_result_source_length (extra+1) (regs 0) (regs 1) (regs 3) (regs 4) (ne 4 0 (by decide)) store
  have status : pairSecond extra regs store (regs 4) =
      (Encoding.unframe (pairFirst extra regs store (regs 0))).isSome::
        (Encoding.unframe (store (regs 0))).isSome::store (regs 4) := by
    rw [pairSecond, flagged_result_flag, pairFirst, flagged_result_flag]
  have combineRun := combineFlags_executes (extra+3) (regs 4) (pairSecond extra regs store)
    (Encoding.unframe (store (regs 0))).isSome
    (Encoding.unframe (pairFirst extra regs store (regs 0))).isSome (store (regs 4)) status
  refine ⟨(firstTime+1+secondTime)+1+3, by omega, ?_⟩
  exact (firstRun.sequence secondRun).sequence combineRun
end Counting.StackMachine.EncodingPrograms
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.EncodingPrograms
structure PairParseResult where
  first : List Bool
  second : List Bool
  suffix : List Bool
  accepted : Bool
  deriving DecidableEq, Repr
def parsePair (input : List Bool) : PairParseResult :=
  match Encoding.unframe input with
  | none => ⟨[],[],[],false⟩
  | some (first,rest) => match Encoding.unframe rest with
    | none => ⟨first,[],[],false⟩
    | some (second,suffix) => ⟨first,second,suffix,true⟩
def pairExpected (extra : Nat) (regs : Fin 5 → Fin (extra+5))
    (store : Fin (extra+5) → List Bool) : Fin (extra+5) → List Bool :=
  let result := parsePair (store (regs 0))
  fun r => if r=regs 0 then result.suffix
    else if r=regs 1 then result.first++store r
    else if r=regs 2 then result.second++store r
    else if r=regs 3 then []
    else if r=regs 4 then result.accepted::store r
    else store r
set_option maxHeartbeats 1000000 in
theorem pair_result_spec (extra : Nat) (regs : Fin 5 → Fin (extra+5))
    (distinct : Function.Injective regs) (store : Fin (extra+5) → List Bool) :
    pairResult extra regs store = pairExpected extra regs store := by
  cases first : Encoding.unframe (store (regs 0)) with
  | none =>
    funext r
    by_cases a : r=regs 0
    · subst r; simp [pairResult,pairFirst,pairSecond,flaggedResult,parserStore,pairExpected,parsePair,first,distinct.eq_iff,Encoding.unframe]
    · by_cases b : r=regs 1
      · subst r; simp [pairResult,pairFirst,pairSecond,flaggedResult,parserStore,pairExpected,parsePair,first,distinct.eq_iff,Encoding.unframe]
      · by_cases c : r=regs 2
        · subst r; simp [pairResult,pairFirst,pairSecond,flaggedResult,parserStore,pairExpected,parsePair,first,distinct.eq_iff,Encoding.unframe]
        · by_cases d : r=regs 3
          · subst r; simp [pairResult,pairFirst,pairSecond,flaggedResult,parserStore,pairExpected,parsePair,first,distinct.eq_iff,Encoding.unframe]
          · by_cases e : r=regs 4
            · subst r; simp [pairResult,pairFirst,pairSecond,flaggedResult,parserStore,pairExpected,parsePair,first,distinct.eq_iff,Encoding.unframe]
            · simp [pairResult,pairFirst,pairSecond,flaggedResult,parserStore,pairExpected,parsePair,first,distinct.eq_iff,Encoding.unframe,a,b,c,d,e]
  | some pair =>
    obtain ⟨payload,rest⟩:=pair
    cases second : Encoding.unframe rest with
    | none =>
      funext r
      by_cases a : r=regs 0
      · subst r; simp [pairResult,pairFirst,pairSecond,flaggedResult,parserStore,pairExpected,parsePair,first,second,distinct.eq_iff]
      · by_cases b : r=regs 1
        · subst r; simp [pairResult,pairFirst,pairSecond,flaggedResult,parserStore,pairExpected,parsePair,first,second,distinct.eq_iff]
        · by_cases c : r=regs 2
          · subst r; simp [pairResult,pairFirst,pairSecond,flaggedResult,parserStore,pairExpected,parsePair,first,second,distinct.eq_iff]
          · by_cases d : r=regs 3
            · subst r; simp [pairResult,pairFirst,pairSecond,flaggedResult,parserStore,pairExpected,parsePair,first,second,distinct.eq_iff]
            · by_cases e : r=regs 4
              · subst r; simp [pairResult,pairFirst,pairSecond,flaggedResult,parserStore,pairExpected,parsePair,first,second,distinct.eq_iff]
              · simp [pairResult,pairFirst,pairSecond,flaggedResult,parserStore,pairExpected,parsePair,first,second,distinct.eq_iff,a,b,c,d,e]
    | some pair =>
      obtain ⟨payload2,suffix⟩:=pair
      funext r
      by_cases a : r=regs 0
      · subst r; simp [pairResult,pairFirst,pairSecond,flaggedResult,parserStore,pairExpected,parsePair,first,second,distinct.eq_iff]
      · by_cases b : r=regs 1
        · subst r; simp [pairResult,pairFirst,pairSecond,flaggedResult,parserStore,pairExpected,parsePair,first,second,distinct.eq_iff]
        · by_cases c : r=regs 2
          · subst r; simp [pairResult,pairFirst,pairSecond,flaggedResult,parserStore,pairExpected,parsePair,first,second,distinct.eq_iff]
          · by_cases d : r=regs 3
            · subst r; simp [pairResult,pairFirst,pairSecond,flaggedResult,parserStore,pairExpected,parsePair,first,second,distinct.eq_iff]
            · by_cases e : r=regs 4
              · subst r; simp [pairResult,pairFirst,pairSecond,flaggedResult,parserStore,pairExpected,parsePair,first,second,distinct.eq_iff]
              · simp [pairResult,pairFirst,pairSecond,flaggedResult,parserStore,pairExpected,parsePair,first,second,distinct.eq_iff,a,b,c,d,e]
def frameCodec : Encoding.Codec (List Bool) where
  encode := Encoding.frame
  decode := Encoding.unframe
  roundtrip := Encoding.unframe_frame
theorem parsePair_codec (input : List Bool) :
    (Encoding.product frameCodec frameCodec).decode input =
      if (parsePair input).accepted then
        some (((parsePair input).first,(parsePair input).second),(parsePair input).suffix)
      else none := by
  unfold Encoding.product
  dsimp only [frameCodec]
  cases first : Encoding.unframe input with
  | none => simp [first,parsePair]
  | some pair =>
    obtain ⟨payload,rest⟩:=pair
    cases second : Encoding.unframe rest <;> simp [first,second,parsePair]
theorem parsePair_frames (first second suffix : List Bool) :
    parsePair (Encoding.frame first++Encoding.frame second++suffix) = ⟨first,second,suffix,true⟩ := by
  simp only [parsePair,List.append_assoc,Encoding.unframe_frame]
theorem parsePair_length_bound (input : List Bool) :
    (parsePair input).first.length+(parsePair input).second.length+
      (parsePair input).suffix.length ≤ input.length := by
  cases first : Encoding.unframe input with
  | none => simp [parsePair,first]
  | some pair =>
    obtain ⟨payload,rest⟩:=pair
    have split := Machine.unframe_sound input payload rest first
    have length : input.length=2*payload.length+1+rest.length := by
      rw [split,List.length_append,Encoding.frame_length]
    cases second : Encoding.unframe rest with
    | none => simp only [parsePair,first,second,List.length_nil,Nat.add_zero]; omega
    | some pair =>
      obtain ⟨payload2,suffix⟩:=pair
      have split2 := Machine.unframe_sound rest payload2 suffix second
      have length2 : rest.length=2*payload2.length+1+suffix.length := by
        rw [split2,List.length_append,Encoding.frame_length]
      simp only [parsePair,first,second]
      omega
theorem pair_executes_spec (extra : Nat) (regs : Fin 5 → Fin (extra+5))
    (distinct : Function.Injective regs) (store : Fin (extra+5) → List Bool)
    (scratch : store (regs 3)=[]) :
    ∃ time ≤ 6*(store (regs 0)).length+13,
      Routine.Executes (pairRoutine extra regs) store time (pairExpected extra regs store) := by
  simpa only [pair_result_spec extra regs distinct store] using pair_executes extra regs distinct store scratch
end Counting.StackMachine.EncodingPrograms
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Binary.Division
open Routine EncodingPrograms
def parseRoles : Fin 5 → Fin 10 := ![0,6,2,8,5]
theorem parseRoles_injective : Function.Injective parseRoles := by decide
abbrev parser : Routine 8 := pairRoutine 5 parseRoles
abbrev reverseInput : Routine 8 := ofProgram (ListPrograms.reverseProgram 8 6 4)
abbrev prepare : Routine 8 := sequence parser (sequence (clear 5) reverseInput)
abbrev parsedDivision : Routine 8 := sequence prepare routine
theorem prepare_executes (input : List Bool) :
    ∃ transitions ≤ 8*input.length+18,
      Executes prepare (file input [] [] [] [] [] [] [] [] []) transitions
        (file (parsePair input).suffix [] (parsePair input).second [] (parsePair input).first.reverse [] [] [] [] []) := by
  let parsed := parsePair input
  obtain ⟨parseTime,parseBound,executed⟩ := pair_executes_spec 5 parseRoles parseRoles_injective
    (file input [] [] [] [] [] [] [] [] []) rfl
  have parsedStore : pairExpected 5 parseRoles (file input [] [] [] [] [] [] [] [] []) =
      file parsed.suffix [] parsed.second [] [] [parsed.accepted] parsed.first [] [] [] := by
    funext r
    fin_cases r <;> simp [pairExpected,parseRoles,file,parsed]
  rw [parsedStore] at executed
  have cleared := clear_executes (registers := 8) 5
    (file parsed.suffix [] parsed.second [] [] [parsed.accepted] parsed.first [] [] [])
  have clearedStore : Function.update (file parsed.suffix [] parsed.second [] [] [parsed.accepted] parsed.first [] [] []) 5 [] =
      file parsed.suffix [] parsed.second [] [] [] parsed.first [] [] [] := by
    funext r
    fin_cases r <;> rfl
  change Executes (clear 5) (file parsed.suffix [] parsed.second [] [] [parsed.accepted] parsed.first [] [] []) 2
    (Function.update (file parsed.suffix [] parsed.second [] [] [parsed.accepted] parsed.first [] [] []) 5 []) at cleared
  rw [clearedStore] at cleared
  have reversed := reverse_executes 8 6 4 (by decide)
    (file parsed.suffix [] parsed.second [] [] [] parsed.first [] [] [])
  change Executes reverseInput (file parsed.suffix [] parsed.second [] [] [] parsed.first [] [] [])
    (2*parsed.first.length+1)
    (Function.update (Function.update (file parsed.suffix [] parsed.second [] [] [] parsed.first [] [] []) 6 []) 4
      (parsed.first.reverse++[])) at reversed
  have reversedStore : Function.update (Function.update (file parsed.suffix [] parsed.second [] [] [] parsed.first [] [] []) 6 []) 4
      (parsed.first.reverse++[]) = file parsed.suffix [] parsed.second [] parsed.first.reverse [] [] [] [] [] := by
    funext r
    fin_cases r <;> simp [file]
  rw [reversedStore] at reversed
  refine ⟨parseTime+1+(2+1+(2*parsed.first.length+1)),?_,executed.sequence (cleared.sequence reversed)⟩
  have lengths := parsePair_length_bound input
  change parsed.first.length+parsed.second.length+parsed.suffix.length ≤ input.length at lengths
  change parseTime ≤ 6*input.length+13 at parseBound
  omega
theorem parsed_division_executes (input : List Bool) :
    ∃ transitions ≤ 120*(input.length+1)^2,
      Executes parsedDivision (file input [] [] [] [] [] [] [] [] []) transitions
        (file (parsePair input).suffix
          (divideBits (parsePair input).first (parsePair input).second).1 (parsePair input).second
          (divideBits (parsePair input).first (parsePair input).second).2 [] [] [] [] [] []) := by
  obtain ⟨prepareTime,prepareBound,prepared⟩ := prepare_executes input
  obtain ⟨divideTime,divideBound,divided⟩ := divide_payloads (parsePair input).suffix (parsePair input).first (parsePair input).second
  refine ⟨prepareTime+1+divideTime,?_,prepared.sequence divided⟩
  have lengths := parsePair_length_bound input
  have aBound : (parsePair input).first.length ≤ input.length := by omega
  have bBound : 2*(parsePair input).second.length+(parsePair input).first.length+2 ≤ 2*input.length+2 := by omega
  have product := Nat.mul_le_mul aBound bBound
  nlinarith
end Counting.StackMachine.Binary.Division
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Binary
open Routine EncodingPrograms
def normalizePayload (extra : Nat) (source frame scratch : Fin (extra+3)) : Routine (extra+1) :=
  sequence (Normalize.formatRoutine extra source frame scratch)
    (ofProgram (unframeProgram extra frame source scratch))
def normalizePayloadCost (bits : List Bool) : Nat :=
  Normalize.formatCost bits+1+(5*(Encoding.value bits).bits.length+2)
theorem normalizePayloadCost_le (bits : List Bool) : normalizePayloadCost bits ≤ 10*bits.length+7 := by
  have first := Normalize.formatCost_le bits
  have second := normalize_length_le bits
  rw [Arithmetic.normalize_eq_bits] at second
  dsimp only [normalizePayloadCost]
  omega
theorem normalizePayload_executes (extra : Nat) (source frame scratch : Fin (extra+3))
    (sf : source ≠ frame) (sw : source ≠ scratch) (fw : frame ≠ scratch)
    (store : Fin (extra+3) → List Bool) (frameEmpty : store frame = []) (scratchEmpty : store scratch = []) :
    Executes (normalizePayload extra source frame scratch) store (normalizePayloadCost (store source))
      (Function.update store source (Encoding.value (store source)).bits) := by
  let bits := (Encoding.value (store source)).bits
  let middle := Function.update (Function.update store source []) frame (Encoding.frame bits)
  have formatted := Normalize.format_executes extra source frame scratch sf sw fw store scratchEmpty
  change Executes (Normalize.formatRoutine extra source frame scratch) store (Normalize.formatCost (store source))
    (Function.update (Function.update store source []) frame (Encoding.frame bits++store frame)) at formatted
  rw [frameEmpty,List.append_nil] at formatted
  have atFrame : middle frame = Encoding.frame bits := by simp only [middle,Function.update_self]
  have atSource : middle source = [] := by simp only [middle,Function.update_of_ne sf,Function.update_self]
  have atScratch : middle scratch = [] := by
    simp only [middle,Function.update_of_ne (Ne.symm fw),Function.update_of_ne (Ne.symm sw),scratchEmpty]
  have start : unframeConfig extra frame source scratch 0 middle (Encoding.frame bits++[]) [] [] =
      (⟨0,middle⟩ : Config (unframeProgram extra frame source scratch)) := by
    apply congrArg (Config.mk _)
    funext r
    by_cases f : r=frame
    · subst r; simp [atFrame]
    · by_cases s : r=source
      · subst r; simp [f,atSource]
      · by_cases w : r=scratch
        · subst r; simp [f,s,atScratch]
        · simp [f,s,w]
  have decoded : Executes (ofProgram (unframeProgram extra frame source scratch)) middle (5*bits.length+2)
      (Function.update store source bits) := by
    refine ⟨unframeConfig extra frame source scratch 7 middle [] bits [],?_,(unframe_halted _ _ _ _ _ _ _ _).1,?_⟩
    · rw [← start]
      have executed := unframe_frames extra frame source scratch (Ne.symm sf) fw sw middle bits [] []
      simp only [List.append_nil] at executed
      simp only [List.append_nil]
      exact executed
    · change (fun r : Fin (extra+3) => if r=frame then [] else if r=source then bits else if r=scratch then [] else middle r) =
        Function.update store source bits
      funext r
      by_cases f : r=frame
      · subst r; simp [Function.update,Ne.symm sf,frameEmpty]
      · by_cases s : r=source
        · subst r; simp [f]
        · by_cases w : r=scratch
          · subst r
            simp only [if_neg f,if_neg s,ite_true,Function.update_of_ne s,scratchEmpty]
          · rw [if_neg f,if_neg s,if_neg w,Function.update_of_ne s]
            dsimp only [middle]
            rw [Function.update_of_ne f,Function.update_of_ne s]
  exact formatted.sequence decoded
end Counting.StackMachine.Binary
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Routine
def move (extra : Nat) (source target scratch : Fin (extra+3)) : Routine (extra+1) :=
  sequence (ofProgram (ListPrograms.copyProgram extra source target scratch)) (clear source)
theorem move_executes (extra : Nat) (source target scratch : Fin (extra+3))
    (st : source ≠ target) (sw : source ≠ scratch) (tw : target ≠ scratch)
    (store : Fin (extra+3) → List Bool) (empty : store scratch = []) :
    Executes (move extra source target scratch) store (6*(store source).length+4)
      (Function.update (Function.update store target (store source++store target)) source []) := by
  have copied := copy_executes extra source target scratch st sw tw store empty
  have cleared := clear_executes (registers := extra+1) source
    (Function.update store target (store source++store target))
  rw [Function.update_of_ne st] at cleared
  have composed := copied.sequence cleared
  simp only [show (5*(store source).length+2)+1+((store source).length+1) =
    6*(store source).length+4 by omega] at composed
  exact composed
end Counting.StackMachine.Routine
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Binary.Gcd
open Routine
abbrev rawDivision : Routine 8 := sequence Division.reverseInput Division.routine
abbrev moveDivisor : Routine 8 := move 7 2 6 8
abbrev normalizeRemainder : Routine 8 := normalizePayload 7 3 7 8
abbrev moveRemainder : Routine 8 := move 7 3 2 8
abbrev reset : Routine 8 := sequence (clear 1) (sequence moveDivisor (sequence normalizeRemainder moveRemainder))
abbrev reduce : Routine 8 := sequence rawDivision reset
def file (counter : List Bool) (first second : Nat) : Fin 10 → List Bool :=
  Division.file counter [] second.bits [] [] [] first.bits [] [] []
theorem raw_executes (counter first second : List Bool) :
    ∃ transitions ≤ 2*first.length+2+(34*first.length*(2*second.length+first.length+2)+1),
      Executes rawDivision (Division.file counter [] second [] [] [] first [] [] []) transitions
        (Division.file counter (divideBits first second).1 second (divideBits first second).2 [] [] [] [] [] []) := by
  have reversed := reverse_executes 8 6 4 (by decide) (Division.file counter [] second [] [] [] first [] [] [])
  change Executes Division.reverseInput (Division.file counter [] second [] [] [] first [] [] []) (2*first.length+1)
    (Function.update (Function.update (Division.file counter [] second [] [] [] first [] [] []) 6 []) 4 (first.reverse++[])) at reversed
  have changed : Function.update (Function.update (Division.file counter [] second [] [] [] first [] [] []) 6 []) 4 (first.reverse++[]) =
      Division.file counter [] second [] first.reverse [] [] [] [] [] := by
    funext r
    fin_cases r <;> simp [Division.file]
  rw [changed] at reversed
  obtain ⟨time,bounded,executed⟩ := Division.divide_payloads counter first second
  exact ⟨(2*first.length+1)+1+time,by omega,reversed.sequence executed⟩
theorem reset_executes (counter quotient divisor remainder : List Bool) :
    ∃ transitions ≤ quotient.length+6*divisor.length+16*remainder.length+19,
      Executes reset (Division.file counter quotient divisor remainder [] [] [] [] [] []) transitions
        (Division.file counter [] (Encoding.value remainder).bits [] [] [] divisor [] [] []) := by
  have cleared := clear_executes (registers := 8) 1 (Division.file counter quotient divisor remainder [] [] [] [] [] [])
  change Executes (clear 1) (Division.file counter quotient divisor remainder [] [] [] [] [] []) (quotient.length+1)
    (Function.update (Division.file counter quotient divisor remainder [] [] [] [] [] []) 1 []) at cleared
  have clearStore : Function.update (Division.file counter quotient divisor remainder [] [] [] [] [] []) 1 [] =
      Division.file counter [] divisor remainder [] [] [] [] [] [] := by
    funext r
    fin_cases r <;> rfl
  rw [clearStore] at cleared
  have moved := move_executes 7 2 6 8 (by decide) (by decide) (by decide)
    (Division.file counter [] divisor remainder [] [] [] [] [] []) rfl
  change Executes moveDivisor (Division.file counter [] divisor remainder [] [] [] [] [] []) (6*divisor.length+4)
    (Function.update (Function.update (Division.file counter [] divisor remainder [] [] [] [] [] []) 6 (divisor++[])) 2 []) at moved
  have moveStore : Function.update (Function.update (Division.file counter [] divisor remainder [] [] [] [] [] []) 6 (divisor++[])) 2 [] =
      Division.file counter [] [] remainder [] [] divisor [] [] [] := by
    funext r
    fin_cases r <;> simp [Division.file]
  rw [moveStore] at moved
  have normalized := normalizePayload_executes 7 3 7 8 (by decide) (by decide) (by decide)
    (Division.file counter [] [] remainder [] [] divisor [] [] []) rfl rfl
  change Executes normalizeRemainder (Division.file counter [] [] remainder [] [] divisor [] [] []) (normalizePayloadCost remainder)
    (Function.update (Division.file counter [] [] remainder [] [] divisor [] [] []) 3 (Encoding.value remainder).bits) at normalized
  have normStore : Function.update (Division.file counter [] [] remainder [] [] divisor [] [] []) 3 (Encoding.value remainder).bits =
      Division.file counter [] [] (Encoding.value remainder).bits [] [] divisor [] [] [] := by
    funext r
    fin_cases r <;> rfl
  rw [normStore] at normalized
  have restored := move_executes 7 3 2 8 (by decide) (by decide) (by decide)
    (Division.file counter [] [] (Encoding.value remainder).bits [] [] divisor [] [] []) rfl
  change Executes moveRemainder (Division.file counter [] [] (Encoding.value remainder).bits [] [] divisor [] [] [])
    (6*(Encoding.value remainder).bits.length+4)
    (Function.update (Function.update (Division.file counter [] [] (Encoding.value remainder).bits [] [] divisor [] [] []) 2
      ((Encoding.value remainder).bits++[])) 3 []) at restored
  have restoreStore : Function.update (Function.update (Division.file counter [] [] (Encoding.value remainder).bits [] [] divisor [] [] []) 2
      ((Encoding.value remainder).bits++[])) 3 [] =
      Division.file counter [] (Encoding.value remainder).bits [] [] [] divisor [] [] [] := by
    funext r
    fin_cases r <;> simp [Division.file]
  rw [restoreStore] at restored
  refine ⟨_,?_,cleared.sequence (moved.sequence (normalized.sequence restored))⟩
  have normalizedBound := normalizePayloadCost_le remainder
  have lengthBound := EncodingPrograms.normalize_length_le remainder
  rw [Arithmetic.normalize_eq_bits] at lengthBound
  omega
theorem reduce_executes (counter : List Bool) (first second : Nat) (positive : 0 < second) :
    ∃ transitions ≤ 200*(first.size+second.size+1)^2,
      Executes reduce (file counter first second) transitions (file counter second (first%second)) := by
  obtain ⟨divideTime,divideBound,divided⟩ := raw_executes counter first.bits second.bits
  obtain ⟨resetTime,resetBound,resetRun⟩ := reset_executes counter (divideBits first.bits second.bits).1
    second.bits (divideBits first.bits second.bits).2
  have correct := divideBits_correct first.bits second.bits (by simpa only [Encoding.value_bits] using positive)
  simp only [Encoding.value_bits] at correct
  rw [correct.2] at resetRun
  refine ⟨divideTime+1+resetTime,?_,divided.sequence resetRun⟩
  have quotientLength : (divideBits first.bits second.bits).1.length = first.size := by
    change (divideAcc first.bits.reverse second.bits [] []).1.length = first.size
    rw [divideAcc_quotient_length,List.length_reverse,List.length_nil,Nat.add_zero,Encoding.bits_length]
  have remainderLength : (divideBits first.bits second.bits).2.length ≤ second.size+first.size := by
    simpa only [divideBits,List.length_reverse,List.length_nil,Nat.max_zero,Encoding.bits_length] using
      divideAcc_remainder_length first.bits.reverse second.bits [] []
  rw [quotientLength,Encoding.bits_length] at resetBound
  simp only [Encoding.bits_length] at divideBound
  nlinarith
end Counting.StackMachine.Binary.Gcd
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Binary.Gcd
open Routine EncodingPrograms
def zeroRoles : Fin 6 ↪ Fin 10 where
  toFun := ![2,3,5,7,8,9]
  inj' := by decide
abbrev zeroTest : Routine 8 := preservingComparison 4 zeroRoles
abbrev body : Routine 8 := sequence zeroTest (branchRoutine 5 (skip 8) reduce)
abbrev routine : Routine 8 := forEach 0 body
theorem body_executes (counter : List Bool) (first second : Nat) :
    ∃ transitions ≤ 250*(first.size+second.size+1)^2,
      Executes body (file counter first second) transitions
        (if second=0 then file counter first second else file counter second (first%second)) := by
  have compared := preservingComparison_executes 4 zeroRoles (file counter first second) rfl rfl rfl
  change Executes zeroTest (file counter first second) (preservingCompareCost second.bits [])
    (Function.update (file counter first second) 5 [compareBits true second.bits []]) at compared
  have cleaned (flag : Bool) : Function.update (Function.update (file counter first second) 5 [flag]) 5 [] =
      file counter first second := by
    rw [Function.update_idem]
    have empty : file counter first second 5 = [] := rfl
    rw [← empty,Function.update_eq_self]
  have cost := preservingCompareCost_le second.bits []
  simp only [Encoding.bits_length,List.length_nil,Nat.add_zero] at cost
  have zeroSpec := compareBits_le second.bits []
  simp only [Encoding.value_bits,Encoding.value,Nat.le_zero] at zeroSpec
  have square : first.size+second.size+1 ≤ (first.size+second.size+1)^2 := by
    simpa only [pow_two] using Nat.le_mul_self (first.size+second.size+1)
  by_cases zero : second=0
  · have flag := zeroSpec.mpr zero
    rw [flag] at compared
    have chosen := branch_executes_true 5 (skip 8) reduce
      (Function.update (file counter first second) 5 [true]) (file counter first second) [] 0
      (by simp) (by rw [cleaned]; exact skip_executes _)
    refine ⟨_,?_,by simpa only [if_pos zero] using compared.sequence chosen⟩
    omega
  · have flag : compareBits true second.bits [] = false :=
      Bool.eq_false_iff.mpr (fun h => zero (zeroSpec.mp h))
    rw [flag] at compared
    obtain ⟨reduceTime,reduceBound,reduced⟩ := reduce_executes counter first second (by omega)
    have chosen := branch_executes_false 5 (skip 8) reduce
      (Function.update (file counter first second) 5 [false]) (file counter second (first%second)) [] reduceTime
      (by simp) (by rw [cleaned]; exact reduced)
    refine ⟨_,?_,by simpa only [if_neg zero] using compared.sequence chosen⟩
    omega
end Counting.StackMachine.Binary.Gcd
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Routine
theorem length_executes (extra : Nat) (source target temporary : Fin (extra+3))
    (st : source ≠ target) (sw : source ≠ temporary) (tw : target ≠ temporary)
    (store : Fin (extra+3) → List Bool) (work : store temporary = []) :
    Executes (ofProgram (Unary.lengthProgram extra source target temporary)) store
      (5*(store source).length+2) (Function.update store target (List.replicate (store source).length true++store target)) := by
  have start : Unary.lengthConfig extra source target temporary 0 store (store source) (store target) [] =
      (⟨0,store⟩ : Config (Unary.lengthProgram extra source target temporary)) := by
    apply congrArg (Config.mk _)
    funext register
    by_cases a : register = source
    · subst register; simp
    · by_cases b : register = target
      · subst register; simp [a]
      · by_cases c : register = temporary
        · subst register; simp [a,b,work]
        · simp [a,b,c]
  refine ⟨Unary.lengthConfig extra source target temporary 8 store (store source) (List.replicate (store source).length true++store target) [],
    ?_,Unary.length_halted _ _ _ _ _ _ _ _,?_⟩
  · rw [← start]
    exact Unary.length_run extra source target temporary st sw tw store (store source) (store target)
  · funext register
    dsimp only [Unary.lengthConfig]
    split_ifs <;> simp_all [Function.update]
    all_goals (intro equal; exact False.elim (st equal))
theorem toBinary_executes (extra : Nat) (counter accumulator scratch : Fin (extra+3))
    (ca : counter ≠ accumulator) (cs : counter ≠ scratch) (as : accumulator ≠ scratch)
    (store : Fin (extra+3) → List Bool) (initial : Nat)
    (binary : store accumulator = initial.bits) (work : store scratch = []) :
    ∃ transitions ≤ 4*(store counter).length*(initial+(store counter).length+1)+1,
      Executes (ofProgram (Unary.toBinaryProgram extra counter accumulator scratch)) store transitions
        (Function.update (Function.update store counter []) accumulator
          (initial+(store counter).length).bits) := by
  have start : Unary.binaryConfig extra counter accumulator scratch 0 store (store counter) initial.bits [] =
      (⟨0,store⟩ : Config (Unary.toBinaryProgram extra counter accumulator scratch)) := by
    apply congrArg (Config.mk _)
    funext register
    by_cases a : register=counter
    · subst register; simp
    · by_cases b : register=accumulator
      · subst register; simp [a,binary]
      · by_cases c : register=scratch
        · subst register; simp [a,b,work]
        · simp [a,b,c]
  obtain ⟨transitions,bounded,executed⟩ := Unary.toBinary_run extra counter accumulator scratch ca cs as
    store (store counter) initial
  refine ⟨transitions,bounded,Unary.binaryConfig extra counter accumulator scratch 6 store []
    (initial+(store counter).length).bits [],?_,Unary.toBinary_halted _ _ _ _ _ _ _ _,?_⟩
  · rw [← start]
    exact executed
  · funext register
    dsimp only [Unary.binaryConfig]
    split_ifs <;> simp_all [Function.update]
    all_goals (intro equal; exact False.elim (ca equal))
end Counting.StackMachine.Routine
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Binary.Gcd
open Routine EncodingPrograms
abbrev normalizeFirst : Routine 8 := normalizePayload 7 6 7 8
abbrev normalizeSecond : Routine 8 := normalizePayload 7 2 7 8
abbrev countLength : Routine 8 := ofProgram (Unary.lengthProgram 7 2 0 8)
abbrev countTwice : Routine 8 := sequence countLength (sequence countLength (pushBit 0 true))
abbrev initialization : Routine 8 := sequence Division.parser
  (sequence (clear 5) (sequence (clear 0) (sequence normalizeFirst (sequence normalizeSecond countTwice))))
theorem count_executes (first second : Nat) :
    Executes countTwice (file [] first second) (10*second.size+7)
      (file (List.replicate (2*second.size+1) true) first second) := by
  have count (counter : List Bool) : Executes countLength (file counter first second) (5*second.size+2)
      (file (List.replicate second.size true++counter) first second) := by
    have counted := length_executes 7 2 0 8 (by decide) (by decide) (by decide) (file counter first second) rfl
    change Executes countLength (file counter first second) (5*second.bits.length+2)
      (Function.update (file counter first second) 0 (List.replicate second.bits.length true++counter)) at counted
    rw [Encoding.bits_length] at counted
    have changed : Function.update (file counter first second) 0 (List.replicate second.size true++counter) =
        file (List.replicate second.size true++counter) first second := by
      funext r
      fin_cases r <;> rfl
    rw [changed] at counted
    exact counted
  have firstRun := count []
  simp only [List.append_nil] at firstRun
  have secondRun := count (List.replicate second.size true)
  have pushed := pushBit_executes (registers := 8) 0 true
    (file (List.replicate second.size true++List.replicate second.size true) first second)
  have result : Function.update (file (List.replicate second.size true++List.replicate second.size true) first second) 0
      (true::(file (List.replicate second.size true++List.replicate second.size true) first second) 0) =
      file (List.replicate (2*second.size+1) true) first second := by
    funext r
    fin_cases r <;> simp [file,Division.file,List.replicate_succ,two_mul]
  rw [result] at pushed
  have composed := firstRun.sequence (secondRun.sequence pushed)
  simpa only [show (5*second.size+2)+1+((5*second.size+2)+1+1)=10*second.size+7 by omega] using composed
theorem initialize_executes (input : List Bool) :
    ∃ transitions ≤ 50*(input.length+1),
      Executes initialization (Division.file input [] [] [] [] [] [] [] [] []) transitions
        (file (List.replicate (2*(Encoding.value (parsePair input).second).size+1) true)
          (Encoding.value (parsePair input).first) (Encoding.value (parsePair input).second)) := by
  let parsed := parsePair input
  obtain ⟨parseTime,parseBound,parsedRun⟩ := pair_executes_spec 5 Division.parseRoles Division.parseRoles_injective
    (Division.file input [] [] [] [] [] [] [] [] []) rfl
  have parsedStore : pairExpected 5 Division.parseRoles (Division.file input [] [] [] [] [] [] [] [] []) =
      Division.file parsed.suffix [] parsed.second [] [] [parsed.accepted] parsed.first [] [] [] := by
    funext r
    fin_cases r <;> simp [pairExpected,Division.parseRoles,Division.file,parsed]
  rw [parsedStore] at parsedRun
  have clearedFlag := clear_executes (registers := 8) 5
    (Division.file parsed.suffix [] parsed.second [] [] [parsed.accepted] parsed.first [] [] [])
  change Executes (clear 5) (Division.file parsed.suffix [] parsed.second [] [] [parsed.accepted] parsed.first [] [] []) 2
    (Function.update (Division.file parsed.suffix [] parsed.second [] [] [parsed.accepted] parsed.first [] [] []) 5 []) at clearedFlag
  have noFlag : Function.update (Division.file parsed.suffix [] parsed.second [] [] [parsed.accepted] parsed.first [] [] []) 5 [] =
      Division.file parsed.suffix [] parsed.second [] [] [] parsed.first [] [] [] := by
    funext r
    fin_cases r <;> rfl
  rw [noFlag] at clearedFlag
  have clearedInput := clear_executes (registers := 8) 0
    (Division.file parsed.suffix [] parsed.second [] [] [] parsed.first [] [] [])
  change Executes (clear 0) (Division.file parsed.suffix [] parsed.second [] [] [] parsed.first [] [] []) (parsed.suffix.length+1)
    (Function.update (Division.file parsed.suffix [] parsed.second [] [] [] parsed.first [] [] []) 0 []) at clearedInput
  have noInput : Function.update (Division.file parsed.suffix [] parsed.second [] [] [] parsed.first [] [] []) 0 [] =
      Division.file [] [] parsed.second [] [] [] parsed.first [] [] [] := by
    funext r
    fin_cases r <;> rfl
  rw [noInput] at clearedInput
  have firstRun := normalizePayload_executes 7 6 7 8 (by decide) (by decide) (by decide)
    (Division.file [] [] parsed.second [] [] [] parsed.first [] [] []) rfl rfl
  change Executes normalizeFirst (Division.file [] [] parsed.second [] [] [] parsed.first [] [] [])
    (normalizePayloadCost parsed.first)
    (Function.update (Division.file [] [] parsed.second [] [] [] parsed.first [] [] []) 6 (Encoding.value parsed.first).bits) at firstRun
  have firstStore : Function.update (Division.file [] [] parsed.second [] [] [] parsed.first [] [] []) 6 (Encoding.value parsed.first).bits =
      Division.file [] [] parsed.second [] [] [] (Encoding.value parsed.first).bits [] [] [] := by
    funext r
    fin_cases r <;> rfl
  rw [firstStore] at firstRun
  have secondRun := normalizePayload_executes 7 2 7 8 (by decide) (by decide) (by decide)
    (Division.file [] [] parsed.second [] [] [] (Encoding.value parsed.first).bits [] [] []) rfl rfl
  change Executes normalizeSecond (Division.file [] [] parsed.second [] [] [] (Encoding.value parsed.first).bits [] [] [])
    (normalizePayloadCost parsed.second)
    (Function.update (Division.file [] [] parsed.second [] [] [] (Encoding.value parsed.first).bits [] [] []) 2 (Encoding.value parsed.second).bits) at secondRun
  have secondStore : Function.update (Division.file [] [] parsed.second [] [] [] (Encoding.value parsed.first).bits [] [] []) 2 (Encoding.value parsed.second).bits =
      file [] (Encoding.value parsed.first) (Encoding.value parsed.second) := by
    funext r
    fin_cases r <;> rfl
  rw [secondStore] at secondRun
  have counted := count_executes (Encoding.value parsed.first) (Encoding.value parsed.second)
  refine ⟨_,?_,parsedRun.sequence (clearedFlag.sequence (clearedInput.sequence (firstRun.sequence (secondRun.sequence counted))))⟩
  have firstBound := normalizePayloadCost_le parsed.first
  have secondBound := normalizePayloadCost_le parsed.second
  have sizeBound := normalize_length_le parsed.second
  rw [Arithmetic.normalize_eq_bits,Encoding.bits_length] at sizeBound
  have lengths := parsePair_length_bound input
  change parsed.first.length+parsed.second.length+parsed.suffix.length ≤ input.length at lengths
  change parseTime ≤ 6*input.length+13 at parseBound
  omega
end Counting.StackMachine.Binary.Gcd
end
section
namespace Counting.StackMachine.Binary
def euclidIter : Nat → Nat → Nat → Nat × Nat
  | 0, a, b => (a,b)
  | fuel+1, a, b => if b=0 then (a,0) else euclidIter fuel b (a%b)
@[simp] theorem euclidIter_zero_right (fuel a : Nat) : euclidIter fuel a 0 = (a,0) := by
  cases fuel <;> simp [euclidIter]
theorem euclidIter_succ (fuel a b : Nat) : euclidIter (fuel+1) a b =
    if b=0 then euclidIter fuel a b else euclidIter fuel b (a%b) := by
  by_cases zero : b=0 <;> simp [euclidIter,zero]
theorem gcd_euclid_step (a b : Nat) : Nat.gcd b (a%b) = Nat.gcd a b := by
  rw [Nat.gcd_comm b (a%b),←Nat.gcd_rec b a,Nat.gcd_comm b a]
theorem euclid_two_remainders_lt (a b k : Nat) (bound : b < 2^(k+1))
    (remainder : a%b ≠ 0) : b%(a%b) < 2^k := by
  by_cases zero : b=0
  · subst b
    simpa only [Nat.zero_mod] using (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^k)
  have positive : 0 < a%b := Nat.pos_of_ne_zero remainder
  by_cases small : a%b < 2^k
  · exact lt_trans (Nat.mod_lt _ positive) small
  · have bp : 0 < b := Nat.pos_of_ne_zero zero
    have smaller := Nat.mod_lt a bp
    have twice : b < 2*(a%b) := by
      rw [pow_succ] at bound
      omega
    rw [Nat.mod_eq_sub_mod (by omega : a%b ≤ b)]
    rw [Nat.mod_eq_of_lt (by omega : b-a%b < a%b)]
    rw [pow_succ] at bound
    omega
theorem euclidIter_power_bound (k a b : Nat) (bound : b < 2^k) :
    euclidIter (2*k+1) a b = (Nat.gcd a b,0) := by
  induction k generalizing a b with
  | zero =>
      have zero : b=0 := by simpa using bound
      simp [zero]
  | succ k ih =>
      by_cases zero : b=0
      · simp [zero]
      · have fuel : 2*(k+1)+1 = (2*k+1)+1+1 := by omega
        rw [fuel,euclidIter,if_neg zero]
        by_cases remzero : a%b=0
        · simp [remzero,←gcd_euclid_step a b]
        · rw [euclidIter,if_neg remzero,
            ih (a%b) (b%(a%b)) (euclid_two_remainders_lt a b k bound remzero)]
          rw [gcd_euclid_step,gcd_euclid_step]
theorem euclidIter_size_bound (a b : Nat) :
    euclidIter (2*Nat.size b+1) a b = (Nat.gcd a b,0) :=
  euclidIter_power_bound (Nat.size b) a b (Nat.lt_size_self b)
theorem euclidIter_le_max (fuel a b : Nat) :
    (euclidIter fuel a b).1 ≤ max a b ∧ (euclidIter fuel a b).2 ≤ max a b := by
  induction fuel generalizing a b with
  | zero => exact ⟨Nat.le_max_left a b,Nat.le_max_right a b⟩
  | succ fuel ih =>
      by_cases zero : b=0
      · simp [zero]
      · rw [euclidIter,if_neg zero]
        have next := ih b (a%b)
        have bound : max b (a%b) ≤ max a b := by
          exact max_le (Nat.le_max_right a b)
            (le_trans (Nat.le_of_lt (Nat.mod_lt a (Nat.pos_of_ne_zero zero)))
              (Nat.le_max_right a b))
        exact ⟨le_trans next.1 bound,le_trans next.2 bound⟩
theorem euclidIter_size_le (fuel a b : Nat) :
    Nat.size (euclidIter fuel a b).1 ≤ max (Nat.size a) (Nat.size b) ∧
      Nat.size (euclidIter fuel a b).2 ≤ max (Nat.size a) (Nat.size b) := by
  have bound := euclidIter_le_max fuel a b
  have first := Nat.size_le_size bound.1
  have second := Nat.size_le_size bound.2
  rcases le_total a b with order | order
  · rw [max_eq_right order] at first second
    exact ⟨le_trans first (Nat.le_max_right _ _),le_trans second (Nat.le_max_right _ _)⟩
  · rw [max_eq_left order] at first second
    exact ⟨le_trans first (Nat.le_max_left _ _),le_trans second (Nat.le_max_left _ _)⟩
end Counting.StackMachine.Binary
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Binary.Gcd
open Routine
theorem gcd_loop_executes (counter : List Bool) (first second : Nat) :
    ∃ transitions ≤ 252*counter.length*(first.size+second.size+1)^2+1,
      Executes routine (file counter first second) transitions
        (file [] (euclidIter counter.length first second).1 (euclidIter counter.length first second).2) := by
  induction counter generalizing first second with
  | nil =>
      obtain ⟨executed,halted⟩ := repeat_empty 0 body (file [] first second) rfl
      exact ⟨1,by simp,⟨1,file [] first second⟩,executed,halted,rfl⟩
  | cons bit rest ih =>
      let nextFirst := if second=0 then first else second
      let nextSecond := if second=0 then second else first%second
      obtain ⟨bodyTime,bodyBound,middle,bodyRun,bodyHalt,bodyStore⟩ := body_executes rest first second
      have consumed : Function.update (file (bit::rest) first second) 0 rest = file rest first second := by
        funext r
        fin_cases r <;> rfl
      have firstRun := repeat_iteration 0 body (file (bit::rest) first second) bit rest rfl bodyTime middle
        (by simpa only [consumed] using bodyRun) bodyHalt
      have changed : middle.store = file rest nextFirst nextSecond := by
        rw [bodyStore]
        by_cases zero : second=0 <;> simp only [nextFirst,nextSecond,zero,ite_true,ite_false]
      obtain ⟨tailTime,tailBound,finish,tailRun,tailHalt,tailStore⟩ := ih nextFirst nextSecond
      have sizeBound : nextFirst.size+nextSecond.size ≤ first.size+second.size := by
        by_cases zero : second=0
        · simp only [nextFirst,nextSecond,if_pos zero]
          exact le_rfl
        · have smaller := Nat.size_le_size (Nat.mod_le first second)
          simp only [nextFirst,nextSecond,if_neg zero]
          omega
      have square : (nextFirst.size+nextSecond.size+1)^2 ≤ (first.size+second.size+1)^2 :=
        Nat.pow_le_pow_left (by omega) 2
      have tailCost := Nat.mul_le_mul_left (252*rest.length) square
      have positive : 1 ≤ (first.size+second.size+1)^2 := Nat.one_le_pow 2 _ (by omega)
      refine ⟨bodyTime+2+tailTime,?_,finish,?_,tailHalt,?_⟩
      · simp only [List.length_cons]
        nlinarith
      · rw [Machine.run_add,firstRun,Option.bind_some,changed]
        exact tailRun
      · rw [tailStore]
        simp only [List.length_cons,euclidIter_succ]
        by_cases zero : second=0 <;> simp only [nextFirst,nextSecond,zero,ite_true,ite_false]
theorem gcd_payloads (first second : Nat) :
    ∃ transitions ≤ 252*(2*second.size+1)*(first.size+second.size+1)^2+1,
      Executes routine (file (List.replicate (2*second.size+1) true) first second) transitions
        (file [] (Nat.gcd first second) 0) := by
  simpa only [List.length_replicate,euclidIter_size_bound] using
    gcd_loop_executes (List.replicate (2*second.size+1) true) first second
end Counting.StackMachine.Binary.Gcd
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Binary.Gcd
open Routine EncodingPrograms
abbrev formatOutput : Routine 8 := Normalize.formatRoutine 7 6 1 8
abbrev gcdRoutine : Routine 8 := sequence initialization (sequence routine formatOutput)
def gcdFunction (input : List Bool) : List Bool :=
  let parsed := parsePair input
  Encoding.natural.encode (Nat.gcd (Encoding.value parsed.first) (Encoding.value parsed.second))
theorem gcd_size_le (first second : Nat) : (Nat.gcd first second).size ≤ first.size+second.size := by
  by_cases zero : first=0
  · simp [zero]
  · have bounded := Nat.size_le_size (Nat.gcd_le_left second (Nat.pos_of_ne_zero zero))
    omega
theorem gcd_computes : ComputesIn gcdRoutine.program gcdFunction (Complexity.polynomial 1000 3) := by
  intro input
  let parsed := parsePair input
  let first := Encoding.value parsed.first
  let second := Encoding.value parsed.second
  obtain ⟨initialTime,initialBound,initialized⟩ := initialize_executes input
  obtain ⟨loopTime,loopBound,executed⟩ := gcd_payloads first second
  have formatted := Normalize.format_executes 7 6 1 8 (by decide) (by decide) (by decide)
    (file [] (Nat.gcd first second) 0) rfl
  change Executes formatOutput (file [] (Nat.gcd first second) 0)
    (Normalize.formatCost (Nat.gcd first second).bits)
    (Function.update (Function.update (file [] (Nat.gcd first second) 0) 6 []) 1
      (Encoding.natural.encode (Encoding.value (Nat.gcd first second).bits)++[])) at formatted
  rw [Encoding.value_bits,List.append_nil] at formatted
  obtain ⟨finish,ran,halted,stored⟩ := initialized.sequence (executed.sequence formatted)
  refine ⟨initialTime+1+(loopTime+1+Normalize.formatCost (Nat.gcd first second).bits),finish,?_,⟨?_,halted⟩,?_⟩
  · have firstBound := normalize_length_le parsed.first
    have secondBound := normalize_length_le parsed.second
    rw [Arithmetic.normalize_eq_bits,Encoding.bits_length] at firstBound secondBound
    change first.size ≤ parsed.first.length at firstBound
    change second.size ≤ parsed.second.length at secondBound
    have lengths := parsePair_length_bound input
    change parsed.first.length+parsed.second.length+parsed.suffix.length ≤ input.length at lengths
    have finalBound := Normalize.formatCost_le (Nat.gcd first second).bits
    rw [Encoding.bits_length] at finalBound
    have gcdSize := gcd_size_le first second
    have factors : (2*second.size+1)*(first.size+second.size+1)^2 ≤ 2*(input.length+1)^3 := by
      have firstFactor : 2*second.size+1 ≤ 2*(input.length+1) := by omega
      have secondFactor : (first.size+second.size+1)^2 ≤ (input.length+1)^2 :=
        Nat.pow_le_pow_left (by omega) 2
      have product := Nat.mul_le_mul firstFactor secondFactor
      nlinarith
    have cube : input.length+1 ≤ (input.length+1)^3 := by
      have square := Nat.one_le_pow' 2 input.length
      have product := Nat.mul_le_mul_left (input.length+1) square
      nlinarith
    change initialTime+1+(loopTime+1+Normalize.formatCost (Nat.gcd first second).bits) ≤ 1000*(input.length+1)^3
    nlinarith
  · have start : initial gcdRoutine.program input = ⟨0,Division.file input [] [] [] [] [] [] [] [] []⟩ := by
      apply congrArg (Config.mk _)
      funext r
      fin_cases r <;> rfl
    rw [start]
    exact ran
  · rw [stored,Function.update_self]
    rfl
theorem gcdFunction_natural (first second : Nat) :
    gcdFunction ((Encoding.product Encoding.natural Encoding.natural).encode (first,second)) =
      Encoding.natural.encode (Nat.gcd first second) := by
  have parsed := parsePair_frames first.bits second.bits []
  simp only [List.append_nil] at parsed
  change Encoding.natural.encode (Nat.gcd
    (Encoding.value (parsePair (Encoding.frame first.bits++Encoding.frame second.bits)).first)
    (Encoding.value (parsePair (Encoding.frame first.bits++Encoding.frame second.bits)).second)) = _
  rw [parsed,Encoding.value_bits,Encoding.value_bits]
end Counting.StackMachine.Binary.Gcd
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Binary
open Arithmetic
def addProgram (extra : Nat) (first second output : Fin (extra+3)) : Program where
  extraRegisters := extra+1
  states := 13
  code state := match state.val with
    | 0 => .pop first 2 3 4
    | 1 => .pop first 5 6 7
    | 2 => .pop second 13 8 9
    | 3 => .pop second 8 8 9
    | 4 => .pop second 9 9 10
    | 5 => .pop second 11 9 10
    | 6 => .pop second 9 9 10
    | 7 => .pop second 10 10 12
    | 8 => .push output false 0
    | 9 => .push output true 0
    | 10 => .push output false 1
    | 11 => .push output true 13
    | 12 => .push output true 1
    | _ => .halt
def addControl (extra : Nat) (first second output : Fin (extra+3)) (carry : Bool) :
    Control (addProgram extra first second output) := if carry then 1 else 0
def addConfig (extra : Nat) (first second output : Fin (extra+3))
    (state : Control (addProgram extra first second output))
    (base : Fin (extra+3) → List Bool) (a b result : List Bool) :
    Config (addProgram extra first second output) :=
  ⟨state, fun r => if r=first then a else if r=second then b else if r=output then result else base r⟩
theorem add_pair (extra : Nat) (first second output : Fin (extra+3))
    (fs : first ≠ second) (fo : first ≠ output) (so : second ≠ output)
    (base : Fin (extra+3) → List Bool) (carry a b : Bool) (as bs result : List Bool) :
    Machine.run (step (addProgram extra first second output)) 3
      (addConfig extra first second output (addControl extra first second output carry) base (a::as) (b::bs) result) =
      some (addConfig extra first second output (addControl extra first second output (carryBit carry a b))
        base as bs (sumBit carry a b::result)) := by
  have sf := Ne.symm fs
  have ofirst := Ne.symm fo
  have os := Ne.symm so
  cases carry <;> cases a <;> cases b <;>
    dsimp [Machine.run, step, addProgram, addConfig, addControl, carryBit, sumBit]
  all_goals
    simp_all
    try refine ⟨rfl, ?_⟩
    try funext r
    by_cases a : r=first
    · subst r; simp_all
    · by_cases b : r=second
      · subst r; simp_all
      · by_cases c : r=output
        · subst r; simp_all
        · simp_all
theorem add_left (extra : Nat) (first second output : Fin (extra+3))
    (fs : first ≠ second) (fo : first ≠ output) (so : second ≠ output)
    (base : Fin (extra+3) → List Bool) (carry a : Bool) (as result : List Bool) :
    Machine.run (step (addProgram extra first second output)) 3
      (addConfig extra first second output (addControl extra first second output carry) base (a::as) [] result) =
      some (addConfig extra first second output (addControl extra first second output (carryBit carry a false))
        base as [] (sumBit carry a false::result)) := by
  have sf := Ne.symm fs
  have ofirst := Ne.symm fo
  have os := Ne.symm so
  cases carry <;> cases a <;>
    dsimp [Machine.run, step, addProgram, addConfig, addControl, carryBit, sumBit]
  all_goals
    simp_all
    try refine ⟨rfl, ?_⟩
    try funext r
    by_cases a : r=first
    · subst r; simp_all
    · by_cases b : r=second
      · subst r; simp_all
      · by_cases c : r=output
        · subst r; simp_all
        · simp_all
theorem add_right (extra : Nat) (first second output : Fin (extra+3))
    (fs : first ≠ second) (fo : first ≠ output) (so : second ≠ output)
    (base : Fin (extra+3) → List Bool) (carry b : Bool) (bs result : List Bool) :
    Machine.run (step (addProgram extra first second output)) 3
      (addConfig extra first second output (addControl extra first second output carry) base [] (b::bs) result) =
      some (addConfig extra first second output (addControl extra first second output (carryBit carry false b))
        base [] bs (sumBit carry false b::result)) := by
  have sf := Ne.symm fs
  have ofirst := Ne.symm fo
  have os := Ne.symm so
  cases carry <;> cases b <;>
    dsimp [Machine.run, step, addProgram, addConfig, addControl, carryBit, sumBit]
  all_goals
    simp_all
    try refine ⟨rfl, ?_⟩
    funext r
    by_cases a : r=first
    · subst r; simp_all
    · by_cases b : r=second
      · subst r; simp_all
      · by_cases c : r=output
        · subst r; simp_all
        · simp_all
theorem add_empty (extra : Nat) (first second output : Fin (extra+3))
    (fs : first ≠ second) (fo : first ≠ output) (so : second ≠ output)
    (base : Fin (extra+3) → List Bool) (carry : Bool) (result : List Bool) :
    Machine.run (step (addProgram extra first second output)) (if carry then 3 else 2)
      (addConfig extra first second output (addControl extra first second output carry) base [] [] result) =
      some (addConfig extra first second output 13 base [] [] ((addBits carry [] []).reverse++result)) := by
  have sf := Ne.symm fs
  have ofirst := Ne.symm fo
  have os := Ne.symm so
  cases carry <;>
    dsimp [Machine.run, step, addProgram, addConfig, addControl, addBits]
  all_goals
    simp_all [addBits]
  all_goals
    try refine ⟨rfl, ?_⟩
    funext r
    by_cases a : r=first
    · subst r; simp_all
    · by_cases b : r=second
      · subst r; simp_all
      · by_cases c : r=output
        · subst r; simp_all
        · simp_all
theorem add_run (extra : Nat) (first second output : Fin (extra+3))
    (fs : first ≠ second) (fo : first ≠ output) (so : second ≠ output)
    (base : Fin (extra+3) → List Bool) (carry : Bool) (a b result : List Bool) :
    ∃ transitions ≤ 3*(a.length+b.length)+3,
      Machine.run (step (addProgram extra first second output)) transitions
        (addConfig extra first second output (addControl extra first second output carry) base a b result) =
        some (addConfig extra first second output 13 base [] [] ((addBits carry a b).reverse++result)) := by
  induction a generalizing carry b result with
  | nil =>
      induction b generalizing carry result with
      | nil =>
          refine ⟨if carry then 3 else 2, ?_, add_empty _ _ _ _ fs fo so base carry result⟩
          cases carry <;> simp
      | cons b bs ih =>
          obtain ⟨transitions, bounded, executed⟩ := ih (carryBit carry false b) (sumBit carry false b::result)
          refine ⟨3+transitions, by simp only [List.length_cons, List.length_nil] at *; omega, ?_⟩
          rw [Machine.run_add, add_right _ _ _ _ fs fo so, Option.bind_some, executed]
          simp only [addBits, List.reverse_cons, List.append_assoc, List.singleton_append]
  | cons a as ih =>
      cases b with
      | nil =>
          obtain ⟨transitions, bounded, executed⟩ := ih (carryBit carry a false) [] (sumBit carry a false::result)
          refine ⟨3+transitions, by simp only [List.length_cons, List.length_nil] at *; omega, ?_⟩
          rw [Machine.run_add, add_left _ _ _ _ fs fo so, Option.bind_some, executed]
          simp only [addBits, List.reverse_cons, List.append_assoc, List.singleton_append]
      | cons b bs =>
          obtain ⟨transitions, bounded, executed⟩ := ih (carryBit carry a b) bs (sumBit carry a b::result)
          refine ⟨3+transitions, by simp only [List.length_cons] at *; omega, ?_⟩
          rw [Machine.run_add, add_pair _ _ _ _ fs fo so, Option.bind_some, executed]
          simp only [addBits, List.reverse_cons, List.append_assoc, List.singleton_append]
theorem add_halted (extra : Nat) (first second output : Fin (extra+3))
    (base : Fin (extra+3) → List Bool) (a b result : List Bool) :
    step (addProgram extra first second output) (addConfig extra first second output 13 base a b result) = none := rfl
end Counting.StackMachine.Binary
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Routine
open Arithmetic
theorem binary_add_executes (extra : Nat) (first second output : Fin (extra+3))
    (fs : first ≠ second) (fo : first ≠ output) (so : second ≠ output)
    (store : Fin (extra+3) → List Bool) :
    ∃ transitions ≤ 3*((store first).length+(store second).length)+3,
      Executes (ofProgram (Binary.addProgram extra first second output)) store transitions
        (Function.update (Function.update (Function.update store first []) second []) output
          ((addBits false (store first) (store second)).reverse++store output)) := by
  have start : Binary.addConfig extra first second output 0 store (store first) (store second) (store output) =
      (⟨0,store⟩ : Config (Binary.addProgram extra first second output)) := by
    apply congrArg (Config.mk _)
    funext register
    by_cases a : register=first
    · subst register; simp
    · by_cases b : register=second
      · subst register; simp [a]
      · by_cases c : register=output
        · subst register; simp [a,b]
        · simp [a,b,c]
  obtain ⟨transitions,bounded,executed⟩ := Binary.add_run extra first second output fs fo so store false
    (store first) (store second) (store output)
  refine ⟨transitions,bounded,
    Binary.addConfig extra first second output 13 store [] []
      ((addBits false (store first) (store second)).reverse++store output),?_,
    Binary.add_halted _ _ _ _ _ _ _ _,?_⟩
  · rw [← start]
    exact executed
  · funext register
    dsimp only [Binary.addConfig]
    by_cases a : register=first
    · subst register
      simp [Function.update]
      intro equal
      exact False.elim (fo equal)
    · by_cases b : register=second
      · subst register
        simp [Function.update,a]
        intro equal
        exact False.elim (so equal)
      · by_cases c : register=output
        · subst register; simp [Function.update,a,b]
        · simp [Function.update,a,b,c]
end Counting.StackMachine.Routine
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Binary
open Arithmetic
def multiplyAcc : List Bool → List Bool → List Bool → List Bool
  | [], _, accumulator => accumulator
  | bit::rest, shifted, accumulator =>
      multiplyAcc rest (false::shifted) (if bit then addBits false accumulator shifted else accumulator)
theorem multiplyAcc_value (multiplier shifted accumulator : List Bool) :
    Encoding.value (multiplyAcc multiplier shifted accumulator) =
      Encoding.value accumulator + Encoding.value multiplier * Encoding.value shifted := by
  induction multiplier generalizing shifted accumulator with
  | nil => simp [multiplyAcc, Encoding.value]
  | cons bit rest ih =>
      rw [multiplyAcc, ih]
      cases bit <;>
        simp only [Bool.false_eq_true, if_false, if_true, Encoding.value, Nat.bit_val,
          Bool.toNat_false, Bool.toNat_true, addBits_value]
      all_goals ring
theorem multiplyAcc_length (multiplier shifted accumulator : List Bool) :
    (multiplyAcc multiplier shifted accumulator).length ≤
      accumulator.length + multiplier.length*(shifted.length+multiplier.length+1) := by
  induction multiplier generalizing shifted accumulator with
  | nil => simp [multiplyAcc]
  | cons bit rest ih =>
      rw [multiplyAcc]
      have bound := ih (false::shifted) (if bit then addBits false accumulator shifted else accumulator)
      have added : (if bit then addBits false accumulator shifted else accumulator).length ≤
          accumulator.length+shifted.length+1 := by
        cases bit
        · simp only [Bool.false_eq_true, if_false]; omega
        · exact addBits_length false accumulator shifted
      simp only [List.length_cons] at bound ⊢
      nlinarith
def multiplyBits (first second : List Bool) : List Bool := multiplyAcc second first []
theorem multiplyBits_value (first second : List Bool) :
    Encoding.value (multiplyBits first second) = Encoding.value first*Encoding.value second := by
  rw [multiplyBits, multiplyAcc_value, Encoding.value, Nat.zero_add, Nat.mul_comm]
theorem multiplyBits_length (first second : List Bool) :
    (multiplyBits first second).length ≤ second.length*(first.length+second.length+1) := by
  simpa only [multiplyBits, List.length_nil, Nat.zero_add] using multiplyAcc_length second first []
theorem multiplyBits_natural (first second : Nat) :
    normalize (multiplyBits first.bits second.bits) = (first*second).bits := by
  rw [normalize_eq_bits, multiplyBits_value, Encoding.value_bits, Encoding.value_bits]
end Counting.StackMachine.Binary
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Binary
open Arithmetic Routine
def file (input accumulator shifted multiplier operand scratch reversed : List Bool) : Fin 7 → List Bool :=
  fun r => match r.val with
    | 0 => input | 1 => accumulator | 2 => shifted | 3 => multiplier
    | 4 => operand | 5 => scratch | _ => reversed
abbrev copyPart : Routine 5 := ofProgram (ListPrograms.copyProgram 4 2 4 5)
abbrev addPart : Routine 5 := ofProgram (addProgram 4 1 4 6)
abbrev reversePart : Routine 5 := ofProgram (ListPrograms.reverseProgram 5 6 1)
abbrev sumPart : Routine 5 := sequence addPart reversePart
abbrev preparePart : Routine 5 := sequence copyPart sumPart
def shiftPart : Routine 5 where
  states := 1
  code state := if state = 0 then .push 2 false 1 else .halt
abbrev multiplyBody : Routine 5 := sequence preparePart shiftPart
abbrev multiplyRoutine : Routine 5 :=
  forBits 3 multiplyBody (rightControl preparePart shiftPart 0) 0
theorem shift_executes (input accumulator shifted multiplier : List Bool) :
    Executes shiftPart (file input accumulator shifted multiplier [] [] []) 1
      (file input accumulator (false::shifted) multiplier [] [] []) := by
  refine ⟨⟨1,file input accumulator (false::shifted) multiplier [] [] []⟩,?_,rfl,rfl⟩
  apply congrArg some
  apply congrArg (Config.mk _)
  funext r
  fin_cases r <;> rfl
theorem sum_executes (input accumulator shifted multiplier : List Bool) :
    ∃ transitions ≤ 5*(accumulator.length+shifted.length)+7,
      Executes sumPart (file input accumulator shifted multiplier shifted [] []) transitions
        (file input (addBits false accumulator shifted) shifted multiplier [] [] []) := by
  obtain ⟨addSteps,addBound,added⟩ := binary_add_executes 4 1 4 6 (by decide) (by decide) (by decide)
    (file input accumulator shifted multiplier shifted [] [])
  have afterAdd : Function.update (Function.update (Function.update
        (file input accumulator shifted multiplier shifted [] []) 1 []) 4 []) 6
        ((addBits false accumulator shifted).reverse++[]) =
      file input [] shifted multiplier [] [] (addBits false accumulator shifted).reverse := by
    funext r
    fin_cases r <;> simp [file]
  change Executes addPart (file input accumulator shifted multiplier shifted [] []) addSteps
    (Function.update (Function.update (Function.update
      (file input accumulator shifted multiplier shifted [] []) 1 []) 4 []) 6
      ((addBits false accumulator shifted).reverse++[])) at added
  rw [afterAdd] at added
  have reversed := reverse_executes 5 6 1 (by decide)
    (file input [] shifted multiplier [] [] (addBits false accumulator shifted).reverse)
  have afterReverse : Function.update (Function.update
        (file input [] shifted multiplier [] [] (addBits false accumulator shifted).reverse) 6 []) 1
        ((addBits false accumulator shifted).reverse.reverse++[]) =
      file input (addBits false accumulator shifted) shifted multiplier [] [] [] := by
    funext r
    fin_cases r <;> simp [file]
  change Executes reversePart (file input [] shifted multiplier [] [] (addBits false accumulator shifted).reverse)
    (2*(addBits false accumulator shifted).reverse.length+1)
    (Function.update (Function.update
      (file input [] shifted multiplier [] [] (addBits false accumulator shifted).reverse) 6 []) 1
      ((addBits false accumulator shifted).reverse.reverse++[])) at reversed
  rw [afterReverse] at reversed
  have composed := added.sequence reversed
  refine ⟨addSteps+1+(2*(addBits false accumulator shifted).reverse.length+1),?_,composed⟩
  change addSteps ≤ 3*(accumulator.length+shifted.length)+3 at addBound
  have length := addBits_length false accumulator shifted
  simp only [List.length_reverse]
  omega
theorem prepare_executes (input accumulator shifted multiplier : List Bool) :
    ∃ transitions ≤ 5*accumulator.length+10*shifted.length+10,
      Executes preparePart (file input accumulator shifted multiplier [] [] []) transitions
        (file input (addBits false accumulator shifted) shifted multiplier [] [] []) := by
  have copied := copy_executes 4 2 4 5 (by decide) (by decide) (by decide)
    (file input accumulator shifted multiplier [] [] []) (by rfl)
  have afterCopy : Function.update (file input accumulator shifted multiplier [] [] []) 4 (shifted++[]) =
      file input accumulator shifted multiplier shifted [] [] := by
    funext r
    fin_cases r <;> simp [file]
  change Executes copyPart (file input accumulator shifted multiplier [] [] []) (5*shifted.length+2)
    (Function.update (file input accumulator shifted multiplier [] [] []) 4 (shifted++[])) at copied
  rw [afterCopy] at copied
  obtain ⟨sumSteps,sumBound,summed⟩ := sum_executes input accumulator shifted multiplier
  refine ⟨(5*shifted.length+2)+1+sumSteps,by omega,copied.sequence summed⟩
theorem body_true_executes (input accumulator shifted multiplier : List Bool) :
    ∃ transitions ≤ 5*accumulator.length+10*shifted.length+12,
      Executes multiplyBody (file input accumulator shifted multiplier [] [] []) transitions
        (file input (addBits false accumulator shifted) (false::shifted) multiplier [] [] []) := by
  obtain ⟨prepareSteps,prepareBound,prepared⟩ := prepare_executes input accumulator shifted multiplier
  refine ⟨prepareSteps+1+1,by omega,prepared.sequence (shift_executes _ _ _ _)⟩
theorem body_executes (bit : Bool) (input accumulator shifted multiplier : List Bool) :
    ∃ transitions ≤ 10*(accumulator.length+shifted.length+2),
      ∃ finish : Config multiplyBody.program,
        Machine.run (step multiplyBody.program) transitions
          ⟨if bit then 0 else rightControl preparePart shiftPart 0,
            file input accumulator shifted multiplier [] [] []⟩ = some finish ∧
        step multiplyBody.program finish = none ∧
        finish.store = file input (if bit then addBits false accumulator shifted else accumulator)
          (false::shifted) multiplier [] [] [] := by
  cases bit with
  | true =>
      obtain ⟨transitions,bounded,finish,executed,halted,stored⟩ := body_true_executes input accumulator shifted multiplier
      exact ⟨transitions,by omega,finish,executed,halted,stored⟩
  | false =>
      obtain ⟨finish,executed,halted,stored⟩ := shift_executes input accumulator shifted multiplier
      refine ⟨1,by omega,rightConfig preparePart shiftPart finish,?_,?_,stored⟩
      · exact (right_run preparePart shiftPart 1 ⟨0,file input accumulator shifted multiplier [] [] []⟩).trans
          (by rw [executed]; rfl)
      · rw [right_step,halted]
        rfl
end Counting.StackMachine.Binary
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Binary
open Arithmetic Routine
def multiplyPotential (count shifted accumulator : Nat) : Nat :=
  accumulator+count*(shifted+count+1)+shifted+count+2
theorem potential_decreases (count : Nat) (shifted accumulator : List Bool) (bit : Bool) :
    multiplyPotential count (false::shifted).length
        (if bit then addBits false accumulator shifted else accumulator).length ≤
      multiplyPotential (count+1) shifted.length accumulator.length := by
  have added : (if bit then addBits false accumulator shifted else accumulator).length ≤
      accumulator.length+shifted.length+1 := by
    cases bit
    · simp only [Bool.false_eq_true,if_false]; omega
    · exact addBits_length false accumulator shifted
  simp only [multiplyPotential,List.length_cons]
  nlinarith
theorem multiply_executes (input multiplier shifted accumulator : List Bool) :
    ∃ transitions ≤ 12*multiplier.length*
        multiplyPotential multiplier.length shifted.length accumulator.length+1,
      Executes multiplyRoutine (file input accumulator shifted multiplier [] [] []) transitions
        (file input (multiplyAcc multiplier shifted accumulator)
          (List.replicate multiplier.length false++shifted) [] [] [] []) := by
  induction multiplier generalizing shifted accumulator with
  | nil =>
      obtain ⟨executed,halted⟩ := bits_empty 3 multiplyBody (rightControl preparePart shiftPart 0) 0
        (file input accumulator shifted [] [] [] []) rfl
      exact ⟨1,by simp,⟨1,file input accumulator shifted [] [] [] []⟩,executed,halted,rfl⟩
  | cons bit rest ih =>
      let nextAccumulator := if bit then addBits false accumulator shifted else accumulator
      obtain ⟨bodySteps,bodyBound,middle,bodyRun,bodyHalt,bodyStore⟩ :=
        body_executes bit input accumulator shifted rest
      have consumed : Function.update (file input accumulator shifted (bit::rest) [] [] []) 3 rest =
          file input accumulator shifted rest [] [] [] := by
        funext r
        fin_cases r <;> rfl
      have firstRun := bits_iteration 3 multiplyBody (rightControl preparePart shiftPart 0) 0
        (file input accumulator shifted (bit::rest) [] [] []) bit rest rfl bodySteps middle
        (by simpa only [consumed] using bodyRun) bodyHalt
      obtain ⟨tailSteps,tailBound,finish,tailRun,tailHalt,tailStore⟩ := ih (false::shifted) nextAccumulator
      have decreasing := potential_decreases rest.length shifted accumulator bit
      have bodyCost : bodySteps+2 ≤ 12*multiplyPotential (rest.length+1) shifted.length accumulator.length := by
        dsimp [multiplyPotential]
        nlinarith
      refine ⟨(bodySteps+2)+tailSteps,?_,finish,?_,tailHalt,?_⟩
      · have tail := Nat.mul_le_mul_left (12*rest.length) decreasing
        simp only [List.length_cons] at tail ⊢
        dsimp [nextAccumulator] at tailBound
        nlinarith
      · rw [Machine.run_add,firstRun,Option.bind_some,bodyStore]
        exact tailRun
      · rw [tailStore]
        simp only [multiplyAcc,List.length_cons,List.replicate_succ',List.append_assoc,
          List.singleton_append]
        rfl
theorem multiply_payloads (first second suffix : List Bool) :
    ∃ transitions ≤ 12*second.length*
        (second.length*(first.length+second.length+1)+first.length+second.length+2)+1,
      Executes multiplyRoutine (file suffix [] first second [] [] []) transitions
        (file suffix (multiplyBits first second) (List.replicate second.length false++first) [] [] [] []) := by
  simpa only [multiplyPotential,List.length_nil,Nat.zero_add,multiplyBits] using
    multiply_executes suffix second first []
end Counting.StackMachine.Binary
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Binary
open Routine EncodingPrograms
abbrev firstParser : Routine 5 := ofProgram (unframeProgram 4 0 2 5)
abbrev secondParser : Routine 5 := ofProgram (unframeProgram 4 0 3 5)
abbrev pairParser : Routine 5 := sequence firstParser secondParser
abbrev parsedMultiply : Routine 5 := sequence pairParser multiplyRoutine
theorem first_parse_executes (first second suffix : List Bool) :
    Executes firstParser (file (Encoding.frame first++Encoding.frame second++suffix) [] [] [] [] [] [])
      (5*first.length+2) (file (Encoding.frame second++suffix) [] first [] [] [] []) := by
  let finish := unframeConfig 4 0 2 5 7 (file [] [] [] [] [] [] [])
    (Encoding.frame second++suffix) first []
  refine ⟨finish,?_,(unframe_halted _ _ _ _ _ _ _ _).1,?_⟩
  · have start : unframeConfig 4 0 2 5 0 (file [] [] [] [] [] [] [])
        (Encoding.frame first++(Encoding.frame second++suffix)) [] [] =
        (⟨0,file (Encoding.frame first++Encoding.frame second++suffix) [] [] [] [] [] []⟩ : Config firstParser.program) := by
      apply congrArg (Config.mk _)
      funext r
      fin_cases r <;> simp only [List.append_assoc] <;> rfl
    rw [← start]
    have executed := unframe_frames 4 0 2 5 (by decide) (by decide) (by decide)
      (file [] [] [] [] [] [] []) first (Encoding.frame second++suffix) []
    simp only [List.append_nil] at executed
    exact executed
  · funext r
    fin_cases r <;> rfl
theorem second_parse_executes (first second suffix : List Bool) :
    Executes secondParser (file (Encoding.frame second++suffix) [] first [] [] [] [])
      (5*second.length+2) (file suffix [] first second [] [] []) := by
  let finish := unframeConfig 4 0 3 5 7 (file [] [] first [] [] [] []) suffix second []
  refine ⟨finish,?_,(unframe_halted _ _ _ _ _ _ _ _).1,?_⟩
  · have start : unframeConfig 4 0 3 5 0 (file [] [] first [] [] [] [])
        (Encoding.frame second++suffix) [] [] =
        (⟨0,file (Encoding.frame second++suffix) [] first [] [] [] []⟩ : Config secondParser.program) := by
      apply congrArg (Config.mk _)
      funext r
      fin_cases r <;> rfl
    rw [← start]
    have executed := unframe_frames 4 0 3 5 (by decide) (by decide) (by decide)
      (file [] [] first [] [] [] []) second suffix []
    simp only [List.append_nil] at executed
    exact executed
  · funext r
    fin_cases r <;> rfl
theorem pair_parse_executes (first second suffix : List Bool) :
    Executes pairParser (file (Encoding.frame first++Encoding.frame second++suffix) [] [] [] [] [] [])
      (5*(first.length+second.length)+5) (file suffix [] first second [] [] []) := by
  have composed := (first_parse_executes first second suffix).sequence
    (second_parse_executes first second suffix)
  convert composed using 1
  omega
theorem parsed_multiply_executes (first second suffix : List Bool) :
    ∃ transitions ≤ 5*(first.length+second.length)+6+
        (12*second.length*(second.length*(first.length+second.length+1)+first.length+second.length+2)+1),
      Executes parsedMultiply (file (Encoding.frame first++Encoding.frame second++suffix) [] [] [] [] [] []) transitions
        (file suffix (multiplyBits first second) (List.replicate second.length false++first) [] [] [] []) := by
  obtain ⟨transitions,bounded,executed⟩ := multiply_payloads first second suffix
  refine ⟨(5*(first.length+second.length)+5)+1+transitions,by omega,
    (pair_parse_executes first second suffix).sequence executed⟩
theorem first_parse_failure (input : List Bool) (invalid : Encoding.unframe input = none) :
    ∃ transitions ≤ 2*input.length+2, ∃ scratch,
      Executes firstParser (file input [] [] [] [] [] []) transitions (file [] [] [] [] [] scratch []) := by
  obtain ⟨transitions,bounded,scratch,executed⟩ := unframe_malformed 4 0 2 5
    (by decide) (by decide) (file [] [] [] [] [] [] []) input [] [] invalid
  refine ⟨transitions,bounded,scratch,unframeConfig 4 0 2 5 8 (file [] [] [] [] [] [] []) [] [] scratch,
    ?_,(unframe_halted _ _ _ _ _ _ _ _).2,?_⟩
  · have start : unframeConfig 4 0 2 5 0 (file [] [] [] [] [] [] []) input [] [] =
        (⟨0,file input [] [] [] [] [] []⟩ : Config firstParser.program) := by
      apply congrArg (Config.mk _)
      funext r
      fin_cases r <;> rfl
    rw [← start]
    exact executed
  · funext r
    fin_cases r <;> rfl
theorem second_parse_failure (input first scratch : List Bool) (invalid : Encoding.unframe input = none) :
    ∃ transitions ≤ 2*input.length+2, ∃ changed,
      Executes secondParser (file input [] first [] [] scratch []) transitions (file [] [] first [] [] changed []) := by
  obtain ⟨transitions,bounded,changed,executed⟩ := unframe_malformed 4 0 3 5
    (by decide) (by decide) (file [] [] first [] [] [] []) input [] scratch invalid
  refine ⟨transitions,bounded,changed,unframeConfig 4 0 3 5 8 (file [] [] first [] [] [] []) [] [] changed,
    ?_,(unframe_halted _ _ _ _ _ _ _ _).2,?_⟩
  · have start : unframeConfig 4 0 3 5 0 (file [] [] first [] [] [] []) input [] scratch =
        (⟨0,file input [] first [] [] scratch []⟩ : Config secondParser.program) := by
      apply congrArg (Config.mk _)
      funext r
      fin_cases r <;> rfl
    rw [← start]
    exact executed
  · funext r
    fin_cases r <;> rfl
theorem empty_multiply_executes (shifted scratch : List Bool) :
    Executes multiplyRoutine (file [] [] shifted [] [] scratch []) 1 (file [] [] shifted [] [] scratch []) := by
  obtain ⟨executed,halted⟩ := bits_empty 3 multiplyBody (rightControl preparePart shiftPart 0) 0
    (file [] [] shifted [] [] scratch []) rfl
  exact ⟨⟨1,file [] [] shifted [] [] scratch []⟩,executed,halted,rfl⟩
end Counting.StackMachine.Binary
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Binary
open Routine EncodingPrograms
def productPayload (input : List Bool) : List Bool :=
  match Encoding.unframe input with
  | none => []
  | some (first,rest) => match Encoding.unframe rest with
    | none => []
    | some (second,_) => multiplyBits first second
def productFunction (input : List Bool) : List Bool := Encoding.natural.encode (Encoding.value (productPayload input))
theorem cubic_dominates_linear (length : Nat) : length+1 ≤ (length+1)^3 := by
  have square : 1 ≤ (length+1)^2 := Nat.one_le_pow' 2 length
  have multiplied := Nat.mul_le_mul_left (length+1) square
  nlinarith
theorem parsed_multiply_total (input : List Bool) :
    ∃ transitions ≤ 40*(input.length+1)^3, ∃ suffix shifted scratch,
      Executes parsedMultiply (file input [] [] [] [] [] []) transitions
        (file suffix (productPayload input) shifted [] [] scratch []) := by
  cases firstParsed : Encoding.unframe input with
  | none =>
      obtain ⟨firstTime,firstBound,firstScratch,firstRun⟩ := first_parse_failure input firstParsed
      obtain ⟨secondTime,secondBound,secondScratch,secondRun⟩ := second_parse_failure [] [] firstScratch rfl
      have parsed := firstRun.sequence secondRun
      have ran := parsed.sequence (empty_multiply_executes [] secondScratch)
      refine ⟨(firstTime+1+secondTime)+1+1,?_,[],[],secondScratch,?_⟩
      · have power := cubic_dominates_linear input.length
        simp only [List.length_nil] at secondBound
        omega
      · simpa only [productPayload,firstParsed] using ran
  | some pair =>
      obtain ⟨first,rest⟩ := pair
      have split := Machine.unframe_sound input first rest firstParsed
      cases secondParsed : Encoding.unframe rest with
      | none =>
          obtain ⟨secondTime,secondBound,scratch,secondRun⟩ := second_parse_failure rest first [] secondParsed
          have parsed : Executes pairParser (file input [] [] [] [] [] [])
              ((5*first.length+2)+1+secondTime) (file [] [] first [] [] scratch []) := by
            have start : Executes firstParser (file input [] [] [] [] [] [])
                (5*first.length+2) (file rest [] first [] [] [] []) := by
              have executed := unframe_frames 4 0 2 5 (by decide) (by decide) (by decide)
                (file [] [] [] [] [] [] []) first rest []
              refine ⟨unframeConfig 4 0 2 5 7 (file [] [] [] [] [] [] []) rest first [],?_,
                (unframe_halted _ _ _ _ _ _ _ _).1,?_⟩
              · have initialFile : unframeConfig 4 0 2 5 0 (file [] [] [] [] [] [] [])
                    (Encoding.frame first++rest) [] [] =
                    (⟨0,file input [] [] [] [] [] []⟩ : Config firstParser.program) := by
                  rw [split]
                  apply congrArg (Config.mk _)
                  funext r
                  fin_cases r <;> rfl
                rw [← initialFile]
                simp only [List.append_nil] at executed
                exact executed
              · funext r
                fin_cases r <;> rfl
            exact start.sequence secondRun
          refine ⟨((5*first.length+2)+1+secondTime)+1+1,?_,[],first,scratch,?_⟩
          · have length : input.length=2*first.length+1+rest.length := by
              rw [split,List.length_append,Encoding.frame_length]
            have power := cubic_dominates_linear input.length
            omega
          · simpa only [productPayload,firstParsed,secondParsed] using
              parsed.sequence (empty_multiply_executes first scratch)
      | some pair =>
          obtain ⟨second,suffix⟩ := pair
          have splitSecond := Machine.unframe_sound rest second suffix secondParsed
          obtain ⟨transitions,bounded,executed⟩ := parsed_multiply_executes first second suffix
          refine ⟨transitions,?_,suffix,List.replicate second.length false++first,[],?_⟩
          · have length : first.length+second.length ≤ input.length := by
              rw [split,splitSecond,List.length_append,List.length_append,Encoding.frame_length,Encoding.frame_length]
              omega
            have secondLength : second.length ≤ input.length := by omega
            have larger : 5*(first.length+second.length)+6+
                  (12*second.length*(second.length*(first.length+second.length+1)+first.length+second.length+2)+1) ≤
                5*input.length+6+(12*input.length*(input.length*(input.length+1)+input.length+2)+1) := by
              have product : second.length*(first.length+second.length+1) ≤
                  input.length*(input.length+1) := Nat.mul_le_mul secondLength (by omega)
              have inner : second.length*(first.length+second.length+1)+first.length+second.length+2 ≤
                  input.length*(input.length+1)+input.length+2 := by omega
              have outer := Nat.mul_le_mul secondLength inner
              simp only [Nat.mul_assoc] at *
              omega
            exact bounded.trans (larger.trans (by nlinarith))
          · simp only [productPayload,firstParsed,secondParsed]
            simpa only [split,splitSecond,List.append_assoc] using executed
theorem productPayload_length (input : List Bool) : (productPayload input).length ≤ (input.length+1)^2 := by
  unfold productPayload
  cases firstParsed : Encoding.unframe input with
  | none => simp
  | some pair =>
      obtain ⟨first,rest⟩ := pair
      cases secondParsed : Encoding.unframe rest with
      | none => simp only [secondParsed,List.length_nil,Nat.zero_le]
      | some pair =>
          obtain ⟨second,suffix⟩ := pair
          have split := Machine.unframe_sound input first rest firstParsed
          have splitSecond := Machine.unframe_sound rest second suffix secondParsed
          have length : first.length+second.length ≤ input.length := by
            rw [split,splitSecond,List.length_append,List.length_append,Encoding.frame_length,Encoding.frame_length]
            omega
          simp only [secondParsed]
          have bounded := multiplyBits_length first second
          have larger : second.length*(first.length+second.length+1) ≤ input.length*(input.length+1) := by
            apply Nat.mul_le_mul <;> omega
          exact bounded.trans (larger.trans (by nlinarith))
theorem productFunction_natural (first second : Nat) :
    productFunction ((Encoding.product Encoding.natural Encoding.natural).encode (first,second)) =
      Encoding.natural.encode (first*second) := by
  change Encoding.natural.encode (Encoding.value (productPayload
    (Encoding.frame first.bits++Encoding.frame second.bits))) = _
  simp only [productPayload,Encoding.unframe_frame]
  have secondDecoded : Encoding.unframe (Encoding.frame second.bits)=some (second.bits,[]) := by
    simpa only [List.append_nil] using Encoding.unframe_frame second.bits []
  simp only [secondDecoded]
  rw [multiplyBits_value,Encoding.value_bits,Encoding.value_bits]
end Counting.StackMachine.Binary
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Binary
open Routine
abbrev formatPart : Routine 5 := Normalize.formatRoutine 4 1 4 6
abbrev copyOutput : Routine 5 := ofProgram (ListPrograms.copyProgram 4 4 1 6)
abbrev finishPart : Routine 5 := sequence formatPart copyOutput
abbrev multiplicationRoutine : Routine 5 := sequence parsedMultiply finishPart
theorem natural_value_length (payload : List Bool) :
    (Encoding.natural.encode (Encoding.value payload)).length ≤ 2*payload.length+1 := by
  have shorter := EncodingPrograms.normalize_length_le payload
  rw [Arithmetic.normalize_eq_bits] at shorter
  change (Encoding.frame (Encoding.value payload).bits).length ≤ _
  rw [Encoding.frame_length]
  omega
theorem finish_executes (suffix payload shifted scratch : List Bool) :
    ∃ transitions ≤ 15*payload.length+12,
      Executes finishPart (file suffix payload shifted [] [] scratch []) transitions
        (file suffix (Encoding.natural.encode (Encoding.value payload)) shifted []
          (Encoding.natural.encode (Encoding.value payload)) scratch []) := by
  let output := Encoding.natural.encode (Encoding.value payload)
  have formatted := Normalize.format_executes 4 1 4 6 (by decide) (by decide) (by decide)
    (file suffix payload shifted [] [] scratch []) rfl
  change Executes formatPart (file suffix payload shifted [] [] scratch []) (Normalize.formatCost payload)
    (Function.update (Function.update (file suffix payload shifted [] [] scratch []) 1 []) 4 (output++[])) at formatted
  have afterFormat : Function.update (Function.update (file suffix payload shifted [] [] scratch []) 1 []) 4 (output++[]) =
      file suffix [] shifted [] output scratch [] := by
    funext r
    fin_cases r <;> simp [file]
  rw [afterFormat] at formatted
  have copied := copy_executes 4 4 1 6 (by decide) (by decide) (by decide)
    (file suffix [] shifted [] output scratch []) rfl
  change Executes copyOutput (file suffix [] shifted [] output scratch []) (5*output.length+2)
    (Function.update (file suffix [] shifted [] output scratch []) 1 (output++[])) at copied
  have afterCopy : Function.update (file suffix [] shifted [] output scratch []) 1 (output++[]) =
      file suffix output shifted [] output scratch [] := by
    funext r
    fin_cases r <;> simp [file]
  rw [afterCopy] at copied
  refine ⟨Normalize.formatCost payload+1+(5*output.length+2),?_,formatted.sequence copied⟩
  have formatBound := Normalize.formatCost_le payload
  have outputBound := natural_value_length payload
  change output.length ≤ 2*payload.length+1 at outputBound
  omega
theorem multiplication_computes :
    ComputesIn multiplicationRoutine.program productFunction (Complexity.polynomial 100 3) := by
  intro input
  obtain ⟨parseTime,parseBound,suffix,shifted,scratch,parsed⟩ := parsed_multiply_total input
  obtain ⟨finishTime,finishBound,finished⟩ := finish_executes suffix (productPayload input) shifted scratch
  obtain ⟨output,ran,halted,stored⟩ := parsed.sequence finished
  refine ⟨parseTime+1+finishTime,output,?_,⟨?_,halted⟩,?_⟩
  · have payloadBound := productPayload_length input
    change parseTime+1+finishTime ≤ 100*(input.length+1)^3
    have squareCube : (input.length+1)^2 ≤ (input.length+1)^3 := by
      have h := Nat.mul_le_mul_left ((input.length+1)^2) (show 1 ≤ input.length+1 by omega)
      nlinarith
    have positive := Nat.one_le_pow' 3 input.length
    omega
  · have start : initial multiplicationRoutine.program input =
        ⟨0,file input [] [] [] [] [] []⟩ := by
      apply congrArg (Config.mk _)
      funext r
      fin_cases r <;> rfl
    rw [start]
    exact ran
  · rw [stored]
    rfl
end Counting.StackMachine.Binary
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Binary.Division
open Routine EncodingPrograms
abbrev zeroTest : Routine 8 := ofProgram (compareProgram 7 2 7 5)
abbrev zeroChoice : Routine 8 := branchRoutine 5 (clear 1) (skip 8)
abbrev guardZero : Routine 8 := sequence zeroTest zeroChoice
abbrev formatOutput : Routine 8 := Normalize.formatRoutine 7 1 6 8
abbrev copyOutput : Routine 8 := ofProgram (ListPrograms.copyProgram 7 6 1 8)
abbrev finishOutput : Routine 8 := sequence formatOutput copyOutput
abbrev outputRoutine : Routine 8 := sequence guardZero finishOutput
abbrev divisionRoutine : Routine 8 := sequence parsedDivision outputRoutine
def zeroAdjusted (divisor quotient : List Bool) : List Bool :=
  if compareBits true divisor [] then [] else quotient
theorem zeroAdjusted_length (divisor quotient : List Bool) :
    (zeroAdjusted divisor quotient).length ≤ quotient.length := by
  unfold zeroAdjusted
  split_ifs <;> simp
theorem guard_executes (input quotient divisor remainder : List Bool) :
    ∃ transitions ≤ 2*divisor.length+quotient.length+6,
      Executes guardZero (file input quotient divisor remainder [] [] [] [] [] []) transitions
        (file input (zeroAdjusted divisor quotient) [] remainder [] [] [] [] [] []) := by
  have compared := binary_compare_executes 7 2 7 5 (by decide) (by decide) (by decide)
    (file input quotient divisor remainder [] [] [] [] [] [])
  change Executes zeroTest (file input quotient divisor remainder [] [] [] [] [] [])
    (2*max divisor.length 0+3)
    (Function.update (Function.update (Function.update (file input quotient divisor remainder [] [] [] [] [] []) 2 []) 7 []) 5
      [compareBits true divisor []]) at compared
  have comparedStore : Function.update (Function.update (Function.update (file input quotient divisor remainder [] [] [] [] [] []) 2 []) 7 []) 5
      [compareBits true divisor []] = file input quotient [] remainder [] [compareBits true divisor []] [] [] [] [] := by
    funext r
    fin_cases r <;> rfl
  rw [comparedStore,Nat.max_zero] at compared
  have cleaned (flag : Bool) : Function.update (file input quotient [] remainder [] [flag] [] [] [] []) 5 [] =
      file input quotient [] remainder [] [] [] [] [] [] := by
    funext r
    fin_cases r <;> rfl
  by_cases zero : compareBits true divisor [] = true
  · have cleared := clear_executes (registers := 8) 1 (file input quotient [] remainder [] [] [] [] [] [])
    change Executes (clear 1) (file input quotient [] remainder [] [] [] [] [] []) (quotient.length+1)
      (Function.update (file input quotient [] remainder [] [] [] [] [] []) 1 []) at cleared
    have clearedStore : Function.update (file input quotient [] remainder [] [] [] [] [] []) 1 [] =
        file input [] [] remainder [] [] [] [] [] [] := by
      funext r
      fin_cases r <;> rfl
    rw [clearedStore] at cleared
    have chosen := branch_executes_true 5 (clear 1) (skip 8)
      (file input quotient [] remainder [] [true] [] [] [] []) (file input [] [] remainder [] [] [] [] [] []) []
      (quotient.length+1) rfl (by rw [cleaned]; exact cleared)
    rw [zero] at compared
    refine ⟨_,?_,by simpa only [zeroAdjusted,zero,ite_true] using compared.sequence chosen⟩
    omega
  · have notZero : compareBits true divisor [] = false := Bool.eq_false_iff.mpr zero
    have chosen := branch_executes_false 5 (clear 1) (skip 8)
      (file input quotient [] remainder [] [false] [] [] [] []) (file input quotient [] remainder [] [] [] [] [] []) [] 0 rfl
      (by rw [cleaned]; exact skip_executes _)
    rw [notZero] at compared
    refine ⟨_,?_,by simpa only [zeroAdjusted,notZero,Bool.false_eq_true,ite_false] using compared.sequence chosen⟩
    omega
theorem finish_executes (input payload remainder : List Bool) :
    ∃ transitions ≤ 15*payload.length+12,
      Executes finishOutput (file input payload [] remainder [] [] [] [] [] []) transitions
        (file input (Encoding.natural.encode (Encoding.value payload)) [] remainder [] []
          (Encoding.natural.encode (Encoding.value payload)) [] [] []) := by
  let encoded := Encoding.natural.encode (Encoding.value payload)
  have formatted := Normalize.format_executes 7 1 6 8 (by decide) (by decide) (by decide)
    (file input payload [] remainder [] [] [] [] [] []) rfl
  change Executes formatOutput (file input payload [] remainder [] [] [] [] [] []) (Normalize.formatCost payload)
    (Function.update (Function.update (file input payload [] remainder [] [] [] [] [] []) 1 []) 6 (encoded++[])) at formatted
  have formattedStore : Function.update (Function.update (file input payload [] remainder [] [] [] [] [] []) 1 []) 6 (encoded++[]) =
      file input [] [] remainder [] [] encoded [] [] [] := by
    funext r
    fin_cases r <;> simp [file]
  rw [formattedStore] at formatted
  have copied := copy_executes 7 6 1 8 (by decide) (by decide) (by decide)
    (file input [] [] remainder [] [] encoded [] [] []) rfl
  change Executes copyOutput (file input [] [] remainder [] [] encoded [] [] []) (5*encoded.length+2)
    (Function.update (file input [] [] remainder [] [] encoded [] [] []) 1 (encoded++[])) at copied
  have copiedStore : Function.update (file input [] [] remainder [] [] encoded [] [] []) 1 (encoded++[]) =
      file input encoded [] remainder [] [] encoded [] [] [] := by
    funext r
    fin_cases r <;> simp [file]
  rw [copiedStore] at copied
  refine ⟨_,?_,formatted.sequence copied⟩
  have formatBound := Normalize.formatCost_le payload
  have outputBound := natural_value_length payload
  change encoded.length ≤ 2*payload.length+1 at outputBound
  omega
def quotientFunction (input : List Bool) : List Bool :=
  let parsed := parsePair input
  Encoding.natural.encode (Encoding.value parsed.first / Encoding.value parsed.second)
theorem adjusted_quotient (dividend divisor : List Bool) :
    Encoding.value (zeroAdjusted divisor (divideBits dividend divisor).1) =
      Encoding.value dividend / Encoding.value divisor := by
  have zeroSpec := compareBits_le divisor []
  simp only [Encoding.value,Nat.le_zero] at zeroSpec
  by_cases zero : compareBits true divisor [] = true
  · rw [zeroAdjusted,if_pos zero,zeroSpec.mp zero]
    simp [Encoding.value]
  · rw [zeroAdjusted,if_neg zero]
    exact (divideBits_correct dividend divisor (by
      have nonzero : Encoding.value divisor ≠ 0 := fun h => zero (zeroSpec.mpr h)
      omega)).1
theorem division_computes : ComputesIn divisionRoutine.program quotientFunction (Complexity.polynomial 180 2) := by
  intro input
  let parsed := parsePair input
  let divided := divideBits parsed.first parsed.second
  obtain ⟨parseTime,parseBound,parsedRun⟩ := parsed_division_executes input
  obtain ⟨guardTime,guardBound,guarded⟩ := guard_executes parsed.suffix divided.1 parsed.second divided.2
  obtain ⟨finishTime,finishBound,finished⟩ := finish_executes parsed.suffix (zeroAdjusted parsed.second divided.1) divided.2
  obtain ⟨finish,ran,halted,stored⟩ := parsedRun.sequence (guarded.sequence finished)
  refine ⟨parseTime+1+(guardTime+1+finishTime),finish,?_,⟨?_,halted⟩,?_⟩
  · have payloadBound := zeroAdjusted_length parsed.second divided.1
    have quotientLength : divided.1.length = parsed.first.length := by
      change (divideAcc parsed.first.reverse parsed.second [] []).1.length = parsed.first.length
      rw [divideAcc_quotient_length,List.length_reverse,List.length_nil,Nat.add_zero]
    have lengths := parsePair_length_bound input
    change parsed.first.length+parsed.second.length+parsed.suffix.length ≤ input.length at lengths
    rw [quotientLength] at guardBound payloadBound
    change parseTime+1+(guardTime+1+finishTime) ≤ 180*(input.length+1)^2
    nlinarith
  · have start : initial divisionRoutine.program input = ⟨0,file input [] [] [] [] [] [] [] [] []⟩ := by
      apply congrArg (Config.mk _)
      funext r
      fin_cases r <;> rfl
    rw [start]
    exact ran
  · rw [stored]
    change Encoding.natural.encode (Encoding.value (zeroAdjusted parsed.second (divideBits parsed.first parsed.second).1)) = _
    rw [adjusted_quotient]
    rfl
theorem quotientFunction_natural (first second : Nat) :
    quotientFunction ((Encoding.product Encoding.natural Encoding.natural).encode (first,second)) =
      Encoding.natural.encode (first/second) := by
  have parsed := parsePair_frames first.bits second.bits []
  simp only [List.append_nil] at parsed
  change Encoding.natural.encode (Encoding.value (parsePair (Encoding.frame first.bits++Encoding.frame second.bits)).first /
    Encoding.value (parsePair (Encoding.frame first.bits++Encoding.frame second.bits)).second) = _
  rw [parsed,Encoding.value_bits,Encoding.value_bits]
end Counting.StackMachine.Binary.Division
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.NaturalCall
open Routine
theorem arguments_length (first second : List Bool) :
    (arguments first second).length ≤ 2*(first.length+second.length)+2 := by
  have a := Binary.natural_value_length first
  have b := Binary.natural_value_length second
  change (Encoding.natural.encode (Encoding.value first)++Encoding.natural.encode (Encoding.value second)).length ≤ _
  rw [List.length_append]
  omega
abbrev gcdRoutine : Routine 11 := callNatural Binary.Gcd.gcdRoutine
abbrev divisionRoutine : Routine 11 := callNatural Binary.Division.divisionRoutine
theorem gcd_executes (first second : List Bool) :
    ∃ time ≤ 820000*(first.length+second.length+1)^3,
      Executes gcdRoutine (file first second [] [] [] [] []) time
        (file first second (Nat.gcd (Encoding.value first) (Encoding.value second)).bits [] [] [] []) := by
  obtain ⟨time,bounded,ran⟩ := call_executes Binary.Gcd.gcdRoutine Binary.Gcd.gcdFunction
    (Complexity.polynomial 1000 3) Binary.Gcd.gcd_computes Nat.gcd Binary.Gcd.gcdFunction_natural first second
  refine ⟨time,bounded.trans ?_,ran⟩
  have encoded := arguments_length first second
  have power := Nat.pow_le_pow_left
    (show (arguments first second).length+1 ≤ 3*(first.length+second.length+1) by omega) 3
  have linear : first.length+second.length+1 ≤ (first.length+second.length+1)^3 := by
    have square := Nat.one_le_pow' 2 (first.length+second.length)
    have product := Nat.mul_le_mul_left (first.length+second.length+1) square
    nlinarith
  change 30*(1000*((arguments first second).length+1)^3+(arguments first second).length+first.length+second.length+10) ≤ _
  nlinarith
theorem division_executes (first second : List Bool) :
    ∃ time ≤ 50000*(first.length+second.length+1)^2,
      Executes divisionRoutine (file first second [] [] [] [] []) time
        (file first second (Encoding.value first/Encoding.value second).bits [] [] [] []) := by
  obtain ⟨time,bounded,ran⟩ := call_executes Binary.Division.divisionRoutine Binary.Division.quotientFunction
    (Complexity.polynomial 180 2) Binary.Division.division_computes (· / ·) Binary.Division.quotientFunction_natural first second
  refine ⟨time,bounded.trans ?_,ran⟩
  have encoded := arguments_length first second
  have power := Nat.pow_le_pow_left
    (show (arguments first second).length+1 ≤ 3*(first.length+second.length+1) by omega) 2
  have linear : first.length+second.length+1 ≤ (first.length+second.length+1)^2 := by nlinarith
  change 30*(180*((arguments first second).length+1)^2+(arguments first second).length+first.length+second.length+10) ≤ _
  nlinarith
end Counting.StackMachine.NaturalCall
end
section
namespace Counting.StackMachine.Signed
open Binary Arithmetic
def value (negative : Bool) (magnitude : List Bool) : Int :=
  Encoding.signedValue negative (Encoding.value magnitude)
def addBits (firstSign secondSign : Bool) (first second : List Bool) : Bool × List Bool :=
  if firstSign = secondSign then (firstSign,Arithmetic.addBits false first second)
  else if compareBits true first second then
    (secondSign,(subtractBits false second first).1)
  else (firstSign,(subtractBits false first second).1)
theorem addBits_value (firstSign secondSign : Bool) (first second : List Bool) :
    value (addBits firstSign secondSign first second).1
      (addBits firstSign secondSign first second).2 =
    value firstSign first + value secondSign second := by
  have sum := Arithmetic.addBits_value false first second
  simp only [Bool.toNat_false,Nat.add_zero] at sum
  have comparison := compareBits_le first second
  by_cases equal : firstSign = secondSign
  · subst secondSign
    simp only [addBits,ite_true,value,sum]
    cases firstSign <;> simp [Encoding.signedValue,add_comm]
  · by_cases ordered : compareBits true first second = true
    · have difference := subtractBits_of_le false second first
        (by simpa using comparison.mp ordered)
      simp only [Bool.false_eq_true,ite_false,Nat.add_zero] at difference
      simp only [addBits,if_neg equal,ordered,ite_true,value,difference]
      have order := comparison.mp ordered
      cases firstSign <;> cases secondSign <;> simp_all [Encoding.signedValue] <;> omega
    · have difference := subtractBits_of_le false first second
        (by have := comparison.not.mp ordered; simp only [Bool.false_eq_true,ite_false,Nat.add_zero]; omega)
      simp only [Bool.false_eq_true,ite_false,Nat.add_zero] at difference
      simp only [addBits,if_neg equal,if_neg ordered,value,difference]
      have order := comparison.not.mp ordered
      cases firstSign <;> cases secondSign <;> simp_all [Encoding.signedValue] <;> omega
theorem addBits_length (firstSign secondSign : Bool) (first second : List Bool) :
    (addBits firstSign secondSign first second).2.length ≤ first.length+second.length+1 := by
  unfold addBits
  split_ifs
  · exact Arithmetic.addBits_length false first second
  · simp only [subtractBits_length]; omega
  · simp only [subtractBits_length]; omega
end Counting.StackMachine.Signed
end
section
namespace Counting.StackMachine.Signed
open Routine Binary
set_option backward.isDefEq.respectTransparency false
def file (input first second firstSign secondSign result resultSign reversed flag : List Bool) :
    Fin 12 → List Bool :=
  ![input,result,first,second,[],[],reversed,[],firstSign,secondSign,resultSign,flag]
abbrev sumPart : Routine 10 := sequence
  (ofProgram (Binary.addProgram 9 2 3 6))
  (ofProgram (ListPrograms.reverseProgram 10 6 1))
def firstIndex (reverse : Bool) : Fin 12 := if reverse then 3 else 2
def secondIndex (reverse : Bool) : Fin 12 := if reverse then 2 else 3
abbrev differencePart (reverse : Bool) : Routine 10 := sequence
  (ofProgram (Binary.subtractProgram 9 (firstIndex reverse) (secondIndex reverse) 6))
  (ofProgram (ListPrograms.reverseProgram 10 6 1))
def compareRoles : Fin 6 ↪ Fin 12 where
  toFun := ![2,3,11,4,5,7]
  inj' := by decide
abbrev comparePart : Routine 10 := preservingComparison 6 compareRoles
theorem sum_executes (input first second : List Bool) :
    ∃ transitions ≤ 5*(first.length+second.length)+7,
      Executes sumPart (file input first second [] [] [] [] [] []) transitions
        (file input [] [] [] [] (Arithmetic.addBits false first second) [] [] []) := by
  obtain ⟨time,bounded,added⟩ := binary_add_executes 9 2 3 6 (by decide) (by decide) (by decide)
    (file input first second [] [] [] [] [] [])
  change Executes (ofProgram (Binary.addProgram 9 2 3 6))
    (file input first second [] [] [] [] [] []) time
    (Function.update (Function.update (Function.update (file input first second [] [] [] [] [] []) 2 []) 3 []) 6
      ((Arithmetic.addBits false first second).reverse++[])) at added
  have afterAdd : Function.update (Function.update (Function.update (file input first second [] [] [] [] [] []) 2 []) 3 []) 6
      ((Arithmetic.addBits false first second).reverse++[]) =
      file input [] [] [] [] [] [] (Arithmetic.addBits false first second).reverse [] := by
    funext r; fin_cases r <;> simp [file]
  simp +instances only [Binary.addProgram] at added
  rw [afterAdd] at added
  have reversed := reverse_executes 10 6 1 (by decide)
    (file input [] [] [] [] [] [] (Arithmetic.addBits false first second).reverse [])
  change Executes (ofProgram (ListPrograms.reverseProgram 10 6 1))
    (file input [] [] [] [] [] [] (Arithmetic.addBits false first second).reverse [])
    (2*(Arithmetic.addBits false first second).reverse.length+1)
    (Function.update (Function.update (file input [] [] [] [] [] [] (Arithmetic.addBits false first second).reverse []) 6 []) 1
      ((Arithmetic.addBits false first second).reverse.reverse++[])) at reversed
  have afterReverse : Function.update (Function.update
      (file input [] [] [] [] [] [] (Arithmetic.addBits false first second).reverse []) 6 []) 1
      ((Arithmetic.addBits false first second).reverse.reverse++[]) =
      file input [] [] [] [] (Arithmetic.addBits false first second) [] [] [] := by
    funext r; fin_cases r <;> simp [file]
  simp +instances only [ListPrograms.reverseProgram] at reversed
  rw [afterReverse] at reversed
  refine ⟨_,?_,added.sequence reversed⟩
  change time ≤ 3*(first.length+second.length)+3 at bounded
  have length := Arithmetic.addBits_length false first second
  simp only [List.length_reverse]
  omega
theorem difference_executes (reverse : Bool) (input first second : List Bool) :
    Executes (differencePart reverse) (file input first second [] [] [] [] [] [])
      (5*max first.length second.length+4)
      (file input [] [] [] []
        (subtractBits false (if reverse then second else first) (if reverse then first else second)).1 [] [] []) := by
  have distinct : firstIndex reverse ≠ secondIndex reverse := by cases reverse <;> decide
  have firstOut : firstIndex reverse ≠ 6 := by cases reverse <;> decide
  have secondOut : secondIndex reverse ≠ 6 := by cases reverse <;> decide
  have subtracted := binary_subtract_executes 9 (firstIndex reverse) (secondIndex reverse) 6
    distinct firstOut secondOut (file input first second [] [] [] [] [] [])
  have firstAt : file input first second [] [] [] [] [] [] (firstIndex reverse) =
      if reverse then second else first := by cases reverse <;> rfl
  have secondAt : file input first second [] [] [] [] [] [] (secondIndex reverse) =
      if reverse then first else second := by cases reverse <;> rfl
  rw [firstAt,secondAt] at subtracted
  let result := (subtractBits false (if reverse then second else first) (if reverse then first else second)).1
  change Executes (ofProgram (Binary.subtractProgram 9 (firstIndex reverse) (secondIndex reverse) 6))
    (file input first second [] [] [] [] [] [])
    (3*max (if reverse then second else first).length (if reverse then first else second).length+2)
    (Function.update (Function.update (Function.update (file input first second [] [] [] [] [] [])
      (firstIndex reverse) []) (secondIndex reverse) []) 6 (result.reverse++[])) at subtracted
  have afterSubtract : Function.update (Function.update (Function.update
      (file input first second [] [] [] [] [] []) (firstIndex reverse) []) (secondIndex reverse) []) 6
      (result.reverse++[]) = file input [] [] [] [] [] [] result.reverse [] := by
    funext r; cases reverse <;> fin_cases r <;> simp [file,firstIndex,secondIndex]
  simp +instances only [Binary.subtractProgram] at subtracted
  rw [afterSubtract] at subtracted
  have reversed := reverse_executes 10 6 1 (by decide) (file input [] [] [] [] [] [] result.reverse [])
  change Executes (ofProgram (ListPrograms.reverseProgram 10 6 1))
    (file input [] [] [] [] [] [] result.reverse []) (2*result.reverse.length+1)
    (Function.update (Function.update (file input [] [] [] [] [] [] result.reverse []) 6 []) 1
      (result.reverse.reverse++[])) at reversed
  have afterReverse : Function.update (Function.update (file input [] [] [] [] [] [] result.reverse []) 6 []) 1
      (result.reverse.reverse++[]) = file input [] [] [] [] result [] [] [] := by
    funext r; fin_cases r <;> simp [file]
  simp +instances only [ListPrograms.reverseProgram] at reversed
  rw [afterReverse] at reversed
  have composed := subtracted.sequence reversed
  have length : result.length = max first.length second.length := by
    dsimp only [result]
    rw [subtractBits_length]
    cases reverse <;> simp [max_comm]
  rw [List.length_reverse,length] at composed
  have cost : 3*max (if reverse then second else first).length
      (if reverse then first else second).length+2+1+(2*max first.length second.length+1) =
      5*max first.length second.length+4 := by
    cases reverse <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  rw [cost] at composed
  exact composed
theorem compare_executes (input first second : List Bool) :
    Executes comparePart (file input first second [] [] [] [] [] [])
      (preservingCompareCost first second)
      (file input first second [] [] [] [] [] [compareBits true first second]) := by
  have compared := preservingComparison_executes 6 compareRoles
    (file input first second [] [] [] [] [] []) rfl rfl rfl
  change Executes comparePart (file input first second [] [] [] [] [] [])
    (preservingCompareCost first second)
    (Function.update (file input first second [] [] [] [] [] []) 11 [compareBits true first second]) at compared
  have afterCompare : Function.update (file input first second [] [] [] [] [] []) 11 [compareBits true first second] =
      file input first second [] [] [] [] [] [compareBits true first second] := by
    funext r; fin_cases r <;> rfl
  rw [afterCompare] at compared
  exact compared
theorem sign_executes (sign : Bool) (input magnitude : List Bool) :
    Executes (pushBit (registers := 10) 10 sign) (file input [] [] [] [] magnitude [] [] []) 1
      (file input [] [] [] [] magnitude [sign] [] []) := by
  have executed := pushBit_executes (registers := 10) 10 sign (file input [] [] [] [] magnitude [] [] [])
  have finish : Function.update (file input [] [] [] [] magnitude [] [] []) 10 [sign] =
      file input [] [] [] [] magnitude [sign] [] [] := by
    funext r; fin_cases r <;> rfl
  change Executes _ _ 1 (Function.update (file input [] [] [] [] magnitude [] [] []) 10 [sign]) at executed
  rw [finish] at executed
  exact executed
end Counting.StackMachine.Signed
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Signed
open Routine Binary EncodingPrograms
theorem branch_bit {registers : Nat} (flag : Fin (registers+2))
    (yes no : Routine registers) (store result : Store registers) (bit : Bool) (time : Nat)
    (condition : store flag = [bit])
    (executed : Executes (if bit then yes else no) (Function.update store flag []) time result) :
    Executes (branchRoutine flag yes no) store (1+time) result := by
  cases bit
  · exact branch_executes_false flag yes no store result [] time condition executed
  · exact branch_executes_true flag yes no store result [] time condition executed
abbrev signedSum (sign : Bool) : Routine 10 := sequence sumPart (pushBit 10 sign)
abbrev signedDifference (reverse sign : Bool) : Routine 10 :=
  sequence (differencePart reverse) (pushBit 10 sign)
abbrev mixed (firstSign secondSign : Bool) : Routine 10 :=
  sequence comparePart (branchRoutine 11 (signedDifference true secondSign) (signedDifference false firstSign))
def signCase (firstSign secondSign : Bool) : Routine 10 :=
  if firstSign = secondSign then signedSum firstSign else mixed firstSign secondSign
abbrev dispatch (firstSign : Bool) : Routine 10 :=
  branchRoutine 9 (signCase firstSign true) (signCase firstSign false)
abbrev additionRoutine : Routine 10 := branchRoutine 8 (dispatch true) (dispatch false)
theorem mixed_executes (firstSign secondSign : Bool) (input first second : List Bool) :
    ∃ time ≤ 12*(first.length+second.length)+17,
      Executes (mixed firstSign secondSign) (file input first second [] [] [] [] [] []) time
        (file input [] [] [] []
          (if compareBits true first second then (subtractBits false second first).1 else (subtractBits false first second).1)
          [if compareBits true first second then secondSign else firstSign] [] []) := by
  have compared := compare_executes input first second
  have reset : Function.update
      (file input first second [] [] [] [] [] [compareBits true first second]) 11 [] =
      file input first second [] [] [] [] [] [] := by
    funext r; fin_cases r <;> rfl
  have selected : Executes
      (if compareBits true first second then signedDifference true secondSign else signedDifference false firstSign)
      (file input first second [] [] [] [] [] []) (5*max first.length second.length+6)
      (file input [] [] [] []
        (if compareBits true first second then (subtractBits false second first).1 else (subtractBits false first second).1)
        [if compareBits true first second then secondSign else firstSign] [] []) := by
    cases ordered : compareBits true first second with
    | false =>
        simpa only [Bool.false_eq_true,ite_false,show 5*max first.length second.length+4+1+1 = 5*max first.length second.length+6 by omega] using
          (difference_executes false input first second).sequence
            (sign_executes firstSign input (subtractBits false first second).1)
    | true =>
        simpa only [ite_true,show 5*max first.length second.length+4+1+1 = 5*max first.length second.length+6 by omega] using
          (difference_executes true input first second).sequence
            (sign_executes secondSign input (subtractBits false second first).1)
  have branched := branch_bit 11 (signedDifference true secondSign) (signedDifference false firstSign)
    (file input first second [] [] [] [] [] [compareBits true first second]) _
    (compareBits true first second) _ rfl (by rw [reset]; exact selected)
  refine ⟨_,?_,compared.sequence branched⟩
  have compareBound := preservingCompareCost_le first second
  omega
theorem signCase_executes (firstSign secondSign : Bool) (input first second : List Bool) :
    ∃ time ≤ 12*(first.length+second.length)+17,
      Executes (signCase firstSign secondSign) (file input first second [] [] [] [] [] []) time
        (file input [] [] [] [] (addBits firstSign secondSign first second).2
          [(addBits firstSign secondSign first second).1] [] []) := by
  by_cases same : firstSign = secondSign
  · obtain ⟨time,bounded,executed⟩ := sum_executes input first second
    have emitted := sign_executes firstSign input (Arithmetic.addBits false first second)
    refine ⟨time+1+1,?_,?_⟩
    · omega
    · simpa only [signCase,if_pos same,addBits] using executed.sequence emitted
  · obtain ⟨time,bounded,executed⟩ := mixed_executes firstSign secondSign input first second
    refine ⟨time,bounded,?_⟩
    simp only [signCase,if_neg same,addBits] at executed ⊢
    cases compared : compareBits true first second <;> simpa only [compared,Bool.false_eq_true,ite_false,ite_true] using executed
theorem addition_executes (firstSign secondSign : Bool) (input first second : List Bool) :
    ∃ time ≤ 12*(first.length+second.length)+19,
      Executes additionRoutine (file input first second [firstSign] [secondSign] [] [] [] []) time
        (file input [] [] [] [] (addBits firstSign secondSign first second).2
          [(addBits firstSign secondSign first second).1] [] []) := by
  obtain ⟨time,bounded,executed⟩ := signCase_executes firstSign secondSign input first second
  have secondReset : Function.update (file input first second [] [secondSign] [] [] [] []) 9 [] =
      file input first second [] [] [] [] [] [] := by
    funext r; fin_cases r <;> rfl
  have firstReset : Function.update (file input first second [firstSign] [secondSign] [] [] [] []) 8 [] =
      file input first second [] [secondSign] [] [] [] [] := by
    funext r; fin_cases r <;> rfl
  have secondDispatch := branch_bit 9 (signCase firstSign true) (signCase firstSign false)
    (file input first second [] [secondSign] [] [] [] [])
    (file input [] [] [] [] (addBits firstSign secondSign first second).2
      [(addBits firstSign secondSign first second).1] [] []) secondSign time rfl
    (by rw [secondReset]; cases secondSign <;> exact executed)
  have firstDispatch := branch_bit 8 (dispatch true) (dispatch false)
    (file input first second [firstSign] [secondSign] [] [] [] [])
    (file input [] [] [] [] (addBits firstSign secondSign first second).2
      [(addBits firstSign secondSign first second).1] [] []) firstSign (1+time) rfl
    (by rw [firstReset]; cases firstSign <;> exact secondDispatch)
  exact ⟨1+(1+time),by omega,firstDispatch⟩
end Counting.StackMachine.Signed
end
section
namespace Counting.StackMachine.Signed
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
abbrev readSign {registers : Nat} (source target : Fin (registers+2)) : Routine registers :=
  branchRoutine source (pushBit target true) (pushBit target false)
theorem readSign_executes {registers : Nat} (source target : Fin (registers+2))
    (distinct : source ≠ target) (store : Store registers) :
    Executes (readSign source target) store 2
      (Function.update (Function.update store source (store source).tail) target
        ((store source).headD false::store target)) := by
  have preserved : (Function.update store source (store source).tail) target = store target := by
    simp [Function.update_of_ne distinct.symm]
  have pushed (bit : Bool) := pushBit_executes target bit (Function.update store source (store source).tail)
  simp only [preserved] at pushed
  cases contents : store source with
  | nil =>
      have restored : Function.update store source (store source).tail = store := by
        simp only [contents,List.tail_nil]
        rw [← contents,Function.update_eq_self]
      have restoredEmpty : Function.update store source [] = store := by rw [← contents,Function.update_eq_self]
      simp only [List.tail_nil,restoredEmpty,List.headD_nil]
      exact
        branch_executes_empty source (pushBit target true) (pushBit target false) store
          (Function.update store target (false::store target)) 1 contents
          (by simpa only [restored] using pushed false)
  | cons bit rest =>
      cases bit
      · simpa only [List.tail_cons,List.headD_cons,contents] using
          branch_executes_false source (pushBit target true) (pushBit target false) store _ rest 1 contents
            (by simpa only [contents,List.tail_cons] using pushed false)
      · simpa only [List.tail_cons,List.headD_cons,contents] using
          branch_executes_true source (pushBit target true) (pushBit target false) store _ rest 1 contents
            (by simpa only [contents,List.tail_cons] using pushed true)
def readRoles (second : Bool) : Fin 5 ↪ Fin 12 where
  toFun := if second then ![0,3,9,7,11] else ![0,2,8,7,11]
  inj' := by cases second <;> decide
abbrev readMagnitude (second : Bool) : Routine 10 := sequence
  (ofProgram (flaggedProgram 8 0 ((readRoles second) 1) 7 11)) (clear 11)
abbrev readOperand (second : Bool) : Routine 10 :=
  sequence (readSign 0 ((readRoles second) 2)) (readMagnitude second)
def operandSign (input : List Bool) : Bool := input.headD false
def operandMagnitude (input : List Bool) : List Bool := unframePayload input.tail
def operandSuffix (input : List Bool) : List Bool := unframeSuffix input.tail
def operandResult (second : Bool) (store : Fin 12 → List Bool) : Fin 12 → List Bool :=
  Function.update
    (Function.update (Function.update store ((readRoles second) 2)
      (operandSign (store 0)::store ((readRoles second) 2))) 0 (operandSuffix (store 0)))
    ((readRoles second) 1) (operandMagnitude (store 0)++store ((readRoles second) 1))
theorem readOperand_executes (second : Bool) (store : Fin 12 → List Bool)
    (temp : store 7 = []) (flag : store 11 = []) :
    ∃ time ≤ 3*(store 0).length+10,
      Executes (readOperand second) store time (operandResult second store) := by
  have distinct (i j : Fin 5) (different : i ≠ j) : readRoles second i ≠ readRoles second j :=
    fun equal => different ((readRoles second).injective equal)
  have source : readRoles second 0 = 0 := by cases second <;> rfl
  have scratch : readRoles second 3 = 7 := by cases second <;> rfl
  have flagIndex : readRoles second 4 = 11 := by cases second <;> rfl
  have sourceSign : (0:Fin 12) ≠ readRoles second 2 := by rw [← source]; exact distinct 0 2 (by decide)
  let signed := Function.update (Function.update store 0 (store 0).tail) (readRoles second 2)
    ((store 0).headD false::store (readRoles second 2))
  have signRead := readSign_executes 0 (readRoles second 2) sourceSign store
  change Executes (readSign 0 (readRoles second 2)) store 2 signed at signRead
  have signedAt (r : Fin 12) (r0 : r ≠ 0) (rs : r ≠ readRoles second 2) : signed r = store r := by
    simp [signed,Function.update_of_ne,r0,rs]
  have signedSource : signed 0 = (store 0).tail := by simp [signed,sourceSign]
  have signedTemp : signed 7 = [] := by
    rw [signedAt 7 (by decide) (by rw [← scratch]; exact distinct 3 2 (by decide)),temp]
  have signedFlag : signed 11 = [] := by
    rw [signedAt 11 (by decide) (by rw [← flagIndex]; exact distinct 4 2 (by decide)),flag]
  have target0 : (0:Fin 12) ≠ readRoles second 1 := by rw [← source]; exact distinct 0 1 (by decide)
  have targetTemp : readRoles second 1 ≠ 7 := by rw [← scratch]; exact distinct 1 3 (by decide)
  have flagTarget : (11:Fin 12) ≠ readRoles second 1 := by rw [← flagIndex]; exact distinct 4 1 (by decide)
  obtain ⟨parseTime,parseBound,parsed⟩ := flagged_executes 8 0 (readRoles second 1) 7 11
    target0 (by decide) targetTemp (by decide) flagTarget (by decide) signed signedTemp
  rw [flagged_result_updates 8 0 (readRoles second 1) 7 11 target0 (by decide) targetTemp
    (by decide) flagTarget (by decide) signed signedTemp,signedSource,signedFlag] at parsed
  let middle := Function.update (Function.update signed 0 (unframeSuffix (store 0).tail))
    (readRoles second 1) (unframePayload (store 0).tail++signed (readRoles second 1))
  change Executes (ofProgram (flaggedProgram 8 0 (readRoles second 1) 7 11)) signed parseTime
    (Function.update middle 11 [(Encoding.unframe (store 0).tail).isSome]) at parsed
  have cleared := clear_executes (registers := 10) 11
    (Function.update middle 11 [(Encoding.unframe (store 0).tail).isSome])
  simp only [Function.update_self,List.length_cons,List.length_nil,Function.update_idem] at cleared
  have middleFlag : middle 11 = [] := by
    simp only [middle,Function.update_of_ne flagTarget,Function.update_of_ne (by decide : (11:Fin 12) ≠ 0),signedFlag]
  have final : Function.update middle 11 [] = operandResult second store := by
    rw [← middleFlag,Function.update_eq_self]
    have targetSign := distinct 1 2 (by decide)
    have targetSource := target0.symm
    dsimp only [middle,operandResult,operandSign,operandSuffix,operandMagnitude]
    rw [signedAt (readRoles second 1) targetSource targetSign]
    funext r
    by_cases isSource : r = 0
    · subst r; simp [signed,target0]
    · by_cases isSign : r = readRoles second 2
      · subst r; simp [signed,sourceSign.symm,targetSign.symm]
      · simp [signed,Function.update,isSource,isSign]
  rw [final] at cleared
  refine ⟨_,?_,signRead.sequence (parsed.sequence cleared)⟩
  rw [signedSource] at parseBound
  have smaller : (store 0).tail.length ≤ (store 0).length := by simp
  omega
theorem operand_length (input : List Bool) :
    (operandMagnitude input).length+(operandSuffix input).length ≤ input.length := by
  cases parsed : Encoding.unframe input.tail with
  | none => simp [operandMagnitude,operandSuffix,unframePayload,unframeSuffix,parsed]
  | some pair =>
      obtain ⟨payload,suffix⟩ := pair
      have split := Machine.unframe_sound input.tail payload suffix parsed
      have length := congrArg List.length split
      simp only [List.length_append,Encoding.frame_length] at length
      have tail : input.tail.length ≤ input.length := by simp
      simp only [operandMagnitude,operandSuffix,unframePayload,unframeSuffix,parsed,Option.map_some,Option.getD_some]
      omega
end Counting.StackMachine.Signed
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Signed
open Routine
abbrev parser : Routine 10 := sequence (readOperand false) (readOperand true)
abbrev parsedAddition : Routine 10 := sequence parser additionRoutine
def parsedFirst (input : List Bool) : Bool × List Bool := (operandSign input,operandMagnitude input)
def parsedSecond (input : List Bool) : Bool × List Bool := parsedFirst (operandSuffix input)
def parsedSuffix (input : List Bool) : List Bool := operandSuffix (operandSuffix input)
def sumPayload (input : List Bool) : Bool × List Bool :=
  addBits (parsedFirst input).1 (parsedSecond input).1 (parsedFirst input).2 (parsedSecond input).2
theorem parser_executes (input : List Bool) :
    ∃ time ≤ 6*input.length+21,
      Executes parser (file input [] [] [] [] [] [] [] []) time
        (file (parsedSuffix input) (parsedFirst input).2 (parsedSecond input).2
          [(parsedFirst input).1] [(parsedSecond input).1] [] [] [] []) := by
  obtain ⟨firstTime,firstBound,firstRun⟩ := readOperand_executes false (file input [] [] [] [] [] [] [] []) rfl rfl
  have firstResult : operandResult false (file input [] [] [] [] [] [] [] []) =
      file (operandSuffix input) (operandMagnitude input) [] [operandSign input] [] [] [] [] [] := by
    funext r; fin_cases r <;> simp [operandResult,file,readRoles]
  rw [firstResult] at firstRun
  obtain ⟨secondTime,secondBound,secondRun⟩ := readOperand_executes true
    (file (operandSuffix input) (operandMagnitude input) [] [operandSign input] [] [] [] [] []) rfl rfl
  have secondResult : operandResult true
      (file (operandSuffix input) (operandMagnitude input) [] [operandSign input] [] [] [] [] []) =
      file (parsedSuffix input) (parsedFirst input).2 (parsedSecond input).2
        [(parsedFirst input).1] [(parsedSecond input).1] [] [] [] [] := by
    funext r; fin_cases r <;> simp [operandResult,file,readRoles,parsedFirst,parsedSecond,parsedSuffix]
  rw [secondResult] at secondRun
  refine ⟨_,?_,firstRun.sequence secondRun⟩
  change firstTime ≤ 3*input.length+10 at firstBound
  change secondTime ≤ 3*(operandSuffix input).length+10 at secondBound
  have length := operand_length input
  omega
theorem parsed_lengths (input : List Bool) :
    (parsedFirst input).2.length+(parsedSecond input).2.length+(parsedSuffix input).length ≤ input.length := by
  have first := operand_length input
  have second := operand_length (operandSuffix input)
  change (operandMagnitude input).length+(operandMagnitude (operandSuffix input)).length+
    (operandSuffix (operandSuffix input)).length ≤ input.length
  omega
theorem sumPayload_length (input : List Bool) : (sumPayload input).2.length ≤ input.length+1 := by
  have bound := addBits_length (parsedFirst input).1 (parsedSecond input).1 (parsedFirst input).2 (parsedSecond input).2
  have lengths := parsed_lengths input
  exact bound.trans (by omega)
theorem parsed_addition_executes (input : List Bool) :
    ∃ time ≤ 18*input.length+41,
      Executes parsedAddition (file input [] [] [] [] [] [] [] []) time
        (file (parsedSuffix input) [] [] [] [] (sumPayload input).2 [(sumPayload input).1] [] []) := by
  obtain ⟨parseTime,parseBound,parsed⟩ := parser_executes input
  obtain ⟨addTime,addBound,added⟩ := addition_executes
    (parsedFirst input).1 (parsedSecond input).1 (parsedSuffix input) (parsedFirst input).2 (parsedSecond input).2
  refine ⟨_,?_,parsed.sequence added⟩
  have lengths := parsed_lengths input
  omega
def signedAdditionFunction (input : List Bool) : List Bool :=
  Encoding.integer.encode (value (parsedFirst input).1 (parsedFirst input).2+
    value (parsedSecond input).1 (parsedSecond input).2)
theorem sumPayload_value (input : List Bool) :
    value (sumPayload input).1 (sumPayload input).2 =
    value (parsedFirst input).1 (parsedFirst input).2+value (parsedSecond input).1 (parsedSecond input).2 :=
  addBits_value _ _ _ _
theorem parsedFirst_integer (integer : Int) (suffix : List Bool) :
    parsedFirst (Encoding.integer.encode integer++suffix) = (Encoding.negative integer,integer.natAbs.bits) := by
  simp [parsedFirst,operandSign,operandMagnitude,Encoding.integer_encode,Encoding.natural,
    EncodingPrograms.unframePayload]
theorem operandSuffix_integer (integer : Int) (suffix : List Bool) :
    operandSuffix (Encoding.integer.encode integer++suffix) = suffix := by
  simp [operandSuffix,Encoding.integer_encode,Encoding.natural,EncodingPrograms.unframeSuffix]
theorem signedAdditionFunction_integer (first second : Int) :
    signedAdditionFunction ((Encoding.product Encoding.integer Encoding.integer).encode (first,second)) =
      Encoding.integer.encode (first+second) := by
  change Encoding.integer.encode (value (parsedFirst (Encoding.integer.encode first++Encoding.integer.encode second)).1
    (parsedFirst (Encoding.integer.encode first++Encoding.integer.encode second)).2+
    value (parsedSecond (Encoding.integer.encode first++Encoding.integer.encode second)).1
    (parsedSecond (Encoding.integer.encode first++Encoding.integer.encode second)).2) = _
  rw [parsedFirst_integer]
  simp only [parsedSecond,operandSuffix_integer]
  have last := parsedFirst_integer second []
  simp only [List.append_nil] at last
  rw [last]
  simp only [value,Encoding.value_bits,Encoding.signedValue_negative_natAbs]
end Counting.StackMachine.Signed
end
section
namespace Counting.StackMachine.Signed
open Routine
set_option backward.isDefEq.respectTransparency false
def canonicalSign (sign : Bool) (magnitude : Nat) : Bool := if magnitude=0 then false else sign
theorem signed_natAbs (sign : Bool) (magnitude : Nat) :
    (Encoding.signedValue sign magnitude).natAbs = magnitude := by
  cases sign <;> simp [Encoding.signedValue]
theorem signed_negative (sign : Bool) (magnitude : Nat) :
    Encoding.negative (Encoding.signedValue sign magnitude) = canonicalSign sign magnitude := by
  cases sign <;> cases magnitude <;> simp [Encoding.negative,Encoding.signedValue,canonicalSign]
  all_goals omega
theorem signed_integer_encode (sign : Bool) (magnitude : Nat) :
    Encoding.integer.encode (Encoding.signedValue sign magnitude) =
      canonicalSign sign magnitude::Encoding.natural.encode magnitude := by
  rw [Encoding.integer_encode,signed_negative,signed_natAbs]
def fixSign : Routine 10 where
  states := 5
  code state := match state.val with
    | 0 => .pop 2 1 1 4
    | 1 => .push 2 false 2
    | 2 => .pop 10 3 3 3
    | 3 => .push 10 false 5
    | 4 => .push 2 true 5
    | _ => .halt
theorem fixSign_frame (input payload : List Bool) (sign : Bool) :
    Executes fixSign (file input (Encoding.frame payload) [] [] [] [] [sign] [] [])
      (if payload=[] then 4 else 2)
      (file input (Encoding.frame payload) [] [] [] [] [if payload=[] then false else sign] [] []) := by
  cases payload with
  | nil =>
      refine ⟨⟨5,file input (Encoding.frame []) [] [] [] [] [false] [] []⟩,?_,rfl,rfl⟩
      cases sign <;> apply congrArg some <;> apply congrArg (Config.mk _)
      all_goals funext r; fin_cases r <;> rfl
  | cons bit rest =>
      refine ⟨⟨5,file input (Encoding.frame (bit::rest)) [] [] [] [] [sign] [] []⟩,?_,rfl,rfl⟩
      apply congrArg some
      apply congrArg (Config.mk _)
      funext r; fin_cases r <;> rfl
theorem fixSign_executes (input : List Bool) (magnitude : Nat) (sign : Bool) :
    ∃ time ≤ 4,
      Executes fixSign (file input (Encoding.natural.encode magnitude) [] [] [] [] [sign] [] []) time
        (file input (Encoding.natural.encode magnitude) [] [] [] [] [canonicalSign sign magnitude] [] []) := by
  have zero : magnitude.bits=[] ↔ magnitude=0 := by
    constructor
    · intro equal
      have := congrArg Encoding.value equal
      simpa [Encoding.value] using this
    · rintro rfl; rfl
  refine ⟨if magnitude.bits=[] then 4 else 2,by split_ifs <;> omega,?_⟩
  simpa only [canonicalSign,zero,Encoding.natural] using fixSign_frame input magnitude.bits sign
abbrev formatMagnitude : Routine 10 := Normalize.formatRoutine 9 1 2 7
abbrev signFrame : Routine 10 := readSign 10 2
abbrev moveOutput : Routine 10 := Routine.move 9 2 1 7
abbrev formatOutput : Routine 10 := sequence formatMagnitude
  (sequence fixSign (sequence signFrame moveOutput))
theorem formatOutput_executes (input payload : List Bool) (sign : Bool) :
    ∃ time ≤ 17*payload.length+29,
      Executes formatOutput (file input [] [] [] [] payload [sign] [] []) time
        (file input [] [] [] [] (Encoding.integer.encode (value sign payload)) [] [] []) := by
  let magnitude := Encoding.value payload
  let framed := Encoding.natural.encode magnitude
  let signed := Encoding.integer.encode (value sign payload)
  have formatted := Normalize.format_executes 9 1 2 7 (by decide) (by decide) (by decide)
    (file input [] [] [] [] payload [sign] [] []) rfl
  change Executes formatMagnitude (file input [] [] [] [] payload [sign] [] [])
    (Normalize.formatCost payload)
    (Function.update (Function.update (file input [] [] [] [] payload [sign] [] []) 1 []) 2 (framed++[])) at formatted
  have formattedStore : Function.update (Function.update (file input [] [] [] [] payload [sign] [] []) 1 []) 2 (framed++[]) =
      file input framed [] [] [] [] [sign] [] [] := by
    funext r; fin_cases r <;> simp [file]
  rw [formattedStore] at formatted
  obtain ⟨fixTime,fixBound,fixed⟩ := fixSign_executes input magnitude sign
  have framedSign := readSign_executes (registers := 10) 10 2 (by decide)
    (file input framed [] [] [] [] [canonicalSign sign magnitude] [] [])
  change Executes signFrame (file input framed [] [] [] [] [canonicalSign sign magnitude] [] []) 2
    (Function.update (Function.update (file input framed [] [] [] [] [canonicalSign sign magnitude] [] []) 10 []) 2
      (canonicalSign sign magnitude::framed)) at framedSign
  have signStore : Function.update (Function.update
      (file input framed [] [] [] [] [canonicalSign sign magnitude] [] []) 10 []) 2
      (canonicalSign sign magnitude::framed) = file input signed [] [] [] [] [] [] [] := by
    have representation : signed = canonicalSign sign magnitude::framed := signed_integer_encode sign magnitude
    rw [representation]
    funext r; fin_cases r <;> rfl
  rw [signStore] at framedSign
  have moved := move_executes 9 2 1 7 (by decide) (by decide) (by decide)
    (file input signed [] [] [] [] [] [] []) rfl
  change Executes moveOutput (file input signed [] [] [] [] [] [] []) (6*signed.length+4)
    (Function.update (Function.update (file input signed [] [] [] [] [] [] []) 1 (signed++[])) 2 []) at moved
  have movedStore : Function.update (Function.update (file input signed [] [] [] [] [] [] []) 1 (signed++[])) 2 [] =
      file input [] [] [] [] signed [] [] [] := by
    funext r; fin_cases r <;> simp [file]
  rw [movedStore] at moved
  refine ⟨_,?_,formatted.sequence (fixed.sequence (framedSign.sequence moved))⟩
  have formatBound := Normalize.formatCost_le payload
  have naturalBound := Binary.natural_value_length payload
  have signedLength : signed.length ≤ 2*payload.length+2 := by
    change (Encoding.integer.encode (Encoding.signedValue sign (Encoding.value payload))).length ≤ _
    rw [signed_integer_encode,List.length_cons]
    omega
  omega
end Counting.StackMachine.Signed
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RationalArithmetic
open Signed
def reducedMagnitude (numerator denominator : Nat) : Nat :=
  if denominator=0 then 0 else numerator/Nat.gcd numerator denominator
def reducedDenominator (numerator denominator : Nat) : Nat :=
  if denominator=0 then 1 else denominator/Nat.gcd numerator denominator
theorem reduced_num (sign : Bool) (numerator denominator : Nat) :
    (mkRat (Encoding.signedValue sign numerator) denominator).num =
      Encoding.signedValue sign (reducedMagnitude numerator denominator) := by
  rw [Rat.num_mkRat,signed_natAbs,Nat.gcd_comm denominator numerator]
  by_cases zero : denominator=0
  · simp only [zero,ite_true,reducedMagnitude]
    cases sign <;> rfl
  · simp only [zero,ite_false,reducedMagnitude]
    cases sign
    · rfl
    · change (-(numerator:Int))/(Nat.gcd numerator denominator:Int) = -((numerator/Nat.gcd numerator denominator:Nat):Int)
      rw [Int.neg_ediv_of_dvd (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left numerator denominator))]
      rfl
theorem reduced_den (sign : Bool) (numerator denominator : Nat) :
    (mkRat (Encoding.signedValue sign numerator) denominator).den =
      reducedDenominator numerator denominator := by
  rw [Rat.den_mkRat,signed_natAbs,Nat.gcd_comm denominator numerator]
  rfl
theorem rational_encode_reduced (sign : Bool) (numerator denominator : Nat) :
    Encoding.rational.encode (mkRat (Encoding.signedValue sign numerator) denominator) =
      Encoding.integer.encode (Encoding.signedValue sign (reducedMagnitude numerator denominator))++
        Encoding.natural.encode (reducedDenominator numerator denominator) := by
  rw [Encoding.rational_encode,reduced_num,reduced_den]
theorem reducedMagnitude_size (numerator denominator : Nat) :
    (reducedMagnitude numerator denominator).size ≤ numerator.size := by
  unfold reducedMagnitude
  split_ifs
  · simp
  · exact Nat.size_le_size (Nat.div_le_self _ _)
theorem reducedDenominator_size (numerator denominator : Nat) :
    (reducedDenominator numerator denominator).size ≤ denominator.size+1 := by
  unfold reducedDenominator
  split_ifs
  · simp
  · exact (Nat.size_le_size (Nat.div_le_self _ _)).trans (Nat.le_succ _)
theorem reduced_encoding_length (sign : Bool) (numerator denominator : Nat) :
    (Encoding.rational.encode (mkRat (Encoding.signedValue sign numerator) denominator)).length ≤
      2*(numerator.size+denominator.size)+5 := by
  rw [Encoding.rational_length,reduced_num,reduced_den,signed_natAbs]
  have n := reducedMagnitude_size numerator denominator
  have d := reducedDenominator_size numerator denominator
  omega
end Counting.StackMachine.RationalArithmetic
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RationalArithmetic
open Routine Binary
def file (numerator denominator common reducedNum reducedDen sign : List Bool) : Fin 16 → List Bool :=
  ![numerator,denominator,common,reducedNum,reducedDen,sign,[],[],[],[],[],[],[],[],[],[]]
def gcdRoles : Fin 13 ↪ Fin 16 := ⟨![0,1,2,6,7,8,9,10,11,12,13,14,15],by decide⟩
def numeratorRoles : Fin 13 ↪ Fin 16 := ⟨![0,2,3,6,7,8,9,10,11,12,13,14,15],by decide⟩
def denominatorRoles : Fin 13 ↪ Fin 16 := ⟨![1,2,4,6,7,8,9,10,11,12,13,14,15],by decide⟩
abbrev computeGcd : Routine 14 := relocate NaturalCall.gcdRoutine gcdRoles
abbrev divideNumerator : Routine 14 := relocate NaturalCall.divisionRoutine numeratorRoles
abbrev divideDenominator : Routine 14 := relocate NaturalCall.divisionRoutine denominatorRoles
abbrev divisions : Routine 14 := sequence computeGcd (sequence divideNumerator divideDenominator)
theorem callAt_executes (routine : Routine 11) (roles : Fin 13 ↪ Fin 16)
    (store : Fin 16 → List Bool) (first second result : List Bool) (time : Nat)
    (restricted : store ∘ roles = NaturalCall.file first second [] [] [] [] [])
    (executed : Executes routine (NaturalCall.file first second [] [] [] [] []) time
      (NaturalCall.file first second result [] [] [] [])) :
    Executes (relocate routine roles) store time (Function.update store (roles 2) result) := by
  have output : NaturalCall.file first second result [] [] [] [] =
      Function.update (NaturalCall.file first second [] [] [] [] []) 2 result := by
    funext r; fin_cases r <;> rfl
  rw [output,← restricted] at executed
  have relocated := relocate_executes routine roles store time
    (Function.update (store ∘ roles) 2 result) executed
  rw [relocatedStore_update,relocatedStore_original] at relocated
  exact relocated
theorem gcd_executes (numerator denominator sign : List Bool) :
    ∃ time ≤ 820000*(numerator.length+denominator.length+1)^3,
      Executes computeGcd (file numerator denominator [] [] [] sign) time
        (file numerator denominator (Nat.gcd (Encoding.value numerator) (Encoding.value denominator)).bits [] [] sign) := by
  obtain ⟨time,bounded,ran⟩ := NaturalCall.gcd_executes numerator denominator
  have restricted : (file numerator denominator [] [] [] sign) ∘ gcdRoles =
      NaturalCall.file numerator denominator [] [] [] [] [] := by
    funext r; fin_cases r <;> rfl
  have lifted := callAt_executes NaturalCall.gcdRoutine gcdRoles (file numerator denominator [] [] [] sign)
    numerator denominator _ time restricted ran
  have result : Function.update (file numerator denominator [] [] [] sign) (gcdRoles 2)
      (Nat.gcd (Encoding.value numerator) (Encoding.value denominator)).bits =
      file numerator denominator (Nat.gcd (Encoding.value numerator) (Encoding.value denominator)).bits [] [] sign := by
    funext r; fin_cases r <;> rfl
  rw [result] at lifted
  exact ⟨time,bounded,lifted⟩
theorem numerator_executes (numerator denominator common sign : List Bool) :
    ∃ time ≤ 50000*(numerator.length+common.length+1)^2,
      Executes divideNumerator (file numerator denominator common [] [] sign) time
        (file numerator denominator common (Encoding.value numerator/Encoding.value common).bits [] sign) := by
  obtain ⟨time,bounded,ran⟩ := NaturalCall.division_executes numerator common
  have restricted : (file numerator denominator common [] [] sign) ∘ numeratorRoles =
      NaturalCall.file numerator common [] [] [] [] [] := by
    funext r; fin_cases r <;> rfl
  have lifted := callAt_executes NaturalCall.divisionRoutine numeratorRoles (file numerator denominator common [] [] sign)
    numerator common _ time restricted ran
  have result : Function.update (file numerator denominator common [] [] sign) (numeratorRoles 2)
      (Encoding.value numerator/Encoding.value common).bits =
      file numerator denominator common (Encoding.value numerator/Encoding.value common).bits [] sign := by
    funext r; fin_cases r <;> rfl
  rw [result] at lifted
  exact ⟨time,bounded,lifted⟩
theorem denominator_executes (numerator denominator common reduced sign : List Bool) :
    ∃ time ≤ 50000*(denominator.length+common.length+1)^2,
      Executes divideDenominator (file numerator denominator common reduced [] sign) time
        (file numerator denominator common reduced (Encoding.value denominator/Encoding.value common).bits sign) := by
  obtain ⟨time,bounded,ran⟩ := NaturalCall.division_executes denominator common
  have restricted : (file numerator denominator common reduced [] sign) ∘ denominatorRoles =
      NaturalCall.file denominator common [] [] [] [] [] := by
    funext r; fin_cases r <;> rfl
  have lifted := callAt_executes NaturalCall.divisionRoutine denominatorRoles (file numerator denominator common reduced [] sign)
    denominator common _ time restricted ran
  have result : Function.update (file numerator denominator common reduced [] sign) (denominatorRoles 2)
      (Encoding.value denominator/Encoding.value common).bits =
      file numerator denominator common reduced (Encoding.value denominator/Encoding.value common).bits sign := by
    funext r; fin_cases r <;> rfl
  rw [result] at lifted
  exact ⟨time,bounded,lifted⟩
theorem divisions_executes (numerator denominator sign : List Bool) :
    ∃ time ≤ 1300000*(numerator.length+denominator.length+1)^3,
      Executes divisions (file numerator denominator [] [] [] sign) time
        (file numerator denominator (Nat.gcd (Encoding.value numerator) (Encoding.value denominator)).bits
          (Encoding.value numerator/Nat.gcd (Encoding.value numerator) (Encoding.value denominator)).bits
          (Encoding.value denominator/Nat.gcd (Encoding.value numerator) (Encoding.value denominator)).bits sign) := by
  let common := Nat.gcd (Encoding.value numerator) (Encoding.value denominator)
  obtain ⟨gcdTime,gcdBound,gcdRan⟩ := gcd_executes numerator denominator sign
  obtain ⟨numeratorTime,numeratorBound,numeratorRan⟩ := numerator_executes numerator denominator common.bits sign
  obtain ⟨denominatorTime,denominatorBound,denominatorRan⟩ := denominator_executes numerator denominator common.bits
    (Encoding.value numerator/common).bits sign
  rw [Encoding.value_bits] at numeratorRan denominatorRan
  refine ⟨_,?_,gcdRan.sequence (numeratorRan.sequence denominatorRan)⟩
  have a := EncodingPrograms.normalize_length_le numerator
  have b := EncodingPrograms.normalize_length_le denominator
  rw [Arithmetic.normalize_eq_bits,Encoding.bits_length] at a b
  have commonBound := Binary.Gcd.gcd_size_le (Encoding.value numerator) (Encoding.value denominator)
  change common.size ≤ _ at commonBound
  rw [Encoding.bits_length] at numeratorBound denominatorBound
  have firstSquare := Nat.pow_le_pow_left
    (show numerator.length+common.size+1 ≤ 2*(numerator.length+denominator.length+1) by omega) 2
  have secondSquare := Nat.pow_le_pow_left
    (show denominator.length+common.size+1 ≤ 2*(numerator.length+denominator.length+1) by omega) 2
  have squareCube : (numerator.length+denominator.length+1)^2 ≤ (numerator.length+denominator.length+1)^3 := by nlinarith
  have positive := Nat.one_le_pow' 3 (numerator.length+denominator.length)
  nlinarith
end Counting.StackMachine.RationalArithmetic
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RationalArithmetic
open Routine Binary EncodingPrograms
def zeroRoles : Fin 6 ↪ Fin 16 := ⟨![1,6,9,10,11,12],by decide⟩
abbrev zeroTest : Routine 14 := preservingComparison 10 zeroRoles
abbrev zeroOutput : Routine 14 := sequence (clear 3) (sequence (clear 4) (pushBit 4 true))
abbrev guardZero : Routine 14 := sequence zeroTest (branchRoutine 9 zeroOutput (skip 14))
abbrev normalizationRoutine : Routine 14 := sequence divisions guardZero
theorem zeroOutput_executes (numerator denominator common reducedNum reducedDen sign : List Bool) :
    Executes zeroOutput (file numerator denominator common reducedNum reducedDen sign)
      (reducedNum.length+reducedDen.length+5)
      (file numerator denominator common [] [true] sign) := by
  have clearNum := clear_executes (registers := 14) 3 (file numerator denominator common reducedNum reducedDen sign)
  change Executes (clear 3) (file numerator denominator common reducedNum reducedDen sign) (reducedNum.length+1)
    (Function.update (file numerator denominator common reducedNum reducedDen sign) 3 []) at clearNum
  have numStore : Function.update (file numerator denominator common reducedNum reducedDen sign) 3 [] =
      file numerator denominator common [] reducedDen sign := by
    funext r; fin_cases r <;> rfl
  rw [numStore] at clearNum
  have clearDen := clear_executes (registers := 14) 4 (file numerator denominator common [] reducedDen sign)
  change Executes (clear 4) (file numerator denominator common [] reducedDen sign) (reducedDen.length+1)
    (Function.update (file numerator denominator common [] reducedDen sign) 4 []) at clearDen
  have denStore : Function.update (file numerator denominator common [] reducedDen sign) 4 [] =
      file numerator denominator common [] [] sign := by
    funext r; fin_cases r <;> rfl
  rw [denStore] at clearDen
  have emitted := pushBit_executes (registers := 14) 4 true (file numerator denominator common [] [] sign)
  change Executes (pushBit 4 true) (file numerator denominator common [] [] sign) 1
    (Function.update (file numerator denominator common [] [] sign) 4 [true]) at emitted
  have emitStore : Function.update (file numerator denominator common [] [] sign) 4 [true] =
      file numerator denominator common [] [true] sign := by
    funext r; fin_cases r <;> rfl
  rw [emitStore] at emitted
  have composed := clearNum.sequence (clearDen.sequence emitted)
  convert composed using 1
  omega
theorem guardZero_executes (numerator denominator common reducedNum reducedDen sign : List Bool) :
    ∃ time ≤ 8*(denominator.length+reducedNum.length+reducedDen.length+3),
      Executes guardZero (file numerator denominator common reducedNum reducedDen sign) time
        (if Encoding.value denominator=0 then file numerator denominator common [] [true] sign
         else file numerator denominator common reducedNum reducedDen sign) := by
  let store := file numerator denominator common reducedNum reducedDen sign
  have compared := preservingComparison_executes 10 zeroRoles store rfl rfl rfl
  change Executes zeroTest store (preservingCompareCost denominator [])
    (Function.update store 9 [compareBits true denominator []]) at compared
  have clean : Function.update store 9 [] = store := by
    funext r; fin_cases r <;> rfl
  have flagged : Function.update (Function.update store 9 [compareBits true denominator []]) 9 [] = store := by
    rw [Function.update_idem,clean]
  have comparison : compareBits true denominator [] = true ↔ Encoding.value denominator=0 := by
    simpa [Encoding.value] using compareBits_le denominator []
  by_cases zero : Encoding.value denominator=0
  · have isZero := comparison.mpr zero
    rw [isZero] at compared
    have zeroed := zeroOutput_executes numerator denominator common reducedNum reducedDen sign
    have chosen := branch_executes_true 9 zeroOutput (skip 14)
      (Function.update store 9 [true]) (file numerator denominator common [] [true] sign) []
      (reducedNum.length+reducedDen.length+5) (by simp)
      (by rw [Function.update_idem,clean]; exact zeroed)
    refine ⟨_,?_,by simpa only [if_pos zero] using compared.sequence chosen⟩
    have bound := preservingCompareCost_le denominator []
    simp only [List.length_nil,Nat.add_zero] at bound
    omega
  · have isNonzero : compareBits true denominator [] = false := Bool.eq_false_iff.mpr (comparison.not.mpr zero)
    rw [isNonzero] at compared
    have chosen := branch_executes_false 9 zeroOutput (skip 14)
      (Function.update store 9 [false]) store [] 0 (by simp)
      (by rw [Function.update_idem,clean]; exact skip_executes store)
    refine ⟨_,?_,by simpa only [if_neg zero] using compared.sequence chosen⟩
    have bound := preservingCompareCost_le denominator []
    simp only [List.length_nil,Nat.add_zero] at bound
    omega
theorem normalization_executes (numerator denominator sign : List Bool) :
    ∃ time ≤ 1400000*(numerator.length+denominator.length+1)^3,
      Executes normalizationRoutine (file numerator denominator [] [] [] sign) time
        (file numerator denominator (Nat.gcd (Encoding.value numerator) (Encoding.value denominator)).bits
          (reducedMagnitude (Encoding.value numerator) (Encoding.value denominator)).bits
          (reducedDenominator (Encoding.value numerator) (Encoding.value denominator)).bits sign) := by
  let common := Nat.gcd (Encoding.value numerator) (Encoding.value denominator)
  obtain ⟨divTime,divBound,divRan⟩ := divisions_executes numerator denominator sign
  obtain ⟨guardTime,guardBound,guardRan⟩ := guardZero_executes numerator denominator common.bits
    (Encoding.value numerator/common).bits (Encoding.value denominator/common).bits sign
  have result : (if Encoding.value denominator=0 then file numerator denominator common.bits [] [true] sign
      else file numerator denominator common.bits (Encoding.value numerator/common).bits (Encoding.value denominator/common).bits sign) =
      file numerator denominator common.bits
        (reducedMagnitude (Encoding.value numerator) (Encoding.value denominator)).bits
        (reducedDenominator (Encoding.value numerator) (Encoding.value denominator)).bits sign := by
    by_cases zero : Encoding.value denominator=0 <;> simp [reducedMagnitude,reducedDenominator,zero,common]
  rw [result] at guardRan
  refine ⟨_,?_,divRan.sequence guardRan⟩
  have a := EncodingPrograms.normalize_length_le numerator
  have b := EncodingPrograms.normalize_length_le denominator
  rw [Arithmetic.normalize_eq_bits,Encoding.bits_length] at a b
  have quotientA := Nat.size_le_size (Nat.div_le_self (Encoding.value numerator) common)
  have quotientB := Nat.size_le_size (Nat.div_le_self (Encoding.value denominator) common)
  rw [Encoding.bits_length,Encoding.bits_length] at guardBound
  have linear : numerator.length+denominator.length+1 ≤ (numerator.length+denominator.length+1)^3 := by
    have square := Nat.one_le_pow' 2 (numerator.length+denominator.length)
    have product := Nat.mul_le_mul_left (numerator.length+denominator.length+1) square
    nlinarith
  omega
end Counting.StackMachine.RationalArithmetic
end
section
namespace Counting.StackMachine.RationalArithmetic
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def parsed (input : List Bool) : PairParseResult := parsePair input.tail
def parsedSign (input : List Bool) : Bool := input.headD false
def normalizationFunction (input : List Bool) : List Bool :=
  Encoding.rational.encode (mkRat
    (Encoding.signedValue (parsedSign input) (Encoding.value (parsed input).first))
    (Encoding.value (parsed input).second))
def parseRoles : Fin 5 → Fin 16 := ![6,0,1,7,8]
abbrev moveInput : Routine 14 := move 13 0 6 7
abbrev rationalParser : Routine 14 := sequence moveInput
  (sequence (Signed.readSign 6 5)
    (sequence (pairRoutine 11 parseRoles) (sequence (clear 6) (clear 8))))
def parserFile (input numerator denominator sign status : List Bool) : Fin 16 → List Bool :=
  ![numerator,denominator,[],[],[],sign,input,[],status,[],[],[],[],[],[],[]]
theorem rationalParser_executes (input : List Bool) :
    ∃ time ≤ 13*input.length+28,
      Executes rationalParser (file input [] [] [] [] []) time
        (file (parsed input).first (parsed input).second [] [] [] [parsedSign input]) := by
  have moved := move_executes 13 0 6 7 (by decide) (by decide) (by decide)
    (file input [] [] [] [] []) rfl
  have moveStore : Function.update (Function.update (file input [] [] [] [] []) 6
      (input++[])) 0 [] = parserFile input [] [] [] [] := by
    funext r; fin_cases r <;> simp [file,parserFile]
  change Executes moveInput (file input [] [] [] [] []) (6*input.length+4)
    (Function.update (Function.update (file input [] [] [] [] []) 6 (input++[])) 0 []) at moved
  rw [moveStore] at moved
  have signed := Signed.readSign_executes (registers := 14) 6 5 (by decide)
    (parserFile input [] [] [] [])
  have signStore : Function.update (Function.update (parserFile input [] [] [] []) 6 input.tail) 5
      [input.headD false] = parserFile input.tail [] [] [parsedSign input] [] := by
    funext r; fin_cases r <;> rfl
  change Executes (Signed.readSign 6 5) (parserFile input [] [] [] []) 2
    (Function.update (Function.update (parserFile input [] [] [] []) 6 input.tail) 5
      [input.headD false]) at signed
  rw [signStore] at signed
  obtain ⟨parseTime,parseBound,ran⟩ := pair_executes_spec 11 parseRoles (by decide)
    (parserFile input.tail [] [] [parsedSign input] []) rfl
  have parseStore : pairExpected 11 parseRoles (parserFile input.tail [] [] [parsedSign input] []) =
      parserFile (parsed input).suffix (parsed input).first (parsed input).second
        [parsedSign input] [(parsed input).accepted] := by
    funext r; fin_cases r <;> simp [pairExpected,parseRoles,parserFile,parsed]
  rw [parseStore] at ran
  have clearedSuffix := clear_executes (registers := 14) 6
    (parserFile (parsed input).suffix (parsed input).first (parsed input).second
      [parsedSign input] [(parsed input).accepted])
  have suffixStore : Function.update
      (parserFile (parsed input).suffix (parsed input).first (parsed input).second
        [parsedSign input] [(parsed input).accepted]) 6 [] =
      parserFile [] (parsed input).first (parsed input).second [parsedSign input] [(parsed input).accepted] := by
    funext r; fin_cases r <;> rfl
  change Executes (clear 6) _ ((parsed input).suffix.length+1) _ at clearedSuffix
  rw [suffixStore] at clearedSuffix
  have clearedFlag := clear_executes (registers := 14) 8
    (parserFile [] (parsed input).first (parsed input).second [parsedSign input] [(parsed input).accepted])
  have finalStore : Function.update
      (parserFile [] (parsed input).first (parsed input).second [parsedSign input] [(parsed input).accepted]) 8 [] =
      file (parsed input).first (parsed input).second [] [] [] [parsedSign input] := by
    funext r; fin_cases r <;> rfl
  change Executes (clear 8) _ 2 _ at clearedFlag
  rw [finalStore] at clearedFlag
  refine ⟨_,?_,moved.sequence (signed.sequence (ran.sequence (clearedSuffix.sequence clearedFlag)))⟩
  change parseTime ≤ 6*input.tail.length+13 at parseBound
  have lengths := parsePair_length_bound input.tail
  change (parsed input).first.length+(parsed input).second.length+(parsed input).suffix.length ≤ input.tail.length at lengths
  have tail : input.tail.length ≤ input.length := by simp
  omega
theorem parsed_lengths (input : List Bool) :
    (parsed input).first.length+(parsed input).second.length ≤ input.length := by
  have bounded := parsePair_length_bound input.tail
  have tail : input.tail.length ≤ input.length := by simp
  change (parsed input).first.length+(parsed input).second.length+(parsed input).suffix.length ≤ input.tail.length at bounded
  omega
theorem normalizationFunction_raw (sign : Bool) (numerator denominator : Nat) (suffix : List Bool) :
    normalizationFunction (sign::(Encoding.natural.encode numerator++Encoding.natural.encode denominator++suffix)) =
      Encoding.rational.encode (mkRat (Encoding.signedValue sign numerator) denominator) := by
  simp only [normalizationFunction,parsedSign,List.headD_cons,parsed,List.tail_cons,
    Encoding.natural,parsePair_frames,Encoding.value_bits]
theorem normalizationFunction_rational (value : Rat) :
    normalizationFunction (Encoding.rational.encode value) = Encoding.rational.encode value := by
  rw [Encoding.rational_encode,Encoding.integer_encode,List.cons_append]
  have raw := normalizationFunction_raw (Encoding.negative value.num) value.num.natAbs value.den []
  simp only [List.append_nil,Encoding.signedValue_negative_natAbs,Rat.mkRat_self] at raw
  exact raw
end Counting.StackMachine.RationalArithmetic
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Routine
theorem relocatedStore_eq {registers targets : Nat} (address : Fin registers ↪ Fin targets)
    (base target : Fin targets → List Bool) (localStore : Fin registers → List Bool)
    (inside : ∀ source, target (address source) = localStore source)
    (outside : ∀ register, (∀ source, address source ≠ register) → target register = base register) :
    relocatedStore address base localStore = target := by
  funext register
  by_cases member : ∃ source, address source = register
  · obtain ⟨source,rfl⟩ := member
    rw [relocatedStore_at,inside]
  · rw [relocatedStore_outside address base localStore register (not_exists.mp member)]
    exact (outside register (not_exists.mp member)).symm
theorem relocate_executes_frame {registers targets : Nat} (routine : Routine registers)
    (address : Fin (registers+2) ↪ Fin (targets+2))
    (store target : Fin (targets+2) → List Bool)
    (localInput localOutput : Fin (registers+2) → List Bool) (time : Nat)
    (restricted : store ∘ address = localInput)
    (inside : ∀ source, target (address source) = localOutput source)
    (outside : ∀ register, (∀ source, address source ≠ register) → target register = store register)
    (executed : Executes routine localInput time localOutput) :
    Executes (relocate routine address) store time target := by
  have result := relocate_executes routine address store time localOutput (by
    rw [restricted]
    exact executed)
  rw [relocatedStore_eq address store target localOutput inside outside] at result
  exact result
end Counting.StackMachine.Routine
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RationalArithmetic.Reader
open Routine EncodingPrograms
def file (input numerator denominator sign flag : List Bool) : Fin 6 → List Bool :=
  ![input,numerator,denominator,sign,[],flag]
def roles : Fin 5 → Fin 6 := ![0,1,2,4,5]
abbrev reader : Routine 4 := sequence (Signed.readSign 0 3)
  (sequence (pairRoutine 1 roles) (clear 5))
theorem reader_executes (input : List Bool) :
    ∃ time ≤ 6*input.length+19,
      Executes reader (file input [] [] [] []) time
        (file (parsed input).suffix (parsed input).first (parsed input).second [parsedSign input] []) := by
  have signed := Signed.readSign_executes (registers := 4) 0 3 (by decide) (file input [] [] [] [])
  have signedStore : Function.update (Function.update (file input [] [] [] []) 0 input.tail) 3 [input.headD false] =
      file input.tail [] [] [parsedSign input] [] := by
    funext r; fin_cases r <;> simp [file,parsedSign]
  change Executes (Signed.readSign 0 3) _ 2
    (Function.update (Function.update (file input [] [] [] []) 0 input.tail) 3 [input.headD false]) at signed
  rw [signedStore] at signed
  obtain ⟨parseTime,parseBound,ran⟩ := pair_executes_spec 1 roles (by decide)
    (file input.tail [] [] [parsedSign input] []) rfl
  have parsedStore : pairExpected 1 roles (file input.tail [] [] [parsedSign input] []) =
      file (parsed input).suffix (parsed input).first (parsed input).second [parsedSign input] [(parsed input).accepted] := by
    funext r; fin_cases r <;> simp [pairExpected,roles,file,parsed]
  rw [parsedStore] at ran
  have cleared := clear_executes (registers := 4) 5
    (file (parsed input).suffix (parsed input).first (parsed input).second [parsedSign input] [(parsed input).accepted])
  have clearedStore : Function.update
      (file (parsed input).suffix (parsed input).first (parsed input).second [parsedSign input] [(parsed input).accepted]) 5 [] =
      file (parsed input).suffix (parsed input).first (parsed input).second [parsedSign input] [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes (clear 5) _ 2 _ at cleared
  rw [clearedStore] at cleared
  refine ⟨_,?_,signed.sequence (ran.sequence cleared)⟩
  change parseTime ≤ 6*input.tail.length+13 at parseBound
  have tail : input.tail.length ≤ input.length := by simp
  omega
end Counting.StackMachine.RationalArithmetic.Reader
end


