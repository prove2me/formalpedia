-- Prove2me | Definitions.hex_b9.hex_dc.Def_ADDN_MC_03
-- name    : ADDN_MC_03
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:43:41.157045+00:00
-- url     : https://prove2.me/theorems/b9dc63a3-0b1e-5943-8239-14e8c2403414
-- title:
--   ADDN library part MC-3
-- statement:
--   Part 3 of the linear chain `MC` (continuing chain `LB`) of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackRationalPair`, `Counting.StackRationalPairSpec`, `Counting.StackRationalPredicates`, `Counting.StackRationalPredicateSpec`, `Counting.StackRationalToNat`, `Counting.StackRationalPositiveIntegral`, `Counting.PositiveNaturalsSpec`, `Counting.StackProtocolScheduleFields`, `Counting.StackProtocolScheduleActions`, `Counting.StackProtocolScheduleCandidates`, `Counting.StackProtocolScheduleControl`, `Counting.StackRoutineIsolateHalt`, `Counting.StackProtocolScheduleComplete`, `Counting.EncodingDag`, `Counting.StackAuditPrefixInput`, `Counting.StackEncodingGuards`, `Counting.StackDagGuards`, `Counting.StackDagDistinctGuard`, `Counting.StackEncodingBoundedCountSpec`, `Counting.StackUnaryMultiply`, `Counting.StackUnaryPower`, `Counting.StackEmitNatural`, `Counting.StackEncodingCountBody`, `Counting.StackEncodingLoop`, `Counting.StackEncodingCountLoop`, `Counting.StackEncodingCountReport`, `Counting.StackEncodingBoundedCount`, `Counting.StackEncodingBoundedNatural`, `Counting.StackDagParentIndex`, `Counting.StackDagPrepareParent`, `Counting.StackEncodingListItem`, `Counting.StackEncodingListSemantics`, `Counting.StackEncodingListCheck`, `Counting.StackEncodingParser`, `Counting.StackEncodingParserProduct`, `Counting.StackEncodingParserNatural`, `Counting.StackEncodingParserBoolean`, `Counting.StackEncodingParserTransport`, `Counting.StackEncodingParserMany`, `Counting.StackEncodingParserLoop`, `Counting.StackEncodingListHeader`, `Counting.StackEncodingParserListPrepare`, `Counting.StackEncodingParserListEffect`, `Counting.StackEncodingParserList` in dependency order, each wrapped in its own section; it imports only the previous part.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_91.hex_af.Def_ADDN_MC_02

section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RationalArithmetic.Pair
open Routine
def file (a b c d sa sc input : List Bool) : Fin 9 → List Bool := ![a,b,c,d,sa,sc,input,[],[]]
def firstRoles : Fin 6 ↪ Fin 9 := ⟨![6,0,1,4,7,8],by decide⟩
def secondRoles : Fin 6 ↪ Fin 9 := ⟨![6,2,3,5,7,8],by decide⟩
abbrev firstReader : Routine 7 := relocate Reader.reader firstRoles
abbrev secondReader : Routine 7 := relocate Reader.reader secondRoles
abbrev parser : Routine 7 := sequence (move 6 0 6 7)
  (sequence firstReader (sequence secondReader (clear 6)))
def secondInput (input : List Bool) : List Bool := (parsed input).suffix
def first (input : List Bool) : EncodingPrograms.PairParseResult := parsed input
def second (input : List Bool) : EncodingPrograms.PairParseResult := parsed (secondInput input)
def firstSign (input : List Bool) : Bool := parsedSign input
def secondSign (input : List Bool) : Bool := parsedSign (secondInput input)
def result (input : List Bool) : Fin 9 → List Bool :=
  file (first input).first (first input).second (second input).first (second input).second
    [firstSign input] [secondSign input] []
theorem first_executes (input : List Bool) :
    ∃ time ≤ 6*input.length+19,
      Executes firstReader (file [] [] [] [] [] [] input) time
        (file (first input).first (first input).second [] [] [firstSign input] [] (secondInput input)) := by
  obtain ⟨time,bounded,ran⟩ := Reader.reader_executes input
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame Reader.reader firstRoles _ _ _ _ time _ _ _ ran
  · funext r; fin_cases r <;> simp [file,Reader.file,firstRoles]
  · intro r; fin_cases r <;> simp [file,Reader.file,firstRoles,first,firstSign,secondInput]
  · intro r outside
    fin_cases r
    · exact False.elim (outside 1 rfl)
    · exact False.elim (outside 2 rfl)
    · simp [file]
    · simp [file]
    · exact False.elim (outside 3 rfl)
    · simp [file]
    · exact False.elim (outside 0 rfl)
    all_goals simp [file]
theorem second_executes (a b sa input : List Bool) :
    ∃ time ≤ 6*input.length+19,
      Executes secondReader (file a b [] [] sa [] input) time
        (file a b (parsed input).first (parsed input).second sa [parsedSign input] (parsed input).suffix) := by
  obtain ⟨time,bounded,ran⟩ := Reader.reader_executes input
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame Reader.reader secondRoles _ _ _ _ time _ _ _ ran
  · funext r; fin_cases r <;> simp [file,Reader.file,secondRoles]
  · intro r; fin_cases r <;> simp [file,Reader.file,secondRoles]
  · intro r outside
    fin_cases r
    · simp [file]
    · simp [file]
    · exact False.elim (outside 1 rfl)
    · exact False.elim (outside 2 rfl)
    · simp [file]
    · exact False.elim (outside 3 rfl)
    · exact False.elim (outside 0 rfl)
    all_goals simp [file]
theorem parsed_lengths (input : List Bool) :
    (first input).first.length+(first input).second.length+
      (second input).first.length+(second input).second.length+(second input).suffix.length ≤ input.length := by
  have firstBound := EncodingPrograms.parsePair_length_bound input.tail
  have secondBound := EncodingPrograms.parsePair_length_bound (secondInput input).tail
  have firstTail : input.tail.length ≤ input.length := by simp
  have secondTail : (secondInput input).tail.length ≤ (secondInput input).length := by simp
  change (first input).first.length+(first input).second.length+(secondInput input).length ≤ input.tail.length at firstBound
  change (second input).first.length+(second input).second.length+(second input).suffix.length ≤ (secondInput input).tail.length at secondBound
  omega
theorem parser_executes (input : List Bool) :
    ∃ time ≤ 19*input.length+46,
      Executes parser (file input [] [] [] [] [] []) time (result input) := by
  have moved := move_executes 6 0 6 7 (by decide) (by decide) (by decide) (file input [] [] [] [] [] []) rfl
  have movedStore : Function.update (Function.update (file input [] [] [] [] [] []) 6 (input++[])) 0 [] =
      file [] [] [] [] [] [] input := by
    funext r; fin_cases r <;> simp [file]
  change Executes (move 6 0 6 7) _ (6*input.length+4)
    (Function.update (Function.update (file input [] [] [] [] [] []) 6 (input++[])) 0 []) at moved
  rw [movedStore] at moved
  obtain ⟨firstTime,firstBound,firstRan⟩ := first_executes input
  obtain ⟨secondTime,secondBound,secondRan⟩ := second_executes (first input).first (first input).second [firstSign input] (secondInput input)
  have cleared := clear_executes (registers := 7) 6
    (file (first input).first (first input).second (second input).first (second input).second
      [firstSign input] [secondSign input] (second input).suffix)
  have clearStore : Function.update
      (file (first input).first (first input).second (second input).first (second input).second
        [firstSign input] [secondSign input] (second input).suffix) 6 [] = result input := by
    funext r; fin_cases r <;> simp [file,result]
  change Executes (clear 6) _ ((second input).suffix.length+1) _ at cleared
  rw [clearStore] at cleared
  refine ⟨_,?_,moved.sequence (firstRan.sequence (secondRan.sequence cleared))⟩
  have split := EncodingPrograms.parsePair_length_bound input.tail
  have tail : input.tail.length ≤ input.length := by simp
  change _+_+(secondInput input).length ≤ _ at split
  have lengths := parsed_lengths input
  omega
end Counting.StackMachine.RationalArithmetic.Pair
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RationalArithmetic.Pair
def firstValue (input : List Bool) : Rat := mkRat
  (Encoding.signedValue (firstSign input) (Encoding.value (first input).first))
  (Encoding.value (first input).second)
def secondValue (input : List Bool) : Rat := mkRat
  (Encoding.signedValue (secondSign input) (Encoding.value (second input).first))
  (Encoding.value (second input).second)
theorem parsed_rational (value : Rat) (suffix : List Bool) :
    parsed (Encoding.rational.encode value++suffix) =
      ⟨value.num.natAbs.bits,value.den.bits,suffix,true⟩ := by
  simp only [Encoding.rational_encode,Encoding.integer_encode,List.cons_append,
    parsed,List.tail_cons,Encoding.natural,EncodingPrograms.parsePair_frames]
theorem sign_rational (value : Rat) (suffix : List Bool) :
    parsedSign (Encoding.rational.encode value++suffix) = Encoding.negative value.num := by
  simp only [Encoding.rational_encode,Encoding.integer_encode,List.cons_append,
    parsedSign,List.headD_cons]
theorem first_rationals (a b : Rat) :
    first ((Encoding.product Encoding.rational Encoding.rational).encode (a,b)) =
      ⟨a.num.natAbs.bits,a.den.bits,Encoding.rational.encode b,true⟩ :=
  parsed_rational a (Encoding.rational.encode b)
theorem second_rationals (a b : Rat) :
    second ((Encoding.product Encoding.rational Encoding.rational).encode (a,b)) =
      ⟨b.num.natAbs.bits,b.den.bits,[],true⟩ := by
  change parsed (first ((Encoding.product Encoding.rational Encoding.rational).encode (a,b))).suffix = _
  rw [first_rationals]
  simpa only [List.append_nil] using parsed_rational b []
theorem firstSign_rationals (a b : Rat) :
    firstSign ((Encoding.product Encoding.rational Encoding.rational).encode (a,b)) = Encoding.negative a.num :=
  sign_rational a (Encoding.rational.encode b)
theorem secondSign_rationals (a b : Rat) :
    secondSign ((Encoding.product Encoding.rational Encoding.rational).encode (a,b)) = Encoding.negative b.num := by
  change parsedSign (first ((Encoding.product Encoding.rational Encoding.rational).encode (a,b))).suffix = _
  rw [first_rationals]
  simpa only [List.append_nil] using sign_rational b []
theorem values_rationals (a b : Rat) :
    firstValue ((Encoding.product Encoding.rational Encoding.rational).encode (a,b)) = a ∧
    secondValue ((Encoding.product Encoding.rational Encoding.rational).encode (a,b)) = b := by
  simp only [firstValue,secondValue,first_rationals,second_rationals,firstSign_rationals,secondSign_rationals,
    Encoding.value_bits,Encoding.signedValue_negative_natAbs,Rat.mkRat_self,and_self]
end Counting.StackMachine.RationalArithmetic.Pair
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RationalArithmetic.Predicates
open Routine
inductive Kind where
  | zero | negative | positive | integral
  deriving DecidableEq
def check : Kind → List Bool → List Bool → Bool → Bool
  | .zero, numerator, _, _ => numerator.isEmpty
  | .negative, _, _, sign => sign
  | .positive, numerator, _, sign => !sign && !numerator.isEmpty
  | .integral, _, denominator, _ => denominator == [true]
def numAfter (kind : Kind) (num : List Bool) (sign : Bool) : List Bool :=
  if kind=.zero ∨ (kind=.positive ∧ sign=false) then num.tail else num
def denAfter (kind : Kind) (den : List Bool) : List Bool :=
  if kind=.integral then if den.headD false then den.tail.tail else den.tail else den
def signAfter (kind : Kind) (sign : Bool) : List Bool :=
  if kind=.negative ∨ kind=.positive then [] else [sign]
def test (kind : Kind) : Routine 14 where
  states := 7
  code state := match state.val with
    | 0 => match kind with
      | .zero => .pop 0 5 6 6
      | .negative => .pop 5 6 6 5
      | .positive => .pop 5 2 2 6
      | .integral => .pop 1 6 6 3
    | 2 => .pop 0 6 5 5
    | 3 => .pop 1 5 6 6
    | 5 => .push 2 true 7
    | 6 => .push 2 false 7
    | _ => .halt
def testCost (kind : Kind) (den : List Bool) (sign : Bool) : Nat :=
  match kind with
  | .zero | .negative => 2
  | .positive => if sign then 2 else 3
  | .integral => if den.headD false then 3 else 2
theorem test_executes (kind : Kind) (num den : List Bool) (sign : Bool) :
    Executes (test kind) (file num den [] [] [] [sign]) (testCost kind den sign)
      (file (numAfter kind num sign) (denAfter kind den) [check kind num den sign] [] [] (signAfter kind sign)) := by
  refine ⟨⟨7,_⟩,?_,rfl,rfl⟩
  cases kind with
  | zero =>
    cases num with
    | nil => apply congrArg some; apply congrArg (Config.mk _); funext r; fin_cases r <;> rfl
    | cons bit rest =>
        cases bit <;> apply congrArg some <;> apply congrArg (Config.mk _)
        all_goals funext r; fin_cases r <;> rfl
  | negative =>
    cases sign <;> apply congrArg some <;> apply congrArg (Config.mk _)
    all_goals funext r; fin_cases r <;> rfl
  | positive =>
    cases sign
    · cases num with
      | nil => apply congrArg some; apply congrArg (Config.mk _); funext r; fin_cases r <;> rfl
      | cons bit rest =>
          cases bit <;> apply congrArg some <;> apply congrArg (Config.mk _)
          all_goals funext r; fin_cases r <;> rfl
    · apply congrArg some; apply congrArg (Config.mk _); funext r; fin_cases r <;> rfl
  | integral =>
    cases den with
    | nil => apply congrArg some; apply congrArg (Config.mk _); funext r; fin_cases r <;> rfl
    | cons bit rest =>
      cases bit
      · apply congrArg some; apply congrArg (Config.mk _); funext r; fin_cases r <;> rfl
      · cases rest with
        | nil => apply congrArg some; apply congrArg (Config.mk _); funext r; fin_cases r <;> rfl
        | cons bit rest =>
            cases bit <;> apply congrArg some <;> apply congrArg (Config.mk _)
            all_goals funext r; fin_cases r <;> rfl
theorem testCost_le (kind : Kind) (den : List Bool) (sign : Bool) : testCost kind den sign ≤ 3 := by
  cases kind <;> simp [testCost]
  · split <;> omega
  · split <;> omega
theorem denAfter_length (kind : Kind) (den : List Bool) : (denAfter kind den).length ≤ den.length := by
  unfold denAfter
  split
  · split
    · simp
      omega
    · simp
  · rfl
abbrev output : Routine 14 := sequence (clear 1) (move 13 2 1 7)
abbrev routine (kind : Kind) : Routine 14 := sequence rationalParser (sequence (test kind) output)
def predicate (kind : Kind) (input : List Bool) : Bool :=
  check kind (parsed input).first (parsed input).second (parsedSign input)
theorem output_executes (num den sign : List Bool) (flag : Bool) :
    Executes output (file num den [flag] [] [] sign) (den.length+12)
      (file num [flag] [] [] [] sign) := by
  have cleared := clear_executes (registers := 14) 1 (file num den [flag] [] [] sign)
  have clearStore : Function.update (file num den [flag] [] [] sign) 1 [] = file num [] [flag] [] [] sign := by
    funext r; fin_cases r <;> simp [file]
  change Executes (clear 1) _ (den.length+1) (Function.update (file num den [flag] [] [] sign) 1 []) at cleared
  rw [clearStore] at cleared
  have moved := move_executes 13 2 1 7 (by decide) (by decide) (by decide) (file num [] [flag] [] [] sign) rfl
  have moveStore : Function.update (Function.update (file num [] [flag] [] [] sign) 1 ([flag]++[])) 2 [] =
      file num [flag] [] [] [] sign := by
    funext r; fin_cases r <;> simp [file]
  change Executes (move 13 2 1 7) _ 10
    (Function.update (Function.update (file num [] [flag] [] [] sign) 1 ([flag]++[])) 2 []) at moved
  rw [moveStore] at moved
  convert cleared.sequence moved using 1
theorem predicate_computes (kind : Kind) : ComputesIn (routine kind).program
    (fun input => Encoding.boolean.encode (predicate kind input)) (Complexity.polynomial 50 1) := by
  intro input
  obtain ⟨parseTime,parseBound,parsedRun⟩ := rationalParser_executes input
  let num := (parsed input).first
  let den := (parsed input).second
  let sign := parsedSign input
  have tested := test_executes kind num den sign
  have formatted := output_executes (numAfter kind num sign) (denAfter kind den) (signAfter kind sign) (check kind num den sign)
  obtain ⟨finish,ran,halted,stored⟩ := parsedRun.sequence (tested.sequence formatted)
  refine ⟨parseTime+1+(testCost kind den sign+1+((denAfter kind den).length+12)),finish,?_,⟨?_,halted⟩,?_⟩
  · have cost := testCost_le kind den sign
    have remaining := denAfter_length kind den
    have lengths := parsed_lengths input
    change num.length+den.length ≤ input.length at lengths
    change _ ≤ 50*(input.length+1)^1
    simp only [pow_one]
    omega
  · have start : initial (routine kind).program input = ⟨0,file input [] [] [] [] []⟩ := by
      apply congrArg (Config.mk _)
      funext r; fin_cases r <;> rfl
    rw [start]
    exact ran
  · rw [stored]
    rfl
end Counting.StackMachine.RationalArithmetic.Predicates
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RationalArithmetic.Predicates
theorem bits_empty (n : Nat) : n.bits.isEmpty = decide (n=0) := by
  have empty : n.bits=[] ↔ n=0 := by
    constructor
    · intro equal
      exact Encoding.bits_injective (show n.bits=Nat.bits 0 from equal)
    · rintro rfl; rfl
  apply Bool.eq_iff_iff.mpr
  simp [empty]
theorem canonical_predicate (kind : Kind) (value : Rat) :
    predicate kind (Encoding.rational.encode value) =
      check kind value.num.natAbs.bits value.den.bits (Encoding.negative value.num) := by
  have parsed := Pair.parsed_rational value []
  have signed := Pair.sign_rational value []
  simp only [List.append_nil] at parsed signed
  simp only [predicate,parsed,signed]
theorem zero_correct (value : Rat) : predicate .zero (Encoding.rational.encode value) = decide (value=0) := by
  rw [canonical_predicate]
  simp only [check,bits_empty,Int.natAbs_eq_zero,Rat.num_eq_zero]
theorem negative_correct (value : Rat) : predicate .negative (Encoding.rational.encode value) = decide (value<0) := by
  rw [canonical_predicate]
  simp only [check,Encoding.negative,Rat.num_neg]
theorem positive_correct (value : Rat) : predicate .positive (Encoding.rational.encode value) = decide (0<value) := by
  rw [canonical_predicate]
  simp only [check,Encoding.negative,bits_empty]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,not_lt,
    Int.natAbs_eq_zero,decide_eq_true_eq]
  rw [← Rat.num_pos]
  omega
theorem integral_correct (value : Rat) : predicate .integral (Encoding.rational.encode value) = decide (value.den=1) := by
  rw [canonical_predicate]
  change (value.den.bits == Nat.bits 1) = _
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq,Encoding.bits_injective.eq_iff]
end Counting.StackMachine.RationalArithmetic.Predicates
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RationalArithmetic
open Routine
abbrev nonnegativeNumerator : Routine 14 := EncodingPrograms.branchRoutine 5 (clear 0) (skip 14)
abbrev numeratorToNatRoutine : Routine 14 := sequence rationalParser
  (sequence nonnegativeNumerator (sequence (clear 1) (Normalize.formatRoutine 13 0 1 7)))
def numeratorNatural (input : List Bool) : Nat :=
  if parsedSign input then 0 else Encoding.value (parsed input).first
theorem nonnegativeNumerator_executes (num den : List Bool) (sign : Bool) :
    Executes nonnegativeNumerator (file num den [] [] [] [sign]) (1+(if sign then num.length+1 else 0))
      (file (if sign then [] else num) den [] [] [] []) := by
  have reset : Function.update (file num den [] [] [] [sign]) 5 [] = file num den [] [] [] [] := by
    funext r; fin_cases r <;> simp [file]
  apply Signed.branch_bit 5 (clear 0) (skip 14) _ _ sign _ rfl
  rw [reset]
  cases sign
  · exact skip_executes (registers := 14) _
  · have cleared := clear_executes (registers := 14) 0 (file num den [] [] [] [])
    have result : Function.update (file num den [] [] [] []) 0 [] = file [] den [] [] [] [] := by
      funext r; fin_cases r <;> simp [file]
    change Executes (clear 0) _ (num.length+1) (Function.update (file num den [] [] [] []) 0 []) at cleared
    rw [result] at cleared
    exact cleared
theorem numeratorToNat_computes : ComputesIn numeratorToNatRoutine.program
    (fun input => Encoding.natural.encode (numeratorNatural input)) (Complexity.polynomial 50 1) := by
  intro input
  let num := (parsed input).first
  let den := (parsed input).second
  let sign := parsedSign input
  let magnitude := if sign then [] else num
  obtain ⟨parseTime,parseBound,parsedRun⟩ := rationalParser_executes input
  have selected := nonnegativeNumerator_executes num den sign
  have cleared := clear_executes (registers := 14) 1 (file magnitude den [] [] [] [])
  have clearStore : Function.update (file magnitude den [] [] [] []) 1 [] = file magnitude [] [] [] [] [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes (clear 1) _ (den.length+1) (Function.update (file magnitude den [] [] [] []) 1 []) at cleared
  rw [clearStore] at cleared
  have formatted := Normalize.format_executes 13 0 1 7 (by decide) (by decide) (by decide)
    (file magnitude [] [] [] [] []) rfl
  have outputStore : Function.update (Function.update (file magnitude [] [] [] [] []) 0 []) 1
      (Encoding.natural.encode (Encoding.value magnitude)++[]) =
      file [] (Encoding.natural.encode (Encoding.value magnitude)) [] [] [] [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes (Normalize.formatRoutine 13 0 1 7) _ (Normalize.formatCost magnitude)
    (Function.update (Function.update (file magnitude [] [] [] [] []) 0 []) 1
      (Encoding.natural.encode (Encoding.value magnitude)++[])) at formatted
  rw [outputStore] at formatted
  obtain ⟨finish,ran,halted,stored⟩ := parsedRun.sequence (selected.sequence (cleared.sequence formatted))
  refine ⟨parseTime+1+((1+(if sign then num.length+1 else 0))+1+(den.length+1+1+Normalize.formatCost magnitude)),finish,?_,⟨?_,halted⟩,?_⟩
  · have formatBound := Normalize.formatCost_le magnitude
    have magBound : magnitude.length ≤ num.length := by unfold magnitude; split <;> simp
    have selectBound : (if sign then num.length+1 else 0) ≤ num.length+1 := by split <;> omega
    have lengths := parsed_lengths input
    change num.length+den.length ≤ input.length at lengths
    change _ ≤ 50*(input.length+1)^1
    simp only [pow_one]
    omega
  · have start : initial numeratorToNatRoutine.program input = ⟨0,file input [] [] [] [] []⟩ := by
      apply congrArg (Config.mk _)
      funext r; fin_cases r <;> rfl
    rw [start]
    exact ran
  · rw [stored]
    change Encoding.natural.encode (Encoding.value magnitude) = Encoding.natural.encode (if sign then 0 else Encoding.value num)
    dsimp only [magnitude]
    cases sign <;> rfl
theorem numeratorNatural_rational (value : Rat) : numeratorNatural (Encoding.rational.encode value) = value.num.toNat := by
  have parsed := Pair.parsed_rational value []
  have signed := Pair.sign_rational value []
  simp only [List.append_nil] at parsed signed
  simp only [numeratorNatural,parsed,signed,Encoding.value_bits,Encoding.negative]
  generalize value.num = z
  cases z <;> simp
theorem positiveIntegral_guard (value : Rat) :
    (Predicates.predicate .integral (Encoding.rational.encode value) &&
      Predicates.predicate .positive (Encoding.rational.encode value)) = true ↔
      value.den=1 ∧ 0<value.num := by
  rw [Predicates.integral_correct,Predicates.positive_correct]
  simp only [Bool.and_eq_true,decide_eq_true_eq,Rat.num_pos]
theorem positiveIntegral_conversion (value : Rat)
    (accepted : (Predicates.predicate .integral (Encoding.rational.encode value) &&
      Predicates.predicate .positive (Encoding.rational.encode value))=true) :
    0<numeratorNatural (Encoding.rational.encode value) ∧
      (numeratorNatural (Encoding.rational.encode value) : Rat)=value := by
  obtain ⟨integer,positive⟩ := (positiveIntegral_guard value).mp accepted
  rw [numeratorNatural_rational]
  constructor
  · omega
  · have cast : (value.num.toNat : Int) = value.num := Int.toNat_of_nonneg (by omega)
    calc
      (value.num.toNat : Rat) = (value.num : Rat) := by exact_mod_cast cast
      _ = value := Rat.coe_int_num_of_den_eq_one integer
end Counting.StackMachine.RationalArithmetic
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RationalArithmetic.Predicates
open Routine
abbrev guardedIntegral : Routine 14 := EncodingPrograms.branchRoutine 2 (test .integral) (pushBit 2 false)
abbrev positiveIntegralRoutine : Routine 14 := sequence rationalParser
  (sequence (test .positive) (sequence guardedIntegral output))
def positiveIntegralPredicate (input : List Bool) : Bool := predicate .positive input && predicate .integral input
theorem integral_emptySign_executes (num den : List Bool) :
    Executes (test .integral) (file num den [] [] [] []) (testCost .integral den false)
      (file num (denAfter .integral den) [check .integral num den false] [] [] []) := by
  refine ⟨⟨7,_⟩,?_,rfl,rfl⟩
  cases den with
  | nil => apply congrArg some; apply congrArg (Config.mk _); funext r; fin_cases r <;> rfl
  | cons bit rest =>
    cases bit
    · apply congrArg some; apply congrArg (Config.mk _); funext r; fin_cases r <;> rfl
    · cases rest with
      | nil => apply congrArg some; apply congrArg (Config.mk _); funext r; fin_cases r <;> rfl
      | cons bit rest =>
        cases bit <;> apply congrArg some <;> apply congrArg (Config.mk _)
        all_goals funext r; fin_cases r <;> rfl
theorem guardedIntegral_executes (num den : List Bool) (flag : Bool) :
    Executes guardedIntegral (file num den [flag] [] [] [])
      (1+(if flag then testCost .integral den false else 1))
      (file num (if flag then denAfter .integral den else den)
        [flag && check .integral num den false] [] [] []) := by
  have reset : Function.update (file num den [flag] [] [] []) 2 [] = file num den [] [] [] [] := by
    funext r; fin_cases r <;> simp [file]
  apply Signed.branch_bit 2 (test .integral) (pushBit 2 false) _ _ flag _ rfl
  rw [reset]
  cases flag
  · have emitted := pushBit_executes (registers := 14) 2 false (file num den [] [] [] [])
    have result : Function.update (file num den [] [] [] []) 2 [false] = file num den [false] [] [] [] := by
      funext r; fin_cases r <;> simp [file]
    change Executes _ _ 1 (Function.update (file num den [] [] [] []) 2 [false]) at emitted
    rw [result] at emitted
    exact emitted
  · exact integral_emptySign_executes num den
theorem positiveIntegral_computes : ComputesIn positiveIntegralRoutine.program
    (fun input => Encoding.boolean.encode (positiveIntegralPredicate input)) (Complexity.polynomial 60 1) := by
  intro input
  let num := (parsed input).first
  let den := (parsed input).second
  let sign := parsedSign input
  let reduced := numAfter .positive num sign
  let flag := check .positive num den sign
  let remaining := if flag then denAfter .integral den else den
  obtain ⟨parseTime,parseBound,parsedRun⟩ := rationalParser_executes input
  have positive := test_executes .positive num den sign
  change Executes (test .positive) _ (testCost .positive den sign) (file reduced den [flag] [] [] []) at positive
  have integral := guardedIntegral_executes reduced den flag
  have finished := output_executes reduced remaining [] (flag && check .integral reduced den false)
  obtain ⟨finish,ran,halted,stored⟩ := parsedRun.sequence (positive.sequence (integral.sequence finished))
  refine ⟨parseTime+1+(testCost .positive den sign+1+(1+(if flag then testCost .integral den false else 1)+1+(remaining.length+12))),finish,?_,⟨?_,halted⟩,?_⟩
  · have firstCost := testCost_le .positive den sign
    have secondCost := testCost_le .integral den false
    have branchCost : (if flag then testCost .integral den false else 1) ≤ 3 := by split <;> omega
    have remainingBound : remaining.length ≤ den.length := by
      unfold remaining
      split
      · exact denAfter_length .integral den
      · rfl
    have lengths := parsed_lengths input
    change num.length+den.length ≤ input.length at lengths
    change _ ≤ 60*(input.length+1)^1
    simp only [pow_one]
    omega
  · have start : initial positiveIntegralRoutine.program input = ⟨0,file input [] [] [] [] []⟩ := by
      apply congrArg (Config.mk _)
      funext r; fin_cases r <;> rfl
    rw [start]
    exact ran
  · rw [stored]
    rfl
theorem positiveIntegral_correct (value : Rat) :
    positiveIntegralPredicate (Encoding.rational.encode value) = decide (value.den=1 ∧ 0<value.num) := by
  simp only [positiveIntegralPredicate,positive_correct,integral_correct]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  rw [← Rat.num_pos,and_comm]
end Counting.StackMachine.RationalArithmetic.Predicates
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Encoding
def optional {α : Type} (codec : Codec α) : Codec (Option α) where
  encode value := match value with
    | none => [false]
    | some value => true::codec.encode value
  decode input := match input with
    | [] => none
    | false::rest => some (none,rest)
    | true::rest => (codec.decode rest).map (fun (value,suffix) => (some value,suffix))
  roundtrip value suffix := by
    cases value with
    | none => rfl
    | some value => simp only [List.cons_append,codec.roundtrip,Option.map_some]
end Counting.Encoding
namespace Counting.PositiveNaturals
def guard (value : Rat) : Bool := decide (value.den=1 ∧ 0<value.num)
def result (row : List Rat) : Option (List Nat) :=
  if row.all guard then some (row.map (fun value => value.num.toNat)) else none
def output (row : List Rat) : List Bool :=
  (Encoding.optional (Encoding.list Encoding.natural)).encode (result row)
theorem guard_scalar (value : Rat) :
    StackMachine.RationalArithmetic.Predicates.positiveIntegralPredicate (Encoding.rational.encode value)=guard value :=
  StackMachine.RationalArithmetic.Predicates.positiveIntegral_correct value
theorem guard_eq (value : Rat) : guard value=(value.den==1 && decide (0<value.num)) := by
  apply Bool.eq_iff_iff.mpr
  simp [guard]
theorem result_executable (row : List Rat) :
    Executable.positiveNaturals? row.toArray = (result row).map List.toArray := by
  have guards : (fun value : Rat => value.den==1 && decide (0<value.num))=guard :=
    funext fun value => (guard_eq value).symm
  simp only [Executable.positiveNaturals?,List.all_toArray,guards,result]
  split <;> simp_all [List.map_toArray]
theorem output_eq (row : List Rat) : output row =
    if row.all guard then true::(Encoding.list Encoding.natural).encode (row.map (fun value => value.num.toNat))
    else [false] := by
  unfold output result
  split <;> rfl
theorem numerator_length (value : Rat) :
    (Encoding.natural.encode value.num.toNat).length ≤ (Encoding.rational.encode value).length := by
  rw [Encoding.natural_length,Encoding.rational_length]
  have magnitude : value.num.toNat ≤ value.num.natAbs := by
    generalize value.num=z
    cases z <;> simp
  have bound := Nat.size_le_size magnitude
  omega
theorem output_sequence_length (row : List Rat) :
    (Encoding.sequence Encoding.natural (row.map (fun value => value.num.toNat))).length ≤
      (Encoding.sequence (Encoding.framed Encoding.rational) row).length := by
  induction row with
  | nil => rfl
  | cons value rest ih =>
      simp only [Encoding.sequence,List.map_cons,List.length_append,Encoding.framed_length]
      have bounded := numerator_length value
      omega
end Counting.PositiveNaturals
end
section
namespace Counting.StackMachine.ProtocolSchedule
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
def file (input output leaders round candidate last flag : List Bool) : Store 14 := fun r=>
  if r=0 then input else if r=1 then output else if r=8 then leaders else if r=9 then round
  else if r=10 then candidate else if r=11 then last else if r=2 then flag else []
def fields (leaders round candidate last : Nat) (flag : List Bool) : Store 14 :=
  file [] [] leaders.bits round.bits candidate.bits last.bits flag
def inputWord (leaders round : Nat) : List Bool := Encoding.natural.encode leaders++Encoding.natural.encode round
def outputWord (result : Option (Nat×Nat)) : List Bool :=
  (Encoding.optional (Encoding.product Encoding.natural Encoding.natural)).encode result
abbrev parse : Routine 14 := sequence (ofProgram (unframeProgram 13 0 8 15))
  (ofProgram (unframeProgram 13 0 9 15))
theorem parse_executes (leaders round : Nat) :
    Executes parse (inputStore 14 (inputWord leaders round)) (5*leaders.size+5*round.size+5)
      (fields leaders round 0 0 []) := by
  let initial:=file (inputWord leaders round) [] [] [] [] [] []
  have a:=unframe_canonical_executes 13 (0:Fin 16) 8 15 (by decide) (by decide) (by decide)
    initial leaders.bits (Encoding.natural.encode round) rfl rfl
  let first:=file (Encoding.natural.encode round) [] leaders.bits [] [] [] []
  have firstStore : Function.update (Function.update initial 0 (Encoding.natural.encode round)) 8
      (leaders.bits++initial 8)=first := by
    funext r;fin_cases r <;> simp [initial,first,file]
  rw [firstStore] at a
  have b:=unframe_canonical_executes 13 (0:Fin 16) 9 15 (by decide) (by decide) (by decide)
    first round.bits [] (by simp [first,file,Encoding.natural]) rfl
  have final : Function.update (Function.update first 0 []) 9 (round.bits++first 9)=fields leaders round 0 0 [] := by
    funext r;fin_cases r <;> simp [first,file,fields]
  rw [final] at b
  have begin:initial=inputStore 14 (inputWord leaders round) := by
    funext r;fin_cases r <;> simp [initial,file,inputStore]
  rw [begin] at a
  have run:=a.sequence b
  simpa only [Encoding.bits_length,show 5*leaders.size+2+1+(5*round.size+2)=5*leaders.size+5*round.size+5 by omega] using run
def roundRoles : Fin 6 ↪ Fin 16 := ⟨![9,8,2,3,4,5],by decide⟩
def candidateRoles : Fin 6 ↪ Fin 16 := ⟨![10,8,2,3,4,5],by decide⟩
def oneRoles : Fin 6 ↪ Fin 16 := ⟨![8,6,2,3,4,5],by decide⟩
abbrev compareRound : Routine 14 := Binary.preservingComparison 10 roundRoles
abbrev compareCandidate : Routine 14 := Binary.preservingComparison 10 candidateRoles
theorem compare_natural (left right : Nat) :
    Binary.compareBits true left.bits right.bits=decide (left≤ right) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Binary.compareBits_le,Encoding.value_bits,decide_eq_true_eq]
theorem compareRound_executes (leaders round candidate last : Nat) :
    ∃ time≤ 7*(round.size+leaders.size)+9,
      Executes compareRound (fields leaders round candidate last []) time
        (fields leaders round candidate last [decide (round≤ leaders)]) := by
  have run:=Binary.preservingComparison_executes 10 roundRoles (fields leaders round candidate last []) rfl rfl rfl
  change Executes _ _ (Binary.preservingCompareCost round.bits leaders.bits)
    (Function.update (fields leaders round candidate last []) 2 [Binary.compareBits true round.bits leaders.bits]) at run
  rw [compare_natural] at run
  have target:Function.update (fields leaders round candidate last []) 2 [decide (round≤ leaders)]=
      fields leaders round candidate last [decide (round≤ leaders)] := by
    funext r;by_cases flag:r=2 <;> simp [fields,file,flag]
  rw [target] at run
  exact ⟨_,by simpa only [Encoding.bits_length] using Binary.preservingCompareCost_le round.bits leaders.bits,run⟩
theorem compareCandidate_executes (leaders round candidate last : Nat) :
    ∃ time≤ 7*(candidate.size+leaders.size)+9,
      Executes compareCandidate (fields leaders round candidate last []) time
        (fields leaders round candidate last [decide (candidate≤ leaders)]) := by
  have run:=Binary.preservingComparison_executes 10 candidateRoles (fields leaders round candidate last []) rfl rfl rfl
  change Executes _ _ (Binary.preservingCompareCost candidate.bits leaders.bits)
    (Function.update (fields leaders round candidate last []) 2 [Binary.compareBits true candidate.bits leaders.bits]) at run
  rw [compare_natural] at run
  have target:Function.update (fields leaders round candidate last []) 2 [decide (candidate≤ leaders)]=
      fields leaders round candidate last [decide (candidate≤ leaders)] := by
    funext r;by_cases flag:r=2 <;> simp [fields,file,flag]
  rw [target] at run
  exact ⟨_,by simpa only [Encoding.bits_length] using Binary.preservingCompareCost_le candidate.bits leaders.bits,run⟩
end Counting.StackMachine.ProtocolSchedule
end
section
namespace Counting.StackMachine.ProtocolSchedule
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
abbrev zeroLeader : Routine 14 := DagValidation.emptyFlag 8 2
theorem zeroLeader_executes (leaders round : Nat) :
    ∃ time≤ 3,Executes zeroLeader (fields leaders round 0 0 []) time
      (fields leaders round 0 0 [decide (leaders=0)]) := by
  have run:=DagValidation.emptyFlag_executes (8:Fin 16) 2 (fields leaders round 0 0 [])
  change Executes _ _ (DagValidation.emptyFlagCost leaders.bits)
    (Function.update (fields leaders round 0 0 []) 2 [decide (leaders.bits=[])]) at run
  have nil_iff:leaders.bits=[] ↔ leaders=0 := by
    have zero:Nat.bits 0=[] := rfl
    rw [←zero,Encoding.bits_injective.eq_iff]
  simp only [nil_iff] at run
  have target:Function.update (fields leaders round 0 0 []) 2 [decide (leaders=0)]=
      fields leaders round 0 0 [decide (leaders=0)] := by
    funext r;by_cases flag:r=2 <;> simp [fields,file,flag]
  rw [target] at run
  refine ⟨_,?_,run⟩
  unfold DagValidation.emptyFlagCost;split <;> omega
abbrev oneLeader : Routine 14 := sequence (pushBit 6 true)
  (sequence (Compare.preservingEquality 10 oneRoles) (clear 6))
theorem oneLeader_executes (leaders round : Nat) :
    ∃ time≤ 6*leaders.size+22,
      Executes oneLeader (fields leaders round 0 0 []) time
        (fields leaders round 0 0 [decide (leaders=1)]) := by
  let initial:=fields leaders round 0 0 []
  have a:=pushBit_executes (6:Fin 16) true initial
  change Executes _ initial 1 (Function.update initial 6 [true]) at a
  let ready:=Function.update initial 6 [true]
  have b:=Compare.preservingEquality_executes 10 oneRoles ready
    (by simp [ready,initial,fields,file,oneRoles])
    (by simp [ready,initial,fields,file,oneRoles])
    (by simp [ready,initial,fields,file,oneRoles])
  change Executes _ ready (Compare.preservingCost leaders.bits [true])
    (Function.update ready 2 [decide (leaders.bits=[true])]) at b
  have equal:leaders.bits=[true] ↔ leaders=1 := by
    rw [←Nat.one_bits,Encoding.bits_injective.eq_iff]
  simp only [equal] at b
  let checked:=Function.update ready 2 [decide (leaders=1)]
  have c:=clear_executes (6:Fin 16) checked
  have source:checked 6=[true] := by simp [checked,ready]
  rw [source,List.length_singleton] at c
  have target:Function.update checked 6 []=fields leaders round 0 0 [decide (leaders=1)] := by
    funext r;fin_cases r <;> simp [checked,ready,initial,fields,file]
  rw [target] at c
  have cost:=Compare.preservingCost_le leaders.bits [true]
  simp only [Encoding.bits_length,List.length_singleton] at cost
  exact ⟨_,by omega,a.sequence (b.sequence c)⟩
abbrev readRound : Routine 14 := sequence (ofProgram (ListPrograms.copyProgram 13 9 10 15)) (splitRound 10 2)
theorem readRound_executes (leaders round : Nat) :
    Executes readRound (fields leaders round 0 0 []) (5*round.size+5)
      (fields leaders round (round/2) 0 [decide (round%2=1)]) := by
  have a:=copy_executes 13 (9:Fin 16) 10 15 (by decide) (by decide) (by decide)
    (fields leaders round 0 0 []) rfl
  have source:fields leaders round 0 0 [] 9=round.bits := rfl
  have vacant:fields leaders round 0 0 [] 10=[] := rfl
  rw [source,vacant,List.append_nil] at a
  change Executes _ _ (5*round.bits.length+2) (Function.update (fields leaders round 0 0 []) 10 round.bits) at a
  let ready:=fields leaders round round 0 []
  have stored:Function.update (fields leaders round 0 0 []) 10 round.bits=ready := by
    funext r;fin_cases r <;> simp [ready,fields,file]
  rw [stored] at a
  have b:=splitRound_executes (10:Fin 16) 2 (by decide) ready round rfl
  have target:Function.update (Function.update ready 10 (round/2).bits) 2 (decide (round%2=1)::ready 2)=
      fields leaders round (round/2) 0 [decide (round%2=1)] := by
    funext r;fin_cases r <;> simp [ready,fields,file]
  rw [target] at b
  have run:=a.sequence b
  simpa only [Encoding.bits_length,show 5*round.size+2+1+2=5*round.size+5 by omega] using run
abbrev incrementCandidate : Routine 14 := DagValidation.incrementRoutine 13 12 10 13
theorem incrementCandidate_executes (leaders round candidate last : Nat) :
    ∃ time≤ 4*candidate.size+7,
      Executes incrementCandidate (fields leaders round candidate last []) time
        (fields leaders round (candidate+1) last []) := by
  obtain ⟨time,bound,run⟩:=DagValidation.increment_natural 13 (12:Fin 16) 10 13
    (by decide) (by decide) (by decide) (fields leaders round candidate last []) rfl rfl candidate rfl
  have target:Function.update (fields leaders round candidate last []) 10 (candidate+1).bits=
      fields leaders round (candidate+1) last [] := by
    funext r;fin_cases r <;> simp [fields,file]
  exact ⟨time,bound,by rwa [target] at run⟩
abbrev saveLast : Routine 14 := ofProgram (ListPrograms.copyProgram 13 10 11 15)
theorem saveLast_executes (leaders round candidate : Nat) :
    Executes saveLast (fields leaders round candidate 0 []) (5*candidate.size+2)
      (fields leaders round candidate candidate []) := by
  have run:=copy_executes 13 (10:Fin 16) 11 15 (by decide) (by decide) (by decide)
    (fields leaders round candidate 0 []) rfl
  have source:fields leaders round candidate 0 [] 10=candidate.bits := rfl
  have vacant:fields leaders round candidate 0 [] 11=[] := rfl
  rw [source,vacant,List.append_nil] at run
  change Executes _ _ (5*candidate.bits.length+2)
    (Function.update (fields leaders round candidate 0 []) 11 candidate.bits) at run
  have target:Function.update (fields leaders round candidate 0 []) 11 candidate.bits=
      fields leaders round candidate candidate [] := by
    funext r;fin_cases r <;> simp [fields,file]
  rwa [target,Encoding.bits_length] at run
abbrev emitCandidate : Routine 14 := sequence (frameRoutine 13 11 1 15)
  (sequence (frameRoutine 13 10 1 15) (pushBit 1 true))
theorem emitCandidate_executes (leaders round candidate last : Nat) :
    Executes emitCandidate (fields leaders round candidate last []) (5*last.size+5*candidate.size+11)
      (file [] (outputWord (some (candidate,last))) leaders.bits round.bits [] [] []) := by
  let initial:=fields leaders round candidate last []
  have a:=frame_executes_updates 13 (11:Fin 16) 1 15 (by decide) (by decide) (by decide) initial rfl
  let first:=file [] (Encoding.natural.encode last) leaders.bits round.bits candidate.bits [] []
  have firstStore:Function.update (Function.update initial 11 []) 1 (Encoding.frame (initial 11)++initial 1)=first := by
    funext r;fin_cases r <;> simp [initial,first,fields,file,Encoding.natural]
  rw [firstStore] at a
  change Executes _ initial (5*last.bits.length+4) first at a
  have b:=frame_executes_updates 13 (10:Fin 16) 1 15 (by decide) (by decide) (by decide) first rfl
  let payload:=Encoding.natural.encode candidate++Encoding.natural.encode last
  let second:=file [] payload leaders.bits round.bits [] [] []
  have secondStore:Function.update (Function.update first 10 []) 1 (Encoding.frame (first 10)++first 1)=second := by
    funext r;fin_cases r <;> simp [first,second,payload,file,Encoding.natural]
  rw [secondStore] at b
  change Executes _ first (5*candidate.bits.length+4) second at b
  have c:=pushBit_executes (1:Fin 16) true second
  have target:Function.update second 1 (true::second 1)=
      file [] (outputWord (some (candidate,last))) leaders.bits round.bits [] [] [] := by
    funext r;fin_cases r <;> simp [second,payload,file,outputWord,Encoding.optional,Encoding.product]
  rw [target] at c
  have run:=a.sequence (b.sequence c)
  simpa only [Encoding.bits_length,show 5*last.size+4+1+(5*candidate.size+4+1+1)=
      5*last.size+5*candidate.size+11 by omega] using run
end Counting.StackMachine.ProtocolSchedule
end
section
namespace Counting.StackMachine.ProtocolSchedule
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
theorem size_succ_bound (n : Nat) : (n+1).size≤ n.size+1 := by
  apply Nat.size_le.mpr
  have less:=Nat.lt_size_self n
  have positive:0<2^n.size:=by positivity
  rw [pow_succ]
  omega
theorem fields_pop_flag (leaders round candidate last : Nat) (bit : Bool) :
    Function.update (fields leaders round candidate last [bit]) 2 []=fields leaders round candidate last [] := by
  funext r;by_cases flag:r=2 <;> simp [fields,file,flag]
abbrev reject : Routine 14 := pushBit 1 false
theorem reject_executes (leaders round candidate last : Nat) :
    ∃ output,Executes reject (fields leaders round candidate last []) 1 output ∧ output 1=outputWord none := by
  have run:=pushBit_executes (1:Fin 16) false (fields leaders round candidate last [])
  exact ⟨_,run,by simp [fields,file,outputWord,Encoding.optional]⟩
abbrev singleCandidate : Routine 14 := sequence incrementCandidate (sequence saveLast emitCandidate)
theorem singleCandidate_executes (leaders round half : Nat) :
    ∃ time output,time≤ 50*(half.size+1) ∧
      Executes singleCandidate (fields leaders round half 0 []) time output ∧
      output 1=outputWord (some (half+1,half+1)) := by
  obtain ⟨a,abound,arun⟩:=incrementCandidate_executes leaders round half 0
  have b:=saveLast_executes leaders round (half+1)
  have c:=emitCandidate_executes leaders round (half+1) (half+1)
  have size:=size_succ_bound half
  exact ⟨_,_,by omega,arun.sequence (b.sequence c),by simp [file]⟩
abbrev checkCandidate : Routine 14 := sequence compareCandidate (branchRoutine 2 reject emitCandidate)
theorem checkCandidate_executes (leaders round candidate last : Nat) :
    ∃ time output,time≤ 30*(leaders.size+candidate.size+last.size+1) ∧
      Executes checkCandidate (fields leaders round candidate last []) time output ∧
      output 1=outputWord (if candidate≤ leaders then none else some (candidate,last)) := by
  obtain ⟨a,abound,arun⟩:=compareCandidate_executes leaders round candidate last
  by_cases small:candidate≤ leaders
  · simp only [small,decide_true] at arun
    obtain ⟨output,b,result⟩:=reject_executes leaders round candidate last
    have branch:=branch_executes_true (2:Fin 16) reject emitCandidate
      (fields leaders round candidate last [true]) output [] 1
      (by simp [fields,file]) (by rw [fields_pop_flag];exact b)
    exact ⟨_,_,by omega,arun.sequence branch,by simpa [small] using result⟩
  · simp only [small,decide_false] at arun
    have b:=emitCandidate_executes leaders round candidate last
    have branch:=branch_executes_false (2:Fin 16) reject emitCandidate
      (fields leaders round candidate last [false]) _ [] _
      (by simp [fields,file]) (by rw [fields_pop_flag];exact b)
    exact ⟨_,_,by omega,arun.sequence branch,by simp [file,small]⟩
abbrev manyCandidate : Routine 14 := sequence saveLast (sequence incrementCandidate checkCandidate)
theorem manyCandidate_executes (leaders round half : Nat) :
    ∃ time output,time≤ 100*(leaders.size+half.size+1) ∧
      Executes manyCandidate (fields leaders round half 0 []) time output ∧
      output 1=outputWord (if half+1≤ leaders then none else some (half+1,half)) := by
  have a:=saveLast_executes leaders round half
  obtain ⟨b,bbound,brun⟩:=incrementCandidate_executes leaders round half half
  obtain ⟨c,output,cbound,crun,result⟩:=checkCandidate_executes leaders round (half+1) half
  have size:=size_succ_bound half
  exact ⟨_,_,by omega,a.sequence (brun.sequence crun),result⟩
abbrev singleRound : Routine 14 := sequence readRound (branchRoutine 2 singleCandidate reject)
theorem singleRound_executes (leaders round : Nat) :
    ∃ time output,time≤ 60*(round.size+1) ∧
      Executes singleRound (fields leaders round 0 0 []) time output ∧
      output 1=outputWord (if round%2=1 then some (round/2+1,round/2+1) else none) := by
  have a:=readRound_executes leaders round
  have halfBits:(round/2).size≤ round.size:=Nat.size_le_size (Nat.div_le_self round 2)
  by_cases odd:round%2=1
  · simp only [odd,decide_true] at a
    obtain ⟨b,output,bbound,brun,result⟩:=singleCandidate_executes leaders round (round/2)
    have branch:=branch_executes_true (2:Fin 16) singleCandidate reject
      (fields leaders round (round/2) 0 [true]) output [] b
      (by simp [fields,file]) (by rw [fields_pop_flag];exact brun)
    exact ⟨_,_,by omega,a.sequence branch,by simpa [odd] using result⟩
  · simp only [odd,decide_false] at a
    obtain ⟨output,b,result⟩:=reject_executes leaders round (round/2) 0
    have branch:=branch_executes_false (2:Fin 16) singleCandidate reject
      (fields leaders round (round/2) 0 [false]) output [] 1
      (by simp [fields,file]) (by rw [fields_pop_flag];exact b)
    exact ⟨_,_,by omega,a.sequence branch,by simpa [odd] using result⟩
abbrev manyRound : Routine 14 := sequence readRound (branchRoutine 2 reject manyCandidate)
theorem manyRound_executes (leaders round : Nat) :
    ∃ time output,time≤ 120*(leaders.size+round.size+1) ∧
      Executes manyRound (fields leaders round 0 0 []) time output ∧
      output 1=outputWord (if round%2=1 then none else
        if round/2+1≤ leaders then none else some (round/2+1,round/2)) := by
  have a:=readRound_executes leaders round
  have halfBits:(round/2).size≤ round.size:=Nat.size_le_size (Nat.div_le_self round 2)
  by_cases odd:round%2=1
  · simp only [odd,decide_true] at a
    obtain ⟨output,b,result⟩:=reject_executes leaders round (round/2) 0
    have branch:=branch_executes_true (2:Fin 16) reject manyCandidate
      (fields leaders round (round/2) 0 [true]) output [] 1
      (by simp [fields,file]) (by rw [fields_pop_flag];exact b)
    exact ⟨_,_,by omega,a.sequence branch,by simpa [odd] using result⟩
  · simp only [odd,decide_false] at a
    obtain ⟨b,output,bbound,brun,result⟩:=manyCandidate_executes leaders round (round/2)
    have branch:=branch_executes_false (2:Fin 16) reject manyCandidate
      (fields leaders round (round/2) 0 [false]) output [] b
      (by simp [fields,file]) (by rw [fields_pop_flag];exact brun)
    exact ⟨_,_,by omega,a.sequence branch,by simpa [odd] using result⟩
end Counting.StackMachine.ProtocolSchedule
end
section
namespace Counting.StackMachine.ProtocolSchedule
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
def selectedOutput (leaders round : Nat) : Option (Nat×Nat) :=
  if leaders=1 then
    if round%2=1 then some (round/2+1,round/2+1) else none
  else if round%2=1 then none
  else if round/2+1≤ leaders then none else some (round/2+1,round/2)
abbrev selectLeader : Routine 14 := sequence oneLeader (branchRoutine 2 singleRound manyRound)
theorem selectLeader_executes (leaders round : Nat) :
    ∃ time output,time≤ 150*(leaders.size+round.size+1) ∧
      Executes selectLeader (fields leaders round 0 0 []) time output ∧
      output 1=outputWord (selectedOutput leaders round) := by
  obtain ⟨a,abound,arun⟩:=oneLeader_executes leaders round
  by_cases single:leaders=1
  · simp only [single,decide_true] at arun
    obtain ⟨b,output,bbound,brun,result⟩:=singleRound_executes 1 round
    have branch:=branch_executes_true (2:Fin 16) singleRound manyRound
      (fields 1 round 0 0 [true]) output [] b
      (by simp [fields,file]) (by rw [fields_pop_flag];exact brun)
    refine ⟨a+1+(1+b),output,?_,?_,?_⟩
    · omega
    · simpa only [single] using arun.sequence branch
    · simpa [selectedOutput,single] using result
  · simp only [single,decide_false] at arun
    obtain ⟨b,output,bbound,brun,result⟩:=manyRound_executes leaders round
    have branch:=branch_executes_false (2:Fin 16) singleRound manyRound
      (fields leaders round 0 0 [false]) output [] b
      (by simp [fields,file]) (by rw [fields_pop_flag];exact brun)
    exact ⟨_,_,by omega,arun.sequence branch,by simpa [selectedOutput,single] using result⟩
abbrev checkRound : Routine 14 := sequence compareRound (branchRoutine 2 reject selectLeader)
theorem checkRound_executes (leaders round : Nat) :
    ∃ time output,time≤ 180*(leaders.size+round.size+1) ∧
      Executes checkRound (fields leaders round 0 0 []) time output ∧
      output 1=outputWord (if round≤ leaders then none else selectedOutput leaders round) := by
  obtain ⟨a,abound,arun⟩:=compareRound_executes leaders round 0 0
  by_cases early:round≤ leaders
  · simp only [early,decide_true] at arun
    obtain ⟨output,b,result⟩:=reject_executes leaders round 0 0
    have branch:=branch_executes_true (2:Fin 16) reject selectLeader
      (fields leaders round 0 0 [true]) output [] 1
      (by simp [fields,file]) (by rw [fields_pop_flag];exact b)
    exact ⟨_,_,by omega,arun.sequence branch,by simpa [early] using result⟩
  · simp only [early,decide_false] at arun
    obtain ⟨b,output,bbound,brun,result⟩:=selectLeader_executes leaders round
    have branch:=branch_executes_false (2:Fin 16) reject selectLeader
      (fields leaders round 0 0 [false]) output [] b
      (by simp [fields,file]) (by rw [fields_pop_flag];exact brun)
    exact ⟨_,_,by omega,arun.sequence branch,by simpa [early] using result⟩
abbrev body : Routine 14 := sequence zeroLeader (branchRoutine 2 reject checkRound)
theorem body_executes (leaders round : Nat) :
    ∃ time output,time≤ 200*(leaders.size+round.size+1) ∧
      Executes body (fields leaders round 0 0 []) time output ∧
      output 1=outputWord (Executable.candidateAt leaders round) := by
  obtain ⟨a,abound,arun⟩:=zeroLeader_executes leaders round
  by_cases zero:leaders=0
  · simp only [zero,decide_true] at arun
    obtain ⟨output,b,result⟩:=reject_executes 0 round 0 0
    have branch:=branch_executes_true (2:Fin 16) reject checkRound
      (fields 0 round 0 0 [true]) output [] 1
      (by simp [fields,file]) (by rw [fields_pop_flag];exact b)
    refine ⟨a+1+(1+1),output,by omega,?_,?_⟩
    · simpa only [zero] using arun.sequence branch
    · simpa [Executable.candidateAt,zero] using result
  · simp only [zero,decide_false] at arun
    obtain ⟨b,output,bbound,brun,result⟩:=checkRound_executes leaders round
    have branch:=branch_executes_false (2:Fin 16) reject checkRound
      (fields leaders round 0 0 [false]) output [] b
      (by simp [fields,file]) (by rw [fields_pop_flag];exact brun)
    refine ⟨_,_,by omega,arun.sequence branch,?_⟩
    rw [←candidateFromParity_eq]
    simpa [candidateFromParity,zero,selectedOutput] using result
end Counting.StackMachine.ProtocolSchedule
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Routine
theorem isolate_halts {registers : Nat} (routine : Routine registers)
    (input output : List Bool) (limit : Nat)
    (halts : ∃ time last,time≤ limit ∧ HaltsAt routine.program input time last ∧ last.store 1=output) :
    ∃ time ≤ (registers+3)*(limit+input.length+3),
      Executes (isolate routine) (inputStore registers input) time (outputStore registers output) := by
  obtain ⟨time,last,timeBound,⟨ran,halted⟩,result⟩ := halts
  have dataBound := run_dataLength (initial routine.program input) last time ran
  rw [initial_dataLength] at dataBound
  have registerBound (register : Fin (registers+2)) : (last.store register).length≤ input.length+time := by
    have localBound : (last.store register).length≤ last.dataLength :=
      Finset.single_le_sum (f:=fun register=>(last.store register).length)
        (fun _ _=>Nat.zero_le _) (Finset.mem_univ register)
    exact localBound.trans dataBound
  obtain ⟨clearTime,clearBound,cleared⟩ := clearRegisters_executes (workRegisters registers)
    last.store (input.length+time) registerBound
  have finalStore : clearedStore (workRegisters registers) last.store=outputStore registers output := by
    funext register
    by_cases atOutput : register=1
    · subst register;simpa [clearedStore,workRegisters,outputStore] using result
    · simp [clearedStore,workRegisters,outputStore,atOutput]
  rw [finalStore] at cleared
  have executed : Executes routine (inputStore registers input) time last.store := ⟨last,ran,halted,rfl⟩
  refine ⟨_,?_,executed.sequence cleared⟩
  have selectedLength : (workRegisters registers).length≤ registers+2 :=
    (List.length_filter_le _ _).trans_eq (by simp)
  have boundClear := Nat.mul_le_mul_right (input.length+time+2) selectedLength
  have total := Nat.mul_le_mul_left (registers+3) timeBound
  nlinarith
end Counting.StackMachine.Routine
end
section
namespace Counting.StackMachine.ProtocolSchedule
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
abbrev completeRaw : Routine 14 := sequence parse body
theorem completeRaw_executes (leaders round : Nat) :
    ∃ time output,time≤ 210*(leaders.size+round.size+1) ∧
      Executes completeRaw (inputStore 14 (inputWord leaders round)) time output ∧
      output 1=outputWord (Executable.candidateAt leaders round) := by
  have a:=parse_executes leaders round
  obtain ⟨b,output,bbound,brun,result⟩:=body_executes leaders round
  exact ⟨_,_,by omega,a.sequence brun,result⟩
abbrev complete : Routine 14 := isolate completeRaw
theorem complete_executes (leaders round : Nat) :
    ∃ time≤ 4000*((inputWord leaders round).length+1),
      Executes complete (inputStore 14 (inputWord leaders round)) time
        (outputStore 14 (outputWord (Executable.candidateAt leaders round))) := by
  obtain ⟨rawTime,rawOutput,rawBound,rawRun,result⟩:=completeRaw_executes leaders round
  obtain ⟨finish,ran,halted,stored⟩:=rawRun
  have rawHalt : ∃ time last,time≤ 210*(leaders.size+round.size+1) ∧
      HaltsAt completeRaw.program (inputWord leaders round) time last ∧
      last.store 1=outputWord (Executable.candidateAt leaders round) :=
    ⟨rawTime,finish,rawBound,⟨ran,halted⟩,by rw [stored];exact result⟩
  obtain ⟨time,bounded,run⟩:=isolate_halts completeRaw (inputWord leaders round)
    (outputWord (Executable.candidateAt leaders round)) _ rawHalt
  refine ⟨time,bounded.trans ?_,run⟩
  simp only [inputWord,List.length_append,Encoding.natural_length]
  omega
theorem complete_halts (leaders round : Nat) :
    ∃ time finish,time≤ 4000*((inputWord leaders round).length+1) ∧
      HaltsAt complete.program (inputWord leaders round) time finish ∧
      finish.store 1=outputWord (Executable.candidateAt leaders round) := by
  obtain ⟨time,bound,finish,ran,halted,stored⟩:=complete_executes leaders round
  exact ⟨time,finish,bound,⟨ran,halted⟩,by rw [stored];rfl⟩
end Counting.StackMachine.ProtocolSchedule
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Encoding
def optionalNatural : Codec (Option Nat) :=
  transport natural (fun value => value.map (· + 1) |>.getD 0)
    (fun n => match n with | 0 => none | n + 1 => some n)
    (by intro value; cases value <;> rfl)
abbrev NodeFields := Nat × Option Nat × Bool × Nat × List (Nat × Nat)
def nodeFields : Codec NodeFields :=
  product natural (product optionalNatural (product boolean (product natural (list (product natural natural)))))
def node : Codec Executable.Node :=
  transport nodeFields
    (fun n => (n.level, n.parent, n.leader, n.degree, n.incoming))
    (fun fields => ⟨fields.1, fields.2.1, fields.2.2.1, fields.2.2.2.1, fields.2.2.2.2⟩)
    (by intro value; rfl)
def vista : Codec Executable.Vista :=
  transport (product (list node) natural)
    (fun v => (v.nodes.toList, v.bottom))
    (fun fields => ⟨fields.1.toArray, fields.2⟩)
    (by intro value; cases value; simp)
theorem node_roundtrip (n : Executable.Node) (suffix : List Bool) :
    node.decode (node.encode n ++ suffix) = some (n, suffix) := node.roundtrip n suffix
theorem vista_roundtrip (v : Executable.Vista) (suffix : List Bool) :
    vista.decode (vista.encode v ++ suffix) = some (v, suffix) := vista.roundtrip v suffix
theorem vista_injective : Function.Injective vista.encode := vista.injective
def nodeBits (n : Executable.Node) : Nat :=
  (2 * n.level.size + 1) +
  (2 * (n.parent.map (· + 1) |>.getD 0).size + 1) +
  1 + (2 * n.degree.size + 1) + (2 * n.incoming.length.size + 1) +
  (n.incoming.map (fun edge => (2 * edge.1.size + 1) + (2 * edge.2.size + 1))).sum
theorem node_length (n : Executable.Node) : (node.encode n).length = nodeBits n := by
  simp only [node, transport, nodeFields, product, List.length_append,
    natural_length, optionalNatural, boolean, List.length_cons, List.length_nil, list_length,
    nodeBits]
  omega
theorem vista_length (v : Executable.Vista) :
    (vista.encode v).length = 2 * v.nodes.size.size + 1 +
      (v.nodes.toList.map nodeBits).sum + (2 * v.bottom.size + 1) := by
  simp only [vista, transport, product, List.length_append, list_length, natural_length,
    Array.length_toList, node_length]
def verifierInput : Codec (Executable.Vista × List Nat × Nat × Nat) :=
  product vista (product (list natural) (product natural natural))
theorem verifierInput_length (v : Executable.Vista) (counts : List Nat) (ell order : Nat) :
    (verifierInput.encode (v, counts, ell, order)).length =
      (vista.encode v).length + (2 * counts.length.size + 1 +
        (counts.map (fun n => 2 * n.size + 1)).sum) +
      (2 * ell.size + 1) + (2 * order.size + 1) := by
  simp only [verifierInput, product, List.length_append, list_length, natural_length]
  omega
theorem verifierInput_counts_bound (v : Executable.Vista) (counts : List Nat) (ell order : Nat)
    (bounded : ∀ count ∈ counts, count ≤ order) :
    (verifierInput.encode (v, counts, ell, order)).length ≤
      (vista.encode v).length + (2 * counts.length.size + 1 +
        counts.length * (2 * order.size + 1)) +
      (2 * ell.size + 1) + (2 * order.size + 1) := by
  have bound := natural_list_length_le counts order bounded
  simp only [verifierInput, product, List.length_append, natural_length]
  omega
end Counting.Encoding
end
section
namespace Counting.StackMachine.AuditPrefix
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def inputWord (vista : Executable.Vista) (leaders candidate last : Nat) : List Bool :=
  Encoding.natural.encode leaders++Encoding.natural.encode candidate++
    Encoding.natural.encode last++Encoding.vista.encode vista
def inputFile (source leaders candidate last code : List Bool) : Store 50 :=
  fun r=>if r=0 then source else if r=37 then leaders else if r=38 then candidate
    else if r=39 then last else if r=40 then code else []
abbrev readInput : Routine 50 := sequence (ofProgram (unframeProgram 49 0 37 51))
  (sequence (ofProgram (unframeProgram 49 0 38 51))
    (sequence (ofProgram (unframeProgram 49 0 39 51)) (move 49 0 40 51)))
theorem inputWord_length (vista : Executable.Vista) (leaders candidate last : Nat) :
    (inputWord vista leaders candidate last).length=
      2*leaders.size+1+(2*candidate.size+1)+(2*last.size+1)+(Encoding.vista.encode vista).length := by
  simp [inputWord,Encoding.natural_length,List.length_append,Nat.add_assoc]
theorem readInput_executes (vista : Executable.Vista) (leaders candidate last : Nat) :
    ∃ time ≤ 100*((inputWord vista leaders candidate last).length+1)^2,
      Executes readInput (inputStore 50 (inputWord vista leaders candidate last)) time
        (inputFile [] leaders.bits candidate.bits last.bits (Encoding.vista.encode vista)) := by
  let code:=Encoding.vista.encode vista
  let initial:=inputFile (inputWord vista leaders candidate last) [] [] [] []
  let first:=inputFile (Encoding.natural.encode candidate++Encoding.natural.encode last++code)
    leaders.bits [] [] []
  have a:=unframe_canonical_executes 49 (0:Fin 52) 37 51 (by decide) (by decide) (by decide)
    initial leaders.bits (Encoding.natural.encode candidate++Encoding.natural.encode last++code)
    (by simp [initial,inputFile,inputWord,Encoding.natural,List.append_assoc,code]) rfl
  have firstStore : Function.update (Function.update initial 0
      (Encoding.natural.encode candidate++Encoding.natural.encode last++code)) 37
        (leaders.bits++initial 37)=first := by
    funext r;fin_cases r <;> simp [initial,first,inputFile]
  rw [firstStore] at a
  let second:=inputFile (Encoding.natural.encode last++code) leaders.bits candidate.bits [] []
  have b:=unframe_canonical_executes 49 (0:Fin 52) 38 51 (by decide) (by decide) (by decide)
    first candidate.bits (Encoding.natural.encode last++code)
    (by simp [first,inputFile,Encoding.natural,List.append_assoc]) rfl
  have secondStore : Function.update (Function.update first 0 (Encoding.natural.encode last++code)) 38
      (candidate.bits++first 38)=second := by
    funext r;fin_cases r <;> simp [first,second,inputFile]
  rw [secondStore] at b
  let third:=inputFile code leaders.bits candidate.bits last.bits []
  have c:=unframe_canonical_executes 49 (0:Fin 52) 39 51 (by decide) (by decide) (by decide)
    second last.bits code rfl rfl
  have thirdStore : Function.update (Function.update second 0 code) 39 (last.bits++second 39)=third := by
    funext r;fin_cases r <;> simp [second,third,inputFile]
  rw [thirdStore] at c
  have d:=move_executes 49 (0:Fin 52) 40 51 (by decide) (by decide) (by decide) third rfl
  have finalStore : Function.update (Function.update third 40 (third 0++third 40)) 0 []=
      inputFile [] leaders.bits candidate.bits last.bits code := by
    funext r;fin_cases r <;> simp [third,inputFile]
  rw [finalStore] at d
  change Executes _ third (6*code.length+4) _ at d
  have initialStore : initial=inputStore 50 (inputWord vista leaders candidate last) := by
    funext r;fin_cases r <;> simp [initial,inputFile,inputStore]
  rw [initialStore] at a
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence d))⟩
  simp only [Encoding.bits_length]
  have length:=inputWord_length vista leaders candidate last
  have linear : (inputWord vista leaders candidate last).length+1 ≤
      ((inputWord vista leaders candidate last).length+1)^2 := Nat.le_self_pow (by decide) _
  dsimp only [code] at *
  omega
end Counting.StackMachine.AuditPrefix
end
section
namespace Counting.StackMachine.EncodingPrograms
open Routine
set_option backward.isDefEq.respectTransparency false
def negateFlag (extra : Nat) (flag : Fin (extra+2)) : Routine extra :=
  branchRoutine flag (pushBit flag false) (pushBit flag true)
theorem negateFlag_executes (extra : Nat) (flag : Fin (extra+2)) (store : Store extra)
    (bit : Bool) (tail : List Bool) (status : store flag=bit::tail) :
    Executes (negateFlag extra flag) store 2 (Function.update store flag ((!bit)::tail)) := by
  have pushed:=pushBit_executes flag (!bit) (Function.update store flag tail)
  simp only [Function.update_self,Function.update_idem] at pushed
  cases bit with
  | false => exact branch_executes_false flag _ _ store _ tail 1 status pushed
  | true => exact branch_executes_true flag _ _ store _ tail 1 status pushed
def positiveGuard (extra : Nat) (source status : Fin (extra+2)) : Routine extra :=
  sequence (pushBit source false)
    (sequence (ofProgram (canonicalProgram extra source status))
      (ofProgram (combineFlagsProgram extra status)))
theorem positiveGuard_executes (extra : Nat) (source status : Fin (extra+2))
    (distinct : source≠status) (store : Store extra) (accepted : Bool) (tail : List Bool)
    (flag : store status=accepted::tail) :
    Executes (positiveGuard extra source status) store ((store source).length+9)
      (Function.update (Function.update store source []) status
        ((accepted && lastPayloadBit false (store source))::tail)) := by
  let pushed:=Function.update store source (false::store source)
  have first:=pushBit_executes source false store
  have second:=canonical_executes extra source status distinct pushed
  simp only [pushed,Function.update_self,Function.update_of_ne (Ne.symm distinct),
    Function.update_idem,canonicalPayload,lastPayloadBit,List.length_cons] at second
  let checked:=Function.update (Function.update store source []) status
    (lastPayloadBit false (store source)::store status)
  have third:=combineFlags_executes extra status checked accepted
    (lastPayloadBit false (store source)) tail (by simp [checked,flag])
  simp only [checked,Function.update_idem] at third
  have composed:=first.sequence (second.sequence third)
  convert composed using 1 <;> first | rfl | omega
def canonicalGuard (extra : Nat) (w : Fin 4 ↪ Fin (extra+4)) : Routine (extra+2) :=
  sequence (ofProgram (ListPrograms.copyProgram (extra+1) (w 0) (w 2) (w 3)))
    (sequence (ofProgram (canonicalProgram (extra+2) (w 2) (w 1)))
      (ofProgram (combineFlagsProgram (extra+2) (w 1))))
theorem canonicalGuard_executes (extra : Nat) (w : Fin 4 ↪ Fin (extra+4))
    (store : Store (extra+2)) (accepted : Bool) (tail : List Bool)
    (flag : store (w 1)=accepted::tail) (copyEmpty : store (w 2)=[]) (scratchEmpty : store (w 3)=[]) :
    Executes (canonicalGuard extra w) store (6*(store (w 0)).length+9)
      (Function.update store (w 1) ((accepted && canonicalPayload (store (w 0)))::tail)) := by
  have ne (i j : Fin 4) (h : i≠j) : w i≠w j := fun eq=>h (w.injective eq)
  let copied:=Function.update store (w 2) (store (w 0))
  have first : Executes (ofProgram (ListPrograms.copyProgram (extra+1) (w 0) (w 2) (w 3)))
      store (5*(store (w 0)).length+2) copied := by
    simpa +instances only [ListPrograms.copyProgram,copyEmpty,List.append_nil,copied] using
      copy_executes (extra+1) (w 0) (w 2) (w 3) (ne 0 2 (by decide))
        (ne 0 3 (by decide)) (ne 2 3 (by decide)) store scratchEmpty
  have restored : Function.update copied (w 2) []=store := by
    simp only [copied,Function.update_idem]
    rw [←copyEmpty,Function.update_eq_self]
  have second:=canonical_executes (extra+2) (w 2) (w 1) (ne 2 1 (by decide)) copied
  simp only [copied,Function.update_self] at second
  rw [restored] at second
  simp only [Function.update_of_ne (ne 1 2 (by decide))] at second
  let checked:=Function.update store (w 1) (canonicalPayload (store (w 0))::store (w 1))
  have third:=combineFlags_executes (extra+2) (w 1) checked accepted
    (canonicalPayload (store (w 0))) tail (by simp [checked,flag])
  simp only [checked,Function.update_idem] at third
  have composed:=first.sequence (second.sequence third)
  convert composed using 1 <;> first | rfl | omega
def strictGuard (extra : Nat) (w : Fin 6 ↪ Fin (extra+6)) : Routine (extra+4) :=
  sequence (Binary.preservingComparison extra w)
    (sequence (negateFlag (extra+4) (w 2)) (ofProgram (combineFlagsProgram (extra+4) (w 2))))
theorem strictGuard_executes (extra : Nat) (w : Fin 6 ↪ Fin (extra+6))
    (store : Store (extra+4)) (accepted : Bool) (tail : List Bool)
    (flag : store (w 2)=accepted::tail) (a : store (w 3)=[]) (b : store (w 4)=[]) (c : store (w 5)=[]) :
    Executes (strictGuard extra w) store
      (Binary.preservingCompareCost (store (w 0)) (store (w 1))+7)
      (Function.update store (w 2)
        ((accepted && !Binary.compareBits true (store (w 0)) (store (w 1)))::tail)) := by
  have first:=Binary.preservingComparison_executes extra w store a b c
  let checked:=Function.update store (w 2) (Binary.compareBits true (store (w 0)) (store (w 1))::store (w 2))
  have second:=negateFlag_executes (extra+4) (w 2) checked
    (Binary.compareBits true (store (w 0)) (store (w 1))) (store (w 2)) (by simp [checked])
  simp only [checked,Function.update_idem] at second
  let negated:=Function.update store (w 2) ((!Binary.compareBits true (store (w 0)) (store (w 1)))::store (w 2))
  have third:=combineFlags_executes (extra+4) (w 2) negated accepted
    (!Binary.compareBits true (store (w 0)) (store (w 1))) tail (by simp [negated,flag])
  simp only [negated,Function.update_idem] at third
  have composed:=first.sequence (second.sequence third)
  exact composed
end Counting.StackMachine.EncodingPrograms
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def positivePreserving (extra : Nat) (w : Fin 4 ↪ Fin (extra+4)) : Routine (extra+2) :=
  sequence (ofProgram (ListPrograms.copyProgram (extra+1) (w 0) (w 2) (w 3)))
    (positiveGuard (extra+2) (w 2) (w 1))
theorem positivePreserving_executes (extra : Nat) (w : Fin 4 ↪ Fin (extra+4))
    (store : Store (extra+2)) (accepted : Bool) (tail : List Bool)
    (flag : store (w 1)=accepted::tail) (copyEmpty : store (w 2)=[]) (scratchEmpty : store (w 3)=[]) :
    Executes (positivePreserving extra w) store (6*(store (w 0)).length+12)
      (Function.update store (w 1) ((accepted && lastPayloadBit false (store (w 0)))::tail)) := by
  have ne (i j : Fin 4) (h : i≠j) : w i≠w j:=fun equal=>h (w.injective equal)
  have copying:=copy_executes (extra+1) (w 0) (w 2) (w 3) (ne 0 2 (by decide))
    (ne 0 3 (by decide)) (ne 2 3 (by decide)) store scratchEmpty
  rw [copyEmpty,List.append_nil] at copying
  let copied:=Function.update store (w 2) (store (w 0))
  have checking:=positiveGuard_executes (extra+2) (w 2) (w 1) (ne 2 1 (by decide)) copied accepted tail
    (by simp [copied,w.injective.eq_iff,flag])
  have reset : Function.update copied (w 2) []=store := by
    simp only [copied,Function.update_idem]
    rw [←copyEmpty,Function.update_eq_self]
  simp only [copied,Function.update_self] at checking
  rw [show Function.update (Function.update store (w 2) (store (w 0))) (w 2) []=store from reset] at checking
  have composed:=copying.sequence checking
  convert composed using 1 <;> first | rfl | omega
def leGuard (extra : Nat) (w : Fin 6 ↪ Fin (extra+6)) : Routine (extra+4) :=
  sequence (Binary.preservingComparison extra w) (ofProgram (combineFlagsProgram (extra+4) (w 2)))
theorem leGuard_executes (extra : Nat) (w : Fin 6 ↪ Fin (extra+6))
    (store : Store (extra+4)) (accepted : Bool) (tail : List Bool)
    (flag : store (w 2)=accepted::tail) (a : store (w 3)=[]) (b : store (w 4)=[]) (c : store (w 5)=[]) :
    Executes (leGuard extra w) store
      (Binary.preservingCompareCost (store (w 0)) (store (w 1))+4)
      (Function.update store (w 2)
        ((accepted && Binary.compareBits true (store (w 0)) (store (w 1)))::tail)) := by
  have compared:=Binary.preservingComparison_executes extra w store a b c
  let checked:=Function.update store (w 2)
    (Binary.compareBits true (store (w 0)) (store (w 1))::store (w 2))
  have combined:=combineFlags_executes (extra+4) (w 2) checked accepted
    (Binary.compareBits true (store (w 0)) (store (w 1))) tail (by simp [checked,flag])
  simp only [checked,Function.update_idem] at combined
  exact compared.sequence combined
def equalityGuard (extra : Nat) (w : Fin 6 ↪ Fin (extra+6)) : Routine (extra+4) :=
  sequence (Compare.preservingEquality extra w) (ofProgram (combineFlagsProgram (extra+4) (w 2)))
theorem equalityGuard_executes (extra : Nat) (w : Fin 6 ↪ Fin (extra+6))
    (store : Store (extra+4)) (accepted : Bool) (tail : List Bool)
    (flag : store (w 2)=accepted::tail) (a : store (w 3)=[]) (b : store (w 4)=[]) (c : store (w 5)=[]) :
    Executes (equalityGuard extra w) store
      (Compare.preservingCost (store (w 0)) (store (w 1))+4)
      (Function.update store (w 2) ((accepted && decide (store (w 0)=store (w 1)))::tail)) := by
  have compared:=Compare.preservingEquality_executes extra w store a b c
  let checked:=Function.update store (w 2) (decide (store (w 0)=store (w 1))::store (w 2))
  have combined:=combineFlags_executes (extra+4) (w 2) checked accepted
    (decide (store (w 0)=store (w 1))) tail (by simp [checked,flag])
  simp only [checked,Function.update_idem] at combined
  exact compared.sequence combined
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def distinctGuard (extra : Nat) (w : Fin 6 ↪ Fin (extra+6)) : Routine (extra+4):=
  sequence (Compare.preservingEquality extra w)
    (sequence (negateFlag (extra+4) (w 2)) (ofProgram (combineFlagsProgram (extra+4) (w 2))))
theorem distinctGuard_executes (extra : Nat) (w : Fin 6 ↪ Fin (extra+6))
    (store : Store (extra+4)) (accepted : Bool) (tail : List Bool)
    (status : store (w 2)=accepted::tail) (e3 : store (w 3)=[]) (e4 : store (w 4)=[]) (e5 : store (w 5)=[]) :
    Executes (distinctGuard extra w) store (Compare.preservingCost (store (w 0)) (store (w 1))+7)
      (Function.update store (w 2) ((accepted && !decide (store (w 0)=store (w 1)))::tail)) := by
  have compared:=Compare.preservingEquality_executes extra w store e3 e4 e5
  let checked:=Function.update store (w 2) (decide (store (w 0)=store (w 1))::store (w 2))
  have negated:=negateFlag_executes (extra+4) (w 2) checked
    (decide (store (w 0)=store (w 1))) (accepted::tail) (by simp [checked,status])
  let middle:=Function.update checked (w 2) ((!decide (store (w 0)=store (w 1)))::accepted::tail)
  have combined:=combineFlags_executes (extra+4) (w 2) middle accepted
    (!decide (store (w 0)=store (w 1))) tail (by simp [middle])
  have final : Function.update middle (w 2) ((accepted && !decide (store (w 0)=store (w 1)))::tail)=
      Function.update store (w 2) ((accepted && !decide (store (w 0)=store (w 1)))::tail):=by
    simp only [middle,checked,Function.update_idem]
  rw [final] at combined
  convert compared.sequence (negated.sequence combined) using 1; rfl
theorem canonical_nodes_distinct (first second : Executable.Node) :
    (!decide (Encoding.node.encode first=Encoding.node.encode second))=decide (first≠second):=by
  simp [Encoding.node.injective.eq_iff]
end Counting.StackMachine.DagValidation
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.EncodingPrograms
def countNext (header : List Bool) (current : Nat) : Nat :=
  if current.bits=header then current else current+1
def countRun (header : List Bool) (current : Nat) : Nat → Nat
  | 0 => current
  | fuel+1 => countRun header (countNext header current) fuel
theorem countNext_le (header : List Bool) (current : Nat) : countNext header current ≤ current+1 := by
  unfold countNext
  split_ifs <;> omega
theorem countRun_le (header : List Bool) (current fuel : Nat) : countRun header current fuel ≤ current+fuel := by
  induction fuel generalizing current with
  | zero => rfl
  | succ fuel ih =>
    have bounded := ih (countNext header current)
    have next := countNext_le header current
    simp only [countRun]
    omega
theorem countRun_fixed (value fuel : Nat) : countRun value.bits value fuel = value := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => simpa only [countRun,countNext,ite_true] using ih
theorem countRun_natural (value current fuel : Nat) (before : current≤value) :
    countRun value.bits current fuel = min (current+fuel) value := by
  induction fuel generalizing current with
  | zero => simp [countRun,Nat.min_eq_left before]
  | succ fuel ih =>
    by_cases same : current=value
    · subst current
      rw [countRun_fixed]
      omega
    · have different : current.bits≠value.bits := fun eq => same (Encoding.bits_injective eq)
      simp only [countRun,countNext,if_neg different]
      rw [ih (current+1) (by omega)]
      congr 1
      omega
theorem countRun_accept_iff (header : List Bool) (budget : Nat) :
    (countRun header 0 budget).bits=header ↔ ∃ value≤budget, header=value.bits := by
  constructor
  · intro accepted
    exact ⟨countRun header 0 budget,by simpa using countRun_le header 0 budget,accepted.symm⟩
  · rintro ⟨value,bounded,rfl⟩
    rw [countRun_natural value 0 budget (Nat.zero_le _)]
    simp only [Nat.zero_add,Nat.min_eq_right bounded]
end Counting.StackMachine.EncodingPrograms
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Routine
def copies (count : Nat) (word : List Bool) : List Bool := (List.replicate count word).flatten
theorem copies_zero (word : List Bool) : copies 0 word = [] := rfl
theorem copies_succ (count : Nat) (word : List Bool) : copies (count+1) word = copies count word ++ word := by
  simp [copies,List.replicate_succ',List.flatten_append]
theorem copies_unary (count length : Nat) (bit : Bool) : copies count (List.replicate length bit) =
    List.replicate (count*length) bit := by
  induction count with
  | zero => simp [copies]
  | succ count ih =>
      rw [copies_succ,ih,← List.replicate_add]
      congr 1
      ring
abbrev repeatedCopy (extra : Nat) (source counter target temporary : Fin (extra+3)) : Routine (extra+1) :=
  forEach counter (ofProgram (ListPrograms.copyProgram extra source target temporary))
theorem repeatedCopy_executes (extra : Nat) (source counter target temporary : Fin (extra+3))
    (sc : source ≠ counter) (st : source ≠ target) (sw : source ≠ temporary)
    (ct : counter ≠ target) (cw : counter ≠ temporary) (tw : target ≠ temporary)
    (counterWord : List Bool) (store : Fin (extra+3) → List Bool)
    (contents : store counter = counterWord) (work : store temporary = []) :
    Executes (repeatedCopy extra source counter target temporary) store
      ((5*(store source).length+4)*counterWord.length+1)
      (Function.update (Function.update store counter []) target
        (copies counterWord.length (store source)++store target)) := by
  induction counterWord generalizing store with
  | nil =>
      have identity : Function.update (Function.update store counter []) target
          (copies 0 (store source)++store target) = store := by
        have cleared : Function.update store counter [] = store := by
          rw [← contents,Function.update_eq_self]
        simp only [copies_zero,List.nil_append,cleared,Function.update_eq_self]
      simp only [List.length_nil] at ⊢
      rw [identity]
      obtain ⟨ran,halted⟩ := repeat_empty counter
        (ofProgram (ListPrograms.copyProgram extra source target temporary)) store contents
      exact ⟨⟨1,store⟩,ran,halted,rfl⟩
  | cons bit rest ih =>
      let consumed := Function.update store counter rest
      let after := Function.update consumed target (store source++store target)
      have consumedSource : consumed source = store source := by simp [consumed,sc]
      have consumedTarget : consumed target = store target := by simp [consumed,Ne.symm ct]
      have consumedWork : consumed temporary = [] := by simp [consumed,Ne.symm cw,work]
      obtain ⟨middle,bodyRun,bodyHalt,bodyStore⟩ :=
        copy_executes extra source target temporary st sw tw consumed consumedWork
      have bodyResult : middle.store = after := by
        rw [bodyStore]
        funext register
        by_cases same : register = target
        · subst register
          simp [after,Function.update,consumedSource,consumedTarget]
        · simp [after,Function.update,same]
          all_goals (intro equal; exact False.elim (same equal))
      have nextContents : after counter = rest := by simp [after,consumed,ct]
      have nextWork : after temporary = [] := by simp [after,consumed,Ne.symm tw,Ne.symm cw,work]
      have nextSource : after source = store source := by simp [after,consumed,st,sc]
      have nextTarget : after target = store source++store target := by simp [after]
      obtain ⟨finish,tailRun,tailHalt,tailStore⟩ := ih after nextContents nextWork
      have firstRun := repeat_iteration counter
        (ofProgram (ListPrograms.copyProgram extra source target temporary)) store bit rest contents
        (5*(consumed source).length+2) middle bodyRun bodyHalt
      have time : (5*(store source).length+4)*(bit::rest).length+1 =
          (5*(consumed source).length+2+2)+((5*(after source).length+4)*rest.length+1) := by
        rw [consumedSource,nextSource,List.length_cons]
        ring
      refine ⟨finish,?_,tailHalt,?_⟩
      · rw [time,Machine.run_add,firstRun,Option.bind_some,bodyResult,tailRun]
      · rw [tailStore,nextSource,nextTarget,List.length_cons,copies_succ]
        funext register
        by_cases a : register = target
        · subst register
          simp [List.append_assoc]
        · by_cases b : register = counter
          · subst register
            simp [ct]
          · simp [after,consumed,a,b]
theorem unary_multiply_executes (extra : Nat) (source counter target temporary : Fin (extra+3))
    (sc : source ≠ counter) (st : source ≠ target) (sw : source ≠ temporary)
    (ct : counter ≠ target) (cw : counter ≠ temporary) (tw : target ≠ temporary)
    (multiplicand multiplier : Nat) (store : Fin (extra+3) → List Bool)
    (left : store source = List.replicate multiplicand true)
    (right : store counter = List.replicate multiplier true) (work : store temporary = []) :
    Executes (repeatedCopy extra source counter target temporary) store
      ((5*multiplicand+4)*multiplier+1)
      (Function.update (Function.update store counter []) target
        (List.replicate (multiplier*multiplicand) true++store target)) := by
  simpa only [left,List.length_replicate,copies_unary] using
    repeatedCopy_executes extra source counter target temporary sc st sw ct cw tw _ store right work
end Counting.StackMachine.Routine
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Routine
abbrev PowerWorkspace (extra : Nat) := Fin 5 ↪ Fin (extra+5)
def powerStep (extra : Nat) (workspace : PowerWorkspace extra) : Routine (extra+3) :=
  sequence (ofProgram (ListPrograms.copyProgram (extra+2) (workspace 0) (workspace 2) (workspace 4)))
    (sequence (repeatedCopy (extra+2) (workspace 1) (workspace 2) (workspace 3) (workspace 4))
      (sequence (clear (workspace 1))
        (ofProgram (ListPrograms.reverseProgram (extra+3) (workspace 3) (workspace 1)))))
variable {extra : Nat}
theorem workspace_ne (workspace : PowerWorkspace extra) {first second : Fin 5} (distinct : first ≠ second) :
    workspace first ≠ workspace second := fun same => distinct (workspace.injective same)
theorem powerStep_executes (extra : Nat) (w : PowerWorkspace extra) (store : Fin (extra+5) → List Bool)
    (base accumulator : Nat) (baseValue : store (w 0) = List.replicate base true)
    (accValue : store (w 1) = List.replicate accumulator true)
    (counterEmpty : store (w 2) = []) (productEmpty : store (w 3) = []) (workEmpty : store (w 4) = []) :
    Executes (powerStep extra w) store (7*accumulator*base+9*base+accumulator+8)
      (Function.update store (w 1) (List.replicate (accumulator*base) true)) := by
  let copied := Function.update store (w 2) (List.replicate base true)
  have copy : Executes (ofProgram (ListPrograms.copyProgram (extra+2) (w 0) (w 2) (w 4))) store
      (5*base+2) copied := by
    obtain ⟨finish, run, halted, finalStore⟩ := copy_executes (extra+2) (w 0) (w 2) (w 4)
      (workspace_ne w (by decide)) (workspace_ne w (by decide)) (workspace_ne w (by decide)) store workEmpty
    refine ⟨finish, ?_, halted, ?_⟩
    · simpa only [baseValue,List.length_replicate] using run
    · rw [finalStore]
      funext register
      by_cases equal : register = w 2
      · subst register; simp [copied,baseValue,counterEmpty]
      · simp [copied,Function.update,equal]
        all_goals (intro same; exact False.elim (equal same))
  let multiplied := Function.update (Function.update copied (w 2) []) (w 3) (List.replicate (base*accumulator) true)
  have multiplication : Executes (repeatedCopy (extra+2) (w 1) (w 2) (w 3) (w 4)) copied
      ((5*accumulator+4)*base+1) multiplied := by
    have left : copied (w 1) = List.replicate accumulator true := by simp [copied,w.injective.eq_iff,accValue]
    have right : copied (w 2) = List.replicate base true := by simp [copied]
    have work : copied (w 4) = [] := by simp [copied,w.injective.eq_iff,workEmpty]
    have product : copied (w 3) = [] := by simp [copied,w.injective.eq_iff,productEmpty]
    simpa only [product,List.append_nil,multiplied] using
      unary_multiply_executes (extra+2) (w 1) (w 2) (w 3) (w 4)
        (workspace_ne w (by decide)) (workspace_ne w (by decide)) (workspace_ne w (by decide))
        (workspace_ne w (by decide)) (workspace_ne w (by decide)) (workspace_ne w (by decide))
        accumulator base copied left right work
  let cleared := Function.update multiplied (w 1) []
  have accMultiplied : multiplied (w 1) = List.replicate accumulator true := by
    simp [multiplied,copied,w.injective.eq_iff,accValue]
  have clearing : Executes (clear (w 1)) multiplied (accumulator+1) cleared := by
    simpa only [accMultiplied,List.length_replicate,cleared] using clear_executes (w 1) multiplied
  have source : cleared (w 3) = List.replicate (base*accumulator) true := by
    simp [cleared,multiplied,w.injective.eq_iff]
  have target : cleared (w 1) = [] := by simp [cleared]
  let result := Function.update (Function.update cleared (w 3) []) (w 1) (List.replicate (base*accumulator) true)
  have reversed : Executes (ofProgram (ListPrograms.reverseProgram (extra+3) (w 3) (w 1))) cleared
      (2*(base*accumulator)+1) result := by
    obtain ⟨finish, run, halted, finalStore⟩ :=
      reverse_executes (extra+3) (w 3) (w 1) (workspace_ne w (by decide)) cleared
    refine ⟨finish, ?_, halted, ?_⟩
    · simpa only [source,List.length_replicate] using run
    · rw [finalStore]
      funext register
      by_cases equal : register = w 1
      · subst register; simp [result,source,target]
      · simp [result,Function.update,equal]
        try exact (if_neg equal).symm
  have combined := copy.sequence (multiplication.sequence (clearing.sequence reversed))
  have cost : 5*base+2+1+(((5*accumulator+4)*base+1)+1+((accumulator+1)+1+(2*(base*accumulator)+1))) =
      7*accumulator*base+9*base+accumulator+8 := by ring
  have result_eq : result = Function.update store (w 1) (List.replicate (accumulator*base) true) := by
    funext register
    by_cases a : register = w 1
    · subst register
      simp [result, Nat.mul_comm]
    · by_cases b : register = w 2
      · subst register
        simp [result,cleared,multiplied,copied,w.injective.eq_iff,counterEmpty]
      · by_cases c : register = w 3
        · subst register
          simp [result,cleared,multiplied,copied,w.injective.eq_iff,productEmpty]
        · simp [result,cleared,multiplied,copied,a,b,c]
  rw [cost,result_eq] at combined
  exact combined
def power (extra : Nat) (workspace : PowerWorkspace extra) : Nat → Routine (extra+3)
  | 0 => skip (extra+3)
  | exponent+1 => sequence (power extra workspace exponent) (powerStep extra workspace)
def powerTime (base accumulator : Nat) : Nat → Nat
  | 0 => 0
  | exponent+1 => powerTime base accumulator exponent+1+
      (7*(accumulator*base^exponent)*base+9*base+accumulator*base^exponent+8)
theorem power_executes (extra : Nat) (w : PowerWorkspace extra) (exponent : Nat)
    (store : Fin (extra+5) → List Bool) (base accumulator : Nat)
    (baseValue : store (w 0) = List.replicate base true)
    (accValue : store (w 1) = List.replicate accumulator true)
    (counterEmpty : store (w 2) = []) (productEmpty : store (w 3) = []) (workEmpty : store (w 4) = []) :
    Executes (power extra w exponent) store (powerTime base accumulator exponent)
      (Function.update store (w 1) (List.replicate (accumulator*base^exponent) true)) := by
  induction exponent with
  | zero =>
      simpa only [power,powerTime,pow_zero,Nat.mul_one,← accValue,Function.update_eq_self] using skip_executes store
  | succ exponent ih =>
      let middle := Function.update store (w 1) (List.replicate (accumulator*base^exponent) true)
      have baseMiddle : middle (w 0) = List.replicate base true := by simp [middle,w.injective.eq_iff,baseValue]
      have accMiddle : middle (w 1) = List.replicate (accumulator*base^exponent) true := by simp [middle]
      have counterMiddle : middle (w 2) = [] := by simp [middle,w.injective.eq_iff,counterEmpty]
      have productMiddle : middle (w 3) = [] := by simp [middle,w.injective.eq_iff,productEmpty]
      have workMiddle : middle (w 4) = [] := by simp [middle,w.injective.eq_iff,workEmpty]
      have next := powerStep_executes extra w middle base (accumulator*base^exponent)
        baseMiddle accMiddle counterMiddle productMiddle workMiddle
      have combined := ih.sequence next
      simpa only [power,powerTime,middle,Function.update_idem,pow_succ,Nat.mul_assoc] using combined
theorem powerTime_bound (base accumulator exponent : Nat) :
    powerTime base accumulator exponent ≤ 20*exponent*(accumulator+1)*(base+1)^exponent := by
  induction exponent with
  | zero => simp [powerTime]
  | succ exponent ih =>
      have one : 1 ≤ (base+1)^exponent := Nat.one_le_pow exponent _ (by omega)
      have powerMono : base^exponent ≤ (base+1)^exponent := Nat.pow_le_pow_left (by omega) _
      have previous : powerTime base accumulator exponent ≤
          20*exponent*(accumulator+1)*(base+1)^(exponent+1) := by
        apply ih.trans
        rw [pow_succ]
        nlinarith
      have contribution : 1+(7*(accumulator*base^exponent)*base+9*base+accumulator*base^exponent+8) ≤
          20*(accumulator+1)*(base+1)^(exponent+1) := by
        rw [pow_succ]
        have product := Nat.mul_le_mul_left (7*accumulator*base+accumulator) powerMono
        have constant := Nat.mul_le_mul_left (9*base+9) one
        have coefficient : 7*accumulator*base+accumulator+9*base+9 ≤ 20*(accumulator+1)*(base+1) := by
          nlinarith
        have scaled := Nat.mul_le_mul_right ((base+1)^exponent) coefficient
        nlinarith
      simp only [powerTime]
      nlinarith
end Counting.StackMachine.Routine
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Routine
def emitNatural (extra : Nat) (w : PowerWorkspace extra) : Routine (extra+3) :=
  sequence (ofProgram (ListPrograms.copyProgram (extra+2) (w 0) (w 2) (w 4)))
    (sequence (ofProgram (Unary.toBinaryProgram (extra+2) (w 2) (w 3) (w 4)))
      (EncodingPrograms.frameRoutine (extra+2) (w 3) (w 1) (w 4)))
theorem emitNatural_executes (extra : Nat) (w : PowerWorkspace extra)
    (store : Fin (extra+5) → List Bool) (counterEmpty : store (w 2) = [])
    (binaryEmpty : store (w 3) = []) (workEmpty : store (w 4) = []) :
    ∃ transitions ≤ 20*((store (w 0)).length+1)^2,
      Executes (emitNatural extra w) store transitions
        (Function.update store (w 1) (Encoding.natural.encode (store (w 0)).length++store (w 1))) := by
  let copied := Function.update store (w 2) (store (w 0))
  have copy : Executes (ofProgram (ListPrograms.copyProgram (extra+2) (w 0) (w 2) (w 4))) store
      (5*(store (w 0)).length+2) copied := by
    obtain ⟨finish,run,halted,finalStore⟩ := copy_executes (extra+2) (w 0) (w 2) (w 4)
      (workspace_ne w (by decide)) (workspace_ne w (by decide)) (workspace_ne w (by decide)) store workEmpty
    refine ⟨finish,run,halted,?_⟩
    rw [finalStore]
    funext register
    by_cases equal : register = w 2
    · subst register; simp [copied,counterEmpty]
    · simp [copied,Function.update,equal]
      all_goals (intro same; exact False.elim (equal same))
  obtain ⟨convertTime,convertBound,convertedRun⟩ := toBinary_executes (extra+2) (w 2) (w 3) (w 4)
    (workspace_ne w (by decide)) (workspace_ne w (by decide)) (workspace_ne w (by decide)) copied 0
    (by simp [copied,w.injective.eq_iff,binaryEmpty])
    (by simp [copied,w.injective.eq_iff,workEmpty])
  let converted := Function.update (Function.update copied (w 2) []) (w 3) (store (w 0)).length.bits
  have conversion : Executes (ofProgram (Unary.toBinaryProgram (extra+2) (w 2) (w 3) (w 4))) copied
      convertTime converted := by
    obtain ⟨finish,run,halted,finalStore⟩ := convertedRun
    refine ⟨finish,run,halted,?_⟩
    rw [finalStore]
    funext register
    by_cases equal : register = w 3
    · subst register; simp [converted,copied]
    · simp [converted,Function.update,equal]
      try exact (if_neg equal).symm
  have convertedBits : converted (w 3) = (store (w 0)).length.bits := by simp [converted]
  have framed := EncodingPrograms.frame_executes (extra+2) (w 3) (w 1) (w 4)
    (workspace_ne w (by decide)) (workspace_ne w (by decide)) (workspace_ne w (by decide)) converted
    (by simp [converted,copied,w.injective.eq_iff,workEmpty])
  have combined := copy.sequence (conversion.sequence framed)
  refine ⟨5*(store (w 0)).length+2+1+(convertTime+1+(5*(converted (w 3)).length+4)),?_,?_⟩
  · have bitsBound : (store (w 0)).length.size ≤ (store (w 0)).length :=
      Nat.size_le.mpr Nat.lt_two_pow_self
    simp only [copied,Function.update_self,Nat.zero_add] at convertBound
    rw [convertedBits,Encoding.bits_length]
    nlinarith
  · have finalStore : EncodingPrograms.frameResult (extra+2) (w 3) (w 1) (w 4) converted =
        Function.update store (w 1) (Encoding.natural.encode (store (w 0)).length++store (w 1)) := by
      funext register
      by_cases binary : register = w 3
      · subst register
        simp [EncodingPrograms.frameResult,w.injective.eq_iff,binaryEmpty]
      · by_cases output : register = w 1
        · subst register
          simp [EncodingPrograms.frameResult,converted,copied,w.injective.eq_iff,Encoding.natural]
        · by_cases scratch : register = w 4
          · subst register
            simp [EncodingPrograms.frameResult,w.injective.eq_iff,workEmpty]
          · by_cases counter : register = w 2
            · subst register
              simp [EncodingPrograms.frameResult,converted,copied,w.injective.eq_iff,counterEmpty]
            · simp [EncodingPrograms.frameResult,converted,copied,binary,output,scratch,counter]
    rw [finalStore] at combined
    exact combined
end Counting.StackMachine.Routine
end
section
namespace Counting.StackMachine.EncodingPrograms
set_option backward.isDefEq.respectTransparency false
abbrev CountWorkspace (extra : Nat) := Fin 11 ↪ Fin (extra+11)
def countEmitRoles (extra : Nat) (w : CountWorkspace extra) : Routine.PowerWorkspace (extra+6) :=
  ⟨fun i => w (![1,2,3,4,5] i),by intro a b same; exact (by decide : Function.Injective (![(1:Fin 11),2,3,4,5])) (w.injective same)⟩
def countCompareRoles (extra : Nat) (w : CountWorkspace extra) : Fin 6 ↪ Fin (extra+11) :=
  ⟨fun i => w (![0,2,6,7,8,9] i),by intro a b same; exact (by decide : Function.Injective (![(0:Fin 11),2,6,7,8,9])) (w.injective same)⟩
def countBody (extra : Nat) (w : CountWorkspace extra) : Routine (extra+9) :=
  Routine.sequence (Routine.emitNatural (extra+6) (countEmitRoles extra w))
    (Routine.sequence (Compare.preservingEquality (extra+5) (countCompareRoles extra w))
      (Routine.sequence (Routine.clear (w 2))
        (branchRoutine (w 6) (Routine.skip (extra+9)) (Routine.pushBit (w 1) true))))
def countBodyResult (extra : Nat) (w : CountWorkspace extra)
    (store : Fin (extra+11) → List Bool) : Fin (extra+11) → List Bool :=
  if Encoding.natural.encode (store (w 1)).length = store (w 0) then store
  else Function.update store (w 1) (true::store (w 1))
theorem countBody_executes (extra : Nat) (w : CountWorkspace extra)
    (store : Fin (extra+11) → List Bool)
    (empty : ∀ i : Fin 11, i∈({2,3,4,5,7,8,9}:Finset (Fin 11)) → store (w i)=[]) :
    ∃ time ≤ 60*((store (w 1)).length+(store (w 0)).length+1)^2,
      Routine.Executes (countBody extra w) store time (countBodyResult extra w store) := by
  let code := Encoding.natural.encode (store (w 1)).length
  let emitted := Function.update store (w 2) code
  have emit2 : store (w 2)=[] := empty 2 (by decide)
  have emit3 : store (w 3)=[] := empty 3 (by decide)
  have emit4 : store (w 4)=[] := empty 4 (by decide)
  have emit5 : store (w 5)=[] := empty 5 (by decide)
  obtain ⟨emitTime,emitBound,emitRun⟩ := Routine.emitNatural_executes (extra+6) (countEmitRoles extra w) store
    emit3 emit4 emit5
  have emit : Routine.Executes (Routine.emitNatural (extra+6) (countEmitRoles extra w)) store emitTime emitted := by
    simpa only [countEmitRoles,Function.Embedding.coeFn_mk,Matrix.cons_val_zero,Matrix.cons_val_one,
      emit2,List.append_nil] using emitRun
  have emittedAt (i : Fin 11) (neq : i≠2) : emitted (w i)=store (w i) := by
    simp only [emitted,Function.update_of_ne (fun same => neq (w.injective same))]
  have comparison := Compare.preservingEquality_executes (extra+5) (countCompareRoles extra w) emitted
    (by simpa [countCompareRoles] using (emittedAt 7 (by decide)).trans (empty 7 (by decide)))
    (by simpa [countCompareRoles] using (emittedAt 8 (by decide)).trans (empty 8 (by decide)))
    (by simpa [countCompareRoles] using (emittedAt 9 (by decide)).trans (empty 9 (by decide)))
  let checked := Function.update emitted (w 6) (decide (store (w 0)=code)::store (w 6))
  have compare : Routine.Executes (Compare.preservingEquality (extra+5) (countCompareRoles extra w)) emitted
      (Compare.preservingCost (store (w 0)) code) checked := by
    simpa [countCompareRoles,emitted,checked,w.injective.eq_iff] using comparison
  have checkedCode : checked (w 2)=code := by simp [checked,emitted,w.injective.eq_iff]
  have cleared : Function.update checked (w 2) [] =
      Function.update store (w 6) (decide (store (w 0)=code)::store (w 6)) := by
    funext r
    by_cases a : r=w 2
    · subst r; simp [w.injective.eq_iff,emit2]
    · by_cases b : r=w 6
      · subst r; simp [checked,w.injective.eq_iff]
      · simp [checked,emitted,a,b]
  have clear := Routine.clear_executes (w 2) checked
  rw [checkedCode,cleared] at clear
  let ready := Function.update store (w 6) (decide (store (w 0)=code)::store (w 6))
  have consumed : Function.update ready (w 6) (store (w 6)) = store := by
    simp only [ready,Function.update_idem,Function.update_eq_self]
  have branch : ∃ branchTime≤2,
      Routine.Executes (branchRoutine (w 6) (Routine.skip (extra+9)) (Routine.pushBit (w 1) true))
        ready branchTime (countBodyResult extra w store) := by
    by_cases equal : store (w 0)=code
    · have condition : ready (w 6)=true::store (w 6) := by simp [ready,equal]
      have skip : Routine.Executes (Routine.skip (extra+9))
          (Function.update ready (w 6) (store (w 6))) 0 store := by
        rw [consumed]; exact Routine.skip_executes store
      refine ⟨1,by decide,?_⟩
      have run := branch_executes_true (w 6) (Routine.skip (extra+9)) (Routine.pushBit (w 1) true)
        ready store (store (w 6)) 0 condition skip
      unfold countBodyResult
      rw [if_pos (show Encoding.natural.encode (store (w 1)).length=store (w 0) from equal.symm)]
      exact run
    · have condition : ready (w 6)=false::store (w 6) := by simp [ready,equal]
      have push : Routine.Executes (Routine.pushBit (w 1) true)
          (Function.update ready (w 6) (store (w 6))) 1
          (Function.update store (w 1) (true::store (w 1))) := by
        rw [consumed]; exact Routine.pushBit_executes (w 1) true store
      refine ⟨2,by decide,?_⟩
      have run := branch_executes_false (w 6) (Routine.skip (extra+9)) (Routine.pushBit (w 1) true)
        ready _ (store (w 6)) 1 condition push
      unfold countBodyResult
      rw [if_neg (show Encoding.natural.encode (store (w 1)).length≠store (w 0) from Ne.symm equal)]
      exact run
  obtain ⟨branchTime,branchBound,branchRun⟩:=branch
  have combined := emit.sequence (compare.sequence (clear.sequence branchRun))
  refine ⟨emitTime+1+(Compare.preservingCost (store (w 0)) code+1+(code.length+1+1+branchTime)),?_,combined⟩
  have compareBound := Compare.preservingCost_le (store (w 0)) code
  have sizeBound : (store (w 1)).length.size ≤ (store (w 1)).length := Nat.size_le.mpr Nat.lt_two_pow_self
  have codeLength : code.length=2*(store (w 1)).length.size+1 := Encoding.natural_length _
  simp only [countEmitRoles,Function.Embedding.coeFn_mk,Matrix.cons_val_zero] at emitBound
  nlinarith [sq_nonneg ((store (w 0)).length : Int)]
end Counting.StackMachine.EncodingPrograms
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.EncodingPrograms
theorem forEach_executes_bounded {extra : Nat} (counter : Fin (extra+2)) (body : Routine extra)
    (transform : Routine.Store extra → Routine.Store extra)
    (invariant : Routine.Store extra → Prop) (bodyBound : Nat)
    (executes : ∀ store, invariant store → ∃ time≤bodyBound,
      Routine.Executes body (Routine.consume counter store) time (transform (Routine.consume counter store)))
    (preserved : ∀ store, invariant store → invariant (Routine.iteration counter transform store))
    (counterPreserved : ∀ store, transform store counter=store counter)
    (count : Nat) (store : Routine.Store extra) (length : (store counter).length=count)
    (valid : invariant store) :
    ∃ time≤count*(bodyBound+2)+1,
      Routine.Executes (Routine.forEach counter body) store time
        ((Routine.iteration counter transform)^[count] store) := by
  induction count generalizing store with
  | zero =>
    have empty : store counter=[] := List.length_eq_zero_iff.mp length
    obtain ⟨ran,halted⟩:=Routine.repeat_empty counter body store empty
    exact ⟨1,by simp,⟨⟨1,store⟩,ran,halted,rfl⟩⟩
  | succ count ih =>
    cases contents : store counter with
    | nil => simp only [contents,List.length_nil] at length; omega
    | cons bit rest =>
      obtain ⟨bodyTime,bodyTimeBound,middle,bodyRun,bodyHalt,bodyStore⟩:=executes store valid
      have nextLength : ((Routine.iteration counter transform store) counter).length=count := by
        simp only [Routine.iteration,counterPreserved,Routine.consume,Function.update_self,contents,List.tail_cons]
        simp only [contents,List.length_cons] at length
        omega
      obtain ⟨tailTime,tailTimeBound,finish,tailRun,tailHalt,tailStore⟩:=
        ih (Routine.iteration counter transform store) nextLength (preserved store valid)
      have firstRun:=Routine.repeat_iteration counter body store bit rest contents bodyTime middle
        (by simpa only [Routine.consume,contents,List.tail_cons] using bodyRun) bodyHalt
      have changed : middle.store=Routine.iteration counter transform store := bodyStore
      refine ⟨bodyTime+2+tailTime,by nlinarith,⟨finish,?_,tailHalt,?_⟩⟩
      · rw [Machine.run_add,firstRun,Option.bind_some,changed,tailRun]
      · rw [Function.iterate_succ_apply]
        exact tailStore
end Counting.StackMachine.EncodingPrograms
end
section
namespace Counting.StackMachine.EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def countState (extra : Nat) (w : CountWorkspace extra) (base : Fin (extra+11) → List Bool)
    (header : List Bool) (current : Nat) (budget : List Bool) : Fin (extra+11) → List Bool :=
  fun r => if r=w 0 then Encoding.frame header else if r=w 1 then List.replicate current true
    else if r=w 10 then budget else base r
theorem frame_injective : Function.Injective Encoding.frame := by
  intro a b equal
  have decoded := congrArg (fun input => Encoding.unframe (input++[])) equal
  simpa only [Encoding.unframe_frame,Option.some.injEq,Prod.mk.injEq,and_true] using decoded
theorem countState_body (extra : Nat) (w : CountWorkspace extra) (base : Fin (extra+11) → List Bool)
    (header : List Bool) (current : Nat) (budget : List Bool) :
    countBodyResult extra w (countState extra w base header current budget) =
      countState extra w base header (countNext header current) budget := by
  have compare : Encoding.natural.encode current=Encoding.frame header ↔ current.bits=header :=
    frame_injective.eq_iff
  simp only [countBodyResult,countState,w.injective.eq_iff]
  simp only [show (0:Fin 11)≠1 by decide,show (1:Fin 11)≠0 by decide,if_false,ite_true,List.length_replicate]
  by_cases same : current.bits=header
  · rw [if_pos (compare.mpr same)]
    simp only [countNext,same,ite_true]
  · rw [if_neg (fun equal => same (compare.mp equal))]
    simp only [countNext,same,if_false]
    funext r
    by_cases a : r=w 0
    · subst r; simp [countState,w.injective.eq_iff]
    · by_cases b : r=w 1
      · subst r; simp [countState,w.injective.eq_iff,List.replicate_succ]
      · simp [countState,a,b]
theorem countState_budget (extra : Nat) (w : CountWorkspace extra) (base : Fin (extra+11) → List Bool)
    (header : List Bool) (current : Nat) (old budget : List Bool) :
    Function.update (countState extra w base header current old) (w 10) budget =
      countState extra w base header current budget := by
  funext r
  by_cases a : r=w 10
  · subst r; simp [countState,w.injective.eq_iff]
  · simp [countState,a]
def countLoop (extra : Nat) (w : CountWorkspace extra) : Routine (extra+9) :=
  Routine.forEach (w 10) (countBody extra w)
theorem countLoop_executes (extra : Nat) (w : CountWorkspace extra)
    (base : Fin (extra+11) → List Bool) (header : List Bool)
    (empty : ∀ i : Fin 11, i∈({2,3,4,5,7,8,9}:Finset (Fin 11)) → base (w i)=[])
    (budget : List Bool) (current limit : Nat) (bounded : current+budget.length≤limit) :
    ∃ time ≤ budget.length*(60*(limit+(Encoding.frame header).length+1)^2+2)+1,
      Routine.Executes (countLoop extra w) (countState extra w base header current budget) time
        (countState extra w base header (countRun header current budget.length) []) := by
  induction budget generalizing current with
  | nil =>
    have source : countState extra w base header current [] (w 10)=[] := by simp [countState,w.injective.eq_iff]
    obtain ⟨ran,halted⟩ := Routine.repeat_empty (w 10) (countBody extra w) _ source
    exact ⟨1,by simp,⟨⟨1,_⟩,ran,halted,rfl⟩⟩
  | cons bit budget ih =>
    let start := countState extra w base header current (bit::budget)
    let consumed := countState extra w base header current budget
    have work : ∀ i : Fin 11, i∈({2,3,4,5,7,8,9}:Finset (Fin 11)) → consumed (w i)=[] := by
      intro i member
      have not0 : i≠0 := by intro eq; subst i; exact (by decide : (0:Fin 11)∉({2,3,4,5,7,8,9}:Finset (Fin 11))) member
      have not1 : i≠1 := by intro eq; subst i; exact (by decide : (1:Fin 11)∉({2,3,4,5,7,8,9}:Finset (Fin 11))) member
      have not10 : i≠10 := by intro eq; subst i; exact (by decide : (10:Fin 11)∉({2,3,4,5,7,8,9}:Finset (Fin 11))) member
      simpa only [consumed,countState,w.injective.eq_iff,if_neg not0,if_neg not1,if_neg not10] using empty i member
    obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalt,bodyStore⟩:=countBody_executes extra w consumed work
    have source : start (w 10)=bit::budget := by simp [start,countState,w.injective.eq_iff]
    have changed : Function.update start (w 10) budget=consumed := countState_budget extra w base header current _ _
    have firstRun := Routine.repeat_iteration (w 10) (countBody extra w) start bit budget source bodyTime finishBody
      (by simpa only [changed] using bodyRun) bodyHalt
    change Machine.run (step (countLoop extra w).program) (bodyTime+2)
      ⟨0,countState extra w base header current (bit::budget)⟩ = some ⟨0,finishBody.store⟩ at firstRun
    have result : finishBody.store=countState extra w base header (countNext header current) budget :=
      bodyStore.trans (countState_body extra w base header current budget)
    have nextBound : countNext header current+budget.length≤limit := by
      have next := countNext_le header current
      simp only [List.length_cons] at bounded
      omega
    obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalt,tailStore⟩:=ih (countNext header current) nextBound
    have currentBound : current≤limit := by omega
    have bodyTimeBound : bodyTime≤60*(limit+(Encoding.frame header).length+1)^2 := by
      have source0 : consumed (w 0)=Encoding.frame header := by simp [consumed,countState]
      have source1 : consumed (w 1)=List.replicate current true := by simp [consumed,countState,w.injective.eq_iff]
      rw [source0,source1,List.length_replicate] at bodyBound
      exact bodyBound.trans (by gcongr)
    refine ⟨bodyTime+2+tailTime,?_,⟨finishTail,?_,tailHalt,?_⟩⟩
    · simp only [List.length_cons]
      nlinarith
    · rw [Machine.run_add,firstRun,Option.bind_some,result]
      exact tailRun
    · exact tailStore
theorem countLoop_final_accepted (header : List Bool) (budget : Nat) :
    Encoding.natural.encode (countRun header 0 budget)=Encoding.frame header ↔
      ∃ value≤budget, header=value.bits := by
  change Encoding.frame (countRun header 0 budget).bits=Encoding.frame header ↔ _
  rw [frame_injective.eq_iff,countRun_accept_iff]
end Counting.StackMachine.EncodingPrograms
end
section
namespace Counting.StackMachine.EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def countReport (extra : Nat) (w : CountWorkspace extra) : Routine (extra+9) :=
  Routine.sequence (Routine.emitNatural (extra+6) (countEmitRoles extra w))
    (Routine.sequence (Compare.preservingEquality (extra+5) (countCompareRoles extra w))
      (Routine.clear (w 2)))
def countReportResult (extra : Nat) (w : CountWorkspace extra)
    (store : Fin (extra+11) → List Bool) : Fin (extra+11) → List Bool :=
  Function.update store (w 6)
    (decide (store (w 0)=Encoding.natural.encode (store (w 1)).length)::store (w 6))
theorem countReport_executes (extra : Nat) (w : CountWorkspace extra)
    (store : Fin (extra+11) → List Bool)
    (empty : ∀ i : Fin 11, i∈({2,3,4,5,7,8,9}:Finset (Fin 11)) → store (w i)=[]) :
    ∃ time ≤ 60*((store (w 1)).length+(store (w 0)).length+1)^2,
      Routine.Executes (countReport extra w) store time (countReportResult extra w store) := by
  let code := Encoding.natural.encode (store (w 1)).length
  let emitted := Function.update store (w 2) code
  have emit2 : store (w 2)=[] := empty 2 (by decide)
  have emit3 : store (w 3)=[] := empty 3 (by decide)
  have emit4 : store (w 4)=[] := empty 4 (by decide)
  have emit5 : store (w 5)=[] := empty 5 (by decide)
  obtain ⟨emitTime,emitBound,emitRun⟩ := Routine.emitNatural_executes (extra+6) (countEmitRoles extra w) store
    emit3 emit4 emit5
  have emit : Routine.Executes (Routine.emitNatural (extra+6) (countEmitRoles extra w)) store emitTime emitted := by
    simpa only [countEmitRoles,Function.Embedding.coeFn_mk,Matrix.cons_val_zero,Matrix.cons_val_one,
      emit2,List.append_nil] using emitRun
  have emittedAt (i : Fin 11) (neq : i≠2) : emitted (w i)=store (w i) := by
    simp only [emitted,Function.update_of_ne (fun same => neq (w.injective same))]
  have comparison := Compare.preservingEquality_executes (extra+5) (countCompareRoles extra w) emitted
    (by simpa [countCompareRoles] using (emittedAt 7 (by decide)).trans (empty 7 (by decide)))
    (by simpa [countCompareRoles] using (emittedAt 8 (by decide)).trans (empty 8 (by decide)))
    (by simpa [countCompareRoles] using (emittedAt 9 (by decide)).trans (empty 9 (by decide)))
  let checked := Function.update emitted (w 6) (decide (store (w 0)=code)::store (w 6))
  have compare : Routine.Executes (Compare.preservingEquality (extra+5) (countCompareRoles extra w)) emitted
      (Compare.preservingCost (store (w 0)) code) checked := by
    simpa [countCompareRoles,emitted,checked,w.injective.eq_iff] using comparison
  have checkedCode : checked (w 2)=code := by simp [checked,emitted,w.injective.eq_iff]
  have cleared : Function.update checked (w 2) [] =
      Function.update store (w 6) (decide (store (w 0)=code)::store (w 6)) := by
    funext r
    by_cases a : r=w 2
    · subst r; simp [w.injective.eq_iff,emit2]
    · by_cases b : r=w 6
      · subst r; simp [checked,w.injective.eq_iff]
      · simp [checked,emitted,a,b]
  have clear := Routine.clear_executes (w 2) checked
  rw [checkedCode,cleared] at clear
  have combined := emit.sequence (compare.sequence clear)
  refine ⟨emitTime+1+(Compare.preservingCost (store (w 0)) code+1+(code.length+1)),?_,combined⟩
  have compareBound := Compare.preservingCost_le (store (w 0)) code
  have sizeBound : (store (w 1)).length.size ≤ (store (w 1)).length := Nat.size_le.mpr Nat.lt_two_pow_self
  have codeLength : code.length=2*(store (w 1)).length.size+1 := Encoding.natural_length _
  simp only [countEmitRoles,Function.Embedding.coeFn_mk,Matrix.cons_val_zero] at emitBound
  nlinarith [sq_nonneg ((store (w 0)).length : Int)]
end Counting.StackMachine.EncodingPrograms
end
section
namespace Counting.StackMachine.EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def boundedCount (extra : Nat) (w : CountWorkspace extra) : Routine (extra+9) :=
  Routine.sequence (countLoop extra w) (countReport extra w)
def boundedCountResult (extra : Nat) (w : CountWorkspace extra)
    (base : Fin (extra+11) → List Bool) (header budget : List Bool) : Fin (extra+11) → List Bool :=
  Function.update (countState extra w base header (countRun header 0 budget.length) []) (w 6)
    (decide (Encoding.frame header=Encoding.natural.encode (countRun header 0 budget.length))::base (w 6))
theorem boundedCount_executes (extra : Nat) (w : CountWorkspace extra)
    (base : Fin (extra+11) → List Bool) (header budget : List Bool)
    (empty : ∀ i : Fin 11, i∈({2,3,4,5,7,8,9}:Finset (Fin 11)) → base (w i)=[]) :
    ∃ time ≤ 64*(budget.length+(Encoding.frame header).length+1)^3,
      Routine.Executes (boundedCount extra w) (countState extra w base header 0 budget) time
        (boundedCountResult extra w base header budget) := by
  obtain ⟨loopTime,loopBound,loopRun⟩ := countLoop_executes extra w base header empty budget 0 budget.length (by omega)
  let result := countState extra w base header (countRun header 0 budget.length) []
  have work : ∀ i : Fin 11, i∈({2,3,4,5,7,8,9}:Finset (Fin 11)) → result (w i)=[] := by
    intro i member
    have not0 : i≠0 := by intro eq; subst i; exact (by decide : (0:Fin 11)∉({2,3,4,5,7,8,9}:Finset (Fin 11))) member
    have not1 : i≠1 := by intro eq; subst i; exact (by decide : (1:Fin 11)∉({2,3,4,5,7,8,9}:Finset (Fin 11))) member
    have not10 : i≠10 := by intro eq; subst i; exact (by decide : (10:Fin 11)∉({2,3,4,5,7,8,9}:Finset (Fin 11))) member
    simpa only [result,countState,w.injective.eq_iff,if_neg not0,if_neg not1,if_neg not10] using empty i member
  obtain ⟨reportTime,reportBound,reportRun⟩ := countReport_executes extra w result work
  have final : countReportResult extra w result=boundedCountResult extra w base header budget := by
    simp [countReportResult,result,countState,boundedCountResult,w.injective.eq_iff]
  rw [final] at reportRun
  refine ⟨loopTime+1+reportTime,?_,loopRun.sequence reportRun⟩
  have capped : countRun header 0 budget.length≤budget.length := by simpa using countRun_le header 0 budget.length
  have reportLimit : reportTime≤60*(budget.length+(Encoding.frame header).length+1)^2 := by
    have r0 : result (w 0)=Encoding.frame header := by simp [result,countState]
    have r1 : result (w 1)=List.replicate (countRun header 0 budget.length) true := by simp [result,countState,w.injective.eq_iff]
    rw [r0,r1,List.length_replicate] at reportBound
    exact reportBound.trans (by gcongr)
  have main := Nat.mul_le_mul_right (60*(budget.length+(Encoding.frame header).length+1)^2)
    (show budget.length+1≤budget.length+(Encoding.frame header).length+1 by omega)
  nlinarith [Nat.le_self_pow (by decide : 3≠0) (budget.length+(Encoding.frame header).length+1)]
theorem boundedCount_status (extra : Nat) (w : CountWorkspace extra)
    (base : Fin (extra+11) → List Bool) (header budget : List Bool) :
    boundedCountResult extra w base header budget (w 6) =
      decide (∃ value≤budget.length,header=value.bits)::base (w 6) := by
  simp only [boundedCountResult,Function.update_self]
  congr 2
  apply propext
  rw [eq_comm,countLoop_final_accepted]
theorem boundedCount_unary_length (extra : Nat) (w : CountWorkspace extra)
    (base : Fin (extra+11) → List Bool) (header budget : List Bool) :
    (boundedCountResult extra w base header budget (w 1)).length≤budget.length := by
  simp only [boundedCountResult,Function.update_of_ne (fun same => (by decide : (1:Fin 11)≠6) (w.injective same))]
  simp only [countState,w.injective.eq_iff]
  simp only [show (1:Fin 11)≠0 by decide,if_false,ite_true,List.length_replicate]
  simpa using countRun_le header 0 budget.length
end Counting.StackMachine.EncodingPrograms
end
section
namespace Counting.StackMachine.EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def boundedNaturalResult (extra : Nat) (w : CountWorkspace extra)
    (store : Fin (extra+11)→List Bool) (value : Nat) : Fin (extra+11)→List Bool :=
  Function.update
    (Function.update (Function.update store (w 1)
      (List.replicate (min value (store (w 10)).length) true)) (w 10) []) (w 6)
    (decide (value≤(store (w 10)).length)::store (w 6))
theorem countRun_natural_zero (value budget : Nat) :
    countRun value.bits 0 budget=min value budget := by
  rw [countRun_natural value 0 budget (Nat.zero_le _),Nat.zero_add,Nat.min_comm]
theorem boundedCount_natural_result (extra : Nat) (w : CountWorkspace extra)
    (store : Fin (extra+11)→List Bool) (value : Nat)
    (header : store (w 0)=Encoding.natural.encode value) :
    boundedCountResult extra w store value.bits (store (w 10))=
      boundedNaturalResult extra w store value := by
  have status:=boundedCount_status extra w store value.bits (store (w 10))
  have canonical : (∃ n≤(store (w 10)).length,value.bits=n.bits) ↔ value≤(store (w 10)).length := by
    constructor
    · rintro ⟨n,bounded,equal⟩
      have same:=Encoding.bits_injective equal
      exact same ▸ bounded
    · intro bounded;exact ⟨value,bounded,rfl⟩
  rw [show decide (∃ n≤(store (w 10)).length,value.bits=n.bits)=
    decide (value≤(store (w 10)).length) by simp only [canonical]] at status
  funext r
  by_cases flag : r=w 6
  · subst r
    simpa only [boundedNaturalResult,Function.update_self] using status
  · by_cases source : r=w 0
    · subst r
      simp [boundedCountResult,boundedNaturalResult,countState,w.injective.eq_iff,header,Encoding.natural]
    · by_cases unary : r=w 1
      · subst r
        simp [boundedCountResult,boundedNaturalResult,countState,w.injective.eq_iff,countRun_natural_zero]
      · by_cases budget : r=w 10
        · subst r
          simp [boundedCountResult,boundedNaturalResult,countState,w.injective.eq_iff]
        · simp [boundedCountResult,boundedNaturalResult,countState,flag,source,unary,budget]
theorem boundedNatural_executes (extra : Nat) (w : CountWorkspace extra)
    (store : Fin (extra+11)→List Bool) (value : Nat)
    (header : store (w 0)=Encoding.natural.encode value) (unaryEmpty : store (w 1)=[])
    (workEmpty : ∀ i : Fin 11,i∈({2,3,4,5,7,8,9}:Finset (Fin 11)) → store (w i)=[]) :
    ∃ time ≤ 64*((store (w 10)).length+(Encoding.natural.encode value).length+1)^3,
      Routine.Executes (boundedCount extra w) store time (boundedNaturalResult extra w store value) := by
  obtain ⟨time,bounded,executed⟩:=boundedCount_executes extra w store value.bits (store (w 10)) workEmpty
  have start : countState extra w store value.bits 0 (store (w 10))=store := by
    funext r
    by_cases source : r=w 0
    · subst r;simp [countState,header,Encoding.natural]
    · by_cases unary : r=w 1
      · subst r;simp [countState,w.injective.eq_iff,unaryEmpty]
      · by_cases budget : r=w 10
        · subst r;simp [countState,w.injective.eq_iff]
        · simp [countState,source,unary,budget]
  rw [start,boundedCount_natural_result extra w store value header] at executed
  exact ⟨time,bounded,executed⟩
theorem boundedNatural_unary (extra : Nat) (w : CountWorkspace extra)
    (store : Fin (extra+11)→List Bool) (value : Nat) :
    boundedNaturalResult extra w store value (w 1)=
      List.replicate (min value (store (w 10)).length) true := by
  simp [boundedNaturalResult,w.injective.eq_iff]
theorem boundedNatural_flag (extra : Nat) (w : CountWorkspace extra)
    (store : Fin (extra+11)→List Bool) (value : Nat) :
    boundedNaturalResult extra w store value (w 6)=
      decide (value≤(store (w 10)).length)::store (w 6) := by
  simp [boundedNaturalResult]
theorem boundedNatural_unary_of_fits (extra : Nat) (w : CountWorkspace extra)
    (store : Fin (extra+11)→List Bool) (value : Nat) (fits : value≤(store (w 10)).length) :
    boundedNaturalResult extra w store value (w 1)=List.replicate value true := by
  rw [boundedNatural_unary,Nat.min_eq_left fits]
end Counting.StackMachine.EncodingPrograms
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def parentIndexRoutine (extra : Nat) (w : CountWorkspace extra) : Routine (extra+9) :=
  sequence (boundedCount extra w) (discardBit (w 1))
def parentIndexStore (extra : Nat) (w : CountWorkspace extra)
    (store : Store (extra+9)) (code : Nat) : Store (extra+9) :=
  Function.update (boundedNaturalResult extra w store code) (w 1)
    (List.replicate (min code (store (w 10)).length-1) true)
theorem parentIndex_executes (extra : Nat) (w : CountWorkspace extra)
    (store : Store (extra+9)) (code : Nat)
    (header : store (w 0)=Encoding.natural.encode code) (unaryEmpty : store (w 1)=[])
    (workEmpty : ∀ i : Fin 11,i∈({2,3,4,5,7,8,9}:Finset (Fin 11)) → store (w i)=[]) :
    ∃ time ≤ 64*((store (w 10)).length+(Encoding.natural.encode code).length+1)^3+2,
      Executes (parentIndexRoutine extra w) store time (parentIndexStore extra w store code) := by
  obtain ⟨time,bounded,executed⟩:=boundedNatural_executes extra w store code header unaryEmpty workEmpty
  have removed:=discardBit_executes (w 1) (boundedNaturalResult extra w store code)
  rw [boundedNatural_unary,List.tail_replicate] at removed
  exact ⟨time+1+1,by omega,executed.sequence removed⟩
theorem parentIndex_fits (extra : Nat) (w : CountWorkspace extra)
    (store : Store (extra+9)) (parent : Nat) (fits : parent<(store (w 10)).length) :
    parentIndexStore extra w store (parent+1)=
      Function.update (Function.update (Function.update store (w 1) (List.replicate parent true))
        (w 10) []) (w 6) (true::store (w 6)) := by
  have bound : parent+1≤(store (w 10)).length:=by omega
  simp only [parentIndexStore,boundedNaturalResult,Nat.min_eq_left bound,Nat.add_sub_cancel,
    decide_eq_true bound]
  funext r
  by_cases one : r=w 1
  · subst r;simp [w.injective.eq_iff]
  · simp [Function.update_apply,one]
theorem parentIndex_bounded (extra : Nat) (w : CountWorkspace extra)
    (store : Store (extra+9)) (code : Nat) :
    (parentIndexStore extra w store code (w 1)).length ≤ (store (w 10)).length := by
  simp only [parentIndexStore,Function.update_self,List.length_replicate]
  omega
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def prepareCountRoles : CountWorkspace 17:=⟨![20,18,0,2,3,4,1,5,6,7,25],by decide⟩
def prepareParent : Routine 26:=
  sequence (ofProgram (ListPrograms.copyProgram 25 22 26 4))
    (sequence (frameRoutine 25 26 20 4)
      (sequence (parentIndexRoutine 17 prepareCountRoles)
        (sequence (ofProgram (combineFlagsProgram 26 1)) (clear 20))))
def prepareParentStore (store : Store 26) (accepted : Bool) (tail : List Bool) (code : Nat) : Store 26:=
  Function.update (Function.update (Function.update store 18
    (List.replicate (min code (store 25).length-1) true)) 25 []) 1
    ((accepted && decide (code≤(store 25).length))::tail)
theorem prepareParent_executes (store : Store 26) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail) (code : Nat) (payload : store 22=code.bits)
    (work : ∀ r : Fin 28,r∈({0,2,3,4,5,6,7,18,20,26}:Finset (Fin 28)) → store r=[]) :
    ∃ time ≤ 100*((store 25).length+2*code.size+2)^3,
      Executes prepareParent store time (prepareParentStore store accepted tail code) := by
  have copied:=copy_executes 25 22 26 4 (by decide) (by decide) (by decide) store (work 4 (by decide))
  rw [work 26 (by decide),List.append_nil,payload] at copied
  let copiedStore:=Function.update store 26 code.bits
  have framed:=frame_executes_updates 25 26 20 4 (by decide) (by decide) (by decide)
    copiedStore (by simp [copiedStore,work 4 (by decide)])
  have copyVal : copiedStore 26=code.bits:=by simp [copiedStore]
  have frameEmpty : copiedStore 20=[]:=by simp [copiedStore,work 20 (by decide)]
  rw [copyVal,frameEmpty,List.append_nil] at framed
  have restored : Function.update copiedStore 26 []=store:=by
    simp only [copiedStore,Function.update_idem,←work 26 (by decide),Function.update_eq_self]
  rw [restored] at framed
  let framedStore:=Function.update store 20 (Encoding.frame code.bits)
  have indexEmpty : framedStore (prepareCountRoles 1)=[]:=by
    simp [framedStore,prepareCountRoles,work 18 (by decide)]
  have indexWork (r : Fin 11) (inside : r∈({2,3,4,5,7,8,9}:Finset (Fin 11))) :
      framedStore (prepareCountRoles r)=[] := by
    fin_cases r <;> simp only [Finset.mem_insert,Finset.mem_singleton] at inside
    all_goals first | contradiction | simp [framedStore,prepareCountRoles,work]
  obtain ⟨indexTime,indexBound,indexRun⟩:=parentIndex_executes 17 prepareCountRoles framedStore code
    (by simp [framedStore,prepareCountRoles,Encoding.natural]) indexEmpty indexWork
  let indexed:=parentIndexStore 17 prepareCountRoles framedStore code
  have indexedFlag : indexed 1=decide (code≤(store 25).length)::accepted::tail:=by
    simp [indexed,parentIndexStore,boundedNaturalResult,framedStore,prepareCountRoles,status]
  have combined:=combineFlags_executes 26 1 indexed accepted (decide (code≤(store 25).length)) tail indexedFlag
  let combinedStore:=Function.update indexed 1 ((accepted && decide (code≤(store 25).length))::tail)
  have frameValue : combinedStore 20=Encoding.frame code.bits:=by
    simp [combinedStore,indexed,parentIndexStore,boundedNaturalResult,framedStore,prepareCountRoles]
  have clearing:=clear_executes 20 combinedStore
  rw [frameValue] at clearing
  have cleaned : Function.update combinedStore 20 []=prepareParentStore store accepted tail code := by
    funext r
    fin_cases r <;> simp [prepareParentStore,combinedStore,indexed,parentIndexStore,boundedNaturalResult,
      framedStore,prepareCountRoles,work 20 (by decide)]
  rw [cleaned] at clearing
  have composed:=copied.sequence (framed.sequence (indexRun.sequence (combined.sequence clearing)))
  have budget : framedStore (prepareCountRoles 10)=store 25:=by simp [framedStore,prepareCountRoles]
  rw [budget,Encoding.natural_length] at indexBound
  have norm : (store 25).length+(2*code.size+1)+1=(store 25).length+2*code.size+2:=by omega
  rw [norm] at indexBound
  refine ⟨_,?_,composed⟩
  rw [Encoding.bits_length,Encoding.frame_length,Encoding.bits_length]
  have growth:=Nat.le_self_pow (by decide : 3≠0) ((store 25).length+2*code.size+2)
  omega
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.EncodingPrograms
set_option backward.isDefEq.respectTransparency false
abbrev ListWorkspace (extra : Nat) := Fin 8 ↪ Fin (extra+8)
def listItem (extra : Nat) (w : ListWorkspace extra) : Routine (extra+6) :=
  Routine.sequence (Routine.ofProgram (flaggedProgram (extra+4) (w 0) (w 1) (w 2) (w 3)))
    (Routine.sequence (Routine.ofProgram (ListPrograms.copyProgram (extra+5) (w 1) (w 4) (w 2)))
      (Routine.sequence (Routine.ofProgram (canonicalProgram (extra+6) (w 4) (w 3)))
        (Routine.sequence (Routine.ofProgram (combineFlagsProgram (extra+6) (w 3)))
          (Routine.sequence (Routine.ofProgram (combineFlagsProgram (extra+6) (w 3)))
            (Routine.sequence (frameRoutine (extra+5) (w 1) (w 5) (w 2))
              (Routine.ofProgram (ListPrograms.reverseProgram (extra+6) (w 5) (w 6))))))))
def itemAccepted (input : List Bool) : Bool :=
  (Encoding.unframe input).isSome && canonicalPayload (unframePayload input)
def listItemResult (extra : Nat) (w : ListWorkspace extra) (store : Fin (extra+8) → List Bool)
    (accepted : Bool) (tail : List Bool) : Fin (extra+8) → List Bool :=
  Function.update
    (Function.update (Function.update store (w 0) (unframeSuffix (store (w 0)))) (w 3)
      ((accepted && itemAccepted (store (w 0)))::tail)) (w 6)
      ((Encoding.frame (unframePayload (store (w 0)))).reverse++store (w 6))
theorem listItem_executes (extra : Nat) (w : ListWorkspace extra)
    (store : Fin (extra+8) → List Bool) (accepted : Bool) (tail : List Bool)
    (status : store (w 3)=accepted::tail)
    (payloadEmpty : store (w 1)=[]) (scratchEmpty : store (w 2)=[])
    (canonicalEmpty : store (w 4)=[]) (encodedEmpty : store (w 5)=[]) :
    ∃ time ≤ 20*(store (w 0)).length+40,
      Routine.Executes (listItem extra w) store time (listItemResult extra w store accepted tail) := by
  have ne (i j : Fin 8) (different : i≠j) : w i≠w j := fun equal => different (w.injective equal)
  let payload := unframePayload (store (w 0))
  let suffix := unframeSuffix (store (w 0))
  let ok := (Encoding.unframe (store (w 0))).isSome
  let parsed := Function.update (Function.update (Function.update store (w 0) suffix) (w 1) payload) (w 3) (ok::store (w 3))
  obtain ⟨parseTime,parseBound,parseRun⟩ := flagged_executes (extra+4) (w 0) (w 1) (w 2) (w 3)
    (ne 0 1 (by decide)) (ne 0 2 (by decide)) (ne 1 2 (by decide))
    (ne 3 0 (by decide)) (ne 3 1 (by decide)) (ne 3 2 (by decide)) store scratchEmpty
  have parsing : Routine.Executes (Routine.ofProgram (flaggedProgram (extra+4) (w 0) (w 1) (w 2) (w 3)))
      store parseTime parsed := by
    rw [flagged_result_updates (extra+4) (w 0) (w 1) (w 2) (w 3)
      (ne 0 1 (by decide)) (ne 0 2 (by decide)) (ne 1 2 (by decide))
      (ne 3 0 (by decide)) (ne 3 1 (by decide)) (ne 3 2 (by decide)) store scratchEmpty,
      payloadEmpty,List.append_nil] at parseRun
    exact parseRun
  have parsedAt (i : Fin 8) (a : i≠0) (b : i≠1) (c : i≠3) : parsed (w i)=store (w i) := by
    simp only [parsed,Function.update_of_ne (ne i 3 c),Function.update_of_ne (ne i 1 b),Function.update_of_ne (ne i 0 a)]
  have parsedPayload : parsed (w 1)=payload := by simp [parsed,w.injective.eq_iff]
  have parsedStatus : parsed (w 3)=ok::store (w 3) := by simp [parsed]
  let copied := Function.update parsed (w 4) payload
  have copying : Routine.Executes (Routine.ofProgram (ListPrograms.copyProgram (extra+5) (w 1) (w 4) (w 2)))
      parsed (5*payload.length+2) copied := by
    have run := Routine.copy_executes (extra+5) (w 1) (w 4) (w 2)
      (ne 1 4 (by decide)) (ne 1 2 (by decide)) (ne 4 2 (by decide)) parsed
      ((parsedAt 2 (by decide) (by decide) (by decide)).trans scratchEmpty)
    simpa only [ListPrograms.copyProgram,parsedPayload,parsedAt 4 (by decide) (by decide) (by decide),canonicalEmpty,List.append_nil] using run
  have clearedCopy : Function.update copied (w 4) []=parsed := by
    simp only [copied,Function.update_idem]
    rw [← (parsedAt 4 (by decide) (by decide) (by decide)).trans canonicalEmpty,Function.update_eq_self]
  let checked := Function.update parsed (w 3) (canonicalPayload payload::ok::store (w 3))
  have canonical : Routine.Executes (Routine.ofProgram (canonicalProgram (extra+6) (w 4) (w 3)))
      copied (payload.length+2) checked := by
    have run := canonical_executes (extra+6) (w 4) (w 3) (ne 4 3 (by decide)) copied
    simp only [copied,Function.update_self] at run
    rw [clearedCopy] at run
    simpa only [Function.update_of_ne (ne 3 4 (by decide)),parsedStatus] using run
  let firstStatus := Function.update parsed (w 3) ((ok && canonicalPayload payload)::store (w 3))
  have firstCombine : Routine.Executes (Routine.ofProgram (combineFlagsProgram (extra+6) (w 3))) checked 3 firstStatus := by
    have run := combineFlags_executes (extra+6) (w 3) checked ok (canonicalPayload payload) (store (w 3)) (by simp [checked])
    simpa only [checked,Function.update_idem] using run
  let finalStatus := Function.update parsed (w 3) ((accepted && (ok && canonicalPayload payload))::tail)
  have secondCombine : Routine.Executes (Routine.ofProgram (combineFlagsProgram (extra+6) (w 3))) firstStatus 3 finalStatus := by
    have run := combineFlags_executes (extra+6) (w 3) firstStatus accepted (ok && canonicalPayload payload) tail (by simp [firstStatus,status])
    simpa only [firstStatus,Function.update_idem] using run
  have finalPayload : finalStatus (w 1)=payload := by simp [finalStatus,parsed,w.injective.eq_iff]
  have finalScratch : finalStatus (w 2)=[] := by simp [finalStatus,parsed,w.injective.eq_iff,scratchEmpty]
  have finalEncoded : finalStatus (w 5)=[] := by simp [finalStatus,parsed,w.injective.eq_iff,encodedEmpty]
  let framed := Function.update (Function.update finalStatus (w 1) []) (w 5) (Encoding.frame payload)
  have framing : Routine.Executes (frameRoutine (extra+5) (w 1) (w 5) (w 2)) finalStatus
      (5*payload.length+4) framed := by
    have run := frame_executes_updates (extra+5) (w 1) (w 5) (w 2)
      (ne 1 5 (by decide)) (ne 1 2 (by decide)) (ne 5 2 (by decide)) finalStatus finalScratch
    simpa only [finalPayload,finalEncoded,List.append_nil] using run
  have frameValue : framed (w 5)=Encoding.frame payload := by simp [framed]
  have oldOutput : framed (w 6)=store (w 6) := by simp [framed,finalStatus,parsed,w.injective.eq_iff]
  have reversing := Routine.reverse_executes (extra+6) (w 5) (w 6) (ne 5 6 (by decide)) framed
  rw [frameValue,oldOutput] at reversing
  have restored : Function.update (Function.update framed (w 5) []) (w 6)
      ((Encoding.frame payload).reverse++store (w 6)) = listItemResult extra w store accepted tail := by
    funext r
    by_cases a : r=w 1
    · subst r; simp [framed,finalStatus,parsed,listItemResult,w.injective.eq_iff,payloadEmpty]
    · by_cases b : r=w 5
      · subst r; simp [framed,finalStatus,parsed,listItemResult,w.injective.eq_iff,encodedEmpty]
      · simp [framed,finalStatus,parsed,listItemResult,payload,suffix,ok,itemAccepted,Function.update_apply,a,b]
  rw [restored] at reversing
  have composed := parsing.sequence (copying.sequence (canonical.sequence (firstCombine.sequence (secondCombine.sequence (framing.sequence reversing)))))
  refine ⟨parseTime+15*payload.length+23,?_,?_⟩
  · have size := unframe_payload_length (store (w 0))
    change payload.length≤(store (w 0)).length at size
    omega
  · simp only [Encoding.frame_length] at composed
    convert composed using 1 <;> first | rfl | omega
end Counting.StackMachine.EncodingPrograms
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.EncodingPrograms
structure ItemsResult where
  suffix : List Bool
  reversed : List Bool
  accepted : Bool
  deriving Repr, DecidableEq
def scanItems : Nat → List Bool → List Bool → Bool → ItemsResult
  | 0,input,reversed,accepted => ⟨input,reversed,accepted⟩
  | count+1,input,reversed,accepted =>
    scanItems count (unframeSuffix input)
      ((Encoding.frame (unframePayload input)).reverse++reversed) (accepted && itemAccepted input)
theorem unframe_suffix_length (input : List Bool) : (unframeSuffix input).length ≤ input.length := by
  cases parsed : Encoding.unframe input with
  | none => simp [unframeSuffix,parsed]
  | some pair =>
    obtain ⟨payload,suffix⟩:=pair
    have split:=Machine.unframe_sound input payload suffix parsed
    simp only [unframeSuffix,parsed,Option.map_some,Option.getD_some]
    rw [split,List.length_append]
    omega
theorem itemAccepted_sound (input : List Bool) (accepted : itemAccepted input=true) :
    input=Encoding.natural.encode (Encoding.value (unframePayload input))++unframeSuffix input ∧
      Encoding.frame (unframePayload input)=Encoding.natural.encode (Encoding.value (unframePayload input)) := by
  cases parsed : Encoding.unframe input with
  | none => simp [itemAccepted,parsed] at accepted
  | some pair =>
    obtain ⟨payload,suffix⟩:=pair
    have split:=Machine.unframe_sound input payload suffix parsed
    have canonical : canonicalPayload payload=true := by
      simpa [itemAccepted,unframePayload,parsed] using accepted
    have exactBits := (canonicalPayload_iff payload).mp canonical
    simp only [unframePayload,unframeSuffix,parsed,Option.map_some,Option.getD_some]
    change input=Encoding.frame (Encoding.value payload).bits++suffix ∧
      Encoding.frame payload=Encoding.frame (Encoding.value payload).bits
    rw [←exactBits]
    exact ⟨split,rfl⟩
theorem scanItems_sound (count : Nat) (input reversed : List Bool) (accepted : Bool)
    (valid : (scanItems count input reversed accepted).accepted=true) :
    accepted=true ∧ ∃ values : List Nat, values.length=count ∧
      Encoding.sequence Encoding.natural values++(scanItems count input reversed accepted).suffix=input ∧
      (scanItems count input reversed accepted).reversed=
        (Encoding.sequence Encoding.natural values).reverse++reversed := by
  induction count generalizing input reversed accepted with
  | zero => exact ⟨valid,[],rfl,rfl,rfl⟩
  | succ count ih =>
    obtain ⟨nextValid,values,length,split,output⟩ := ih (unframeSuffix input)
      ((Encoding.frame (unframePayload input)).reverse++reversed) (accepted && itemAccepted input) valid
    have both : accepted=true ∧ itemAccepted input=true := by simpa only [Bool.and_eq_true] using nextValid
    obtain ⟨initialValid,itemValid⟩ := both
    obtain ⟨firstSplit,firstCode⟩ := itemAccepted_sound input itemValid
    refine ⟨initialValid,Encoding.value (unframePayload input)::values,by simp [length],?_,?_⟩
    · change Encoding.natural.encode (Encoding.value (unframePayload input))++Encoding.sequence Encoding.natural values++_ = _
      rw [scanItems,List.append_assoc,split,←firstSplit]
    · change (scanItems count _ _ _).reversed = _
      rw [output,Encoding.sequence,List.reverse_append,←firstCode,List.append_assoc]
theorem scanItems_naturals (values : List Nat) (suffix reversed : List Bool) :
    scanItems values.length (Encoding.sequence Encoding.natural values++suffix) reversed true =
      ⟨suffix,(Encoding.sequence Encoding.natural values).reverse++reversed,true⟩ := by
  induction values generalizing reversed with
  | nil => rfl
  | cons value values ih =>
    have canonical : canonicalPayload value.bits=true := (canonicalPayload_iff value.bits).mpr (by rw [Encoding.value_bits])
    simp only [List.length_cons,Encoding.sequence,List.append_assoc,scanItems]
    have parsed : Encoding.unframe (Encoding.natural.encode value++(Encoding.sequence Encoding.natural values++suffix)) =
        some (value.bits,Encoding.sequence Encoding.natural values++suffix) := Encoding.unframe_frame _ _
    simp only [unframeSuffix,unframePayload,itemAccepted,parsed,Option.map_some,Option.getD_some,
      Option.isSome_some,canonical,Bool.true_and]
    rw [ih]
    simp only [List.reverse_append,List.append_assoc]
    rfl
theorem scanItems_accept_iff (count : Nat) (input : List Bool) :
    (scanItems count input [] true).accepted=true ↔
      ∃ values : List Nat, values.length=count ∧ ∃ suffix,
        Encoding.sequence Encoding.natural values++suffix=input := by
  constructor
  · intro accepted
    obtain ⟨_,values,length,split,_⟩ := scanItems_sound count input [] true accepted
    exact ⟨values,length,_,split⟩
  · rintro ⟨values,rfl,suffix,rfl⟩
    rw [scanItems_naturals]
end Counting.StackMachine.EncodingPrograms
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.EncodingPrograms
def listCount (input : List Bool) : Nat :=
  countRun (unframePayload input) 0 (unframeSuffix input).length
def listHeaderAccepted (input : List Bool) : Bool :=
  (Encoding.unframe input).isSome &&
    decide (Encoding.frame (unframePayload input)=Encoding.natural.encode (listCount input))
def listScan (input : List Bool) : ItemsResult :=
  scanItems (listCount input) (unframeSuffix input) [] (listHeaderAccepted input)
def listCheck (input : List Bool) : Bool :=
  (listScan input).accepted && decide ((listScan input).suffix=[])
theorem listCount_le (input : List Bool) : listCount input ≤ (unframeSuffix input).length := by
  simpa [listCount] using countRun_le (unframePayload input) 0 (unframeSuffix input).length
theorem natural_sequence_count (values : List Nat) :
    values.length ≤ (Encoding.sequence Encoding.natural values).length := by
  induction values with
  | nil => rfl
  | cons value values ih =>
    simp only [Encoding.sequence,List.length_append,Encoding.natural_length,List.length_cons]
    omega
theorem listHeaderAccepted_sound (input : List Bool) (accepted : listHeaderAccepted input=true) :
    input=Encoding.natural.encode (listCount input)++unframeSuffix input := by
  have both : (Encoding.unframe input).isSome=true ∧
      Encoding.frame (unframePayload input)=Encoding.natural.encode (listCount input) := by
    simpa [listHeaderAccepted] using accepted
  cases parsed : Encoding.unframe input with
  | none => simp [parsed] at both
  | some pair =>
    obtain ⟨payload,suffix⟩:=pair
    have split:=Machine.unframe_sound input payload suffix parsed
    have code := both.2
    simp only [unframePayload,parsed,Option.map_some,Option.getD_some] at code
    simp only [unframeSuffix,parsed,Option.map_some,Option.getD_some]
    rw [←code]
    exact split
theorem listCheck_sound (input : List Bool) (accepted : listCheck input=true) :
    ∃ values : List Nat, (Encoding.list Encoding.natural).encode values=input := by
  have both : (listScan input).accepted=true ∧ (listScan input).suffix=[] := by
    simpa [listCheck] using accepted
  obtain ⟨header,values,length,split,_⟩:=scanItems_sound (listCount input) (unframeSuffix input) []
    (listHeaderAccepted input) both.1
  have rest : Encoding.sequence Encoding.natural values=unframeSuffix input := by
    simpa only [show (scanItems (listCount input) (unframeSuffix input) [] (listHeaderAccepted input)).suffix=[] from both.2,
      List.append_nil] using split
  refine ⟨values,?_⟩
  change Encoding.natural.encode values.length++Encoding.sequence Encoding.natural values=input
  rw [length,rest,←listHeaderAccepted_sound input header]
theorem listScan_encode (values : List Nat) :
    listScan ((Encoding.list Encoding.natural).encode values)=
      ⟨[],(Encoding.sequence Encoding.natural values).reverse,true⟩ := by
  have parsed : Encoding.unframe ((Encoding.list Encoding.natural).encode values)=
      some (values.length.bits,Encoding.sequence Encoding.natural values) := Encoding.unframe_frame _ _
  have count : listCount ((Encoding.list Encoding.natural).encode values)=values.length := by
    simp only [listCount,unframePayload,unframeSuffix,parsed,Option.map_some,Option.getD_some]
    rw [countRun_natural _ _ _ (by omega),Nat.zero_add,Nat.min_eq_right (natural_sequence_count values)]
  have status : listHeaderAccepted ((Encoding.list Encoding.natural).encode values)=true := by
    simp only [listHeaderAccepted,parsed,unframePayload,count,Option.isSome_some,Option.map_some,Option.getD_some]
    simp [Encoding.natural]
  simp only [listScan,count,status,unframeSuffix,parsed,Option.map_some,Option.getD_some]
  simpa only [List.append_nil] using scanItems_naturals values [] []
theorem listScan_append (values : List Nat) (suffix : List Bool) :
    listScan ((Encoding.list Encoding.natural).encode values++suffix)=
      ⟨suffix,(Encoding.sequence Encoding.natural values).reverse,true⟩ := by
  have parsed : Encoding.unframe ((Encoding.list Encoding.natural).encode values++suffix)=
      some (values.length.bits,Encoding.sequence Encoding.natural values++suffix) := by
    change Encoding.unframe ((Encoding.frame values.length.bits++Encoding.sequence Encoding.natural values)++suffix)=_
    rw [List.append_assoc,Encoding.unframe_frame]
  have count : listCount ((Encoding.list Encoding.natural).encode values++suffix)=values.length := by
    simp only [listCount,unframePayload,unframeSuffix,parsed,Option.map_some,Option.getD_some]
    rw [countRun_natural _ _ _ (by omega),Nat.zero_add,Nat.min_eq_right]
    simpa only [List.length_append] using (natural_sequence_count values).trans (Nat.le_add_right _ _)
  have status : listHeaderAccepted ((Encoding.list Encoding.natural).encode values++suffix)=true := by
    simp only [listHeaderAccepted,parsed,unframePayload,count,Option.isSome_some,Option.map_some,Option.getD_some]
    simp [Encoding.natural]
  simp only [listScan,count,status,unframeSuffix,parsed,Option.map_some,Option.getD_some]
  simpa only [List.append_nil] using scanItems_naturals values suffix []
theorem listScan_sound (input : List Bool) (accepted : (listScan input).accepted=true) :
    ∃ values : List Nat, (Encoding.list Encoding.natural).encode values++(listScan input).suffix=input ∧
      (listScan input).reversed=(Encoding.sequence Encoding.natural values).reverse := by
  obtain ⟨header,values,length,split,output⟩:=scanItems_sound (listCount input) (unframeSuffix input) []
    (listHeaderAccepted input) accepted
  refine ⟨values,?_,by simpa only [listScan,List.append_nil] using output⟩
  change (Encoding.natural.encode values.length++Encoding.sequence Encoding.natural values)++_=input
  rw [length,List.append_assoc,listScan,split,←listHeaderAccepted_sound input header]
theorem listScan_accept_iff (input : List Bool) :
    (listScan input).accepted=true ↔
      ∃ values : List Nat, ∃ suffix, (Encoding.list Encoding.natural).encode values++suffix=input := by
  constructor
  · intro accepted
    obtain ⟨values,split,_⟩:=listScan_sound input accepted
    exact ⟨values,_,split⟩
  · rintro ⟨values,suffix,rfl⟩
    rw [listScan_append]
theorem listCheck_encode (values : List Nat) :
    listCheck ((Encoding.list Encoding.natural).encode values)=true := by
  simp [listCheck,listScan_encode]
theorem listCheck_decodeExact (input : List Bool) :
    listCheck input=((Encoding.list Encoding.natural).decodeExact input).isSome := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro accepted
    obtain ⟨values,equal⟩:=listCheck_sound input accepted
    rw [(Encoding.Codec.decodeExact_iff _ input values).mpr equal]
    rfl
  · intro accepted
    obtain ⟨values,decoded⟩:=Option.isSome_iff_exists.mp accepted
    have equal := (Encoding.Codec.decodeExact_iff _ input values).mp decoded
    rw [←equal,listCheck_encode]
theorem scanItems_lengths (count : Nat) (input reversed : List Bool) (accepted : Bool) :
    (scanItems count input reversed accepted).suffix.length≤ input.length ∧
      (scanItems count input reversed accepted).reversed.length≤
        reversed.length+count*(2*input.length+1) := by
  induction count generalizing input reversed accepted with
  | zero => simp [scanItems]
  | succ count ih =>
    obtain ⟨suffixBound,outputBound⟩:=ih (unframeSuffix input)
      ((Encoding.frame (unframePayload input)).reverse++reversed) (accepted && itemAccepted input)
    have suffix := unframe_suffix_length input
    have payload := unframe_payload_length input
    change _≤ input.length ∧ _≤_
    refine ⟨suffixBound.trans suffix,?_⟩
    simp only [List.length_append,List.length_reverse,Encoding.frame_length] at outputBound
    have product := Nat.mul_le_mul_left count (show 2*(unframeSuffix input).length+1≤2*input.length+1 by omega)
    simp only [scanItems]
    nlinarith
end Counting.StackMachine.EncodingPrograms
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.EncodingPrograms
structure ParseEffect where
  suffix : List Bool
  code : List Bool
  accepted : Bool
  deriving Repr, DecidableEq
def parseStore {registers : Nat} (source status output : Fin (registers+2))
    (store : Routine.Store registers) (accepted : Bool) (tail : List Bool) (result : ParseEffect) : Routine.Store registers :=
  fun r => if r=source then result.suffix else if r=status then (accepted && result.accepted)::tail
    else if r=output then result.code.reverse++store output else store r
structure VerifiedParser (registers : Nat) (source status output : Fin (registers+2))
    (α : Type) (codec : Encoding.Codec α) where
  work : Finset (Fin (registers+2))
  separate : ∀ r∈work, r≠source ∧ r≠status ∧ r≠output
  routine : Routine registers
  effect : List Bool → ParseEffect
  coefficient : Nat
  exponent : Nat
  suffix_le : ∀ input, (effect input).suffix.length ≤ input.length
  code_le : ∀ input, (effect input).code.length ≤ Complexity.polynomial coefficient exponent input.length
  sound : ∀ input, (effect input).accepted=true → ∃ value,
    codec.encode value++(effect input).suffix=input ∧ (effect input).code=codec.encode value
  roundtrip : ∀ value suffix, effect (codec.encode value++suffix)=⟨suffix,codec.encode value,true⟩
  executes : ∀ store accepted tail, store status=accepted::tail → (∀ r∈work,store r=[]) →
    ∃ time ≤ Complexity.polynomial coefficient exponent (store source).length,
      Routine.Executes routine store time (parseStore source status output store accepted tail (effect (store source)))
namespace VerifiedParser
theorem accepts_iff {registers : Nat} {source status output : Fin (registers+2)}
    {α : Type} {codec : Encoding.Codec α} (parser : VerifiedParser registers source status output α codec)
    (input : List Bool) :
    (parser.effect input).accepted=true ↔ ∃ value suffix, codec.encode value++suffix=input := by
  constructor
  · intro accepted
    obtain ⟨value,split,_⟩:=parser.sound input accepted
    exact ⟨value,_,split⟩
  · rintro ⟨value,suffix,rfl⟩
    rw [parser.roundtrip]
theorem scratch_unchanged {registers : Nat} {source status output : Fin (registers+2)}
    {α : Type} {codec : Encoding.Codec α} (parser : VerifiedParser registers source status output α codec)
    (store : Routine.Store registers) (accepted : Bool) (tail : List Bool) (result : ParseEffect)
    (r : Fin (registers+2)) (member : r∈parser.work) :
    parseStore source status output store accepted tail result r=store r := by
  obtain ⟨a,b,c⟩:=parser.separate r member
  simp [parseStore,a,b,c]
end VerifiedParser
end Counting.StackMachine.EncodingPrograms
end
section
namespace Counting.StackMachine.EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def productEffect (first second : List Bool → ParseEffect) (input : List Bool) : ParseEffect :=
  let a:=first input
  let b:=second a.suffix
  ⟨b.suffix,a.code++b.code,a.accepted && b.accepted⟩
theorem parseStore_product {registers : Nat} (source status output : Fin (registers+2))
    (ss : source≠status) (so : source≠output) (statusOutput : status≠output)
    (store : Routine.Store registers) (accepted : Bool) (tail : List Bool) (first second : ParseEffect) :
    parseStore source status output (parseStore source status output store accepted tail first)
      (accepted && first.accepted) tail second =
    parseStore source status output store accepted tail
      ⟨second.suffix,first.code++second.code,first.accepted && second.accepted⟩ := by
  funext r
  by_cases a : r=source
  · subst r; simp [parseStore]
  · by_cases b : r=status
    · subst r; simp [parseStore,Ne.symm ss,Bool.and_assoc]
    · by_cases c : r=output
      · subst r; simp [parseStore,Ne.symm so,Ne.symm statusOutput,List.reverse_append,List.append_assoc]
      · simp [parseStore,a,b,c]
theorem polynomial_pair_bound (a b p q n m : Nat) (bounded : m≤n) :
    Complexity.polynomial a p n+1+Complexity.polynomial b q m ≤
      Complexity.polynomial (a+b+1) (max p q) n := by
  have first : (n+1)^p ≤ (n+1)^(max p q) := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have second : (m+1)^q ≤ (n+1)^(max p q) := by
    calc
      _≤(n+1)^q := by gcongr
      _≤_ := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have positive : 1≤(n+1)^(max p q) := Nat.one_le_pow _ _ (by omega)
  unfold Complexity.polynomial
  nlinarith [Nat.mul_le_mul_left a first,Nat.mul_le_mul_left b second]
namespace VerifiedParser
def product {registers : Nat} {source status output : Fin (registers+2)}
    (ss : source≠status) (so : source≠output) (statusOutput : status≠output)
    {α β : Type} {a : Encoding.Codec α} {b : Encoding.Codec β}
    (first : VerifiedParser registers source status output α a)
    (second : VerifiedParser registers source status output β b) :
    VerifiedParser registers source status output (α×β) (Encoding.product a b) where
  work := first.work ∪ second.work
  separate r member := by
    rcases Finset.mem_union.mp member with member | member
    · exact first.separate r member
    · exact second.separate r member
  routine := Routine.sequence first.routine second.routine
  effect := productEffect first.effect second.effect
  coefficient := first.coefficient+second.coefficient+1
  exponent := max first.exponent second.exponent
  suffix_le input := (second.suffix_le _).trans (first.suffix_le input)
  code_le input := by
    have firstBound:=first.code_le input
    have secondBound:=second.code_le (first.effect input).suffix
    have total:=polynomial_pair_bound first.coefficient second.coefficient first.exponent second.exponent
      input.length (first.effect input).suffix.length (first.suffix_le input)
    simp only [productEffect,List.length_append]
    omega
  sound input accepted := by
    have both : (first.effect input).accepted=true ∧ (second.effect (first.effect input).suffix).accepted=true := by
      simpa only [productEffect,Bool.and_eq_true] using accepted
    obtain ⟨va,splitA,codeA⟩:=first.sound input both.1
    obtain ⟨vb,splitB,codeB⟩:=second.sound (first.effect input).suffix both.2
    refine ⟨(va,vb),?_,?_⟩
    · change (a.encode va++b.encode vb)++_=input
      rw [List.append_assoc,productEffect,splitB,splitA]
    · change (first.effect input).code++(second.effect (first.effect input).suffix).code=_
      rw [codeA,codeB]
      rfl
  roundtrip value suffix := by
    obtain ⟨va,vb⟩:=value
    change productEffect first.effect second.effect ((a.encode va++b.encode vb)++suffix)=_
    rw [List.append_assoc]
    simp only [productEffect,first.roundtrip,second.roundtrip,Bool.true_and]
    rfl
  executes store accepted tail statusEq workEmpty := by
    have firstEmpty r member : store r=[] := workEmpty r (Finset.mem_union_left _ member)
    obtain ⟨firstTime,firstBound,firstRun⟩:=first.executes store accepted tail statusEq firstEmpty
    let middle := parseStore source status output store accepted tail (first.effect (store source))
    have nextStatus : middle status=(accepted && (first.effect (store source)).accepted)::tail := by
      simp [middle,parseStore,Ne.symm ss]
    have nextSource : middle source=(first.effect (store source)).suffix := by simp [middle,parseStore]
    have secondEmpty (r : Fin (registers+2)) (member : r∈second.work) : middle r=[] := by
      obtain ⟨r0,r1,r2⟩:=second.separate r member
      simp only [middle,parseStore,if_neg r0,if_neg r1,if_neg r2]
      exact workEmpty r (Finset.mem_union_right _ member)
    obtain ⟨secondTime,secondBound,secondRun⟩:=second.executes middle
      (accepted && (first.effect (store source)).accepted) tail nextStatus secondEmpty
    rw [nextSource] at secondRun secondBound
    have composed:=firstRun.sequence secondRun
    change Routine.Executes _ _ _ (parseStore source status output
      (parseStore source status output store accepted tail (first.effect (store source)))
      (accepted && (first.effect (store source)).accepted) tail (second.effect (first.effect (store source)).suffix)) at composed
    rw [parseStore_product source status output ss so statusOutput] at composed
    refine ⟨firstTime+1+secondTime,?_,composed⟩
    have total:=polynomial_pair_bound first.coefficient second.coefficient first.exponent second.exponent
      (store source).length (first.effect (store source)).suffix.length (first.suffix_le _)
    omega
end VerifiedParser
end Counting.StackMachine.EncodingPrograms
end
section
namespace Counting.StackMachine.EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def naturalEffect (input : List Bool) : ParseEffect :=
  ⟨unframeSuffix input,Encoding.frame (unframePayload input),itemAccepted input⟩
def naturalParser (extra : Nat) (w : ListWorkspace extra) :
    VerifiedParser (extra+6) (w 0) (w 3) (w 6) Nat Encoding.natural where
  work := {w 1,w 2,w 4,w 5}
  separate r member := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl|rfl|rfl|rfl <;> simp [w.injective.eq_iff]
  routine := listItem extra w
  effect := naturalEffect
  coefficient := 40
  exponent := 1
  suffix_le := unframe_suffix_length
  code_le input := by
    have payload:=unframe_payload_length input
    simp only [naturalEffect,Encoding.frame_length,Complexity.polynomial,pow_one]
    omega
  sound input accepted := by
    obtain ⟨split,code⟩:=itemAccepted_sound input accepted
    exact ⟨Encoding.value (unframePayload input),split.symm,code⟩
  roundtrip value suffix := by
    have canonical : canonicalPayload value.bits=true := (canonicalPayload_iff value.bits).mpr (by rw [Encoding.value_bits])
    have parsed : Encoding.unframe (Encoding.natural.encode value++suffix)=some (value.bits,suffix) := Encoding.unframe_frame _ _
    simp only [naturalEffect,unframeSuffix,unframePayload,itemAccepted,parsed,Option.map_some,Option.getD_some,
      Option.isSome_some,canonical,Bool.true_and]
    rfl
  executes store accepted tail status empty := by
    obtain ⟨time,bound,ran⟩:=listItem_executes extra w store accepted tail status
      (empty (w 1) (by simp)) (empty (w 2) (by simp)) (empty (w 4) (by simp)) (empty (w 5) (by simp))
    have result : listItemResult extra w store accepted tail=
        parseStore (w 0) (w 3) (w 6) store accepted tail (naturalEffect (store (w 0))) := by
      funext r
      by_cases a : r=w 0
      · subst r; simp [listItemResult,parseStore,naturalEffect,w.injective.eq_iff]
      · by_cases b : r=w 3
        · subst r; simp [listItemResult,parseStore,naturalEffect,w.injective.eq_iff]
        · by_cases c : r=w 6
          · subst r; simp [listItemResult,parseStore,naturalEffect,w.injective.eq_iff]
          · simp [listItemResult,parseStore,a,b,c]
    rw [result] at ran
    exact ⟨time,by simpa only [Complexity.polynomial,pow_one] using (show time≤40*((store (w 0)).length+1) by omega),ran⟩
end Counting.StackMachine.EncodingPrograms
end
section
namespace Counting.StackMachine.EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def booleanEffect : List Bool → ParseEffect
  | [] => ⟨[],[],false⟩
  | bit::rest => ⟨rest,[bit],true⟩
def booleanItem (registers : Nat) (source status output : Fin (registers+2)) : Routine registers where
  states := 5
  code control := match control.val with
    | 0 => .pop source 3 1 2
    | 1 => .push output false 5
    | 2 => .push output true 5
    | 3 => .pop status 4 4 4
    | 4 => .push status false 5
    | _ => .halt
theorem booleanItem_executes (registers : Nat) (source status output : Fin (registers+2))
    (ss : source≠status) (so : source≠output) (statusOutput : status≠output)
    (store : Routine.Store registers) (accepted : Bool) (tail : List Bool)
    (statusEq : store status=accepted::tail) :
    Routine.Executes (booleanItem registers source status output) store
      (if (store source).isEmpty then 3 else 2)
      (parseStore source status output store accepted tail (booleanEffect (store source))) := by
  cases input : store source with
  | nil =>
    let finish : Config (booleanItem registers source status output).program :=
      ⟨5,Function.update store status (false::tail)⟩
    refine ⟨finish,?_,rfl,?_⟩
    · cases accepted <;> simp [Machine.run,step,booleanItem,input,statusEq,finish]
    · funext r
      by_cases a : r=source
      · subst r; simp [finish,parseStore,booleanEffect,ss,input]
      · by_cases b : r=status
        · subst r; simp [finish,parseStore,booleanEffect,Ne.symm ss]
        · by_cases c : r=output
          · subst r; simp [finish,parseStore,booleanEffect,Ne.symm so,Ne.symm statusOutput]
          · simp [finish,parseStore,a,b,c]
  | cons bit rest =>
    let finish : Config (booleanItem registers source status output).program :=
      ⟨5,Function.update (Function.update store source rest) output (bit::store output)⟩
    refine ⟨finish,?_,rfl,?_⟩
    · cases bit <;> simp [Machine.run,step,booleanItem,input,finish,Ne.symm so]
    · funext r
      by_cases a : r=source
      · subst r; simp [finish,parseStore,booleanEffect,so]
      · by_cases b : r=status
        · subst r; simp [finish,parseStore,booleanEffect,Ne.symm ss,statusOutput,statusEq]
        · by_cases c : r=output
          · subst r; simp [finish,parseStore,booleanEffect,Ne.symm so,Ne.symm statusOutput]
          · simp [finish,parseStore,a,b,c]
def booleanParser (registers : Nat) (source status output : Fin (registers+2))
    (ss : source≠status) (so : source≠output) (statusOutput : status≠output) :
    VerifiedParser registers source status output Bool Encoding.boolean where
  work := ∅
  separate := by simp
  routine := booleanItem registers source status output
  effect := booleanEffect
  coefficient := 4
  exponent := 1
  suffix_le input := by cases input <;> simp [booleanEffect]
  code_le input := by
    cases input <;> simp [booleanEffect,Complexity.polynomial]
    omega
  sound input accepted := by
    cases input with
    | nil => simp [booleanEffect] at accepted
    | cons bit rest => exact ⟨bit,rfl,rfl⟩
  roundtrip _ _ := rfl
  executes store accepted tail statusEq _ := by
    refine ⟨_,?_,booleanItem_executes registers source status output ss so statusOutput store accepted tail statusEq⟩
    simp only [Complexity.polynomial,pow_one]
    split_ifs <;> omega
end Counting.StackMachine.EncodingPrograms
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.EncodingPrograms.VerifiedParser
def transport {registers : Nat} {source status output : Fin (registers+2)}
    {α β : Type} {codec : Encoding.Codec α}
    (parser : VerifiedParser registers source status output α codec)
    (encode : β → α) (decode : α → β)
    (left : ∀ value,decode (encode value)=value) (right : ∀ value,encode (decode value)=value) :
    VerifiedParser registers source status output β (Encoding.transport codec encode decode left) where
  work := parser.work
  separate := parser.separate
  routine := parser.routine
  effect := parser.effect
  coefficient := parser.coefficient
  exponent := parser.exponent
  suffix_le := parser.suffix_le
  code_le := parser.code_le
  sound input accepted := by
    obtain ⟨value,split,code⟩:=parser.sound input accepted
    refine ⟨decode value,?_,?_⟩ <;> simpa only [Encoding.transport,right] using (by first | exact split | exact code)
  roundtrip value suffix := parser.roundtrip (encode value) suffix
  executes := parser.executes
end Counting.StackMachine.EncodingPrograms.VerifiedParser
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.EncodingPrograms
def manyEffect (effect : List Bool → ParseEffect) : Nat → List Bool → ParseEffect
  | 0,input => ⟨input,[],true⟩
  | count+1,input => productEffect effect (manyEffect effect count) input
namespace VerifiedParser
variable {registers : Nat} {source status output : Fin (registers+2)}
  {α : Type} {codec : Encoding.Codec α}
  (parser : VerifiedParser registers source status output α codec)
theorem many_suffix_le (count : Nat) (input : List Bool) :
    (manyEffect parser.effect count input).suffix.length ≤ input.length := by
  induction count generalizing input with
  | zero => rfl
  | succ count ih => exact (ih (parser.effect input).suffix).trans (parser.suffix_le input)
theorem many_code_le (count : Nat) (input : List Bool) :
    (manyEffect parser.effect count input).code.length ≤
      count*Complexity.polynomial parser.coefficient parser.exponent input.length := by
  induction count generalizing input with
  | zero => simp [manyEffect]
  | succ count ih =>
    have head := parser.code_le input
    have tail := ih (parser.effect input).suffix
    have polynomial : Complexity.polynomial parser.coefficient parser.exponent (parser.effect input).suffix.length ≤
        Complexity.polynomial parser.coefficient parser.exponent input.length := by
      unfold Complexity.polynomial
      gcongr
      exact parser.suffix_le input
    simp only [manyEffect,productEffect,List.length_append]
    nlinarith [Nat.mul_le_mul_left count polynomial]
theorem many_sound (count : Nat) (input : List Bool)
    (accepted : (manyEffect parser.effect count input).accepted=true) :
    ∃ values : List α, values.length=count ∧
      Encoding.sequence codec values++(manyEffect parser.effect count input).suffix=input ∧
      (manyEffect parser.effect count input).code=Encoding.sequence codec values := by
  induction count generalizing input with
  | zero => exact ⟨[],rfl,rfl,rfl⟩
  | succ count ih =>
    have both : (parser.effect input).accepted=true ∧
        (manyEffect parser.effect count (parser.effect input).suffix).accepted=true := by
      simpa only [manyEffect,productEffect,Bool.and_eq_true] using accepted
    obtain ⟨value,firstSplit,firstCode⟩:=parser.sound input both.1
    obtain ⟨values,length,restSplit,restCode⟩:=ih (parser.effect input).suffix both.2
    refine ⟨value::values,by simp [length],?_,?_⟩
    · simp only [Encoding.sequence,manyEffect,productEffect,List.append_assoc]
      rw [restSplit,firstSplit]
    · simp only [manyEffect,productEffect,firstCode,restCode,Encoding.sequence]
theorem many_roundtrip (values : List α) (suffix : List Bool) :
    manyEffect parser.effect values.length (Encoding.sequence codec values++suffix)=
      ⟨suffix,Encoding.sequence codec values,true⟩ := by
  induction values with
  | nil => rfl
  | cons value values ih =>
    simp only [List.length_cons,Encoding.sequence,List.append_assoc,manyEffect,productEffect,
      parser.roundtrip,ih,Bool.true_and]
theorem sequence_count_le (positive : ∀ value,0<(codec.encode value).length) (values : List α) :
    values.length≤(Encoding.sequence codec values).length := by
  induction values with
  | nil => rfl
  | cons value values ih =>
    have first:=positive value
    simp only [Encoding.sequence,List.length_cons,List.length_append]
    omega
end VerifiedParser
end Counting.StackMachine.EncodingPrograms
end
section
namespace Counting.StackMachine.EncodingPrograms
set_option backward.isDefEq.respectTransparency false
theorem parseStore_update_other {registers : Nat} (source status output counter : Fin (registers+2))
    (cs : counter≠source) (ct : counter≠status) (co : counter≠output)
    (store : Routine.Store registers) (accepted : Bool) (tail bits : List Bool) (result : ParseEffect) :
    Function.update (parseStore source status output store accepted tail result) counter bits=
      parseStore source status output (Function.update store counter bits) accepted tail result := by
  funext r
  by_cases a : r=counter
  · subst r; simp [parseStore,cs,ct,co]
  · simp [parseStore,a,Ne.symm co]
namespace VerifiedParser
theorem loop_executes {registers : Nat} {source status output : Fin (registers+2)}
    (ss : source≠status) (so : source≠output) (statusOutput : status≠output)
    {α : Type} {codec : Encoding.Codec α}
    (parser : VerifiedParser registers source status output α codec)
    (counter : Fin (registers+2)) (cs : counter≠source) (ct : counter≠status) (co : counter≠output)
    (unused : counter∉parser.work)
    (bits : List Bool) (store : Routine.Store registers) (accepted : Bool) (tail : List Bool)
    (statusEq : store status=accepted::tail) (workEmpty : ∀ r∈parser.work,store r=[])
    (counterEq : store counter=bits) (limit : Nat) (inputBound : (store source).length≤limit) :
    ∃ time ≤ bits.length*(Complexity.polynomial parser.coefficient parser.exponent limit+2)+1,
      Routine.Executes (Routine.forEach counter parser.routine) store time
        (parseStore source status output (Function.update store counter []) accepted tail
          (manyEffect parser.effect bits.length (store source))) := by
  induction bits generalizing store accepted with
  | nil =>
    have unchanged : parseStore source status output (Function.update store counter []) accepted tail
        (manyEffect parser.effect 0 (store source))=store := by
      rw [←counterEq,Function.update_eq_self]
      funext r
      by_cases a : r=source
      · subst r; simp [parseStore,manyEffect]
      · by_cases b : r=status
        · subst r; simp [parseStore,manyEffect,Ne.symm ss,statusEq]
        · by_cases c : r=output
          · subst r; simp [parseStore,manyEffect,Ne.symm so,Ne.symm statusOutput]
          · simp [parseStore,a,b,c]
    obtain ⟨ran,halted⟩:=Routine.repeat_empty counter parser.routine store counterEq
    refine ⟨1,by simp,⟨⟨1,store⟩,ran,halted,?_⟩⟩
    exact unchanged.symm
  | cons bit bits ih =>
    let consumed := Function.update store counter bits
    have consumedSource : consumed source=store source := by simp [consumed,Ne.symm cs]
    have consumedStatus : consumed status=accepted::tail := by simp [consumed,Ne.symm ct,statusEq]
    have consumedEmpty (r : Fin (registers+2)) (member : r∈parser.work) : consumed r=[] := by
      have different : r≠counter := fun same => unused (same ▸ member)
      simpa only [consumed,Function.update_of_ne different] using workEmpty r member
    obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalt,bodyStore⟩:=parser.executes consumed accepted tail consumedStatus consumedEmpty
    rw [consumedSource] at bodyBound bodyStore
    let middle := parseStore source status output consumed accepted tail (parser.effect (store source))
    have nextSource : middle source=(parser.effect (store source)).suffix := by simp [middle,parseStore]
    have nextStatus : middle status=(accepted && (parser.effect (store source)).accepted)::tail := by simp [middle,parseStore,Ne.symm ss]
    have nextCounter : middle counter=bits := by simp [middle,parseStore,cs,ct,co,consumed]
    have nextEmpty (r : Fin (registers+2)) (member : r∈parser.work) : middle r=[] := by
      exact (parser.scratch_unchanged consumed accepted tail (parser.effect (store source)) r member).trans (consumedEmpty r member)
    have nextBound : (middle source).length≤limit := by rw [nextSource]; exact (parser.suffix_le _).trans inputBound
    obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalt,tailStore⟩:=ih middle
      (accepted && (parser.effect (store source)).accepted) nextStatus nextEmpty nextCounter nextBound
    have firstRun := Routine.repeat_iteration counter parser.routine store bit bits counterEq bodyTime finishBody bodyRun bodyHalt
    have bodyLimit : bodyTime≤Complexity.polynomial parser.coefficient parser.exponent limit := by
      apply bodyBound.trans
      unfold Complexity.polynomial
      gcongr
    have combinedStore :
        parseStore source status output (Function.update middle counter [])
          (accepted && (parser.effect (store source)).accepted) tail
          (manyEffect parser.effect bits.length (middle source)) =
        parseStore source status output (Function.update store counter []) accepted tail
          (manyEffect parser.effect (bit::bits).length (store source)) := by
      rw [nextSource]
      change parseStore source status output
        (Function.update (parseStore source status output consumed accepted tail (parser.effect (store source))) counter [])
        _ _ _ = _
      rw [parseStore_update_other source status output counter cs ct co,
        parseStore_product source status output ss so statusOutput]
      simp only [consumed,Function.update_idem,List.length_cons,manyEffect,productEffect]
    refine ⟨bodyTime+2+tailTime,?_,⟨finishTail,?_,tailHalt,tailStore.trans combinedStore⟩⟩
    · simp only [List.length_cons]
      nlinarith
    · rw [Machine.run_add,firstRun,Option.bind_some,bodyStore]
      exact tailRun
end VerifiedParser
end Counting.StackMachine.EncodingPrograms
end
section
namespace Counting.StackMachine.EncodingPrograms
set_option backward.isDefEq.respectTransparency false
abbrev FullListWorkspace (extra : Nat) := Fin 17 ↪ Fin (extra+17)
def listCountRoles (extra : Nat) (w : FullListWorkspace extra) : CountWorkspace (extra+6) where
  toFun i := w (![3,4,11,12,13,8,1,14,15,16,5] i)
  inj' := by
    intro a b same
    have eq := w.injective same
    fin_cases a <;> fin_cases b <;> simp_all
def listHeaderRoutine (extra : Nat) (w : FullListWorkspace extra) : Routine (extra+15) :=
  Routine.sequence (Routine.ofProgram (flaggedProgram (extra+13) (w 0) (w 2) (w 8) (w 1)))
    (Routine.sequence (frameRoutine (extra+14) (w 2) (w 3) (w 8))
      (Routine.sequence (Routine.ofProgram (ListPrograms.copyProgram (extra+14) (w 0) (w 5) (w 8)))
        (Routine.sequence (boundedCount (extra+6) (listCountRoles extra w))
          (Routine.ofProgram (combineFlagsProgram (extra+15) (w 1))))))
def listHeaderStore (extra : Nat) (w : FullListWorkspace extra)
    (base : Fin (extra+17) → List Bool) : Fin (extra+17) → List Bool :=
  fun r => if r=w 0 then unframeSuffix (base (w 0))
    else if r=w 1 then listHeaderAccepted (base (w 0))::base (w 1)
    else if r=w 3 then Encoding.frame (unframePayload (base (w 0)))
    else if r=w 4 then List.replicate (listCount (base (w 0))) true else base r
theorem listHeader_executes (extra : Nat) (w : FullListWorkspace extra)
    (store : Fin (extra+17) → List Bool)
    (empty : ∀ i : Fin 17, i∈({2,3,4,5,8,11,12,13,14,15,16}:Finset (Fin 17)) → store (w i)=[]) :
    ∃ time ≤ 1800*((store (w 0)).length+1)^3,
      Routine.Executes (listHeaderRoutine extra w) store time (listHeaderStore extra w store) := by
  have ne (i j : Fin 17) (h : i≠j) : w i≠w j := fun eq => h (w.injective eq)
  let input := store (w 0)
  let header := unframePayload input
  let suffix := unframeSuffix input
  let ok := (Encoding.unframe input).isSome
  let parsed := Function.update (Function.update (Function.update store (w 0) suffix) (w 2) header) (w 1) (ok::store (w 1))
  obtain ⟨parseTime,parseBound,parsing⟩ := flagged_executes (extra+13) (w 0) (w 2) (w 8) (w 1)
    (ne 0 2 (by decide)) (ne 0 8 (by decide)) (ne 2 8 (by decide))
    (ne 1 0 (by decide)) (ne 1 2 (by decide)) (ne 1 8 (by decide)) store (empty 8 (by decide))
  have parsedEq : flaggedResult (extra+13) (w 0) (w 2) (w 8) (w 1) store=parsed := by
    rw [flagged_result_updates (extra+13) (w 0) (w 2) (w 8) (w 1)
      (ne 0 2 (by decide)) (ne 0 8 (by decide)) (ne 2 8 (by decide))
      (ne 1 0 (by decide)) (ne 1 2 (by decide)) (ne 1 8 (by decide)) store (empty 8 (by decide)),empty 2 (by decide),List.append_nil]
  rw [parsedEq] at parsing
  have framing := frame_executes_updates (extra+14) (w 2) (w 3) (w 8)
    (ne 2 3 (by decide)) (ne 2 8 (by decide)) (ne 3 8 (by decide)) parsed
    (by simp [parsed,w.injective.eq_iff,empty 8 (by decide)])
  have cleared : Function.update parsed (w 2) []=
      Function.update (Function.update store (w 0) suffix) (w 1) (ok::store (w 1)) := by
    funext r
    by_cases same : r=w 2
    · subst r; simp [parsed,w.injective.eq_iff,empty 2 (by decide)]
    · simp [parsed,Function.update_apply,same]
  let framed := Function.update (Function.update (Function.update store (w 0) suffix) (w 1) (ok::store (w 1))) (w 3) (Encoding.frame header)
  have framedRun : Routine.Executes (frameRoutine (extra+14) (w 2) (w 3) (w 8)) parsed (5*header.length+4) framed := by
    have p2 : parsed (w 2)=header := by simp [parsed,w.injective.eq_iff]
    have p3 : parsed (w 3)=[] := by simp [parsed,w.injective.eq_iff,empty 3 (by decide)]
    simpa only [p2,p3,List.append_nil,cleared] using framing
  have copying := Routine.copy_executes (extra+14) (w 0) (w 5) (w 8)
    (ne 0 5 (by decide)) (ne 0 8 (by decide)) (ne 5 8 (by decide)) framed
    (by simp [framed,w.injective.eq_iff,empty 8 (by decide)])
  let copied := Function.update framed (w 5) suffix
  have copiedRun : Routine.Executes (Routine.ofProgram (ListPrograms.copyProgram (extra+14) (w 0) (w 5) (w 8)))
      framed (5*suffix.length+2) copied := by
    simpa only [framed,Function.update_of_ne (ne 0 3 (by decide)),Function.update_of_ne (ne 0 1 (by decide)),Function.update_self,
      Function.update_of_ne (ne 5 3 (by decide)),Function.update_of_ne (ne 5 1 (by decide)),
      Function.update_of_ne (ne 5 0 (by decide)),empty 5 (by decide),List.append_nil] using copying
  let roles := listCountRoles extra w
  have countStart : countState (extra+6) roles framed header 0 suffix=copied := by
    funext r
    by_cases a : r=w 3
    · subst r; simp [countState,roles,listCountRoles,framed,copied,w.injective.eq_iff]
    · by_cases b : r=w 4
      · subst r; simp [countState,roles,listCountRoles,framed,copied,w.injective.eq_iff,empty 4 (by decide)]
      · by_cases c : r=w 5
        · subst r; simp [countState,roles,listCountRoles,framed,copied,w.injective.eq_iff]
        · simp [countState,roles,listCountRoles,copied,a,b,c]
  have countEmpty (i : Fin 11) (member : i∈({2,3,4,5,7,8,9}:Finset (Fin 11))) : framed (roles i)=[] := by
    fin_cases i <;> simp only [Finset.mem_insert,Finset.mem_singleton] at member
    all_goals first | contradiction | simp [roles,listCountRoles,framed,w.injective.eq_iff,empty]
  obtain ⟨countTime,countBound,counting⟩:=boundedCount_executes (extra+6) roles framed header suffix countEmpty
  rw [countStart] at counting
  let counted := boundedCountResult (extra+6) roles framed header suffix
  let countOk := decide (Encoding.frame header=Encoding.natural.encode (listCount input))
  have countedStatus : counted (w 1)=countOk::ok::store (w 1) := by
    simp [counted,boundedCountResult,roles,listCountRoles,framed,w.injective.eq_iff,countOk,listCount,header,suffix,input]
  have combining := combineFlags_executes (extra+15) (w 1) counted ok countOk (store (w 1)) countedStatus
  have final : Function.update counted (w 1) ((ok && countOk)::store (w 1))=listHeaderStore extra w store := by
    funext r
    by_cases a : r=w 1
    · subst r; simp [listHeaderStore,w.injective.eq_iff,listHeaderAccepted,ok,countOk,input,header]
    · by_cases b : r=w 3
      · subst r; simp [counted,boundedCountResult,countState,roles,listCountRoles,framed,listHeaderStore,
          w.injective.eq_iff,header,input]
      · by_cases c : r=w 4
        · subst r; simp [counted,boundedCountResult,countState,roles,listCountRoles,framed,listHeaderStore,
            w.injective.eq_iff,listCount,header,suffix,input]
        · by_cases d : r=w 5
          · subst r; simp [counted,boundedCountResult,countState,roles,listCountRoles,framed,listHeaderStore,
              w.injective.eq_iff,empty 5 (by decide)]
          · simp [counted,boundedCountResult,countState,roles,listCountRoles,framed,listHeaderStore,
              Function.update_apply,a,b,c,d,header,suffix,input]
  rw [final] at combining
  have composed := parsing.sequence (framedRun.sequence (copiedRun.sequence (counting.sequence combining)))
  refine ⟨parseTime+1+(5*header.length+4+1+(5*suffix.length+2+1+(countTime+1+3))),?_,composed⟩
  have hp := unframe_payload_length input
  have hs := unframe_suffix_length input
  have cubic : countTime≤1728*(input.length+1)^3 := by
    apply countBound.trans
    rw [Encoding.frame_length]
    have inside : suffix.length+(2*header.length+1)+1≤3*(input.length+1) := by
      change header.length≤ input.length at hp
      change suffix.length≤ input.length at hs
      omega
    calc
      _ ≤ 64*(3*(input.length+1))^3 := by gcongr
      _ = _ := by ring
  have linear := Nat.le_self_pow (by decide : 3≠0) (input.length+1)
  change header.length≤ input.length at hp
  change suffix.length≤ input.length at hs
  change parseTime≤3*input.length+4 at parseBound
  change _≤1800*(input.length+1)^3
  omega
end Counting.StackMachine.EncodingPrograms
end
section
namespace Counting.StackMachine.EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def listHeaderWork (extra : Nat) (w : FullListWorkspace extra) : Finset (Fin (extra+17)) :=
  {w 2,w 3,w 4,w 5,w 8,w 11,w 12,w 13,w 14,w 15,w 16}
def headerEffect (input : List Bool) : ParseEffect :=
  ⟨unframeSuffix input,Encoding.frame (unframePayload input),listHeaderAccepted input⟩
def listPrepare (extra : Nat) (w : FullListWorkspace extra) : Routine (extra+15) :=
  Routine.sequence (listHeaderRoutine extra w)
    (Routine.sequence (Routine.ofProgram (combineFlagsProgram (extra+15) (w 1)))
      (Routine.ofProgram (ListPrograms.reverseProgram (extra+15) (w 3) (w 6))))
theorem listPrepare_executes (extra : Nat) (w : FullListWorkspace extra)
    (store : Fin (extra+17) → List Bool) (accepted : Bool) (tail : List Bool)
    (status : store (w 1)=accepted::tail)
    (empty : ∀ r∈listHeaderWork extra w,store r=[]) :
    ∃ time ≤ 1810*((store (w 0)).length+1)^3,
      Routine.Executes (listPrepare extra w) store time
        (Function.update (parseStore (w 0) (w 1) (w 6) store accepted tail (headerEffect (store (w 0))))
          (w 4) (List.replicate (listCount (store (w 0))) true)) := by
  have ne (i j : Fin 17) (h : i≠j) : w i≠w j := fun eq => h (w.injective eq)
  have baseEmpty (i : Fin 17) (member : i∈({2,3,4,5,8,11,12,13,14,15,16}:Finset (Fin 17))) : store (w i)=[] := by
    apply empty
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [listHeaderWork]
  obtain ⟨headerTime,headerBound,headerRun⟩:=listHeader_executes extra w store baseEmpty
  let input:=store (w 0)
  let headerState:=listHeaderStore extra w store
  have headStatus : headerState (w 1)=listHeaderAccepted input::accepted::tail := by
    simp [headerState,listHeaderStore,w.injective.eq_iff,input,status]
  have combining:=combineFlags_executes (extra+15) (w 1) headerState accepted (listHeaderAccepted input) tail headStatus
  let combined:=Function.update headerState (w 1) ((accepted && listHeaderAccepted input)::tail)
  have source : combined (w 3)=Encoding.frame (unframePayload input) := by
    simp [combined,headerState,listHeaderStore,w.injective.eq_iff,input]
  have output : combined (w 6)=store (w 6) := by
    simp [combined,headerState,listHeaderStore,w.injective.eq_iff]
  have reversing:=Routine.reverse_executes (extra+15) (w 3) (w 6) (ne 3 6 (by decide)) combined
  rw [source,output] at reversing
  have result : Function.update (Function.update combined (w 3) []) (w 6)
      ((Encoding.frame (unframePayload input)).reverse++store (w 6))=
      Function.update (parseStore (w 0) (w 1) (w 6) store accepted tail (headerEffect input))
        (w 4) (List.replicate (listCount input) true) := by
    funext r
    by_cases a : r=w 0
    · subst r; simp [combined,headerState,listHeaderStore,parseStore,headerEffect,w.injective.eq_iff,input]
    · by_cases b : r=w 1
      · subst r; simp [combined,parseStore,headerEffect,w.injective.eq_iff,input]
      · by_cases c : r=w 3
        · subst r; simp [parseStore,headerEffect,w.injective.eq_iff,baseEmpty 3 (by decide)]
        · by_cases d : r=w 4
          · subst r; simp [combined,headerState,listHeaderStore,w.injective.eq_iff,input]
          · by_cases e : r=w 6
            · subst r; simp [parseStore,headerEffect,w.injective.eq_iff]
            · simp [combined,headerState,listHeaderStore,parseStore,a,b,c,d,e]
  rw [result] at reversing
  have composed:=headerRun.sequence (combining.sequence reversing)
  refine ⟨headerTime+1+(3+1+(2*(Encoding.frame (unframePayload input)).length+1)),?_,composed⟩
  have payload:=unframe_payload_length input
  have cubic:=Nat.le_self_pow (by decide : 3≠0) (input.length+1)
  rw [Encoding.frame_length]
  change headerTime≤1800*(input.length+1)^3 at headerBound
  change _≤1810*(input.length+1)^3
  omega
end Counting.StackMachine.EncodingPrograms
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.EncodingPrograms
def listEffect (effect : List Bool → ParseEffect) (input : List Bool) : ParseEffect :=
  let items := manyEffect effect (listCount input) (unframeSuffix input)
  ⟨items.suffix,Encoding.frame (unframePayload input)++items.code,listHeaderAccepted input && items.accepted⟩
namespace VerifiedParser
variable {registers : Nat} {source status output : Fin (registers+2)}
  {α : Type} {codec : Encoding.Codec α}
  (parser : VerifiedParser registers source status output α codec)
theorem list_effect_suffix (input : List Bool) :
    (listEffect parser.effect input).suffix.length≤ input.length :=
  (parser.many_suffix_le _ _).trans (unframe_suffix_length input)
theorem list_effect_sound (input : List Bool) (accepted : (listEffect parser.effect input).accepted=true) :
    ∃ values : List α, (Encoding.list codec).encode values++(listEffect parser.effect input).suffix=input ∧
      (listEffect parser.effect input).code=(Encoding.list codec).encode values := by
  have both : listHeaderAccepted input=true ∧
      (manyEffect parser.effect (listCount input) (unframeSuffix input)).accepted=true := by
    simpa only [listEffect,Bool.and_eq_true] using accepted
  obtain ⟨values,length,split,code⟩:=parser.many_sound _ _ both.2
  have header := listHeaderAccepted_sound input both.1
  have headerCode : Encoding.frame (unframePayload input)=Encoding.natural.encode (listCount input) := by
    have h : (Encoding.unframe input).isSome=true ∧
        Encoding.frame (unframePayload input)=Encoding.natural.encode (listCount input) := by
      simpa [listHeaderAccepted] using both.1
    exact h.2
  refine ⟨values,?_,?_⟩
  · change (Encoding.natural.encode values.length++Encoding.sequence codec values)++_=input
    rw [listEffect,List.append_assoc,split,length,←header]
  · simp only [listEffect,code,headerCode,Encoding.list,length]
theorem list_effect_roundtrip (positive : ∀ value,0<(codec.encode value).length)
    (values : List α) (suffix : List Bool) :
    listEffect parser.effect ((Encoding.list codec).encode values++suffix)=
      ⟨suffix,(Encoding.list codec).encode values,true⟩ := by
  let input := (Encoding.list codec).encode values++suffix
  have parsed : Encoding.unframe input=some (values.length.bits,Encoding.sequence codec values++suffix) := by
    change Encoding.unframe ((Encoding.frame values.length.bits++Encoding.sequence codec values)++suffix)=_
    rw [List.append_assoc,Encoding.unframe_frame]
  have count : listCount input=values.length := by
    simp only [listCount,unframePayload,unframeSuffix,parsed,Option.map_some,Option.getD_some]
    rw [countRun_natural _ _ _ (by omega),Nat.zero_add,Nat.min_eq_right]
    have countBound:=sequence_count_le positive values
    simpa only [List.length_append] using countBound.trans (Nat.le_add_right _ _)
  have header : listHeaderAccepted input=true := by
    simp only [listHeaderAccepted,unframePayload,parsed,count,Option.map_some,Option.getD_some,Option.isSome_some]
    simp [Encoding.natural]
  change listEffect parser.effect input=_
  simp only [listEffect,header,count,unframeSuffix,unframePayload,parsed,Option.map_some,Option.getD_some,
    parser.many_roundtrip,Bool.true_and]
  rfl
theorem list_effect_code_bound (input : List Bool) :
    (listEffect parser.effect input).code.length ≤
      Complexity.polynomial (parser.coefficient+3) (parser.exponent+1) input.length := by
  have items:=parser.many_code_le (listCount input) (unframeSuffix input)
  have countBound:=(listCount_le input).trans (unframe_suffix_length input)
  have suffixBound:=unframe_suffix_length input
  have payloadBound:=unframe_payload_length input
  have polynomial : Complexity.polynomial parser.coefficient parser.exponent (unframeSuffix input).length ≤
      Complexity.polynomial parser.coefficient parser.exponent input.length := by
    unfold Complexity.polynomial
    gcongr
  have product := Nat.mul_le_mul countBound polynomial
  have positive : 1≤(input.length+1)^parser.exponent := Nat.one_le_pow _ _ (by omega)
  simp only [listEffect,List.length_append,Encoding.frame_length,Complexity.polynomial,pow_succ]
  unfold Complexity.polynomial at items product
  nlinarith
end VerifiedParser
end Counting.StackMachine.EncodingPrograms
end
section
namespace Counting.StackMachine.EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def listParser (extra : Nat) (w : FullListWorkspace extra)
    {α : Type} {codec : Encoding.Codec α}
    (item : VerifiedParser (extra+15) (w 0) (w 1) (w 6) α codec)
    (unused : w 4∉item.work) (positive : ∀ value,0<(codec.encode value).length) :
    VerifiedParser (extra+15) (w 0) (w 1) (w 6) (List α) (Encoding.list codec) where
  work := listHeaderWork extra w ∪ item.work
  separate r member := by
    rcases Finset.mem_union.mp member with header | child
    · simp only [listHeaderWork,Finset.mem_insert,Finset.mem_singleton] at header
      rcases header with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [w.injective.eq_iff]
    · exact item.separate r child
  routine := Routine.sequence (listPrepare extra w) (Routine.forEach (w 4) item.routine)
  effect := listEffect item.effect
  coefficient := 1820+item.coefficient
  exponent := max 3 (item.exponent+1)
  suffix_le := item.list_effect_suffix
  code_le input := by
    apply (item.list_effect_code_bound input).trans
    unfold Complexity.polynomial
    apply Nat.mul_le_mul
    · omega
    · exact Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  sound := item.list_effect_sound
  roundtrip := item.list_effect_roundtrip positive
  executes store accepted tail statusEq workEmpty := by
    have ne (i j : Fin 17) (h : i≠j) : w i≠w j := fun eq => h (w.injective eq)
    have headerEmpty r member : store r=[] := workEmpty r (Finset.mem_union_left _ member)
    obtain ⟨prepareTime,prepareBound,prepareRun⟩:=listPrepare_executes extra w store accepted tail statusEq headerEmpty
    let input:=store (w 0)
    let headerStore:=parseStore (w 0) (w 1) (w 6) store accepted tail (headerEffect input)
    let prepared:=Function.update headerStore (w 4) (List.replicate (listCount input) true)
    have nextSource : prepared (w 0)=unframeSuffix input := by
      simp [prepared,headerStore,parseStore,headerEffect,w.injective.eq_iff]
    have nextStatus : prepared (w 1)=(accepted && listHeaderAccepted input)::tail := by
      simp [prepared,headerStore,parseStore,headerEffect,w.injective.eq_iff]
    have nextCounter : prepared (w 4)=List.replicate (listCount input) true := by simp [prepared]
    have nextEmpty (r : Fin (extra+17)) (member : r∈item.work) : prepared r=[] := by
      obtain ⟨rs,rt,ro⟩:=item.separate r member
      have rc : r≠w 4 := fun same => unused (same ▸ member)
      simp only [prepared,Function.update_of_ne rc,headerStore,parseStore,if_neg rs,if_neg rt,if_neg ro]
      exact workEmpty r (Finset.mem_union_right _ member)
    have nextBound : (prepared (w 0)).length≤ input.length := by rw [nextSource]; exact unframe_suffix_length input
    obtain ⟨loopTime,loopBound,loopRun⟩:=item.loop_executes
      (ne 0 1 (by decide)) (ne 0 6 (by decide)) (ne 1 6 (by decide))
      (w 4) (ne 4 0 (by decide)) (ne 4 1 (by decide)) (ne 4 6 (by decide)) unused
      (List.replicate (listCount input) true) prepared (accepted && listHeaderAccepted input) tail
      nextStatus nextEmpty nextCounter input.length nextBound
    have counterEmpty : store (w 4)=[] := headerEmpty _ (by simp [listHeaderWork])
    have restoredCounter : Function.update prepared (w 4) []=headerStore := by
      simp only [prepared,Function.update_idem]
      have initial : headerStore (w 4)=[] := by simp [headerStore,parseStore,w.injective.eq_iff,counterEmpty]
      rw [←initial,Function.update_eq_self]
    rw [nextSource,restoredCounter,List.length_replicate] at loopRun
    have combined :
        parseStore (w 0) (w 1) (w 6) headerStore (accepted && listHeaderAccepted input) tail
          (manyEffect item.effect (listCount input) (unframeSuffix input))=
        parseStore (w 0) (w 1) (w 6) store accepted tail (listEffect item.effect input) := by
      change parseStore (w 0) (w 1) (w 6)
        (parseStore (w 0) (w 1) (w 6) store accepted tail (headerEffect input))
        (accepted && (headerEffect input).accepted) tail _=_
      rw [parseStore_product (w 0) (w 1) (w 6) (ne 0 1 (by decide)) (ne 0 6 (by decide)) (ne 1 6 (by decide))]
      rfl
    rw [combined] at loopRun
    refine ⟨prepareTime+1+loopTime,?_,prepareRun.sequence loopRun⟩
    simp only [List.length_replicate] at loopBound
    have countBound:=(listCount_le input).trans (unframe_suffix_length input)
    let L:=input.length+1
    let E:=max 3 (item.exponent+1)
    have cubes : L^3≤ L^E := Nat.pow_le_pow_right (by dsimp [L];omega) (le_max_left _ _)
    have powers : L^(item.exponent+1)≤ L^E := Nat.pow_le_pow_right (by dsimp [L];omega) (le_max_right _ _)
    have linear : L≤ L^E := Nat.le_self_pow (by dsimp [E];omega) L
    have body : input.length*Complexity.polynomial item.coefficient item.exponent input.length≤ item.coefficient*L^E := by
      calc
        _≤ L*(item.coefficient*L^item.exponent) := by unfold Complexity.polynomial L;gcongr;omega
        _=item.coefficient*L^(item.exponent+1) := by ring
        _≤_ := Nat.mul_le_mul_left _ powers
    change prepareTime≤1810*L^3 at prepareBound
    change _≤(1820+item.coefficient)*L^E
    have prep:=prepareBound.trans (Nat.mul_le_mul_left 1810 cubes)
    have countCost:=Nat.mul_le_mul_right (Complexity.polynomial item.coefficient item.exponent input.length+2) countBound
    change input.length+1≤L^E at linear
    nlinarith only [prep,body,loopBound,countCost,linear]
end Counting.StackMachine.EncodingPrograms
end


