-- Prove2me | Definitions.hex_95.hex_3b.Def_Tile_Construction_Passes_Cbp_RawCbpCorrect
-- name    : Tile_Construction_Passes_Cbp_RawCbpCorrect
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:53:09.366692+00:00
-- url     : https://prove2.me/theorems/953b3bc4-3a0e-4eed-8633-394dcfbebf93
-- title:
--   Tile.Construction.Passes.Cbp.RawCbpCorrect
-- statement:
--   Source-level proofs for C13(a)'s fixed raw CBP prefix compiler.
--
--   Definition layer of module `Tile.Construction.Passes.Cbp.RawCbpCorrect` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Cbp/RawCbpCorrect.lean

import Definitions.hex_33.hex_a0.Def_Tile_Construction_Passes_Cbp_RawCbp_grp
import Init.Core
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.String.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Std.Data.String.ToNat

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.RawCbpCorrect

open Tile.Construction.Passes.Lift.SourceBits Tile.Construction.Passes.Cbp.RawCbp

open Tile.Construction.Platform.StaticContracts.InstalledCbp (Header)

/-- A source option's event is exactly the event computed from its actual
input/output symbols; there is no independent annotation choice. -/
theorem sourceOption_effect (side : Fin 4) {stage : Header}
    (phase : Phase stage) (input output : Bit6) (next : Next stage) (effect : Effect)
    (member : (output,next,effect) ∈ sourceOptions side phase input) :
    effect = sourceEffect phase input output := by
  unfold sourceOptions at member
  obtain ⟨⟨written,target⟩,_,same⟩ := List.mem_map.mp member
  have output_eq : written = output := congrArg Prod.fst same
  have effect_eq : sourceEffect phase input written = effect :=
    congrArg (fun option => option.2.2) same
  simpa only [output_eq] using effect_eq.symm

/-- The event tests just input bits 0,1,4 and output bit 4. All other
stages and parser phases are plain by the exact source definition. -/
theorem sourceEffect_congr {stage : Header} (phase : Phase stage)
    (input output input' output' : Bit6)
    (h0 : input 0 = input' 0) (h1 : input 1 = input' 1)
    (h4 : input 4 = input' 4) (written : output 4 = output' 4) :
    sourceEffect phase input output = sourceEffect phase input' output' := by
  cases stage <;> cases phase <;> simp only [sourceEffect,h0,h1,h4,written]

/-- Candidates at bit 4 have the same complete five-bit input prefix.
The arbitrary completion symbols may still differ in their sixth bit. -/
theorem candidate_input_five (side : Fin 4) {stage : Header}
    (phase : Phase stage) (seenPrefix : Prefix) (read : Bool)
    (length : seenPrefix.input.length = 4)
    (input output input' output' : Bit6) (next next' : Next stage)
    (effect effect' : Effect)
    (first : Candidate side phase seenPrefix read input output next effect)
    (second : Candidate side phase seenPrefix read input' output' next' effect') :
    input 0 = input' 0 ∧ input 1 = input' 1 ∧ input 2 = input' 2 ∧
      input 3 = input' 3 ∧ input 4 = input' 4 := by
  have same : (bits input).take 5 = (bits input').take 5 := by
    simpa only [length] using first.1.trans second.1.symm
  change [input 0,input 1,input 2,input 3,input 4] =
    [input' 0,input' 1,input' 2,input' 3,input' 4] at same
  obtain ⟨h0,tail0⟩ := List.cons.inj same
  obtain ⟨h1,tail1⟩ := List.cons.inj tail0
  obtain ⟨h2,tail2⟩ := List.cons.inj tail1
  obtain ⟨h3,tail3⟩ := List.cons.inj tail2
  exact ⟨h0,h1,h2,h3,(List.cons.inj tail3).1⟩

/-- The fixed source's bit-4 event is prefix-decidable. Reachability is
retained in the public contract, although the prefix equations prove the
stronger source-syntactic statement for every pair of candidates. -/
theorem prefix_effects_agree (side : Fin 4) : PrefixEffectsAgree side := by
  intro stage phase seenPrefix read _reachable length
    input output input' output' next next' effect effect' first second written
  have same := candidate_input_five side phase seenPrefix read length
    input output input' output' next next' effect effect' first second
  have output_eq : output 4 = output' 4 := by
    change output 4 = output' 4 at written
    exact written
  calc
    effect = sourceEffect phase input output :=
      sourceOption_effect side phase input output next effect first.2.1
    _ = sourceEffect phase input' output' :=
      sourceEffect_congr phase input output input' output'
        same.1 same.2.1 same.2.2.2.2 output_eq
    _ = effect' :=
      (sourceOption_effect side phase input' output' next' effect' second.2.1).symm

/-- One actual source option supplies every candidate of its own six-bit
raw path. The six constructor applications follow bit positions, not a
symbol or state enumeration. -/
theorem sourceOption_path (side : Fin 4) {stage : Header}
    (phase : Phase stage) (input output : Bit6) (next : Next stage) (effect : Effect)
    (member : (output,next,effect) ∈ sourceOptions side phase input) :
    RawPath side (.q stage phase Prefix.empty) (bits input) (bits output)
      (symbolEffects effect) (boundary next) := by
  change RawPath side (.q stage phase Prefix.empty)
    [input 0,input 1,input 2,input 3,input 4,input 5]
    [output 0,output 1,output 2,output 3,output 4,output 5]
    [.plain,.plain,.plain,.plain,effect,.plain] (boundary next)
  refine .cons (.prefixStep phase Prefix.empty (input 0) input output next effect
    (by simp [Prefix.extend,Prefix.empty]) ⟨rfl,member,rfl⟩) ?_
  refine .cons (.prefixStep phase _ (input 1) input output next effect
    (by simp [Prefix.extend,Prefix.empty]) ⟨rfl,member,rfl⟩) ?_
  refine .cons (.prefixStep phase _ (input 2) input output next effect
    (by simp [Prefix.extend,Prefix.empty]) ⟨rfl,member,rfl⟩) ?_
  refine .cons (.prefixStep phase _ (input 3) input output next effect
    (by simp [Prefix.extend,Prefix.empty]) ⟨rfl,member,rfl⟩) ?_
  refine .cons (.prefixStep phase _ (input 4) input output next effect
    (by simp [Prefix.extend,Prefix.empty]) ⟨rfl,member,rfl⟩) ?_
  exact .cons (.complete phase _ (input 5) input output next effect
    rfl ⟨rfl,member,rfl⟩) (.nil _)

theorem boundary_ne_bad {stage : Header} (next : Next stage) : boundary next ≠ .bad := by
  cases next <;> intro same <;> cases same

/-- The source-to-raw half needs no progressivity premise: retain the
same option throughout all six prefix edges. -/
theorem sixBitCorrect_reverse (side : Fin 4) (stage : Header) (phase : Phase stage)
    (input : Bit6) (output : List Bool) (effects : List Effect) (finish : RawState)
    (source : ∃ (written : Bit6) (next : Next stage) (effect : Effect),
      (written,next,effect) ∈ sourceOptions side phase input ∧
      output = bits written ∧ finish = boundary next ∧ effects = symbolEffects effect) :
    RawPath side (.q stage phase Prefix.empty) (bits input) output effects finish ∧
      finish ≠ .bad := by
  obtain ⟨written,next,effect,member,rfl,rfl,rfl⟩ := source
  exact ⟨sourceOption_path side phase input written next effect member,boundary_ne_bad next⟩

/-- BADBIT has only its copying self edges, so a surviving block cannot
have entered it at any earlier prefix. -/
theorem rawPath_bad_finish (side : Fin 4) {start finish : RawState}
    {input output : List Bool} {effects : List Effect}
    (path : RawPath side start input output effects finish) :
    start = .bad → finish = .bad := by
  induction path with
  | nil => exact id
  | cons edge tail ih =>
      intro same
      cases same
      cases edge
      exact ih rfl

/-- Fixed-width symbol bits retain their complete six coordinates. -/
theorem bits_injective : Function.Injective bits := by
  intro input input' same
  funext index
  have coordinate := congrArg (fun word => word.getD index.val false) same
  fin_cases index <;> exact coordinate

theorem take_prefix_next (seen : List Bool) (read : Bool) (remaining : List Bool) :
    (seen ++ read :: remaining).take (seen.length + 1) = seen ++ [read] := by
  induction seen with
  | nil => rfl
  | cons bit seen ih => exact congrArg (List.cons bit) ih

theorem take_prefix_same (seen remaining : List Bool) :
    (seen ++ remaining).take seen.length = seen := by
  rw [List.take_append_of_le_length (le_refl _),List.take_length]

theorem getD_prefix_next (seen : List Bool) (read : Bool) (remaining : List Bool) :
    (seen ++ read :: remaining).getD seen.length false = read := by
  induction seen with
  | nil => rfl
  | cons bit seen ih => exact ih

/-- A surviving suffix which exactly completes a symbol is supplied by
one actual completed source option. Earlier provisional candidates may
differ, but the sixth candidate fixes the whole input, output and next
source control. This lemma deliberately ignores the event annotation. -/
theorem source_corridor (side : Fin 4) {stage : Header} (phase : Phase stage)
    (seenPrefix : Prefix) (input output : List Bool) (effects : List Effect)
    (finish : RawState)
    (path : RawPath side (.q stage phase seenPrefix) input output effects finish)
    (completeLength : seenPrefix.input.length + input.length = 6)
    (survives : finish ≠ .bad) :
    ∃ (wholeInput wholeOutput : Bit6) (next : Next stage) (effect : Effect),
      (wholeOutput,next,effect) ∈ sourceOptions side phase wholeInput ∧
      bits wholeInput = seenPrefix.input ++ input ∧
      bits wholeOutput = seenPrefix.output ++ output ∧ finish = boundary next := by
  induction input generalizing seenPrefix output effects finish with
  | nil =>
      have short := seenPrefix.short
      simp only [List.length_nil,Nat.add_zero] at completeLength
      omega
  | cons read input ih =>
      cases path with
      | cons edge tail =>
          cases edge with
          | missing phase seenPrefix read missing =>
              exact False.elim (survives (rawPath_bad_finish side tail rfl))
          | prefixStep phase seenPrefix read candidateInput candidateOutput next effect proper candidate =>
              have restLength :
                  (seenPrefix.extend read (outputBit candidateOutput seenPrefix.input.length)
                      proper).input.length +
                    input.length = 6 := by
                simp only [Prefix.extend,List.length_append,List.length_singleton]
                simp only [List.length_cons] at completeLength
                omega
              obtain ⟨wholeInput,wholeOutput,next',effect',member,input_eq,output_eq,finish_eq⟩ :=
                ih _ _ _ _ tail restLength survives
              refine ⟨wholeInput,wholeOutput,next',effect',member,?_,?_,finish_eq⟩
              · simpa only [Prefix.extend,List.append_assoc,List.cons_append,List.nil_append] using
                  input_eq
              · simpa only [Prefix.extend,List.append_assoc,List.cons_append,List.nil_append] using
                  output_eq
          | complete phase seenPrefix read wholeInput wholeOutput next effect last candidate =>
              have empty : input = [] := by
                apply List.eq_nil_of_length_eq_zero
                simp only [List.length_cons] at completeLength
                omega
              subst input
              cases tail
              refine ⟨wholeInput,wholeOutput,next,effect,candidate.2.1,?_,?_,rfl⟩
              · have full := candidate.1
                rw [last] at full
                change bits wholeInput = seenPrefix.input ++ [read] at full
                exact full
              · have old := candidate.2.2
                rw [last] at old
                have full : bits wholeOutput = (bits wholeOutput).take 5 ++
                    [outputBit wholeOutput 5] := rfl
                simpa only [old] using full

/-- The fixed six-position event word advances by one source bit. -/
theorem symbolEffects_drop_step (effect : Effect) (index : Nat) (proper : index < 5) :
    (symbolEffects effect).drop index =
      (if index = 4 then effect else .plain) :: (symbolEffects effect).drop (index+1) := by
  interval_cases index <;> rfl

/-- For a completed actual source option, every surviving raw suffix has
its exact remaining event word. The provisional fifth-edge annotation is
identified with the completed option by prefix effect agreement. -/
theorem event_corridor (side : Fin 4) {stage : Header} (phase : Phase stage)
    (seenPrefix : Prefix) (input output : List Bool) (effects : List Effect)
    (finish : RawState)
    (path : RawPath side (.q stage phase seenPrefix) input output effects finish)
    (reachable : RawReach side (.q stage phase seenPrefix))
    (completeLength : seenPrefix.input.length + input.length = 6)
    (survives : finish ≠ .bad)
    (wholeInput wholeOutput : Bit6) (wholeNext : Next stage) (wholeEffect : Effect)
    (member : (wholeOutput,wholeNext,wholeEffect) ∈ sourceOptions side phase wholeInput)
    (input_eq : bits wholeInput = seenPrefix.input ++ input)
    (output_eq : bits wholeOutput = seenPrefix.output ++ output) :
    effects = (symbolEffects wholeEffect).drop seenPrefix.input.length := by
  induction input generalizing seenPrefix output effects finish with
  | nil =>
      have short := seenPrefix.short
      simp only [List.length_nil,Nat.add_zero] at completeLength
      omega
  | cons read input ih =>
      cases path with
      | @cons _ _ _ _ _ _ _ tailOutput tailEffects edge tail =>
          cases edge with
          | missing phase seenPrefix read missing =>
              exact False.elim (survives (rawPath_bad_finish side tail rfl))
          | prefixStep phase seenPrefix read candidateInput candidateOutput next effect proper candidate =>
              have fixedCandidate : Candidate side phase seenPrefix read
                  wholeInput wholeOutput wholeNext wholeEffect := by
                refine ⟨?_,member,?_⟩
                · rw [input_eq,take_prefix_next]
                · rw [output_eq,seenPrefix.same,take_prefix_same]
              have currentOutput : outputBit wholeOutput seenPrefix.input.length =
                  outputBit candidateOutput seenPrefix.input.length := by
                unfold outputBit
                rw [output_eq,seenPrefix.same,getD_prefix_next]
                rfl
              have event_eq : (if seenPrefix.input.length = 4 then effect else .plain) =
                  (if seenPrefix.input.length = 4 then wholeEffect else .plain) := by
                by_cases fourth : seenPrefix.input.length = 4
                · have same := prefix_effects_agree side stage phase seenPrefix read reachable
                    fourth
                    candidateInput candidateOutput wholeInput wholeOutput next
                        wholeNext effect wholeEffect
                    candidate fixedCandidate (by simpa only [fourth] using currentOutput.symm)
                  simpa only [fourth,↓reduceIte] using same
                · simp only [fourth,↓reduceIte]
              have restLength :
                  (seenPrefix.extend read (outputBit candidateOutput seenPrefix.input.length)
                      proper).input.length +
                    input.length = 6 := by
                simp only [Prefix.extend,List.length_append,List.length_singleton]
                simp only [List.length_cons] at completeLength
                omega
              have restReach := RawReach.next reachable
                (RawEdge.prefixStep phase seenPrefix read candidateInput candidateOutput next
                    effect proper candidate)
              have restInput : bits wholeInput =
                  (seenPrefix.extend read (outputBit candidateOutput seenPrefix.input.length)
                      proper).input ++ input := by
                simpa only [Prefix.extend,List.append_assoc,List.cons_append,List.nil_append] using
                    input_eq
              have restOutput : bits wholeOutput =
                  (seenPrefix.extend read (outputBit candidateOutput seenPrefix.input.length)
                      proper).output ++ tailOutput := by
                simpa only [Prefix.extend,List.append_assoc,List.cons_append,List.nil_append] using
                    output_eq
              have restEvents := ih _ tailOutput tailEffects _ tail restReach restLength survives
                  restInput restOutput
              have nextEvents : tailEffects = (symbolEffects wholeEffect).drop
                  (seenPrefix.input.length+1) := by
                simpa only [Prefix.extend,List.length_append,List.length_singleton] using restEvents
              rw [event_eq,nextEvents]
              exact (symbolEffects_drop_step wholeEffect seenPrefix.input.length proper).symm
          | complete phase seenPrefix read completedInput completedOutput next effect last candidate =>
              have empty : input = [] := by
                apply List.eq_nil_of_length_eq_zero
                simp only [List.length_cons] at completeLength
                omega
              subst input
              cases tail
              change [Effect.plain] = (symbolEffects wholeEffect).drop seenPrefix.input.length
              rw [last]
              rfl

/-- Exact two-way six-bit correspondence for the fixed raw compiler.
Progressivity is a separate source-output-set clause; it is not a premise
of this path theorem. The reachable starting phase remains unchanged. -/
theorem six_bit_correct (side : Fin 4) : SixBitCorrect side := by
  intro stage phase reachable input output effects finish
  constructor
  · rintro ⟨path,survives⟩
    obtain ⟨wholeInput,wholeOutput,next,effect,member,input_eq,output_eq,finish_eq⟩ :=
      source_corridor side phase Prefix.empty (bits input) output effects finish path (by rfl)
          survives
    have sameInput : wholeInput = input := bits_injective
      (by simpa only [Prefix.empty,List.nil_append] using input_eq)
    subst wholeInput
    refine ⟨wholeOutput,next,effect,member,?_,finish_eq,?_⟩
    · simpa only [Prefix.empty,List.nil_append] using output_eq.symm
    · have event_eq := event_corridor side phase Prefix.empty (bits input) output effects finish
        path reachable (by rfl) survives input wholeOutput next effect member input_eq output_eq
      simpa only [Prefix.empty,List.length_nil,List.drop_zero] using event_eq
  · exact sixBitCorrect_reverse side stage phase input output effects finish

/-- SELECT's source rejects a true final input bit in every B kind,
including the dagger record. The split follows the four grammar tags. -/
theorem select_bChoices_last_true_nil (side : Fin 4) (first live taken flag : Bool)
    (input : Bit6) (last : input 5 = true) :
    bChoices side (.select first live taken flag) input = [] := by
  cases h0 : input 0 <;> cases h1 : input 1 <;>
    cases h2 : input 2 <;> cases h3 : input 3 <;>
    simp [bChoices,bKind,h0,h1,h2,h3,last]

theorem select_body_last_true_nil (side : Fin 4) (first live taken flag : Bool)
    (input : Bit6) (last : input 5 = true) :
    sourceOptions side (.body (.select first live taken flag)) input = [] := by
  have notSep : input ≠ separator false := by
    intro same
    have coordinate := congrArg (fun symbol : Bit6 => symbol 5) same
    simp [separator,make,last] at coordinate
  by_cases terminal : travelKind input = .terminal
  · simp [sourceOptions,sourceChoices,terminal]
  · simp [sourceOptions,sourceChoices,terminal,notSep,
      select_bChoices_last_true_nil side first live taken flag input last]

theorem select_body_last_false (side : Fin 4) (first live taken flag : Bool)
    (input : Bit6)
    (admitted : ∃ output next effect,
      (output,next,effect) ∈ sourceOptions side (.body (.select first live taken flag)) input) :
    input 5 = false := by
  cases last : input 5
  case false => rfl
  case true =>
    obtain ⟨output,next,effect,member⟩ := admitted
    simp [select_body_last_true_nil side first live taken flag input last] at member

/-- The record tag fixes its four-bit grammar head independently of payload. -/
theorem bKind_record_head (input : Bit6) (kind : bKind input = .record) :
    input 0 = false ∧ input 1 = false ∧ input 2 = true ∧ input 3 = true := by
  cases h0 : input 0 <;> cases h1 : input 1 <;>
    cases h2 : input 2 <;> cases h3 : input 3
  all_goals simp_all [bKind]
  all_goals split at kind <;> contradiction

/-- Only leading-one symbols have the B flag tag. -/
theorem bKind_flag_head (input : Bit6) (kind : bKind input = .flag) :
    input 0 = true := by
  cases h0 : input 0 <;> cases h1 : input 1 <;>
    cases h2 : input 2 <;> cases h3 : input 3
  all_goals simp_all [bKind]
  all_goals split at kind <;> contradiction

/-- SELECT's flag outputs share their first four bits even in the
nondeterministic two-option case. -/
theorem select_flag_head_four (side : Fin 4) (first live taken flag : Bool)
    (input output : Bit6) (next : BNext .select)
    (kind : bKind input = .flag)
    (member : (output,next) ∈ bChoices side (.select first live taken flag) input) :
    (bits output).take 4 = [true,input 1,input 2,if live then flag else input 3] := by
  have leading := bKind_flag_head input kind
  simp only [bChoices,kind] at member
  by_cases invalid : input 3 || input 4 || (input 2 && !input 1)
  · simp only [if_pos invalid,List.not_mem_nil] at member
  · rw [if_neg invalid] at member
    cases active : live
    case false =>
      simp only [active,Bool.not_false,↓reduceIte] at member
      have same : output = input := congrArg Prod.fst (List.mem_singleton.mp member)
      rw [same]
      simp [bits,leading]
    case true =>
      simp only [active,Bool.not_true,↓reduceIte] at member
      by_cases unchanged : taken || !input 1
      · rw [if_pos unchanged] at member
        have same := congrArg Prod.fst (List.mem_singleton.mp member)
        change output = make true (input 1) (input 2) flag false false at same
        rw [same]
        simp [bits,make]
      · rw [if_neg unchanged] at member
        have second : input 1 = true := by
          cases bit : input 1
          · simp [bit] at unchanged
          · rfl
        cases third : input 2
        case false =>
          simp only [third,↓reduceIte] at member
          rcases List.mem_cons.mp member with chosen | other
          · have same := congrArg Prod.fst chosen
            change output = make true true false flag true false at same
            rw [same]
            simp [bits,make,second,third]
          · have same := congrArg Prod.fst (List.mem_singleton.mp other)
            change output = make true true false flag false false at same
            rw [same]
            simp [bits,make,second,third]
        case true =>
          simp only [third,↓reduceIte] at member
          have same := congrArg Prod.fst (List.mem_singleton.mp member)
          change output = make true true true flag true false at same
          rw [same]
          simp [bits,make,second,third]

/-- The first four emitted bits are fixed before SELECT's possible bit4
choice. Each source kind is handled before its local output options. -/
theorem select_bChoices_head_four (side : Fin 4) (first live taken flag : Bool)
    (input output : Bit6) (next : BNext .select)
    (member : (output,next) ∈ bChoices side (.select first live taken flag) input) :
    (bits output).take 4 =
      [input 0,input 1,input 2,if input 0 && live then flag else input 3] := by
  cases kind : bKind input with
  | bit | sep | bad => simp only [bChoices,kind,List.not_mem_nil] at member
  | digit =>
      have leading : input 0 = false := by
        cases h0 : input 0
        · rfl
        · cases h5 : input 5 <;> simp [bKind,h0,h5] at kind
      have same : output = input := congrArg Prod.fst
        (List.mem_singleton.mp (by simpa only [bChoices,kind] using member))
      rw [same]
      simp [bits,leading]
  | segment =>
      have leading : input 0 = false := by
        cases h0 : input 0
        · rfl
        · cases h5 : input 5 <;> simp [bKind,h0,h5] at kind
      have same : output = input := congrArg Prod.fst
        (List.mem_singleton.mp (by simpa only [bChoices,kind] using member))
      rw [same]
      simp [bits,leading]
  | terminal =>
      have leading : input 0 = false := by
        cases h0 : input 0
        · rfl
        · cases h5 : input 5 <;> simp [bKind,h0,h5] at kind
      have same : output = input := congrArg Prod.fst
        (List.mem_singleton.mp (by simpa only [bChoices,kind] using member))
      rw [same]
      simp [bits,leading]
  | record =>
      obtain ⟨h0,h1,h2,h3⟩ := bKind_record_head input kind
      simp only [bChoices,kind] at member
      by_cases invalid : input 4 || input 5
      · simp only [if_pos invalid,List.not_mem_nil] at member
      · rw [if_neg invalid] at member
        have same := congrArg Prod.fst (List.mem_singleton.mp member)
        change output = (if first then input else record true false) at same
        rw [same]
        cases first <;> simp [bits,record,make,h0,h1,h2,h3]
  | flag =>
      have leading := bKind_flag_head input kind
      simpa only [leading,Bool.true_and] using
        select_flag_head_four side first live taken flag input output next kind member

/-- BODY's separator uses the synthetic END operation and emits the
separator itself. Other surviving choices retain an actual B state. -/
theorem select_body_output_cases (side : Fin 4) (first live taken flag : Bool)
    (input output : Bit6) (next : Next .select) (effect : Effect)
    (member : (output,next,effect) ∈
      sourceOptions side (.body (.select first live taken flag)) input) :
    (input = separator false ∧ output = separator false) ∨
      ∃ target : BNext .select,
        (output,target) ∈ bChoices side (.select first live taken flag) input := by
  unfold sourceOptions at member
  obtain ⟨⟨written,target⟩,choice,same⟩ := List.mem_map.mp member
  have output_eq : written = output := congrArg Prod.fst same
  subst written
  by_cases terminal : travelKind input = .terminal
  · simp [sourceChoices,terminal] at choice
  by_cases sep : input = separator false
  · left
    refine ⟨sep,?_⟩
    subst input
    have separatorChoices :
        sourceChoices side (.body (.select first live taken flag)) (separator false) =
          [(separator false,.live (.tail (if taken then .align else .halt) false))] := by
      simp [sourceChoices,bChoices,bKind,travelKind,separator,endSymbol,make]
    rw [separatorChoices] at choice
    exact congrArg Prod.fst (List.mem_singleton.mp choice)
  · right
    simp only [sourceChoices,if_neg terminal,if_neg sep] at choice
    obtain ⟨⟨written,target⟩,option,matched⟩ := List.mem_filterMap.mp choice
    cases target with
    | state control =>
        have output_eq : written = output := congrArg Prod.fst (Option.some.inj matched)
        subst written
        exact ⟨.state control,option⟩
    | terminal key => simp at matched

theorem select_body_head_four (side : Fin 4) (first live taken flag : Bool)
    (input output : Bit6) (next : Next .select) (effect : Effect)
    (member : (output,next,effect) ∈
      sourceOptions side (.body (.select first live taken flag)) input) :
    (bits output).take 4 =
      [input 0,input 1,input 2,if input 0 && live then flag else input 3] := by
  rcases select_body_output_cases side first live taken flag input output next effect member with
    ⟨rfl,rfl⟩ | ⟨target,option⟩
  · simp [bits,separator,make]
  · exact select_bChoices_head_four side first live taken flag input output target option

/-- On the admitted SELECT domain, five equal input bits already fix the
whole symbol. This preserves both source options by literal equality. -/
theorem bits_eq_of_take_five_last_false (input input' : Bit6)
    (same : (bits input).take 5 = (bits input').take 5)
    (last : input 5 = false) (last' : input' 5 = false) : input = input' := by
  apply bits_injective
  calc
    bits input = (bits input).take 5 ++ [input 5] := rfl
    _ = (bits input').take 5 ++ [input' 5] := by rw [same,last,last']
    _ = bits input' := rfl

/-- SELECT BODY's actual nonempty completion sets have equal projected
output sets at equal input prefixes. The input witnesses keep both
completion sets nonempty; no raw reachability invariant is assumed. -/
theorem select_body_prefix_projection (side : Fin 4) (first live taken flag : Bool)
    (count : Nat) (bound : count ≤ 5) (input input' : Bit6)
    (same : (bits input).take count = (bits input').take count)
    (admitted : ∃ output next effect,
      (output,next,effect) ∈ sourceOptions side (.body (.select first live taken flag)) input)
    (admitted' : ∃ output next effect,
      (output,next,effect) ∈ sourceOptions side (.body (.select first live taken flag)) input')
    (prefixOutput : List Bool) :
    (∃ output next effect,
      (output,next,effect) ∈ sourceOptions side (.body (.select first live taken flag)) input ∧
      (bits output).take count = prefixOutput) ↔
    (∃ output next effect,
      (output,next,effect) ∈ sourceOptions side (.body (.select first live taken flag)) input' ∧
      (bits output).take count = prefixOutput) := by
  by_cases fifth : count = 5
  · subst count
    have last := select_body_last_false side first live taken flag input admitted
    have last' := select_body_last_false side first live taken flag input' admitted'
    have symbols := bits_eq_of_take_five_last_false input input' same last last'
    subst input'
    rfl
  · have four : count ≤ 4 := by omega
    have head_eq :
        ([input 0,input 1,input 2,if input 0 && live then flag else input 3] : List Bool).take
            count =
        ([input' 0,input' 1,input' 2,if input' 0 && live then flag else input' 3] : List Bool).take
            count := by
      interval_cases count <;> simp_all [bits]
    have project (symbol written : Bit6) (next : Next .select) (effect : Effect)
        (member : (written,next,effect) ∈
          sourceOptions side (.body (.select first live taken flag)) symbol) :
        (bits written).take count =
          ([symbol 0,symbol 1,symbol 2,if symbol 0 && live then flag else symbol 3] :
              List Bool).take count := by
      have full := select_body_head_four side first live taken flag symbol written next
                                                      effect member
      have shorter := congrArg (List.take count) full
      simpa only [List.take_take,Nat.min_eq_left four] using shorter
    constructor
    · rintro ⟨output,next,effect,member,output_eq⟩
      obtain ⟨output',next',effect',member'⟩ := admitted'
      have matchOutput := (project input output next effect member).trans
        (head_eq.trans (project input' output' next' effect' member').symm)
      exact ⟨output',next',effect',member',matchOutput.symm.trans output_eq⟩
    · rintro ⟨output',next',effect',member',output_eq⟩
      obtain ⟨output,next,effect,member⟩ := admitted
      have matchOutput := (project input output next effect member).trans
        (head_eq.trans (project input' output' next' effect' member').symm)
      exact ⟨output,next,effect,member,matchOutput.trans output_eq⟩

/-- Remaining live B tags fix only the four grammar coordinates. -/
theorem bKind_digit_head (input : Bit6) (kind : bKind input = .digit) :
    input 0 = false ∧ input 1 = true ∧ input 2 = false ∧ input 3 = true := by
  cases h0 : input 0 <;> cases h1 : input 1 <;>
    cases h2 : input 2 <;> cases h3 : input 3
  all_goals simp_all [bKind]
  all_goals split at kind <;> contradiction

theorem bKind_segment_head (input : Bit6) (kind : bKind input = .segment) :
    input 0 = false ∧ input 1 = true ∧ input 2 = false ∧ input 3 = false := by
  cases h0 : input 0 <;> cases h1 : input 1 <;>
    cases h2 : input 2 <;> cases h3 : input 3
  all_goals simp_all [bKind]
  all_goals split at kind <;> contradiction

theorem bKind_terminal_head (input : Bit6) (kind : bKind input = .terminal) :
    input 0 = false ∧ input 1 = false ∧ input 2 = true ∧ input 3 = false := by
  cases h0 : input 0 <;> cases h1 : input 1 <;>
    cases h2 : input 2 <;> cases h3 : input 3
  all_goals simp_all [bKind]
  all_goals split at kind <;> contradiction

theorem choice_singleton_output {stage : Header} {output written : Bit6}
    {next target : BNext stage} (member : (output,next) ∈ [(written,target)]) :
    output = written := congrArg Prod.fst (List.mem_singleton.mp member)

/-- The BODY wrapper emits its input separator, or retains the output of
an actual B choice. This only erases the wrapper's state/effect metadata. -/
theorem body_output_cases (side : Fin 4) {stage : Header} (control : BState stage)
    (input output : Bit6) (next : Next stage) (effect : Effect)
    (member : (output,next,effect) ∈ sourceOptions side (.body control) input) :
    (input = separator false ∧ output = separator false) ∨
      ∃ target : BNext stage, (output,target) ∈ bChoices side control input := by
  unfold sourceOptions at member
  obtain ⟨⟨written,target⟩,choice,same⟩ := List.mem_map.mp member
  have output_eq : written = output := congrArg Prod.fst same
  subst written
  by_cases terminal : travelKind input = .terminal
  · simp [sourceChoices,terminal] at choice
  by_cases sep : input = separator false
  · left
    refine ⟨sep,?_⟩
    simp only [sourceChoices,if_neg terminal,if_pos sep] at choice
    obtain ⟨⟨written,target⟩,_,matched⟩ := List.mem_filterMap.mp choice
    cases target with
    | state control' => simp at matched
    | terminal key =>
        have output_eq : input = output := congrArg Prod.fst (Option.some.inj matched)
        exact output_eq.symm.trans sep
  · right
    simp only [sourceChoices,if_neg terminal,if_neg sep] at choice
    obtain ⟨⟨written,target⟩,option,matched⟩ := List.mem_filterMap.mp choice
    cases target with
    | state control' =>
        have output_eq : written = output := congrArg Prod.fst (Option.some.inj matched)
        subst written
        exact ⟨.state control',option⟩
    | terminal key => simp at matched

/-- ALIGN's bit3 expression, with unbounded original source controls. -/
def alignHead4 (live : Bool) (effect : Nat) (input : Bit6) : List Bool :=
  [input 0,input 1,input 2,
    if input 0 && live then (if input 3 then false else decide (effect = 1)) else input 3]

theorem align_bChoices_last_true_nil (side : Fin 4) (walker effect : Nat) (live : Bool)
    (input : Bit6) (last : input 5 = true) :
    bChoices side (.align walker effect live) input = [] := by
  cases h0 : input 0 <;> cases h1 : input 1 <;>
    cases h2 : input 2 <;> cases h3 : input 3 <;>
    simp [bChoices,bKind,h0,h1,h2,h3,last]

theorem align_body_last_false (side : Fin 4) (walker effect : Nat) (live : Bool)
    (input : Bit6)
    (admitted : ∃ output next event,
      (output,next,event) ∈ sourceOptions side (.body (.align walker effect live)) input) :
    input 5 = false := by
  cases last : input 5
  case false => rfl
  case true =>
    obtain ⟨output,next,event,member⟩ := admitted
    have notSep : input ≠ separator false := by
      intro same
      have coordinate := congrArg (fun symbol : Bit6 => symbol 5) same
      simp [separator,make,last] at coordinate
    by_cases terminal : travelKind input = .terminal
    · simp [sourceOptions,sourceChoices,terminal] at member
    · simp [sourceOptions,sourceChoices,terminal,notSep,
        align_bChoices_last_true_nil side walker effect live input last] at member

theorem align_bChoices_head_four (side : Fin 4) (walker effect : Nat) (live : Bool)
    (input output : Bit6) (next : BNext .align)
    (member : (output,next) ∈ bChoices side (.align walker effect live) input) :
    (bits output).take 4 = alignHead4 live effect input := by
  have copied (same : output = input) (leading : input 0 = false) :
      (bits output).take 4 = alignHead4 live effect input := by
    rw [same]
    simp [alignHead4,bits,leading]
  cases kind : bKind input with
  | bit | sep | bad => simp only [bChoices,kind,List.not_mem_nil] at member
  | digit =>
      exact copied (choice_singleton_output (by simpa only [bChoices,kind] using member))
        (bKind_digit_head input kind).1
  | segment =>
      exact copied (choice_singleton_output (by simpa only [bChoices,kind] using member))
        (bKind_segment_head input kind).1
  | terminal =>
      exact copied (choice_singleton_output (by simpa only [bChoices,kind] using member))
        (bKind_terminal_head input kind).1
  | record =>
      obtain ⟨h0,h1,h2,h3⟩ := bKind_record_head input kind
      have recordCopy (w d : Bool) (same : output = record w d) :
          (bits output).take 4 = alignHead4 live effect input := by
        rw [same]
        simp [alignHead4,bits,record,make,h0,h1,h2,h3]
      simp only [bChoices,kind] at member
      by_cases dagger : input 5
      · simp only [if_pos dagger,List.not_mem_nil] at member
      · rw [if_neg dagger] at member
        by_cases marked : input 4
        · rw [if_pos marked] at member
          by_cases occupied : walker ≠ 0
          · simp only [if_pos occupied,List.not_mem_nil] at member
          · rw [if_neg occupied] at member
            exact recordCopy false false (choice_singleton_output member)
        · rw [if_neg marked] at member
          by_cases one : walker = 1
          · rw [if_pos one] at member
            exact recordCopy true false (choice_singleton_output member)
          · rw [if_neg one] at member
            exact copied (choice_singleton_output member) h0
  | flag =>
      have leading := bKind_flag_head input kind
      simp only [bChoices,kind] at member
      cases active : live
      case false =>
        simp only [active,Bool.not_false,↓reduceIte] at member
        rw [choice_singleton_output member]
        simp [alignHead4,bits,leading]
      case true =>
        simp only [active,Bool.not_true,Bool.false_eq_true,↓reduceIte] at member
        by_cases prior : input 3
        · rw [if_pos prior] at member
          by_cases occupied : effect ≠ 0
          · simp only [if_pos occupied,List.not_mem_nil] at member
          · rw [if_neg occupied] at member
            rw [choice_singleton_output member]
            simp [alignHead4,bits,make,leading,prior]
        · rw [if_neg prior] at member
          by_cases one : effect = 1
          · rw [if_pos one] at member
            rw [choice_singleton_output member]
            simp [alignHead4,bits,make,leading,prior,one]
          · rw [if_neg one] at member
            rw [choice_singleton_output member]
            simp [alignHead4,bits,leading,prior,one]

theorem align_body_head_four (side : Fin 4) (walker effect : Nat) (live : Bool)
    (input output : Bit6) (next : Next .align) (event : Effect)
    (member : (output,next,event) ∈
      sourceOptions side (.body (.align walker effect live)) input) :
    (bits output).take 4 = alignHead4 live effect input := by
  rcases body_output_cases side (.align walker effect live) input output next event member with
    ⟨rfl,rfl⟩ | ⟨target,option⟩
  · simp [alignHead4,bits,separator,make]
  · exact align_bChoices_head_four side walker effect live input output target option

theorem align_body_prefix_projection (side : Fin 4) (walker effect : Nat) (live : Bool)
    (count : Nat) (bound : count ≤ 5) (input input' : Bit6)
    (same : (bits input).take count = (bits input').take count)
    (admitted : ∃ output next event,
      (output,next,event) ∈ sourceOptions side (.body (.align walker effect live)) input)
    (admitted' : ∃ output next event,
      (output,next,event) ∈ sourceOptions side (.body (.align walker effect live)) input')
    (prefixOutput : List Bool) :
    (∃ output next event,
      (output,next,event) ∈ sourceOptions side (.body (.align walker effect live)) input ∧
      (bits output).take count = prefixOutput) ↔
    (∃ output next event,
      (output,next,event) ∈ sourceOptions side (.body (.align walker effect live)) input' ∧
      (bits output).take count = prefixOutput) := by
  by_cases fifth : count = 5
  · subst count
    have last := align_body_last_false side walker effect live input admitted
    have last' := align_body_last_false side walker effect live input' admitted'
    have symbols := bits_eq_of_take_five_last_false input input' same last last'
    subst input'
    rfl
  · have four : count ≤ 4 := by omega
    have head_eq : (alignHead4 live effect input).take count =
        (alignHead4 live effect input').take count := by
      interval_cases count <;> simp_all [alignHead4,bits]
    have project (symbol written : Bit6) (next : Next .align) (event : Effect)
        (member : (written,next,event) ∈
          sourceOptions side (.body (.align walker effect live)) symbol) :
        (bits written).take count = (alignHead4 live effect symbol).take count := by
      have shorter := congrArg (List.take count)
        (align_body_head_four side walker effect live symbol written next event member)
      simpa only [List.take_take,Nat.min_eq_left four] using shorter
    constructor
    · rintro ⟨output,next,event,member,output_eq⟩
      obtain ⟨output',next',event',member'⟩ := admitted'
      have matchOutput := (project input output next event member).trans
        (head_eq.trans (project input' output' next' event' member').symm)
      exact ⟨output',next',event',member',matchOutput.symm.trans output_eq⟩
    · rintro ⟨output',next',event',member',output_eq⟩
      obtain ⟨output,next,event,member⟩ := admitted
      have matchOutput := (project input output next event member).trans
        (head_eq.trans (project input' output' next' event' member').symm)
      exact ⟨output,next,event,member,matchOutput.trans output_eq⟩

/-- The source record discriminator uses no final payload bit. -/
def recordHead (input : Bit6) : Bool :=
  !input 0 && !input 1 && input 2 && input 3

/-- PACE's five emitted bits; dagger affects only bit5 and the successor. -/
def paceHead5 (walker : Nat) (input : Bit6) : List Bool :=
  [input 0,input 1,input 2,input 3,
    if recordHead input then (if input 4 then false else decide (walker = 1)) else input 4]

theorem pace_bChoices_head_five (side : Fin 4) (dagger : Bool) (walker : Nat)
    (input output : Bit6) (next : BNext .pace)
    (member : (output,next) ∈ bChoices side (.pace dagger walker) input) :
    (bits output).take 5 = paceHead5 walker input := by
  have copied (same : output = input) (ordinary : recordHead input = false) :
      (bits output).take 5 = paceHead5 walker input := by
    rw [same]
    simp [paceHead5,bits,ordinary]
  cases kind : bKind input with
  | bit | sep | bad => simp only [bChoices,kind,List.not_mem_nil] at member
  | digit =>
      obtain ⟨h0,h1,h2,h3⟩ := bKind_digit_head input kind
      exact copied (choice_singleton_output (by simpa only [bChoices,kind] using member))
        (by simp [recordHead,h0,h1,h2,h3])
  | segment =>
      obtain ⟨h0,h1,h2,h3⟩ := bKind_segment_head input kind
      exact copied (choice_singleton_output (by simpa only [bChoices,kind] using member))
        (by simp [recordHead,h0,h1,h2,h3])
  | terminal =>
      obtain ⟨h0,h1,h2,h3⟩ := bKind_terminal_head input kind
      exact copied (choice_singleton_output (by simpa only [bChoices,kind] using member))
        (by simp [recordHead,h0,h1,h2,h3])
  | flag =>
      have leading := bKind_flag_head input kind
      exact copied (choice_singleton_output (by simpa only [bChoices,kind] using member))
        (by simp [recordHead,leading])
  | record =>
      obtain ⟨h0,h1,h2,h3⟩ := bKind_record_head input kind
      simp only [bChoices,kind] at member
      by_cases marked : input 4
      · rw [if_pos marked] at member
        by_cases occupied : walker ≠ 0
        · simp only [if_pos occupied,List.not_mem_nil] at member
        · rw [if_neg occupied] at member
          rw [choice_singleton_output member]
          simp [paceHead5,recordHead,bits,record,make,h0,h1,h2,h3,marked]
      · rw [if_neg marked] at member
        by_cases one : walker = 1
        · rw [if_pos one] at member
          rw [choice_singleton_output member]
          simp [paceHead5,recordHead,bits,record,make,h0,h1,h2,h3,marked,one]
        · rw [if_neg one] at member
          rw [choice_singleton_output member]
          simp [paceHead5,recordHead,bits,h0,h1,h2,h3,marked,one]

theorem pace_body_head_five (side : Fin 4) (dagger : Bool) (walker : Nat)
    (input output : Bit6) (next : Next .pace) (event : Effect)
    (member : (output,next,event) ∈ sourceOptions side (.body (.pace dagger walker)) input) :
    (bits output).take 5 = paceHead5 walker input := by
  rcases body_output_cases side (.pace dagger walker) input output next event member with
    ⟨rfl,rfl⟩ | ⟨target,option⟩
  · simp [paceHead5,recordHead,bits,separator,make]
  · exact pace_bChoices_head_five side dagger walker input output target option

/-- OUT's first five output coordinates, with its original signed-turn
expression. The final record payload changes only successor metadata. -/
def outHead5 (side : Fin 4) (ds : List Bool) (selected : Bool) (segmentIndex : Nat)
    (input : Bit6) : List Bool :=
  [input 0,input 1,input 2,if input 0 then false else input 3,
    if input 0 then false
    else if recordHead input then false
    else if !input 0 && input 1 && !input 2 && !input 3 then
      selected && decide (segmentIndex =
        (2 * (ds.getD 0 false).toNat + (ds.getD 1 false).toNat + 4 - side.val) % 4)
    else input 4]

theorem out_bChoices_head_five (side : Fin 4) (ds : List Bool) (selected : Bool)
    (segmentIndex : Nat) (target good : Bool) (input output : Bit6) (next : BNext .out)
    (member : (output,next) ∈ bChoices side (.out ds selected segmentIndex target good) input) :
    (bits output).take 5 = outHead5 side ds selected segmentIndex input := by
  cases kind : bKind input with
  | bit | sep | bad => simp [bChoices,outChoices,kind] at member
  | digit =>
      obtain ⟨h0,h1,h2,h3⟩ := bKind_digit_head input kind
      simp only [bChoices,outChoices,kind] at member
      by_cases full : ds.length ≥ 2
      · simp only [if_pos full,List.not_mem_nil] at member
      · rw [if_neg full] at member
        rw [choice_singleton_output member]
        simp [outHead5,recordHead,bits,h0,h1,h2,h3]
  | record =>
      obtain ⟨h0,h1,h2,h3⟩ := bKind_record_head input kind
      simp only [bChoices,outChoices,kind] at member
      by_cases incomplete : ds.length ≠ 2
      · simp only [if_pos incomplete,List.not_mem_nil] at member
      · rw [if_neg incomplete] at member
        rw [choice_singleton_output member]
        simp [outHead5,recordHead,bits,record,make,h0,h1,h2,h3]
  | segment =>
      obtain ⟨h0,h1,h2,h3⟩ := bKind_segment_head input kind
      simp only [bChoices,outChoices,kind] at member
      by_cases incomplete : ds.length ≠ 2
      · simp only [if_pos incomplete,List.not_mem_nil] at member
      · rw [if_neg incomplete] at member
        rw [choice_singleton_output member]
        simp [outHead5,recordHead,bits,Tile.Construction.Passes.Lift.SourceBits.segment,make,h0,h1,
            h2,h3]
  | flag =>
      have leading := bKind_flag_head input kind
      simp only [bChoices,outChoices,kind] at member
      by_cases incomplete : ds.length ≠ 2
      · simp only [if_pos incomplete,List.not_mem_nil] at member
      · rw [if_neg incomplete] at member
        rw [choice_singleton_output member]
        simp [outHead5,recordHead,bits,make,leading]
  | terminal =>
      obtain ⟨h0,h1,h2,h3⟩ := bKind_terminal_head input kind
      simp only [bChoices,outChoices,kind] at member
      by_cases incomplete : ds.length ≠ 2
      · simp only [if_pos incomplete,List.not_mem_nil] at member
      · rw [if_neg incomplete] at member
        rw [choice_singleton_output member]
        simp [outHead5,recordHead,bits,h0,h1,h2,h3]

theorem out_body_head_five (side : Fin 4) (ds : List Bool) (selected : Bool)
    (segmentIndex : Nat) (target good : Bool)
    (input output : Bit6) (next : Next .out) (event : Effect)
    (member : (output,next,event) ∈
      sourceOptions side (.body (.out ds selected segmentIndex target good)) input) :
    (bits output).take 5 = outHead5 side ds selected segmentIndex input := by
  rcases body_output_cases side (.out ds selected segmentIndex target good)
      input output next event member with ⟨rfl,rfl⟩ | ⟨choice,option⟩
  · simp [outHead5,recordHead,bits,separator,make]
  · exact out_bChoices_head_five side ds selected segmentIndex target good input output choice
      option

/-- Logical transfer of actual option witnesses whose five-bit heads are
fixed. Its hypotheses are discharged by the original source clauses. -/
theorem head_five_projection (side : Fin 4) {stage : Header} (phase : Phase stage)
    (head : Bit6 → List Bool)
    (emitted : ∀ input output next event,
      (output,next,event) ∈ sourceOptions side phase input → (bits output).take 5 = head input)
    (count : Nat) (bound : count ≤ 5) (input input' : Bit6)
    (head_eq : (head input).take count = (head input').take count)
    (admitted : ∃ output next event, (output,next,event) ∈ sourceOptions side phase input)
    (admitted' : ∃ output next event, (output,next,event) ∈ sourceOptions side phase input')
    (prefixOutput : List Bool) :
    (∃ output next event, (output,next,event) ∈ sourceOptions side phase input ∧
      (bits output).take count = prefixOutput) ↔
    (∃ output next event, (output,next,event) ∈ sourceOptions side phase input' ∧
      (bits output).take count = prefixOutput) := by
  have project (symbol written : Bit6) (next : Next stage) (event : Effect)
      (member : (written,next,event) ∈ sourceOptions side phase symbol) :
      (bits written).take count = (head symbol).take count := by
    have shorter := congrArg (List.take count) (emitted symbol written next event member)
    simpa only [List.take_take,Nat.min_eq_left bound] using shorter
  constructor
  · rintro ⟨output,next,event,member,output_eq⟩
    obtain ⟨output',next',event',member'⟩ := admitted'
    have matchOutput := (project input output next event member).trans
      (head_eq.trans (project input' output' next' event' member').symm)
    exact ⟨output',next',event',member',matchOutput.symm.trans output_eq⟩
  · rintro ⟨output',next',event',member',output_eq⟩
    obtain ⟨output,next,event,member⟩ := admitted
    have matchOutput := (project input output next event member).trans
      (head_eq.trans (project input' output' next' event' member').symm)
    exact ⟨output,next,event,member,matchOutput.trans output_eq⟩

theorem pace_body_prefix_projection (side : Fin 4) (dagger : Bool) (walker count : Nat)
    (bound : count ≤ 5) (input input' : Bit6)
    (same : (bits input).take count = (bits input').take count)
    (admitted : ∃ output next event,
      (output,next,event) ∈ sourceOptions side (.body (.pace dagger walker)) input)
    (admitted' : ∃ output next event,
      (output,next,event) ∈ sourceOptions side (.body (.pace dagger walker)) input')
    (prefixOutput : List Bool) :
    (∃ output next event,
      (output,next,event) ∈ sourceOptions side (.body (.pace dagger walker)) input ∧
      (bits output).take count = prefixOutput) ↔
    (∃ output next event,
      (output,next,event) ∈ sourceOptions side (.body (.pace dagger walker)) input' ∧
      (bits output).take count = prefixOutput) := by
  have head_eq : (paceHead5 walker input).take count = (paceHead5 walker input').take count := by
    interval_cases count <;> simp_all [paceHead5,recordHead,bits]
  exact head_five_projection side (.body (.pace dagger walker)) (paceHead5 walker)
    (pace_body_head_five side dagger walker) count bound input input' head_eq admitted admitted'
        prefixOutput

theorem out_body_prefix_projection (side : Fin 4) (ds : List Bool) (selected : Bool)
    (segmentIndex : Nat) (target good : Bool) (count : Nat) (bound : count ≤ 5)
    (input input' : Bit6) (same : (bits input).take count = (bits input').take count)
    (admitted : ∃ output next event,
      (output,next,event) ∈ sourceOptions side (.body (.out ds selected segmentIndex target good))
          input)
    (admitted' : ∃ output next event,
      (output,next,event) ∈ sourceOptions side (.body (.out ds selected segmentIndex target good))
          input')
    (prefixOutput : List Bool) :
    (∃ output next event,
      (output,next,event) ∈ sourceOptions side (.body (.out ds selected segmentIndex target good))
          input ∧
      (bits output).take count = prefixOutput) ↔
    (∃ output next event,
      (output,next,event) ∈ sourceOptions side (.body (.out ds selected segmentIndex target good))
          input' ∧
      (bits output).take count = prefixOutput) := by
  have head_eq : (outHead5 side ds selected segmentIndex input).take count =
      (outHead5 side ds selected segmentIndex input').take count := by
    interval_cases count <;> simp_all [outHead5,recordHead,bits]
  exact head_five_projection side (.body (.out ds selected segmentIndex target good))
    (outHead5 side ds selected segmentIndex) (out_body_head_five side ds selected segmentIndex
        target good)
    count bound input input' head_eq admitted admitted' prefixOutput

/-- TRAVEL's additional BIT/S cases cannot manufacture a B digit tag. -/
theorem travelKind_digit_bKind (input : Bit6) (kind : travelKind input = .digit) :
    bKind input = .digit := by
  unfold travelKind at kind
  split at kind
  · contradiction
  · split at kind
    · split at kind <;> contradiction
    · split at kind
      · split at kind <;> contradiction
      · exact kind

/-- Every admitted B digit option emits that same input digit, including
OUT's bounded digit-prefix guard. -/
theorem digit_bChoices_output (side : Fin 4) {stage : Header} (control : BState stage)
    (input output : Bit6) (next : BNext stage) (kind : bKind input = .digit)
    (member : (output,next) ∈ bChoices side control input) : output = input := by
  cases control with
  | select first live taken flag =>
      exact choice_singleton_output (by simpa only [bChoices,kind] using member)
  | align walker effect live =>
      exact choice_singleton_output (by simpa only [bChoices,kind] using member)
  | pace dagger walker =>
      exact choice_singleton_output (by simpa only [bChoices,kind] using member)
  | out ds selected segmentIndex target good =>
      simp only [bChoices,outChoices,kind] at member
      by_cases full : ds.length ≥ 2
      · simp only [if_pos full,List.not_mem_nil] at member
      · rw [if_neg full] at member
        exact choice_singleton_output member

/-- All five non-BODY source phases echo each admitted input symbol.
The exclusion is discharged by constructors in the all-phase theorem. -/
theorem nonbody_output_eq_input (side : Fin 4) {stage : Header} (phase : Phase stage)
    (nonbody : ∀ control, phase ≠ .body control)
    (input output : Bit6) (next : Next stage) (event : Effect)
    (member : (output,next,event) ∈ sourceOptions side phase input) : output = input := by
  unfold sourceOptions at member
  obtain ⟨⟨written,target⟩,choice,same⟩ := List.mem_map.mp member
  have output_eq : written = output := congrArg Prod.fst same
  subst written
  cases phase with
  | body control => exact False.elim (nonbody control rfl)
  | digits control count =>
      by_cases wrong : travelKind input ≠ .digit
      · simp only [sourceChoices,if_pos wrong,List.not_mem_nil] at choice
      · simp only [sourceChoices,if_neg wrong] at choice
        obtain ⟨⟨written,target⟩,option,matched⟩ := List.mem_filterMap.mp choice
        cases target with
        | terminal key => simp at matched
        | state control' =>
            have output_eq : written = output := congrArg Prod.fst (Option.some.inj matched)
            exact output_eq.symm.trans (digit_bChoices_output side control input written
              (.state control') (travelKind_digit_bKind input (not_not.mp wrong)) option)
  | counterSep control =>
      by_cases sep : input = separator false
      · simp only [sourceChoices,if_pos sep] at choice
        exact congrArg Prod.fst (List.mem_singleton.mp choice)
      · simp only [sourceChoices,if_neg sep,List.not_mem_nil] at choice
  | counter control field parity seen =>
      by_cases bit : travelKind input = .bit
      · simp only [sourceChoices,if_pos bit] at choice
        exact congrArg Prod.fst (List.mem_singleton.mp choice)
      · simp only [sourceChoices,if_neg bit] at choice
        by_cases invalid : input ≠ separator false ∨ parity = true ∨ seen = false
        · simp only [if_pos invalid,List.not_mem_nil] at choice
        · rw [if_neg invalid] at choice
          exact congrArg Prod.fst (List.mem_singleton.mp choice)
  | tail key seen =>
      by_cases bit : travelKind input = .bit
      · simp only [sourceChoices,if_pos bit] at choice
        exact congrArg Prod.fst (List.mem_singleton.mp choice)
      · simp only [sourceChoices,if_neg bit] at choice
        by_cases finished : seen = true ∧ input = separator false
        · rw [if_pos finished] at choice
          exact congrArg Prod.fst (List.mem_singleton.mp choice)
        · simp only [if_neg finished,List.not_mem_nil] at choice
  | final key =>
      by_cases terminal : input = endSymbol
      · simp only [sourceChoices,if_pos terminal] at choice
        exact congrArg Prod.fst (List.mem_singleton.mp choice)
      · simp only [sourceChoices,if_neg terminal,List.not_mem_nil] at choice

/-- Equal input prefixes give equal actual output-prefix sets whenever
both source completion sets are nonempty. No reachability invariant is
added; BODY uses its exact four source controls, the other phases echo. -/
theorem source_prefix_projection (side : Fin 4) {stage : Header} (phase : Phase stage)
    (count : Nat) (bound : count ≤ 5) (input input' : Bit6)
    (same : (bits input).take count = (bits input').take count)
    (admitted : ∃ output next event, (output,next,event) ∈ sourceOptions side phase input)
    (admitted' : ∃ output next event, (output,next,event) ∈ sourceOptions side phase input')
    (prefixOutput : List Bool) :
    (∃ output next event, (output,next,event) ∈ sourceOptions side phase input ∧
      (bits output).take count = prefixOutput) ↔
    (∃ output next event, (output,next,event) ∈ sourceOptions side phase input' ∧
      (bits output).take count = prefixOutput) := by
  have echo (nonbody : ∀ control, phase ≠ .body control) :
      (∃ output next event, (output,next,event) ∈ sourceOptions side phase input ∧
        (bits output).take count = prefixOutput) ↔
      (∃ output next event, (output,next,event) ∈ sourceOptions side phase input' ∧
        (bits output).take count = prefixOutput) := by
    constructor
    · rintro ⟨output,next,event,member,output_eq⟩
      obtain ⟨output',next',event',member'⟩ := admitted'
      have copied := nonbody_output_eq_input side phase nonbody input output next event member
      have copied' := nonbody_output_eq_input side phase nonbody input' output' next' event' member'
      subst output
      subst output'
      exact ⟨input',next',event',member',same.symm.trans output_eq⟩
    · rintro ⟨output',next',event',member',output_eq⟩
      obtain ⟨output,next,event,member⟩ := admitted
      have copied := nonbody_output_eq_input side phase nonbody input output next event member
      have copied' := nonbody_output_eq_input side phase nonbody input' output' next' event' member'
      subst output
      subst output'
      exact ⟨input,next,event,member,same.trans output_eq⟩
  cases phase with
  | body control =>
      cases control with
      | select first live taken flag =>
          exact select_body_prefix_projection side first live taken flag count bound input input'
            same admitted admitted' prefixOutput
      | align walker effect live =>
          exact align_body_prefix_projection side walker effect live count bound input input'
            same admitted admitted' prefixOutput
      | pace dagger walker =>
          exact pace_body_prefix_projection side dagger walker count bound input input'
            same admitted admitted' prefixOutput
      | out ds selected segmentIndex target good =>
          exact out_body_prefix_projection side ds selected segmentIndex target good count bound
            input input' same admitted admitted' prefixOutput
  | digits control count => exact echo (by intro other impossible; cases impossible)
  | counterSep control => exact echo (by intro other impossible; cases impossible)
  | counter control field parity seen => exact echo (by intro other impossible; cases impossible)
  | tail key seen => exact echo (by intro other impossible; cases impossible)
  | final key => exact echo (by intro other impossible; cases impossible)

/-- Separating a written prefix from its next bit uses no symbol census. -/
theorem take_successor_iff (values seen : List Bool) (written : Bool)
    (available : seen.length < values.length) :
    values.take (seen.length + 1) = seen ++ [written] ↔
      values.take seen.length = seen ∧ values.getD seen.length false = written := by
  induction seen generalizing values with
  | nil =>
      cases values with
      | nil => simp at available
      | cons value values => simp
  | cons bit seen ih =>
      cases values with
      | nil => simp at available
      | cons value values =>
          have shorter : seen.length < values.length := by
            simp only [List.length_cons] at available
            omega
          change (value :: values.take (seen.length + 1) = bit :: (seen ++ [written])) ↔
            ((value :: values.take seen.length = bit :: seen) ∧
              values.getD seen.length false = written)
          rw [List.cons.injEq,List.cons.injEq,ih values shorter]
          constructor
          · rintro ⟨same,previous,next⟩
            exact ⟨⟨same,previous⟩,next⟩
          · rintro ⟨⟨same,previous⟩,next⟩
            exact ⟨same,previous,next⟩

/-- Conditional progressivity for the fixed raw compiler, retaining the
public reachability domain and both nonempty-completion hypotheses. -/
theorem progressive (side : Fin 4) : Progressive side := by
  intro stage phase seenPrefix read _reachable proper input input' admitted admitted' written
  obtain ⟨firstOutput,firstNext,firstEvent,firstCandidate⟩ := admitted
  obtain ⟨secondOutput,secondNext,secondEvent,secondCandidate⟩ := admitted'
  have sameInput : (bits input).take (seenPrefix.input.length + 1) =
      (bits input').take (seenPrefix.input.length + 1) :=
    firstCandidate.1.trans secondCandidate.1.symm
  have projected := source_prefix_projection side phase (seenPrefix.input.length + 1)
    (by omega) input input' sameInput
    ⟨firstOutput,firstNext,firstEvent,firstCandidate.2.1⟩
    ⟨secondOutput,secondNext,secondEvent,secondCandidate.2.1⟩ (seenPrefix.output ++ [written])
  have translate (symbol : Bit6)
      (input_eq : (bits symbol).take (seenPrefix.input.length + 1) = seenPrefix.input ++ [read]) :
      (∃ output next event, Candidate side phase seenPrefix read symbol output next event ∧
        outputBit output seenPrefix.input.length = written) ↔
      (∃ output next event, (output,next,event) ∈ sourceOptions side phase symbol ∧
        (bits output).take (seenPrefix.input.length + 1) = seenPrefix.output ++ [written]) := by
    have splitOutput (output : Bit6) :
        (bits output).take (seenPrefix.input.length + 1) = seenPrefix.output ++ [written] ↔
          (bits output).take seenPrefix.input.length = seenPrefix.output ∧
            outputBit output seenPrefix.input.length = written := by
      have available : seenPrefix.output.length < (bits output).length := by
        change seenPrefix.output.length < 6
        have short := seenPrefix.short
        have same := seenPrefix.same
        omega
      have separated := take_successor_iff (bits output) seenPrefix.output written available
      simpa only [← seenPrefix.same,outputBit] using separated
    constructor
    · rintro ⟨output,next,event,candidate,bit_eq⟩
      exact ⟨output,next,event,candidate.2.1,
        (splitOutput output).mpr ⟨candidate.2.2,bit_eq⟩⟩
    · rintro ⟨output,next,event,member,output_eq⟩
      obtain ⟨previous,bit_eq⟩ := (splitOutput output).mp output_eq
      exact ⟨output,next,event,⟨input_eq,member,previous⟩,bit_eq⟩
  exact (translate input firstCandidate.1).trans
    (projected.trans (translate input' secondCandidate.1).symm)

/-- C13(a) for the literal source grammar and compiler. -/
theorem source_prefix_correct : SourcePrefixCorrect := fun side =>
  ⟨progressive side,prefix_effects_agree side,six_bit_correct side⟩

end Tile.Construction.Passes.Cbp.RawCbpCorrect


