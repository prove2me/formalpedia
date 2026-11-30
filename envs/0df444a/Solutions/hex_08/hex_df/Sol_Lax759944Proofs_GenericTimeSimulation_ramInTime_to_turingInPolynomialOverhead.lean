-- Prove2me | solution 1 for Lax759944Proofs.GenericTimeSimulation.ramInTime_to_turingInPolynomialOverhead
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-28T12:00:13.652878+00:00
-- url     : https://prove2.me/submissions/a558c2b0-ef2e-4321-bb0e-34598b991658

import Mathlib
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.IntervalCases
import Theorems.hex_c5.hex_a0.Thm_Lax759944Proofs_TapeRamGenericTime_genericTime_of_lowering_finite_explicit

/- Source: the buffer lowering of the RAM-TM project, commit 134e398cef46599371df99f10c9007bc34ba3868 (Apache-2.0), and word-RAM commit 9394e531cc51cb67a0214bca3f9264dfe97ba5c7. -/

section
-- Lax759944Proofs.TapeRamVirtualMemory
namespace Lax759944Proofs.TapeRamVirtualMemory

open Lax808846.Ram

/-- A virtual RAM owns even physical addresses; an input adapter owns odd
addresses. At physical width `v+1`, all `v`-bit virtual addresses fit. -/
def merge (memory scratch : Nat → Nat) (address : Nat) : Nat :=
  if address % 2 = 0 then memory (address / 2) else scratch (address / 2)

theorem merge_even (memory scratch : Nat → Nat) (a : Nat) :
    merge memory scratch (2 * a) = memory a := by
  simp [merge, Nat.mul_div_right]

theorem merge_odd (memory scratch : Nat → Nat) (a : Nat) :
    merge memory scratch (2 * a + 1) = scratch a := by
  simp [merge, Nat.add_div, Nat.mul_div_right]

theorem even_address_lt (v a : Nat) : 2 * (a % 2 ^ v) < 2 ^ (v + 1) := by
  have := Nat.mod_lt a (Nat.two_pow_pos v)
  rw [Nat.pow_succ]
  omega

theorem odd_address_lt (v a : Nat) : 2 * (a % 2 ^ v) + 1 < 2 ^ (v + 1) := by
  have := Nat.mod_lt a (Nat.two_pow_pos v)
  rw [Nat.pow_succ]
  omega

/-- Reducing to the physical word and then to the virtual word agrees
with reducing to the virtual word directly. This is needed after arithmetic. -/
theorem mod_physical_virtual (v value : Nat) :
    value % 2 ^ (v + 1) % 2 ^ v = value % 2 ^ v := by
  apply Nat.mod_mod_of_dvd
  exact ⟨2, Nat.pow_succ 2 v⟩

/-- A write to an even address, with virtual-word truncation, updates
exactly the simulated cell. There is no unused-cell assumption on memory. -/
theorem set_virtual (v : Nat) (memory scratch : Nat → Nat) (a value : Nat) :
    setCell (v + 1) (merge memory scratch) (2 * (a % 2 ^ v)) (value % 2 ^ v) =
      merge (setCell v memory a value) scratch := by
  funext address
  have hvalue : value % 2 ^ v < 2 ^ (v + 1) :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos v))
      (Nat.pow_le_pow_right (by decide) (by omega))
  simp only [setCell, Nat.mod_eq_of_lt (even_address_lt v a),
    Nat.mod_eq_of_lt hvalue, merge]
  by_cases heven : address % 2 = 0
  · simp only [heven, ↓reduceIte]
    have heq : address = 2 * (a % 2 ^ v) ↔ address / 2 = a % 2 ^ v := by omega
    simp only [heq]
  · have hne : address ≠ 2 * (a % 2 ^ v) := by omega
    simp [heven, hne]

/-- Adapter writes never change the simulated memory. Odd cells may hold
full physical words, even though simulated data uses one fewer bit. -/
theorem set_scratch (v : Nat) (memory scratch : Nat → Nat) (a value : Nat) :
    setCell (v + 1) (merge memory scratch) (2 * (a % 2 ^ v) + 1) value =
      merge memory
        (fun b => if b = a % 2 ^ v then value % 2 ^ (v + 1) else scratch b) := by
  funext address
  simp only [setCell, Nat.mod_eq_of_lt (odd_address_lt v a), merge]
  by_cases heven : address % 2 = 0
  · have hne : address ≠ 2 * (a % 2 ^ v) + 1 := by omega
    simp [heven, hne]
  · simp only [heven, ↓reduceIte]
    have heq : address = 2 * (a % 2 ^ v) + 1 ↔ address / 2 = a % 2 ^ v := by omega
    simp only [heq]

end Lax759944Proofs.TapeRamVirtualMemory
end

section
-- Lax759944Proofs.TapeRamVirtualCompiler
namespace Lax759944Proofs.TapeRamVirtualCompiler

open Lax808846.Ram TapeRamVirtualMemory

-- All compiler registers are odd physical cells. They never alias a
-- simulated cell, even when the source program uses every virtual address.
def maskRegister : Nat := 1
def twoRegister : Nat := 3
def addressRegister : Nat := 5
def leftRegister : Nat := 7
def rightRegister : Nat := 9
def resultRegister : Nat := 11

/-- Initialize the virtual mask without knowing the physical word width.
At width `v+1`, halving the physical all-ones word gives `2^v-1`. -/
def initializationCode : Program := [.set 1 0, .not 1 1, .set 3 2, .div 1 1 3]

/-- Read a virtual direct-addressed cell into an odd compiler register. -/
def readCell (target address : Nat) : Program :=
  [.set 5 address, .and 5 5 1, .mul 5 5 3, .load target 5]

/-- Write the result register to a virtual direct-addressed cell. -/
def writeCell (address : Nat) : Program :=
  [.set 5 address, .and 5 5 1, .mul 5 5 3, .and 11 11 1, .store 5 11]

/-- Straight-line part of one translated instruction. Sequential and indexed
input use the same original input on both machines; indexed results and lengths
are masked to the virtual width when written back. EOF branches use no body. -/
def body : Instr → Program
  | .set a value => [.set 11 value] ++ writeCell a
  | .load a b => readCell 7 b ++ [.mul 5 7 3, .load 11 5] ++ writeCell a
  | .store a b => readCell 7 a ++ readCell 11 b ++
      [.mul 5 7 3, .and 11 11 1, .store 5 11]
  | .add a b c => readCell 7 b ++ readCell 9 c ++ [.add 11 7 9] ++ writeCell a
  | .sub a b c => readCell 7 b ++ readCell 9 c ++ [.sub 11 7 9] ++ writeCell a
  | .mul a b c => readCell 7 b ++ readCell 9 c ++ [.mul 11 7 9] ++ writeCell a
  | .div a b c => readCell 7 b ++ readCell 9 c ++ [.div 11 7 9] ++ writeCell a
  | .and a b c => readCell 7 b ++ readCell 9 c ++ [.and 11 7 9] ++ writeCell a
  | .shiftl a b c => readCell 7 b ++ readCell 9 c ++ [.shiftl 11 7 9] ++ writeCell a
  | .not a b => readCell 7 b ++ [.sub 11 1 7] ++ writeCell a
  | .inputLength a => [.inputLength 11] ++ writeCell a
  | .inputLoad a b => readCell 7 b ++ [.inputLoad 11 7] ++ writeCell a
  | .read a => [.read 11] ++ writeCell a
  | .write a => readCell 11 a ++ [.write 11]
  | .jzero a _ => readCell 11 a
  | .jump _ | .jeof _ | .halt => []

theorem body_length_le (i : Instr) : (body i).length ≤ 16 := by
  cases i <;> simp [body, readCell, writeCell]

/-- Every translated straight-line body occupies exactly sixteen slots.
Padding touches only compiler scratch and makes branch locations uniform. -/
def paddedBody (i : Instr) : Program :=
  body i ++ List.replicate (16 - (body i).length) (.set 5 0)

@[simp] theorem paddedBody_length (i : Instr) : (paddedBody i).length = 16 := by
  simp only [paddedBody, List.length_append, List.length_replicate]
  have := body_length_le i
  omega

/-- Fixed block addresses allow jumps to be translated independently of
the source program and of the runtime word width. -/
def location (pc : Nat) : Nat := 4 + 18 * pc

def branch (pc : Nat) : Instr → Program
  | .halt => [.halt, .halt]
  | .jump target => [.jump (location target), .halt]
  | .jzero _ target => [.jzero 11 (location target), .jump (location (pc + 1))]
  | .jeof target => [.jeof (location target), .jump (location (pc + 1))]
  | _ => [.jump (location (pc + 1)), .halt]

def block (pc : Nat) (i : Instr) : Program :=
  paddedBody i ++ branch pc i

def blocks (pc : Nat) : Program → Program
  | [] => []
  | i :: rest => block pc i ++ blocks (pc + 1) rest

def compile (p : Program) : Program := initializationCode ++ blocks 0 p

@[simp] theorem branch_length (pc : Nat) (i : Instr) : (branch pc i).length = 2 := by
  cases i <;> rfl

@[simp] theorem block_length (pc : Nat) (i : Instr) : (block pc i).length = 18 := by
  simp [block]

@[simp] theorem blocks_length (pc : Nat) (p : Program) :
    (blocks pc p).length = 18 * p.length := by
  induction p generalizing pc with
  | nil => rfl
  | cons i rest ih => simp only [blocks, List.length_append, block_length, ih,
      List.length_cons]; omega

@[simp] theorem compile_length (p : Program) : (compile p).length = location p.length := by
  simp [compile, initializationCode, location]
  omega

theorem blocks_get (p : Program) (base pc offset : Nat) (hoff : offset < 18) :
    (blocks base p)[18 * pc + offset]? =
      p[pc]?.bind (fun i => (block (base + pc) i)[offset]?) := by
  induction p generalizing base pc with
  | nil => simp [blocks]
  | cons i rest ih =>
    cases pc with
    | zero => simp [blocks, List.getElem?_append, hoff]
    | succ pc =>
      have hlarge : ¬18 * (pc + 1) + offset < 18 := by omega
      simp only [blocks, List.getElem?_append, block_length, hlarge, ↓reduceIte,
        List.getElem?_cons_succ]
      rw [show 18 * (pc + 1) + offset - 18 = 18 * pc + offset by omega, ih]
      simp [Nat.add_comm, Nat.add_left_comm]

theorem compile_get (p : Program) (pc offset : Nat) (hoff : offset < 18) :
    (compile p)[location pc + offset]? =
      p[pc]?.bind (fun i => (block pc i)[offset]?) := by
  have hlarge : ¬location pc + offset < initializationCode.length := by simp [location, initializationCode]; omega
  simp only [compile, List.getElem?_append, hlarge, ↓reduceIte]
  have hsub : location pc + offset - initializationCode.length = 18 * pc + offset := by
    simp [location, initializationCode]; omega
  rw [hsub, blocks_get p 0 pc offset hoff, Nat.zero_add]

theorem compile_get_paddedBody (p : Program) (pc : Nat) (i : Instr)
    (hfetch : p[pc]? = some i) (offset : Nat) (hoff : offset < 16) :
    (compile p)[location pc + offset]? = (paddedBody i)[offset]? := by
  rw [compile_get p pc offset (by omega), hfetch]
  simp [block, List.getElem?_append, hoff]

theorem compile_get_branch (p : Program) (pc : Nat) (i : Instr)
    (hfetch : p[pc]? = some i) (offset : Nat) (hoff : offset < 2) :
    (compile p)[location pc + 16 + offset]? = (branch pc i)[offset]? := by
  rw [show location pc + 16 + offset = location pc + (16 + offset) by omega,
    compile_get p pc (16 + offset) (by omega), hfetch]
  simp [block, List.getElem?_append, hoff]

/-- Masking a physical arithmetic result gives the exact virtual result. -/
theorem mask_result (v value : Nat) :
    Nat.land (value % 2 ^ (v + 1)) (2 ^ v - 1) = value % 2 ^ v := by
  change ((value % 2 ^ (v + 1)) &&& (2 ^ v - 1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, mod_physical_virtual]

theorem half_all_ones (v : Nat) : (2 ^ (v + 1) - 1) / 2 = 2 ^ v - 1 := by
  have := Nat.two_pow_pos v
  rw [Nat.pow_succ]
  omega

end Lax759944Proofs.TapeRamVirtualCompiler
end

section
-- Lax759944Proofs.TapeRamVirtualMacros
namespace Lax759944Proofs.TapeRamVirtualMacros

open Lax808846.Ram TapeRamVirtualMemory TapeRamVirtualCompiler

/-- Execute a straight-line instruction sequence. The later fetch lemma
connects this fold to `Ram.run` inside the containing compiled program. -/
def execute (w : Nat) : Program → State → Option State
  | [], s => some s
  | i :: rest, s => (i.effect w s).bind (execute w rest)

theorem execute_append (w : Nat) (first second : Program) (s : State) :
    execute w (first ++ second) s =
      (execute w first s).bind (execute w second) := by
  induction first generalizing s with
  | nil => rfl
  | cons i first ih => simp [execute, ih, Option.bind_assoc]

/-- Straight-line instructions may halt (notably on exhausted input), but
cannot move the counter anywhere other than its successor when they run. -/
def StraightLine : Instr → Prop
  | .jump _ | .jzero _ _ | .jeof _ => False
  | _ => True

theorem straightLine_effect_pc (i : Instr) (hlinear : StraightLine i)
    (w : Nat) (s next : State) (heffect : i.effect w s = some next) :
    next.pc = s.pc + 1 := by
  cases i <;> simp only [StraightLine] at hlinear
  all_goals try contradiction
  all_goals simp only [Instr.effect] at heffect
  all_goals try { cases heffect; rfl }
  case read a =>
    cases hi : s.inp.head? with
    | none => rw [hi] at heffect; cases heffect
    | some value => rw [hi] at heffect; cases heffect; rfl

/-- The straight-line proof fold is precisely the real RAM run when the
instructions occur at the current program position. This includes failure
from a halt instruction or exhausted read, rather than assuming success. -/
theorem run_eq_execute (w : Nat) (p code : Program) (s : State)
    (hlinear : ∀ i ∈ code, StraightLine i)
    (hfetch : ∀ k, k < code.length → p[s.pc + k]? = code[k]?) :
    run w p code.length s = execute w code s := by
  induction code generalizing s with
  | nil => rfl
  | cons i code ih =>
    have hfirst : p[s.pc]? = some i := by simpa using hfetch 0 (by simp)
    simp only [List.length_cons, run, step, hfirst, Option.bind_some, execute]
    cases heffect : i.effect w s with
    | none => rfl
    | some next =>
      simp only [Option.bind_some]
      have hpc := straightLine_effect_pc i (hlinear i (by simp)) w s next heffect
      apply ih next
      · intro j hj
        exact hlinear j (by simp [hj])
      · intro k hk
        have := hfetch (k + 1) (by simp; omega)
        simpa [hpc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

theorem run_add (w : Nat) (p : Program) (first second : Nat) (s : State) :
    run w p (first + second) s = (run w p first s).bind (run w p second) := by
  induction first generalizing s with
  | zero => simp [run]
  | succ first ih =>
      simp only [Nat.succ_add, run]
      cases hstep : step w p s with
      | none => rfl
      | some next =>
          simp only [Option.bind_some]
          exact ih next

def put (scratch : Nat → Nat) (index value : Nat) : Nat → Nat :=
  fun a => if a = index then value else scratch a

@[simp] theorem put_same (scratch : Nat → Nat) (index value : Nat) :
    put scratch index value index = value := by simp [put]

@[simp] theorem put_other (scratch : Nat → Nat) (index value a : Nat) (h : a ≠ index) :
    put scratch index value a = scratch a := by simp [put, h]

@[simp] theorem put_overwrite (scratch : Nat → Nat) (index first second : Nat) :
    put (put scratch index first) index second = put scratch index second := by
  funext a
  by_cases ha : a = index <;> simp [put, ha]

/-- The immutable original input and the unread sequential suffix are distinct. -/
def state (original : List Nat) (pc : Nat) (memory scratch : Nat → Nat) (input output : List Nat) : State :=
  ⟨pc, merge memory scratch, original, input, output⟩

variable {original : List Nat}

def Normalized (v : Nat) (memory : Nat → Nat) : Prop :=
  ∀ address, memory address < 2 ^ v

def CompilerScratch (v : Nat) (scratch : Nat → Nat) : Prop :=
  scratch 0 = 2 ^ v - 1 ∧ scratch 1 = 2

def ScratchPreservedFrom (threshold : Nat) (before after : Nat → Nat) : Prop :=
  ∀ index, threshold ≤ index → after index = before index

theorem scratchPreservedFrom_refl (threshold : Nat) (scratch : Nat → Nat) :
    ScratchPreservedFrom threshold scratch scratch := by
  intro index hindex
  rfl

theorem ScratchPreservedFrom.trans {threshold : Nat} {first second third : Nat → Nat}
    (hfirst : ScratchPreservedFrom threshold first second)
    (hsecond : ScratchPreservedFrom threshold second third) :
    ScratchPreservedFrom threshold first third := by
  intro index hindex
  rw [hsecond index hindex, hfirst index hindex]

theorem scratchPreservedFrom_put (threshold : Nat) (scratch : Nat → Nat)
    (index value : Nat) (hindex : index < threshold) :
    ScratchPreservedFrom threshold scratch (put scratch index value) := by
  intro other hother
  simp [put]
  omega

theorem normalized_setCell (v : Nat) (memory : Nat → Nat)
    (h : Normalized v memory) (address value : Nat) :
    Normalized v (setCell v memory address value) := by
  intro a
  simp only [setCell]
  split
  · exact Nat.mod_lt _ (Nat.two_pow_pos v)
  · exact h a

theorem compilerScratch_put (v : Nat) (scratch : Nat → Nat)
    (h : CompilerScratch v scratch) (index value : Nat) (hindex : 2 ≤ index) :
    CompilerScratch v (put scratch index value) := by
  rcases h with ⟨hmask, htwo⟩
  constructor <;> simp [put, hmask, htwo] <;> omega

theorem set_odd (v : Nat) (memory scratch : Nat → Nat) (address value : Nat)
    (hodd : address % 2 = 1) (hbound : address < 2 ^ (v + 1)) :
    setCell (v + 1) (merge memory scratch) address value =
      merge memory (put scratch (address / 2) (value % 2 ^ (v + 1))) := by
  have hindex : address / 2 < 2 ^ v := by rw [Nat.pow_succ] at hbound; omega
  have heq : 2 * (address / 2) + 1 = address := by omega
  simpa only [Nat.mod_eq_of_lt hindex, heq, put] using!
    set_scratch v memory scratch (address / 2) value

theorem setRegister_execute (v pc target value : Nat)
    (memory scratch : Nat → Nat) (input output : List Nat)
    (htarget : 2 * target + 1 < 2 ^ (v + 1)) :
    execute (v + 1) [.set (2 * target + 1) value]
      (state original pc memory scratch input output) =
      some (state original (pc + 1) memory
        (put scratch target (value % 2 ^ (v + 1))) input output) := by
  have hmod := Nat.mod_eq_of_lt htarget
  have hset := set_odd v memory scratch (2 * target + 1) value (by omega) htarget
  simp only [execute, state, Instr.effect, hmod, hset, Option.bind_some]
  simpa [Nat.add_div, Nat.mul_div_right]

theorem readRegister_execute (v pc target value : Nat) (rest : List Nat)
    (memory scratch : Nat → Nat) (output : List Nat)
    (htarget : 2 * target + 1 < 2 ^ (v + 1)) :
    execute (v + 1) [.read (2 * target + 1)]
      (state original pc memory scratch (value :: rest) output) =
      some (state original (pc + 1) memory
        (put scratch target (value % 2 ^ (v + 1))) rest output) := by
  have hmod := Nat.mod_eq_of_lt htarget
  have hset := set_odd v memory scratch (2 * target + 1) value (by omega) htarget
  simp only [execute, state, Instr.effect, List.head?_cons, Option.map_some,
    List.tail_cons, hmod, hset, Option.bind_some]
  simpa [Nat.add_div, Nat.mul_div_right]

theorem registerValue (memory scratch : Nat → Nat) (target : Nat) :
    merge memory scratch (2 * target + 1) = scratch target := by
  exact merge_odd _ _ _

inductive BinaryKind
  | add | sub | mul | div | and | shiftl

def BinaryKind.instruction (kind : BinaryKind) (target left right : Nat) : Instr :=
  match kind with
  | .add => .add target left right
  | .sub => .sub target left right
  | .mul => .mul target left right
  | .div => .div target left right
  | .and => .and target left right
  | .shiftl => .shiftl target left right

def BinaryKind.value (kind : BinaryKind) (left right : Nat) : Nat :=
  match kind with
  | .add => left + right
  | .sub => left - right
  | .mul => left * right
  | .div => left / right
  | .and => Nat.land left right
  | .shiftl => left * 2 ^ right

theorem binaryRegister_execute (kind : BinaryKind) (v pc target left right : Nat)
    (memory scratch : Nat → Nat) (input output : List Nat)
    (htarget : 2 * target + 1 < 2 ^ (v + 1))
    (hleft : 2 * left + 1 < 2 ^ (v + 1))
    (hright : 2 * right + 1 < 2 ^ (v + 1)) :
    execute (v + 1) [kind.instruction (2 * target + 1) (2 * left + 1) (2 * right + 1)]
      (state original pc memory scratch input output) =
      some (state original (pc + 1) memory
        (put scratch target (kind.value (scratch left) (scratch right) % 2 ^ (v + 1)))
        input output) := by
  have ht := Nat.mod_eq_of_lt htarget
  have hl := Nat.mod_eq_of_lt hleft
  have hr := Nat.mod_eq_of_lt hright
  have hset := set_odd v memory scratch (2 * target + 1)
    (kind.value (scratch left) (scratch right)) (by omega) htarget
  cases kind <;> simp only [execute, BinaryKind.instruction, BinaryKind.value,
    state, Instr.effect, ht, hl, hr, merge_odd, Option.bind_some]
  all_goals simpa [BinaryKind.value, Nat.add_div, Nat.mul_div_right] using hset

theorem body_straightLine (i : Instr) : ∀ j ∈ body i, StraightLine j := by
  cases i <;> simp [body, readCell, writeCell, StraightLine]

/-- Padding changes only the temporary address register. In particular it
preserves the branch-test register used by the translated `jzero`. -/
theorem padding_execute (v count pc : Nat) (memory scratch : Nat → Nat)
    (input output : List Nat) (hcapacity : 16 ≤ 2 ^ (v + 1))
    (hscratch : CompilerScratch v scratch) :
    ∃ nextScratch,
      CompilerScratch v nextScratch ∧ nextScratch 5 = scratch 5 ∧
      ScratchPreservedFrom 6 scratch nextScratch ∧
      execute (v + 1) (List.replicate count (.set 5 0))
        (state original pc memory scratch input output) =
        some (state original (pc + count) memory nextScratch input output) := by
  induction count generalizing pc scratch with
  | zero =>
      exact ⟨scratch, hscratch, rfl, scratchPreservedFrom_refl 6 scratch,
        by simp [execute]⟩
  | succ count ih =>
      let afterSet := put scratch 2 0
      have hsAfter : CompilerScratch v afterSet :=
        compilerScratch_put v scratch hscratch 2 0 (by omega)
      rcases ih (pc := pc + 1) (scratch := afterSet) hsAfter with
        ⟨nextScratch, hsNext, hfive, hhigh, hexecute⟩
      refine ⟨nextScratch, hsNext, ?_, ?_, ?_⟩
      · rw [hfive]
        simp [afterSet]
      · exact (scratchPreservedFrom_put 6 scratch 2 0 (by omega)).trans hhigh
      · rw [List.replicate_succ]
        change execute (v + 1)
          ([Instr.set 5 0] ++ List.replicate count (Instr.set 5 0))
          (state original pc memory scratch input output) = _
        rw [execute_append,
          setRegister_execute v pc 2 0 memory scratch input output (by omega)]
        simp only [Nat.zero_mod, Option.bind_some]
        change execute (v + 1) (List.replicate count (Instr.set 5 0))
          (state original (pc + 1) memory afterSet input output) = _
        rw [hexecute]
        congr 2
        omega

/-- Uniform initialization of the compiler constants preserves all virtual
memory and all adapter scratch except the two designated constant slots. -/
theorem initializationCode_execute (v pc : Nat) (memory scratch : Nat → Nat)
    (input output : List Nat) (hcapacity : 16 ≤ 2 ^ (v + 1)) :
    execute (v + 1) initializationCode (state original pc memory scratch input output) =
      some (state original (pc + 4) memory (put (put scratch 1 2) 0 (2 ^ v - 1)) input output) := by
  have h1 : 1 % 2 ^ (v + 1) = 1 := Nat.mod_eq_of_lt (by omega)
  have h2 : 2 % 2 ^ (v + 1) = 2 := Nat.mod_eq_of_lt (by omega)
  have h3 : 3 % 2 ^ (v + 1) = 3 := Nat.mod_eq_of_lt (by omega)
  have hset1 (sc : Nat → Nat) (value : Nat) :
      setCell (v + 1) (merge memory sc) 1 value =
        merge memory (put sc 0 (value % 2 ^ (v + 1))) :=
    set_odd v memory sc 1 value (by decide) (by omega)
  have hset3 (sc : Nat → Nat) (value : Nat) :
      setCell (v + 1) (merge memory sc) 3 value =
        merge memory (put sc 1 (value % 2 ^ (v + 1))) :=
    set_odd v memory sc 3 value (by decide) (by omega)
  have hread1 (sc : Nat → Nat) : merge memory sc 1 = sc 0 := by simp [merge]
  have hread3 (sc : Nat → Nat) : merge memory sc 3 = sc 1 := by simp [merge]
  have hall : 2 ^ (v + 1) - 1 < 2 ^ (v + 1) := by omega
  have hmask : 2 ^ v - 1 < 2 ^ (v + 1) := by
    have := Nat.two_pow_pos v
    rw [Nat.pow_succ]
    omega
  simp only [execute, initializationCode, state, Instr.effect, Option.bind_some,
    h1, h2, h3, hset1, hset3, hread1, hread3, put_same, put_overwrite,
    Nat.zero_mod, Nat.sub_zero, Nat.mod_eq_of_lt hall]
  simp [put, half_all_ones, Nat.mod_eq_of_lt hmask]
  apply congrArg (merge memory)
  funext index
  by_cases hindex : index = 0 <;> simp [put, hindex]

/-- The real compiled program initializes the virtual mask in four RAM
steps, starting from the standard all-zero machine state. -/
theorem compile_start (v : Nat) (p : Program) (input : List Nat)
    (hcapacity : 16 ≤ 2 ^ (v + 1)) :
    run (v + 1) (compile p) 4 (initState input) =
      some (state input 4 (fun _ => 0) (put (put (fun _ => 0) 1 2) 0 (2 ^ v - 1)) input []) := by
  have hlinear : ∀ i ∈ initializationCode, StraightLine i := by simp [initializationCode, StraightLine]
  have hfetch : ∀ k, k < initializationCode.length →
      (compile p)[(initState input).pc + k]? = initializationCode[k]? := by
    intro k hk
    simp [compile, initState, List.getElem?_append, hk]
  change run (v + 1) (compile p) initializationCode.length (initState input) = _
  rw [run_eq_execute _ _ _ _ hlinear hfetch]
  have hinitial : initState input = state input 0 (fun _ => 0) (fun _ => 0) input [] := by
    simp only [initState, state]
    congr 1
    funext a
    simp [merge]
  rw [hinitial]
  exact initializationCode_execute v 0 _ _ input [] hcapacity

/-- Exact semantics of the four-instruction virtual-cell read macro.
The two compiler constants are preserved provided the chosen target is
neither of their odd cells; the formula itself covers every odd target. -/
theorem readCell_execute (v pc address target : Nat)
    (memory scratch : Nat → Nat) (input output : List Nat)
    (hcapacity : 16 ≤ 2 ^ (v + 1)) (htarget : 2 * target + 1 < 2 ^ (v + 1))
    (hmask : scratch 0 = 2 ^ v - 1) (htwo : scratch 1 = 2)
    (hnormal : ∀ a, memory a < 2 ^ v) :
    execute (v + 1) (readCell (2 * target + 1) address)
      (state original pc memory scratch input output) =
      some (state original (pc + 4) memory
        (put (put scratch 2 (2 * (address % 2 ^ v))) target (memory (address % 2 ^ v)))
        input output) := by
  have h1 : 1 % 2 ^ (v + 1) = 1 := Nat.mod_eq_of_lt (by omega)
  have h3 : 3 % 2 ^ (v + 1) = 3 := Nat.mod_eq_of_lt (by omega)
  have h5 : 5 % 2 ^ (v + 1) = 5 := Nat.mod_eq_of_lt (by omega)
  have hset5 (sc : Nat → Nat) (value : Nat) :
      setCell (v + 1) (merge memory sc) 5 value =
        merge memory (put sc 2 (value % 2 ^ (v + 1))) :=
    set_odd v memory sc 5 value (by decide) (by omega)
  have hsetTarget (sc : Nat → Nat) (value : Nat) :
      setCell (v + 1) (merge memory sc) (2 * target + 1) value =
        merge memory (put sc target (value % 2 ^ (v + 1))) := by
    simpa [Nat.add_div, Nat.mul_div_right] using
      set_odd v memory sc (2 * target + 1) value (by omega) htarget
  have hread1 (sc : Nat → Nat) : merge memory sc 1 = sc 0 := by simp [merge]
  have hread3 (sc : Nat → Nat) : merge memory sc 3 = sc 1 := by simp [merge]
  have hread5 (sc : Nat → Nat) : merge memory sc 5 = sc 2 := by simp [merge]
  have hdouble := Nat.mod_eq_of_lt (even_address_lt v address)
  have hvalue : memory (address % 2 ^ v) < 2 ^ (v + 1) :=
    Nat.lt_of_lt_of_le (hnormal _) (Nat.pow_le_pow_right (by decide) (by omega))
  simp only [execute, readCell, state, Instr.effect, Option.bind_some,
    h1, h3, h5, hset5, hsetTarget, hread1, hread3, hread5, put_same, put_overwrite]
  congr 2
  simp [put, hmask, htwo, mod_physical_virtual,
    Nat.mul_comm (address % 2 ^ v) 2, hdouble, merge_even, Nat.mod_eq_of_lt hvalue]

/-- Exact write-macro semantics: scratch writes stay in odd cells, and
the final even-cell write agrees with virtual truncation of the result. -/
theorem writeCell_execute (v pc address : Nat)
    (memory scratch : Nat → Nat) (input output : List Nat)
    (hcapacity : 16 ≤ 2 ^ (v + 1))
    (hmask : scratch 0 = 2 ^ v - 1) (htwo : scratch 1 = 2) :
    execute (v + 1) (writeCell address) (state original pc memory scratch input output) =
      some (state original (pc + 5) (setCell v memory address (scratch 5))
        (put (put scratch 2 (2 * (address % 2 ^ v))) 5 (scratch 5 % 2 ^ v))
        input output) := by
  have h1 : 1 % 2 ^ (v + 1) = 1 := Nat.mod_eq_of_lt (by omega)
  have h3 : 3 % 2 ^ (v + 1) = 3 := Nat.mod_eq_of_lt (by omega)
  have h5 : 5 % 2 ^ (v + 1) = 5 := Nat.mod_eq_of_lt (by omega)
  have h11 : 11 % 2 ^ (v + 1) = 11 := Nat.mod_eq_of_lt (by omega)
  have hset5 (sc : Nat → Nat) (value : Nat) :
      setCell (v + 1) (merge memory sc) 5 value =
        merge memory (put sc 2 (value % 2 ^ (v + 1))) :=
    set_odd v memory sc 5 value (by decide) (by omega)
  have hset11 (sc : Nat → Nat) (value : Nat) :
      setCell (v + 1) (merge memory sc) 11 value =
        merge memory (put sc 5 (value % 2 ^ (v + 1))) :=
    set_odd v memory sc 11 value (by decide) (by omega)
  have hread1 (sc : Nat → Nat) : merge memory sc 1 = sc 0 := by simp [merge]
  have hread3 (sc : Nat → Nat) : merge memory sc 3 = sc 1 := by simp [merge]
  have hread5 (sc : Nat → Nat) : merge memory sc 5 = sc 2 := by simp [merge]
  have hread11 (sc : Nat → Nat) : merge memory sc 11 = sc 5 := by simp [merge]
  have hdouble := Nat.mod_eq_of_lt (even_address_lt v address)
  have hsmall (value : Nat) : value % 2 ^ v < 2 ^ (v + 1) :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos v))
      (Nat.pow_le_pow_right (by decide) (by omega))
  simp only [execute, writeCell, state, Instr.effect, Option.bind_some,
    h1, h3, h5, h11, hset5, hset11, hread1, hread3, hread5, hread11,
    put_same, put_overwrite]
  simp [put, hmask, htwo, mod_physical_virtual,
    Nat.mul_comm (address % 2 ^ v) 2, hdouble, Nat.mod_eq_of_lt (hsmall _), set_virtual]

end Lax759944Proofs.TapeRamVirtualMacros
end

section
-- Lax759944Proofs.TapeRamVirtualSimulation
namespace Lax759944Proofs.TapeRamVirtualSimulation

open Lax808846.Ram
open TapeRamVirtualMemory TapeRamVirtualCompiler TapeRamVirtualMacros

def Simulates (v : Nat) (source physical : State) : Prop :=
  ∃ scratch,
    CompilerScratch v scratch ∧ Normalized v source.mem ∧
      physical = state source.input (location source.pc) source.mem scratch source.inp source.out

theorem normalized_init (v : Nat) (input : List Nat) :
    Normalized v (initState input).mem := by
  intro address
  exact Nat.two_pow_pos v

theorem normalized_effect {v : Nat} {i : Instr} {source next : State}
    (hnormal : Normalized v source.mem) (heffect : i.effect v source = some next) :
    Normalized v next.mem := by
  cases i <;> simp only [Instr.effect] at heffect
  all_goals try { cases heffect; exact hnormal }
  case halt => cases heffect
  case read address =>
    cases hi : source.inp.head? with
    | none => rw [hi] at heffect; cases heffect
    | some value =>
      rw [hi] at heffect
      cases heffect
      exact normalized_setCell v source.mem hnormal address value
  all_goals
    cases heffect
    exact normalized_setCell v source.mem hnormal _ _

variable {original : List Nat}

theorem body_set (v pc address value : Nat) (memory scratch : Nat → Nat)
    (input output : List Nat) (hcapacity : 16 ≤ 2 ^ (v + 1))
    (hscratch : CompilerScratch v scratch) :
    ∃ nextScratch,
      CompilerScratch v nextScratch ∧
      ScratchPreservedFrom 6 scratch nextScratch ∧
      execute (v + 1) (body (.set address value))
        (state original pc memory scratch input output) =
        some (state original (pc + (body (.set address value)).length)
          (setCell v memory address value) nextScratch input output) := by
  rcases hscratch with ⟨hmask, htwo⟩
  rw [show body (.set address value) = [.set 11 value] ++ writeCell address by rfl,
    execute_append, setRegister_execute v pc 5 value memory scratch input output (by omega)]
  simp only [Option.bind_some]
  rw [writeCell_execute v (pc + 1) address memory
    (put scratch 5 (value % 2 ^ (v + 1))) input output hcapacity]
  · let nextScratch :=
      put (put (put scratch 5 (value % 2 ^ (v + 1))) 2
        (2 * (address % 2 ^ v))) 5 (value % 2 ^ v)
    refine ⟨nextScratch, ?_, ?_, ?_⟩
    · exact compilerScratch_put v _
        (compilerScratch_put v _
          (compilerScratch_put v scratch ⟨hmask, htwo⟩ 5 _ (by omega))
          2 _ (by omega)) 5 _ (by omega)
    · intro index hindex
      have h2 : index ≠ 2 := by omega
      have h5 : index ≠ 5 := by omega
      simp [nextScratch, put, h2, h5]
    simp only [body, List.length_append, List.length_cons, List.length_nil,
      Nat.add_zero, writeCell]
    dsimp [nextScratch]
    have hmemory : setCell v memory address (value % 2 ^ (v + 1)) =
        setCell v memory address value := by
      funext a
      simp [setCell, TapeRamVirtualMemory.mod_physical_virtual]
    simp only [put_same]
    rw [hmemory]
    congr 2
    simp [put, TapeRamVirtualMemory.mod_physical_virtual]
  · simp [put, hmask]
  · simp [put, htwo]

def sourceInstruction (kind : BinaryKind) (target left right : Nat) : Instr :=
  match kind with
  | .add => .add target left right
  | .sub => .sub target left right
  | .mul => .mul target left right
  | .div => .div target left right
  | .and => .and target left right
  | .shiftl => .shiftl target left right

theorem body_sourceInstruction (kind : BinaryKind) (target left right : Nat) :
    body (sourceInstruction kind target left right) =
      readCell 7 left ++ readCell 9 right ++
        [kind.instruction 11 7 9] ++ writeCell target := by
  cases kind <;> rfl

theorem body_binary (kind : BinaryKind) (v pc target left right : Nat)
    (memory scratch : Nat → Nat) (input output : List Nat)
    (hcapacity : 16 ≤ 2 ^ (v + 1)) (hscratch : CompilerScratch v scratch)
    (hnormal : Normalized v memory) :
    ∃ nextScratch,
      CompilerScratch v nextScratch ∧
      ScratchPreservedFrom 6 scratch nextScratch ∧
      execute (v + 1) (body (sourceInstruction kind target left right))
        (state original pc memory scratch input output) =
        some (state original (pc + (body (sourceInstruction kind target left right)).length)
          (setCell v memory target (kind.value (memory (left % 2 ^ v))
            (memory (right % 2 ^ v)))) nextScratch input output) := by
  rcases hscratch with ⟨hmask, htwo⟩
  let sLeft := put (put scratch 2 (2 * (left % 2 ^ v))) 3 (memory (left % 2 ^ v))
  let sRight := put (put sLeft 2 (2 * (right % 2 ^ v))) 4 (memory (right % 2 ^ v))
  let raw := kind.value (memory (left % 2 ^ v)) (memory (right % 2 ^ v))
  let sResult := put sRight 5 (raw % 2 ^ (v + 1))
  let nextScratch := put (put sResult 2 (2 * (target % 2 ^ v))) 5 (raw % 2 ^ v)
  have hsLeft : CompilerScratch v sLeft :=
    compilerScratch_put v _ (compilerScratch_put v scratch ⟨hmask, htwo⟩ 2 _ (by omega)) 3 _ (by omega)
  have hsRight : CompilerScratch v sRight :=
    compilerScratch_put v _ (compilerScratch_put v sLeft hsLeft 2 _ (by omega)) 4 _ (by omega)
  have hsResult : CompilerScratch v sResult := compilerScratch_put v sRight hsRight 5 _ (by omega)
  have hsNext : CompilerScratch v nextScratch :=
    compilerScratch_put v _ (compilerScratch_put v sResult hsResult 2 _ (by omega)) 5 _ (by omega)
  refine ⟨nextScratch, hsNext, ?_, ?_⟩
  · intro index hindex
    have h2 : index ≠ 2 := by omega
    have h3 : index ≠ 3 := by omega
    have h4 : index ≠ 4 := by omega
    have h5 : index ≠ 5 := by omega
    simp [nextScratch, sResult, sRight, sLeft, put, h2, h3, h4, h5]
  rw [body_sourceInstruction, execute_append, execute_append, execute_append]
  rw [readCell_execute v pc left 3 memory scratch input output hcapacity (by omega)
    hmask htwo hnormal]
  simp only [Option.bind_some]
  rw [readCell_execute v (pc + 4) right 4 memory sLeft input output
    hcapacity (by omega) hsLeft.1 hsLeft.2 hnormal]
  simp only [Option.bind_some]
  rw [binaryRegister_execute kind v (pc + 4 + 4) 5 3 4 memory sRight
    input output (by omega) (by omega) (by omega)]
  simp only [Option.bind_some]
  have hsRightLeft : sRight 3 = memory (left % 2 ^ v) := by
    simp [sRight, sLeft, put]
  have hsRightRight : sRight 4 = memory (right % 2 ^ v) := by
    simp [sRight, sLeft, put]
  rw [hsRightLeft, hsRightRight]
  rw [writeCell_execute v (pc + 4 + 4 + 1) target memory sResult input output hcapacity
    hsResult.1 hsResult.2]
  have hmemory : setCell v memory target (raw % 2 ^ (v + 1)) =
      setCell v memory target raw := by
    funext a
    simp [setCell, TapeRamVirtualMemory.mod_physical_virtual]
  simp only [sResult, put_same]
  rw [hmemory]
  dsimp [sLeft, sRight, raw, sResult, nextScratch]
  congr 2 <;> simp [put, TapeRamVirtualMemory.mod_physical_virtual,
    body_sourceInstruction, readCell, writeCell]

theorem body_read (v pc address value : Nat) (rest : List Nat)
    (memory scratch : Nat → Nat) (output : List Nat)
    (hcapacity : 16 ≤ 2 ^ (v + 1)) (hscratch : CompilerScratch v scratch) :
    ∃ nextScratch,
      CompilerScratch v nextScratch ∧
      ScratchPreservedFrom 6 scratch nextScratch ∧
      execute (v + 1) (body (.read address))
        (state original pc memory scratch (value :: rest) output) =
        some (state original (pc + (body (.read address)).length)
          (setCell v memory address value) nextScratch rest output) := by
  rcases hscratch with ⟨hmask, htwo⟩
  let afterRead := put scratch 5 (value % 2 ^ (v + 1))
  let nextScratch := put (put afterRead 2 (2 * (address % 2 ^ v))) 5 (value % 2 ^ v)
  have hsAfter : CompilerScratch v afterRead :=
    compilerScratch_put v scratch ⟨hmask, htwo⟩ 5 _ (by omega)
  have hsNext : CompilerScratch v nextScratch := compilerScratch_put v _
    (compilerScratch_put v afterRead hsAfter 2 _ (by omega)) 5 _ (by omega)
  refine ⟨nextScratch, hsNext, ?_, ?_⟩
  · intro index hindex
    have h2 : index ≠ 2 := by omega
    have h5 : index ≠ 5 := by omega
    simp [nextScratch, afterRead, put, h2, h5]
  rw [show body (.read address) = [.read 11] ++ writeCell address by rfl,
    execute_append]
  have h11 : 11 % 2 ^ (v + 1) = 11 := Nat.mod_eq_of_lt (by omega)
  have hset11 := set_odd v memory scratch 11 value (by decide) (by omega)
  simp only [execute, Instr.effect, state, List.head?_cons, List.tail_cons,
    Option.map_some, Option.bind_some, h11, hset11]
  change execute (v + 1) (writeCell address)
    (state original (pc + 1) memory afterRead rest output) = _
  rw [writeCell_execute v (pc + 1) address memory afterRead rest output hcapacity
    hsAfter.1 hsAfter.2]
  simp only [afterRead, put_same]
  have hmemory : setCell v memory address (value % 2 ^ (v + 1)) =
      setCell v memory address value := by
    funext a
    simp [setCell, TapeRamVirtualMemory.mod_physical_virtual]
  rw [hmemory]
  dsimp [afterRead, nextScratch]
  congr 2 <;> simp [TapeRamVirtualMemory.mod_physical_virtual, writeCell]

theorem body_write (v pc address : Nat) (memory scratch : Nat → Nat)
    (input output : List Nat) (hcapacity : 16 ≤ 2 ^ (v + 1))
    (hscratch : CompilerScratch v scratch) (hnormal : Normalized v memory) :
    ∃ nextScratch,
      CompilerScratch v nextScratch ∧
      ScratchPreservedFrom 6 scratch nextScratch ∧
      execute (v + 1) (body (.write address))
        (state original pc memory scratch input output) =
        some (state original (pc + (body (.write address)).length) memory nextScratch input
          (output ++ [memory (address % 2 ^ v)])) := by
  rcases hscratch with ⟨hmask, htwo⟩
  let nextScratch := put (put scratch 2 (2 * (address % 2 ^ v))) 5
    (memory (address % 2 ^ v))
  have hsNext : CompilerScratch v nextScratch := compilerScratch_put v _
    (compilerScratch_put v scratch ⟨hmask, htwo⟩ 2 _ (by omega)) 5 _ (by omega)
  refine ⟨nextScratch, hsNext, ?_, ?_⟩
  · intro index hindex
    have h2 : index ≠ 2 := by omega
    have h5 : index ≠ 5 := by omega
    simp [nextScratch, put, h2, h5]
  rw [show body (.write address) = readCell 11 address ++ [.write 11] by rfl,
    execute_append, readCell_execute v pc address 5 memory scratch input output
      hcapacity (by omega) hmask htwo hnormal]
  simp only [Option.bind_some, execute, Instr.effect, state]
  have h11 : 11 % 2 ^ (v + 1) = 11 := Nat.mod_eq_of_lt (by omega)
  have hvalue : memory (address % 2 ^ v) < 2 ^ (v + 1) :=
    Nat.lt_of_lt_of_le (hnormal _) (Nat.pow_le_pow_right (by decide) (by omega))
  simp [h11, nextScratch, merge, put, Nat.mod_eq_of_lt hvalue, readCell]

theorem body_jzero (v pc address target : Nat) (memory scratch : Nat → Nat)
    (input output : List Nat) (hcapacity : 16 ≤ 2 ^ (v + 1))
    (hscratch : CompilerScratch v scratch) (hnormal : Normalized v memory) :
    ∃ nextScratch,
      CompilerScratch v nextScratch ∧
      ScratchPreservedFrom 6 scratch nextScratch ∧
      execute (v + 1) (body (.jzero address target))
        (state original pc memory scratch input output) =
        some (state original (pc + (body (.jzero address target)).length) memory nextScratch
          input output) ∧ nextScratch 5 = memory (address % 2 ^ v) := by
  rcases hscratch with ⟨hmask, htwo⟩
  let nextScratch := put (put scratch 2 (2 * (address % 2 ^ v))) 5
    (memory (address % 2 ^ v))
  refine ⟨nextScratch,
    compilerScratch_put v _ (compilerScratch_put v scratch ⟨hmask, htwo⟩ 2 _ (by omega))
      5 _ (by omega), ?_, ?_, by simp [nextScratch]⟩
  · intro index hindex
    have h2 : index ≠ 2 := by omega
    have h5 : index ≠ 5 := by omega
    simp [nextScratch, put, h2, h5]
  simpa [body, readCell] using
    readCell_execute v pc address 5 memory scratch input output hcapacity (by omega)
      hmask htwo hnormal

theorem body_not (v pc target source : Nat) (memory scratch : Nat → Nat)
    (input output : List Nat) (hcapacity : 16 ≤ 2 ^ (v + 1))
    (hscratch : CompilerScratch v scratch) (hnormal : Normalized v memory) :
    ∃ nextScratch,
      CompilerScratch v nextScratch ∧
      ScratchPreservedFrom 6 scratch nextScratch ∧
      execute (v + 1) (body (.not target source))
        (state original pc memory scratch input output) =
        some (state original (pc + (body (.not target source)).length)
          (setCell v memory target (2 ^ v - 1 - memory (source % 2 ^ v)))
          nextScratch input output) := by
  rcases hscratch with ⟨hmask, htwo⟩
  let afterRead := put (put scratch 2 (2 * (source % 2 ^ v))) 3
    (memory (source % 2 ^ v))
  let complement := 2 ^ v - 1 - memory (source % 2 ^ v)
  let afterSub := put afterRead 5 complement
  let nextScratch := put (put afterSub 2 (2 * (target % 2 ^ v))) 5 complement
  have hsRead : CompilerScratch v afterRead := compilerScratch_put v _
    (compilerScratch_put v scratch ⟨hmask, htwo⟩ 2 _ (by omega)) 3 _ (by omega)
  have hsSub : CompilerScratch v afterSub := compilerScratch_put v afterRead hsRead 5 _ (by omega)
  have hsNext : CompilerScratch v nextScratch := compilerScratch_put v _
    (compilerScratch_put v afterSub hsSub 2 _ (by omega)) 5 _ (by omega)
  refine ⟨nextScratch, hsNext, ?_, ?_⟩
  · intro index hindex
    have h2 : index ≠ 2 := by omega
    have h3 : index ≠ 3 := by omega
    have h5 : index ≠ 5 := by omega
    simp [nextScratch, afterSub, afterRead, put, h2, h3, h5]
  rw [show body (.not target source) =
      readCell 7 source ++ [.sub 11 1 7] ++ writeCell target by rfl,
    execute_append, execute_append,
    readCell_execute v pc source 3 memory scratch input output hcapacity (by omega)
      hmask htwo hnormal]
  simp only [Option.bind_some]
  change (execute (v + 1) [.sub 11 1 7]
    (state original (pc + 4) memory afterRead input output)).bind
      (execute (v + 1) (writeCell target)) = _
  have hvalue : complement < 2 ^ (v + 1) := by
    have := Nat.two_pow_pos v
    rw [Nat.pow_succ]
    omega
  have hsubexec : execute (v + 1) [.sub 11 1 7]
      (state original (pc + 4) memory afterRead input output) =
      some (state original (pc + 4 + 1) memory
        (put afterRead 5 ((afterRead 0 - afterRead 3) % 2 ^ (v + 1))) input output) := by
    simpa [BinaryKind.instruction, BinaryKind.value] using
      binaryRegister_execute .sub v (pc + 4) 5 0 3 memory afterRead input output
        (by omega) (by omega) (by omega)
  rw [hsubexec]
  simp only [Option.bind_some]
  have hzero : afterRead 0 = 2 ^ v - 1 := hsRead.1
  have hthree : afterRead 3 = memory (source % 2 ^ v) := by simp [afterRead]
  rw [hzero, hthree, Nat.mod_eq_of_lt hvalue]
  change execute (v + 1) (writeCell target)
    (state original (pc + 4 + 1) memory afterSub input output) = _
  rw [writeCell_execute v (pc + 4 + 1) target memory afterSub input output hcapacity
    hsSub.1 hsSub.2]
  simp only [afterSub, put_same]
  have hvirtual : complement < 2 ^ v := by
    have := Nat.two_pow_pos v
    omega
  dsimp [afterRead, complement, afterSub, nextScratch]
  congr 2
  rw [Nat.mod_eq_of_lt hvirtual]

theorem body_load (v pc target addressCell : Nat) (memory scratch : Nat → Nat)
    (input output : List Nat) (hcapacity : 16 ≤ 2 ^ (v + 1))
    (hscratch : CompilerScratch v scratch) (hnormal : Normalized v memory) :
    ∃ nextScratch,
      CompilerScratch v nextScratch ∧
      ScratchPreservedFrom 6 scratch nextScratch ∧
      execute (v + 1) (body (.load target addressCell))
        (state original pc memory scratch input output) =
        some (state original (pc + (body (.load target addressCell)).length)
          (setCell v memory target (memory (memory (addressCell % 2 ^ v))))
          nextScratch input output) := by
  rcases hscratch with ⟨hmask, htwo⟩
  let pointer := memory (addressCell % 2 ^ v)
  let afterRead := put (put scratch 2 (2 * (addressCell % 2 ^ v))) 3 pointer
  let afterDouble := put afterRead 2 (2 * pointer)
  let afterLoad := put afterDouble 5 (memory pointer)
  let nextScratch := put (put afterLoad 2 (2 * (target % 2 ^ v))) 5
    (memory pointer)
  have hpointer : pointer < 2 ^ v := hnormal _
  have hdouble : 2 * pointer < 2 ^ (v + 1) := by
    rw [Nat.pow_succ]
    omega
  have hloaded : memory pointer < 2 ^ (v + 1) :=
    Nat.lt_of_lt_of_le (hnormal pointer)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hsRead : CompilerScratch v afterRead := compilerScratch_put v _
    (compilerScratch_put v scratch ⟨hmask, htwo⟩ 2 _ (by omega)) 3 _ (by omega)
  have hsDouble : CompilerScratch v afterDouble :=
    compilerScratch_put v afterRead hsRead 2 _ (by omega)
  have hsLoad : CompilerScratch v afterLoad :=
    compilerScratch_put v afterDouble hsDouble 5 _ (by omega)
  have hsNext : CompilerScratch v nextScratch := compilerScratch_put v _
    (compilerScratch_put v afterLoad hsLoad 2 _ (by omega)) 5 _ (by omega)
  refine ⟨nextScratch, hsNext, ?_, ?_⟩
  · intro index hindex
    have h2 : index ≠ 2 := by omega
    have h3 : index ≠ 3 := by omega
    have h5 : index ≠ 5 := by omega
    simp [nextScratch, afterLoad, afterDouble, afterRead, put, h2, h3, h5]
  rw [show body (.load target addressCell) =
      readCell 7 addressCell ++ [.mul 5 7 3] ++ [.load 11 5] ++
        writeCell target by rfl,
    execute_append, execute_append, execute_append,
    readCell_execute v pc addressCell 3 memory scratch input output hcapacity
      (by omega) hmask htwo hnormal]
  simp only [Option.bind_some]
  have hmul : execute (v + 1) [.mul 5 7 3]
      (state original (pc + 4) memory afterRead input output) =
      some (state original (pc + 4 + 1) memory afterDouble input output) := by
    rw [show [.mul 5 7 3] =
        [BinaryKind.instruction .mul (2 * 2 + 1) (2 * 3 + 1) (2 * 1 + 1)] by
          rfl,
      binaryRegister_execute .mul v (pc + 4) 2 3 1 memory afterRead input output
      (by omega) (by omega) (by omega)]
    change some (state original (pc + 4 + 1) memory
      (put afterRead 2 (afterRead 3 * afterRead 1 % 2 ^ (v + 1))) input output) =
      some (state original (pc + 4 + 1) memory afterDouble input output)
    have hthree : afterRead 3 = pointer := by simp [afterRead]
    rw [hthree, hsRead.2, Nat.mul_comm, Nat.mod_eq_of_lt hdouble]
  rw [hmul]
  simp only [Option.bind_some]
  have hload : execute (v + 1) [.load 11 5]
      (state original (pc + 4 + 1) memory afterDouble input output) =
      some (state original (pc + 4 + 1 + 1) memory afterLoad input output) := by
    have h5 : 5 % 2 ^ (v + 1) = 5 := Nat.mod_eq_of_lt (by omega)
    have h11 : 11 % 2 ^ (v + 1) = 11 := Nat.mod_eq_of_lt (by omega)
    have hset11 := set_odd v memory afterDouble 11 (memory pointer)
      (by decide) (by omega)
    have haddress : merge memory afterDouble 5 = 2 * pointer := by
      simpa [afterDouble] using merge_odd memory afterDouble 2
    have hread : merge memory afterDouble (2 * pointer) = memory pointer :=
      merge_even memory afterDouble pointer
    have hset : setCell (v + 1) (merge memory afterDouble) 11 (memory pointer) =
        merge memory (put afterDouble 5 (memory pointer)) := by
      simpa [Nat.mod_eq_of_lt hloaded, Nat.add_div, Nat.mul_div_right] using hset11
    simp only [execute, Instr.effect, state, h5, haddress,
      Nat.mod_eq_of_lt hdouble, hread, hset, Option.bind_some]
    rfl
  rw [hload]
  simp only [Option.bind_some]
  rw [writeCell_execute v (pc + 4 + 1 + 1) target memory afterLoad input output
    hcapacity hsLoad.1 hsLoad.2]
  have hmemory : setCell v memory target (memory pointer) =
      setCell v memory target (memory (memory (addressCell % 2 ^ v))) := by
    rfl
  rw [hmemory]
  congr 2
  change put (put afterLoad 2 (2 * (target % 2 ^ v))) 5
      (afterLoad 5 % 2 ^ v) = nextScratch
  rw [show afterLoad 5 = memory pointer by simp [afterLoad],
    Nat.mod_eq_of_lt (hnormal pointer)]

theorem body_store (v pc addressCell valueCell : Nat) (memory scratch : Nat → Nat)
    (input output : List Nat) (hcapacity : 16 ≤ 2 ^ (v + 1))
    (hscratch : CompilerScratch v scratch) (hnormal : Normalized v memory) :
    ∃ nextScratch,
      CompilerScratch v nextScratch ∧
      ScratchPreservedFrom 6 scratch nextScratch ∧
      execute (v + 1) (body (.store addressCell valueCell))
        (state original pc memory scratch input output) =
        some (state original (pc + (body (.store addressCell valueCell)).length)
          (setCell v memory (memory (addressCell % 2 ^ v))
            (memory (valueCell % 2 ^ v))) nextScratch input output) := by
  rcases hscratch with ⟨hmask, htwo⟩
  let pointer := memory (addressCell % 2 ^ v)
  let value := memory (valueCell % 2 ^ v)
  let afterPointer := put (put scratch 2 (2 * (addressCell % 2 ^ v))) 3 pointer
  let afterValue := put (put afterPointer 2 (2 * (valueCell % 2 ^ v))) 5 value
  let afterDouble := put afterValue 2 (2 * pointer)
  let nextScratch := put afterDouble 5 value
  have hpointer : pointer < 2 ^ v := hnormal _
  have hvalue : value < 2 ^ v := hnormal _
  have hdouble : 2 * pointer < 2 ^ (v + 1) := by
    rw [Nat.pow_succ]
    omega
  have hsPointer : CompilerScratch v afterPointer := compilerScratch_put v _
    (compilerScratch_put v scratch ⟨hmask, htwo⟩ 2 _ (by omega)) 3 _ (by omega)
  have hsValue : CompilerScratch v afterValue := compilerScratch_put v _
    (compilerScratch_put v afterPointer hsPointer 2 _ (by omega)) 5 _ (by omega)
  have hsDouble : CompilerScratch v afterDouble :=
    compilerScratch_put v afterValue hsValue 2 _ (by omega)
  have hsNext : CompilerScratch v nextScratch :=
    compilerScratch_put v afterDouble hsDouble 5 _ (by omega)
  refine ⟨nextScratch, hsNext, ?_, ?_⟩
  · intro index hindex
    have h2 : index ≠ 2 := by omega
    have h3 : index ≠ 3 := by omega
    have h5 : index ≠ 5 := by omega
    simp [nextScratch, afterDouble, afterValue, afterPointer, put, h2, h3, h5]
  rw [show body (.store addressCell valueCell) =
      readCell 7 addressCell ++ readCell 11 valueCell ++ [.mul 5 7 3] ++
        [.and 11 11 1] ++ [.store 5 11] by rfl,
    execute_append, execute_append, execute_append, execute_append,
    readCell_execute v pc addressCell 3 memory scratch input output hcapacity
      (by omega) hmask htwo hnormal]
  simp only [Option.bind_some]
  rw [readCell_execute v (pc + 4) valueCell 5 memory afterPointer input output
    hcapacity (by omega) hsPointer.1 hsPointer.2 hnormal]
  simp only [Option.bind_some]
  have hmul : execute (v + 1) [.mul 5 7 3]
      (state original (pc + 4 + 4) memory afterValue input output) =
      some (state original (pc + 4 + 4 + 1) memory afterDouble input output) := by
    rw [show [.mul 5 7 3] =
        [BinaryKind.instruction .mul (2 * 2 + 1) (2 * 3 + 1) (2 * 1 + 1)] by
          rfl,
      binaryRegister_execute .mul v (pc + 4 + 4) 2 3 1 memory afterValue
        input output (by omega) (by omega) (by omega)]
    change some (state original (pc + 4 + 4 + 1) memory
      (put afterValue 2 (afterValue 3 * afterValue 1 % 2 ^ (v + 1))) input output) =
      some (state original (pc + 4 + 4 + 1) memory afterDouble input output)
    have hthree : afterValue 3 = pointer := by simp [afterValue, afterPointer]
    rw [hthree, hsValue.2, Nat.mul_comm, Nat.mod_eq_of_lt hdouble]
  rw [hmul]
  simp only [Option.bind_some]
  have hand : execute (v + 1) [.and 11 11 1]
      (state original (pc + 4 + 4 + 1) memory afterDouble input output) =
      some (state original (pc + 4 + 4 + 1 + 1) memory nextScratch input output) := by
    rw [show [.and 11 11 1] =
        [BinaryKind.instruction .and (2 * 5 + 1) (2 * 5 + 1) (2 * 0 + 1)] by
          rfl,
      binaryRegister_execute .and v (pc + 4 + 4 + 1) 5 5 0 memory afterDouble
        input output (by omega) (by omega) (by omega)]
    change some (state original (pc + 4 + 4 + 1 + 1) memory
      (put afterDouble 5 (Nat.land (afterDouble 5) (afterDouble 0) % 2 ^ (v + 1)))
        input output) =
      some (state original (pc + 4 + 4 + 1 + 1) memory nextScratch input output)
    have hfive : afterDouble 5 = value := by simp [afterDouble, afterValue]
    have hzero : afterDouble 0 = 2 ^ v - 1 := hsDouble.1
    have hland : Nat.land value (2 ^ v - 1) = value := by
      change (value &&& (2 ^ v - 1)) = value
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hvalue]
    rw [hfive, hzero, hland, Nat.mod_eq_of_lt
        (Nat.lt_of_lt_of_le hvalue (Nat.pow_le_pow_right (by decide) (by omega)))]
  rw [hand]
  simp only [Option.bind_some]
  have hstore : execute (v + 1) [.store 5 11]
      (state original (pc + 4 + 4 + 1 + 1) memory nextScratch input output) =
      some (state original (pc + 4 + 4 + 1 + 1 + 1)
        (setCell v memory pointer value) nextScratch input output) := by
    have h5 : 5 % 2 ^ (v + 1) = 5 := Nat.mod_eq_of_lt (by omega)
    have h11 : 11 % 2 ^ (v + 1) = 11 := Nat.mod_eq_of_lt (by omega)
    have haddress : merge memory nextScratch 5 = 2 * pointer := by
      simpa [nextScratch, afterDouble] using merge_odd memory nextScratch 2
    have hstored : merge memory nextScratch 11 = value := by
      simpa [nextScratch] using merge_odd memory nextScratch 5
    have hset : setCell (v + 1) (merge memory nextScratch) (2 * pointer) value =
        merge (setCell v memory pointer value) nextScratch := by
      simpa [Nat.mod_eq_of_lt hpointer, Nat.mod_eq_of_lt hvalue] using
        set_virtual v memory nextScratch pointer value
    simp only [execute, Instr.effect, state, h5, h11, haddress, hstored, hset,
      Option.bind_some]
  rw [hstore]
  congr 2

/-- Original input length is read independently of the sequential cursor. -/
theorem body_inputLength (v pc address : Nat) (memory scratch : Nat → Nat)
    (input output : List Nat) (hcapacity : 16 ≤ 2 ^ (v + 1))
    (hscratch : CompilerScratch v scratch) :
    ∃ nextScratch,
      CompilerScratch v nextScratch ∧
      ScratchPreservedFrom 6 scratch nextScratch ∧
      execute (v + 1) (body (.inputLength address))
        (state original pc memory scratch input output) =
        some (state original (pc + (body (.inputLength address)).length)
          (setCell v memory address original.length) nextScratch input output) := by
  simpa only [body, List.singleton_append, List.length_cons, execute, Instr.effect, state] using
    (body_set (original := original) v pc address original.length memory scratch
      input output hcapacity hscratch)

/-- Indexed input reads use the virtual word index and retain both input views. -/
theorem body_inputLoad (v pc target addressCell : Nat) (memory scratch : Nat → Nat)
    (input output : List Nat) (hcapacity : 16 ≤ 2 ^ (v + 1))
    (hscratch : CompilerScratch v scratch) (hnormal : Normalized v memory) :
    ∃ nextScratch,
      CompilerScratch v nextScratch ∧
      ScratchPreservedFrom 6 scratch nextScratch ∧
      execute (v + 1) (body (.inputLoad target addressCell))
        (state original pc memory scratch input output) =
        some (state original (pc + (body (.inputLoad target addressCell)).length)
          (setCell v memory target (original[memory (addressCell % 2 ^ v)]?.getD 0))
          nextScratch input output) := by
  let pointer := memory (addressCell % 2 ^ v)
  let afterRead := put (put scratch 2 (2 * (addressCell % 2 ^ v))) 3 pointer
  let value := original[pointer]?.getD 0
  have hsRead : CompilerScratch v afterRead := compilerScratch_put v _
    (compilerScratch_put v scratch hscratch 2 _ (by omega)) 3 _ (by omega)
  have hhigh : ScratchPreservedFrom 6 scratch afterRead := by
    intro index hindex
    simp [afterRead, put, show index ≠ 2 by omega, show index ≠ 3 by omega]
  rcases body_set (original := original) v (pc + 4) target value memory afterRead
      input output hcapacity hsRead with ⟨nextScratch, hsNext, hsHigh, hset⟩
  refine ⟨nextScratch, hsNext, hhigh.trans hsHigh, ?_⟩
  rw [show body (.inputLoad target addressCell) =
      readCell 7 addressCell ++ ([.inputLoad 11 7] ++ writeCell target) by rfl,
    execute_append, readCell_execute v pc addressCell 3 memory scratch input output
      hcapacity (by omega) hscratch.1 hscratch.2 hnormal]
  simp only [Option.bind_some]
  change execute (v + 1) ([.inputLoad 11 7] ++ writeCell target)
      (state original (pc + 4) memory afterRead input output) = _
  have h7 : 7 % 2 ^ (v + 1) = 7 := Nat.mod_eq_of_lt (by omega)
  have hindex : pointer < 2 ^ (v + 1) :=
    (hnormal _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hlookup : merge memory afterRead 7 % 2 ^ (v + 1) = pointer := by
    rw [show merge memory afterRead 7 = afterRead 3 from merge_odd memory afterRead 3,
      show afterRead 3 = pointer by simp [afterRead], Nat.mod_eq_of_lt hindex]
  have htail : execute (v + 1) ([.inputLoad 11 7] ++ writeCell target)
      (state original (pc + 4) memory afterRead input output) =
      execute (v + 1) (body (.set target value))
        (state original (pc + 4) memory afterRead input output) := by
    simp only [body, List.singleton_append, execute, Instr.effect, state, h7, hlookup]
    rfl
  rw [htail, hset]
  congr 2

/-- The only body-to-branch datum is the value tested by `jzero`; every
other translated instruction needs no scratch postcondition beyond the two
compiler constants. -/
def BranchReady (v : Nat) (i : Instr) (source : State)
    (scratch : Nat → Nat) : Prop :=
  match i with
  | .jzero address _ => scratch 5 = source.mem (address % 2 ^ v)
  | _ => True

/-- Uniform straight-line simulation of every source instruction that has a
successor state. Jumps deliberately leave the physical counter at the end of
the empty body; the following branch slots perform the source control flow. -/
theorem body_effect {v physicalPc : Nat} {i : Instr} {source next : State}
    {scratch : Nat → Nat} (hcapacity : 16 ≤ 2 ^ (v + 1))
    (hscratch : CompilerScratch v scratch) (hnormal : Normalized v source.mem)
    (heffect : i.effect v source = some next) :
    ∃ nextScratch,
      CompilerScratch v nextScratch ∧ BranchReady v i source nextScratch ∧
      ScratchPreservedFrom 6 scratch nextScratch ∧
      execute (v + 1) (body i)
        (state source.input physicalPc source.mem scratch source.inp source.out) =
        some (state next.input (physicalPc + (body i).length) next.mem nextScratch
          next.inp next.out) := by
  cases i with
  | set address value =>
      simp only [Instr.effect] at heffect
      cases heffect
      rcases body_set v physicalPc address value source.mem scratch source.inp source.out
        hcapacity hscratch with ⟨nextScratch, hsNext, hhigh, hrun⟩
      exact ⟨nextScratch, hsNext, trivial, hhigh, hrun⟩
  | load target addressCell =>
      simp only [Instr.effect] at heffect
      cases heffect
      let pointer := source.mem (addressCell % 2 ^ v)
      have hpointer : pointer < 2 ^ v := hnormal _
      rcases body_load v physicalPc target addressCell source.mem scratch source.inp
        source.out hcapacity hscratch hnormal with ⟨nextScratch, hsNext, hhigh, hrun⟩
      refine ⟨nextScratch, hsNext, trivial, hhigh, ?_⟩
      simpa [pointer, Nat.mod_eq_of_lt hpointer] using hrun
  | store addressCell valueCell =>
      simp only [Instr.effect] at heffect
      cases heffect
      rcases body_store v physicalPc addressCell valueCell source.mem scratch source.inp
        source.out hcapacity hscratch hnormal with ⟨nextScratch, hsNext, hhigh, hrun⟩
      exact ⟨nextScratch, hsNext, trivial, hhigh, hrun⟩
  | add target left right =>
      simp only [Instr.effect] at heffect
      cases heffect
      rcases body_binary .add v physicalPc target left right source.mem scratch source.inp
        source.out hcapacity hscratch hnormal with ⟨nextScratch, hsNext, hhigh, hrun⟩
      exact ⟨nextScratch, hsNext, trivial, hhigh, hrun⟩
  | sub target left right =>
      simp only [Instr.effect] at heffect
      cases heffect
      rcases body_binary .sub v physicalPc target left right source.mem scratch source.inp
        source.out hcapacity hscratch hnormal with ⟨nextScratch, hsNext, hhigh, hrun⟩
      exact ⟨nextScratch, hsNext, trivial, hhigh, hrun⟩
  | mul target left right =>
      simp only [Instr.effect] at heffect
      cases heffect
      rcases body_binary .mul v physicalPc target left right source.mem scratch source.inp
        source.out hcapacity hscratch hnormal with ⟨nextScratch, hsNext, hhigh, hrun⟩
      exact ⟨nextScratch, hsNext, trivial, hhigh, hrun⟩
  | div target left right =>
      simp only [Instr.effect] at heffect
      cases heffect
      rcases body_binary .div v physicalPc target left right source.mem scratch source.inp
        source.out hcapacity hscratch hnormal with ⟨nextScratch, hsNext, hhigh, hrun⟩
      exact ⟨nextScratch, hsNext, trivial, hhigh, hrun⟩
  | and target left right =>
      simp only [Instr.effect] at heffect
      cases heffect
      rcases body_binary .and v physicalPc target left right source.mem scratch source.inp
        source.out hcapacity hscratch hnormal with ⟨nextScratch, hsNext, hhigh, hrun⟩
      exact ⟨nextScratch, hsNext, trivial, hhigh, hrun⟩
  | shiftl target left right =>
      simp only [Instr.effect] at heffect
      cases heffect
      rcases body_binary .shiftl v physicalPc target left right source.mem scratch source.inp
        source.out hcapacity hscratch hnormal with ⟨nextScratch, hsNext, hhigh, hrun⟩
      exact ⟨nextScratch, hsNext, trivial, hhigh, hrun⟩
  | not target sourceCell =>
      simp only [Instr.effect] at heffect
      cases heffect
      rcases body_not v physicalPc target sourceCell source.mem scratch source.inp source.out
        hcapacity hscratch hnormal with ⟨nextScratch, hsNext, hhigh, hrun⟩
      exact ⟨nextScratch, hsNext, trivial, hhigh, hrun⟩
  | jump target =>
      simp only [Instr.effect] at heffect
      cases heffect
      exact ⟨scratch, hscratch, trivial, scratchPreservedFrom_refl 6 scratch,
        by simp [body, execute]⟩
  | jzero address target =>
      simp only [Instr.effect] at heffect
      cases heffect
      rcases body_jzero v physicalPc address target source.mem scratch source.inp source.out
        hcapacity hscratch hnormal with ⟨nextScratch, hsNext, hhigh, hrun, hready⟩
      exact ⟨nextScratch, hsNext, hready, hhigh, hrun⟩
  | jeof target =>
      simp only [Instr.effect] at heffect
      cases heffect
      exact ⟨scratch, hscratch, trivial, scratchPreservedFrom_refl 6 scratch,
        by simp [body, execute]⟩
  | inputLength address =>
      simp only [Instr.effect] at heffect
      cases heffect
      rcases body_inputLength v physicalPc address source.mem scratch source.inp source.out
        hcapacity hscratch with ⟨nextScratch, hsNext, hhigh, hrun⟩
      exact ⟨nextScratch, hsNext, trivial, hhigh, hrun⟩
  | inputLoad target addressCell =>
      simp only [Instr.effect] at heffect
      cases heffect
      rcases body_inputLoad v physicalPc target addressCell source.mem scratch
        source.inp source.out hcapacity hscratch hnormal with
        ⟨nextScratch, hsNext, hhigh, hrun⟩
      refine ⟨nextScratch, hsNext, trivial, hhigh, ?_⟩
      simpa only [Nat.mod_eq_of_lt (hnormal _)] using hrun
  | halt =>
      simp only [Instr.effect] at heffect
      contradiction
  | read address =>
      simp only [Instr.effect] at heffect
      cases hinput : source.inp with
      | nil => simp [hinput] at heffect
      | cons value rest =>
          simp [hinput] at heffect
          cases heffect
          rcases body_read v physicalPc address value rest source.mem scratch source.out
            hcapacity hscratch with ⟨nextScratch, hsNext, hhigh, hrun⟩
          exact ⟨nextScratch, hsNext, trivial, hhigh, hrun⟩
  | write address =>
      simp only [Instr.effect] at heffect
      cases heffect
      rcases body_write v physicalPc address source.mem scratch source.inp source.out
        hcapacity hscratch hnormal with ⟨nextScratch, hsNext, hhigh, hrun⟩
      refine ⟨nextScratch, hsNext, trivial, hhigh, ?_⟩
      simpa [Nat.mod_eq_of_lt (hnormal _)] using hrun

/-- Completing the fixed body padding preserves the simulated successor and
places the physical counter at branch slot sixteen. -/
theorem paddedBody_effect {v physicalPc : Nat} {i : Instr} {source next : State}
    {scratch : Nat → Nat} (hcapacity : 16 ≤ 2 ^ (v + 1))
    (hscratch : CompilerScratch v scratch) (hnormal : Normalized v source.mem)
    (heffect : i.effect v source = some next) :
    ∃ nextScratch,
      CompilerScratch v nextScratch ∧ BranchReady v i source nextScratch ∧
      ScratchPreservedFrom 6 scratch nextScratch ∧
      execute (v + 1) (paddedBody i)
        (state source.input physicalPc source.mem scratch source.inp source.out) =
        some (state next.input (physicalPc + 16) next.mem nextScratch next.inp next.out) := by
  rcases body_effect (physicalPc := physicalPc) hcapacity hscratch hnormal heffect with
    ⟨bodyScratch, hsBody, hready, hbodyHigh, hbody⟩
  rcases padding_execute v (16 - (body i).length)
      (physicalPc + (body i).length) next.mem bodyScratch next.inp next.out
      hcapacity hsBody with ⟨nextScratch, hsNext, hfive, hpaddingHigh, hpadding⟩
  refine ⟨nextScratch, hsNext, ?_, hbodyHigh.trans hpaddingHigh, ?_⟩
  · cases i <;> simp only [BranchReady] at hready ⊢
    all_goals try trivial
    rw [hfive]
    exact hready
  · rw [paddedBody, execute_append, hbody, Option.bind_some, hpadding]
    congr 2
    have := body_length_le i
    omega

/-- The padded body is a real sixteen-step prefix of the compiled block. -/
theorem run_paddedBody {v : Nat} {program : Program} {i : Instr}
    {source next : State} {scratch : Nat → Nat}
    (hcapacity : 16 ≤ 2 ^ (v + 1)) (hfetch : program[source.pc]? = some i)
    (hscratch : CompilerScratch v scratch) (hnormal : Normalized v source.mem)
    (heffect : i.effect v source = some next) :
    ∃ nextScratch,
      CompilerScratch v nextScratch ∧ BranchReady v i source nextScratch ∧
      ScratchPreservedFrom 6 scratch nextScratch ∧
      run (v + 1) (compile program) 16
        (state source.input (location source.pc) source.mem scratch source.inp source.out) =
        some (state next.input (location source.pc + 16) next.mem nextScratch
          next.inp next.out) := by
  have hlinear : ∀ instruction ∈ paddedBody i, StraightLine instruction := by
    intro instruction hinstruction
    simp only [paddedBody, List.mem_append, List.mem_replicate] at hinstruction
    rcases hinstruction with hinstruction | ⟨_, rfl⟩
    · exact body_straightLine i instruction hinstruction
    · trivial
  have hpaddedFetch : ∀ k, k < (paddedBody i).length →
      (compile program)[(state source.input (location source.pc) source.mem scratch
        source.inp source.out).pc + k]? = (paddedBody i)[k]? := by
    intro k hk
    exact compile_get_paddedBody program source.pc i hfetch k (by simpa using hk)
  rw [show 16 = (paddedBody i).length by simp,
    run_eq_execute (v + 1) (compile program) (paddedBody i)
      (state source.input (location source.pc) source.mem scratch source.inp source.out)
      hlinear hpaddedFetch]
  simpa using (paddedBody_effect (physicalPc := location source.pc)
    hcapacity hscratch hnormal heffect)

/-- The branch suffix performs exactly the source control-flow update. Most
instructions use one physical jump; a nonzero conditional uses its second
slot and therefore takes two steps. -/
theorem run_branch {v : Nat} {program : Program} {i : Instr}
    {source next : State} {scratch : Nat → Nat}
    (hcapacity : 16 ≤ 2 ^ (v + 1)) (hfetch : program[source.pc]? = some i)
    (hready : BranchReady v i source scratch)
    (heffect : i.effect v source = some next) :
    ∃ cost, 1 ≤ cost ∧ cost ≤ 2 ∧
      run (v + 1) (compile program) cost
        (state next.input (location source.pc + 16) next.mem scratch next.inp next.out) =
        some (state next.input (location next.pc) next.mem scratch next.inp next.out) := by
  have hfirst := compile_get_branch program source.pc i hfetch 0 (by omega)
  have hsecond := compile_get_branch program source.pc i hfetch 1 (by omega)
  have h11 : 11 % 2 ^ (v + 1) = 11 := Nat.mod_eq_of_lt (by omega)
  cases i with
  | set address value =>
      simp only [Instr.effect] at heffect
      cases heffect
      refine ⟨1, by omega, by omega, ?_⟩
      simp [run, step, hfirst, branch, Instr.effect, state]
  | load target addressCell =>
      simp only [Instr.effect] at heffect
      cases heffect
      refine ⟨1, by omega, by omega, ?_⟩
      simp [run, step, hfirst, branch, Instr.effect, state]
  | store addressCell valueCell =>
      simp only [Instr.effect] at heffect
      cases heffect
      refine ⟨1, by omega, by omega, ?_⟩
      simp [run, step, hfirst, branch, Instr.effect, state]
  | add target left right =>
      simp only [Instr.effect] at heffect
      cases heffect
      refine ⟨1, by omega, by omega, ?_⟩
      simp [run, step, hfirst, branch, Instr.effect, state]
  | sub target left right =>
      simp only [Instr.effect] at heffect
      cases heffect
      refine ⟨1, by omega, by omega, ?_⟩
      simp [run, step, hfirst, branch, Instr.effect, state]
  | mul target left right =>
      simp only [Instr.effect] at heffect
      cases heffect
      refine ⟨1, by omega, by omega, ?_⟩
      simp [run, step, hfirst, branch, Instr.effect, state]
  | div target left right =>
      simp only [Instr.effect] at heffect
      cases heffect
      refine ⟨1, by omega, by omega, ?_⟩
      simp [run, step, hfirst, branch, Instr.effect, state]
  | and target left right =>
      simp only [Instr.effect] at heffect
      cases heffect
      refine ⟨1, by omega, by omega, ?_⟩
      simp [run, step, hfirst, branch, Instr.effect, state]
  | shiftl target left right =>
      simp only [Instr.effect] at heffect
      cases heffect
      refine ⟨1, by omega, by omega, ?_⟩
      simp [run, step, hfirst, branch, Instr.effect, state]
  | not target sourceCell =>
      simp only [Instr.effect] at heffect
      cases heffect
      refine ⟨1, by omega, by omega, ?_⟩
      simp [run, step, hfirst, branch, Instr.effect, state]
  | jump target =>
      simp only [Instr.effect] at heffect
      cases heffect
      refine ⟨1, by omega, by omega, ?_⟩
      simp [run, step, hfirst, branch, Instr.effect, state]
  | jzero address target =>
      simp only [Instr.effect] at heffect
      cases heffect
      simp only [BranchReady] at hready
      have htest : merge source.mem scratch 11 = source.mem (address % 2 ^ v) := by
        calc
          merge source.mem scratch 11 = scratch 5 := by
            simpa using merge_odd source.mem scratch 5
          _ = source.mem (address % 2 ^ v) := hready
      by_cases hzero : source.mem (address % 2 ^ v) = 0
      · refine ⟨1, by omega, by omega, ?_⟩
        simp [run, step, hfirst, branch, Instr.effect, state, h11, htest, hzero]
      · refine ⟨2, by omega, by omega, ?_⟩
        simp [run, step, hfirst, hsecond, branch, Instr.effect, state, h11,
          htest, hzero]
  | jeof target =>
      simp only [Instr.effect] at heffect
      cases heffect
      cases hinput : source.inp with
      | nil =>
          refine ⟨1, by omega, by omega, ?_⟩
          simp [run, step, hfirst, branch, Instr.effect, state, hinput]
      | cons value rest =>
          refine ⟨2, by omega, by omega, ?_⟩
          simp [run, step, hfirst, hsecond, branch, Instr.effect, state, hinput]
  | inputLength address =>
      simp only [Instr.effect] at heffect
      cases heffect
      refine ⟨1, by omega, by omega, ?_⟩
      simp [run, step, hfirst, branch, Instr.effect, state]
  | inputLoad target addressCell =>
      simp only [Instr.effect] at heffect
      cases heffect
      refine ⟨1, by omega, by omega, ?_⟩
      simp [run, step, hfirst, branch, Instr.effect, state]
  | halt =>
      simp only [Instr.effect] at heffect
      contradiction
  | read address =>
      simp only [Instr.effect] at heffect
      cases hinput : source.inp with
      | nil => simp [hinput] at heffect
      | cons value rest =>
          simp [hinput] at heffect
          cases heffect
          refine ⟨1, by omega, by omega, ?_⟩
          simp [run, step, hfirst, branch, Instr.effect, state]
  | write address =>
      simp only [Instr.effect] at heffect
      cases heffect
      refine ⟨1, by omega, by omega, ?_⟩
      simp [run, step, hfirst, branch, Instr.effect, state]

/-- One successful virtual RAM step is simulated by at most eighteen
physical instructions, with no assumption that any virtual address is free. -/
theorem simulation_step {v : Nat} {program : Program} {source next physical : State}
    (hcapacity : 16 ≤ 2 ^ (v + 1)) (hsimulates : Simulates v source physical)
    (hstep : step v program source = some next) :
    ∃ cost nextPhysical,
      cost ≤ 18 ∧ run (v + 1) (compile program) cost physical = some nextPhysical ∧
      Simulates v next nextPhysical := by
  rcases hsimulates with ⟨scratch, hscratch, hnormal, rfl⟩
  simp only [step] at hstep
  cases hfetch : program[source.pc]? with
  | none => simp [hfetch] at hstep
  | some instruction =>
      rw [hfetch] at hstep
      simp only [Option.bind_some] at hstep
      rcases run_paddedBody hcapacity hfetch hscratch hnormal hstep with
        ⟨bodyScratch, hsBody, hready, hbodyHigh, hbody⟩
      rcases run_branch hcapacity hfetch hready hstep with
        ⟨branchCost, hcostPositive, hcost, hbranch⟩
      let nextPhysical := state next.input (location next.pc) next.mem bodyScratch next.inp next.out
      refine ⟨16 + branchCost, nextPhysical, by omega, ?_, ?_⟩
      · rw [run_add, hbody, Option.bind_some, hbranch]
      · exact ⟨bodyScratch, hsBody, normalized_effect hnormal hstep, rfl⟩

/-- A finite successful source run lifts compositionally, with at most the
constant factor eighteen in executed instructions. -/
theorem simulation_run {v : Nat} {program : Program} {time : Nat}
    {source next physical : State} (hcapacity : 16 ≤ 2 ^ (v + 1))
    (hsimulates : Simulates v source physical)
    (hrun : run v program time source = some next) :
    ∃ cost nextPhysical,
      cost ≤ 18 * time ∧
      run (v + 1) (compile program) cost physical = some nextPhysical ∧
      Simulates v next nextPhysical := by
  induction time generalizing source next physical with
  | zero =>
      simp only [run] at hrun
      cases hrun
      exact ⟨0, physical, by omega, by simp [run], hsimulates⟩
  | succ time ih =>
      simp only [run] at hrun
      cases hsourceStep : step v program source with
      | none => simp [hsourceStep] at hrun
      | some intermediate =>
          rw [hsourceStep] at hrun
          simp only [Option.bind_some] at hrun
          rcases simulation_step hcapacity hsimulates hsourceStep with
            ⟨firstCost, intermediatePhysical, hfirstCost, hfirstRun, hfirstSimulates⟩
          rcases ih hfirstSimulates hrun with
            ⟨restCost, nextPhysical, hrestCost, hrestRun, hnextSimulates⟩
          refine ⟨firstCost + restCost, nextPhysical, by omega, ?_, hnextSimulates⟩
          rw [run_add, hfirstRun, Option.bind_some, hrestRun]

theorem simulation_start (v : Nat) (program : Program) (input : List Nat)
    (hcapacity : 16 ≤ 2 ^ (v + 1)) :
    ∃ physical,
      run (v + 1) (compile program) 4 (initState input) = some physical ∧
      Simulates v (initState input) physical := by
  let scratch := put (put (fun _ => 0) 1 2) 0 (2 ^ v - 1)
  let physical := state input 4 (fun _ => 0) scratch input []
  refine ⟨physical, compile_start v program input hcapacity, ?_⟩
  refine ⟨scratch, ?_, normalized_init v input, ?_⟩
  · constructor <;> simp [scratch]
  · simp [physical, initState, location]

/-- A simulated source state input whose next step halts can be advanced to a
physical halt in at most sixteen preparation steps. This covers explicit
`halt`, exhausted reads, and counters outside the program. -/
theorem simulation_halt {v : Nat} {program : Program} {source physical : State}
    (hcapacity : 16 ≤ 2 ^ (v + 1)) (hsimulates : Simulates v source physical)
    (hhalt : step v program source = none) :
    ∃ cost final,
      cost ≤ 16 ∧ run (v + 1) (compile program) cost physical = some final ∧
      step (v + 1) (compile program) final = none ∧ final.out = source.out := by
  rcases hsimulates with ⟨scratch, hscratch, hnormal, rfl⟩
  simp only [step] at hhalt
  cases hfetch : program[source.pc]? with
  | none =>
      have hcompiled : (compile program)[location source.pc]? = none := by
        have hcompiledAtZero := compile_get program source.pc 0 (by omega)
        simpa [hfetch] using hcompiledAtZero
      refine ⟨0, state source.input (location source.pc) source.mem scratch source.inp source.out,
        by omega, by simp [run], ?_, rfl⟩
      simp [step, state, hcompiled]
  | some instruction =>
      rw [hfetch] at hhalt
      simp only [Option.bind_some] at hhalt
      cases instruction with
      | halt =>
          let padding := List.replicate 16 (Instr.set 5 0)
          have hpaddingDef : paddedBody Instr.halt = padding := by
            rfl
          have hlinear : ∀ i ∈ padding, StraightLine i := by
            intro i hi
            simp only [padding, List.mem_replicate] at hi
            rcases hi with ⟨_, rfl⟩
            trivial
          have hprefix : ∀ k, k < padding.length →
              (compile program)[location source.pc + k]? = padding[k]? := by
            intro k hk
            rw [← hpaddingDef]
            exact compile_get_paddedBody program source.pc Instr.halt hfetch k
              (by simpa [padding] using hk)
          rcases padding_execute v 16 (location source.pc) source.mem scratch
              source.inp source.out hcapacity hscratch with
            ⟨nextScratch, hsNext, hfive, hpaddingHigh, hpadding⟩
          let final := state source.input (location source.pc + 16) source.mem nextScratch
            source.inp source.out
          have hrun : run (v + 1) (compile program) 16
              (state source.input (location source.pc) source.mem scratch source.inp source.out) =
              some final := by
            rw [show 16 = padding.length by simp [padding],
              run_eq_execute (v + 1) (compile program) padding
                (state source.input (location source.pc) source.mem scratch source.inp source.out)
                hlinear hprefix]
            exact hpadding
          have hbranch := compile_get_branch program source.pc Instr.halt hfetch 0 (by omega)
          have hfinalHalt : step (v + 1) (compile program) final = none := by
            simp [step, final, hbranch, branch, Instr.effect, state]
          exact ⟨16, final, by omega, hrun, hfinalHalt, rfl⟩
      | read address =>
          cases hinput : source.inp with
          | nil =>
              have hcompiled := compile_get_paddedBody program source.pc (.read address)
                hfetch 0 (by omega)
              have hcompiledRead :
                  (compile program)[location source.pc]? = some (.read 11) := by
                simpa [paddedBody, body] using hcompiled
              refine ⟨0, state source.input (location source.pc) source.mem scratch [] source.out,
                by omega, ?_, ?_, rfl⟩
              · simp [run, hinput]
              · simp [step, hcompiledRead, Instr.effect, state]
          | cons value rest =>
              simp [Instr.effect, hinput] at hhalt
      | set address value => simp [Instr.effect] at hhalt
      | load target addressCell => simp [Instr.effect] at hhalt
      | store addressCell valueCell => simp [Instr.effect] at hhalt
      | add target left right => simp [Instr.effect] at hhalt
      | sub target left right => simp [Instr.effect] at hhalt
      | mul target left right => simp [Instr.effect] at hhalt
      | div target left right => simp [Instr.effect] at hhalt
      | and target left right => simp [Instr.effect] at hhalt
      | shiftl target left right => simp [Instr.effect] at hhalt
      | not target sourceCell => simp [Instr.effect] at hhalt
      | jump target => simp [Instr.effect] at hhalt
      | jzero address target => simp [Instr.effect] at hhalt
      | write address => simp [Instr.effect] at hhalt
      | jeof target => simp [Instr.effect] at hhalt
      | inputLength address => simp [Instr.effect] at hhalt
      | inputLoad target addressCell => simp [Instr.effect] at hhalt

/-- Every Lax808846 program has an exact-output simulation at one extra bit
of width. The bound includes both machines' fetched terminal instructions.
No bound on the original input length or its entries is required. -/
theorem runsTo_compile {v : Nat} {program : Program} {input output : List Nat}
    {time : Nat} (hcapacity : 16 ≤ 2 ^ (v + 1))
    (hruns : RunsTo v program input output time) :
    ∃ physicalTime ≤ 18 * time + 21,
      RunsTo (v + 1) (compile program) input output physicalTime := by
  rcases hruns with ⟨sourceSteps, sourceFinal, hsourceRun, hsourceHalt, houtput, htime⟩
  rcases simulation_start v program input hcapacity with
    ⟨physicalStart, hstart, hstartSimulates⟩
  rcases simulation_run hcapacity hstartSimulates hsourceRun with
    ⟨runCost, physicalFinal, hrunCost, hrun, hfinalSimulates⟩
  rcases simulation_halt hcapacity hfinalSimulates hsourceHalt with
    ⟨haltCost, final, hhaltCost, hhaltRun, hphysicalHalt, hfinalOutput⟩
  have hterminal : terminalCost (compile program) final ≤ 1 := by
    unfold terminalCost
    split <;> omega
  refine ⟨4 + runCost + haltCost + terminalCost (compile program) final, by omega,
    4 + runCost + haltCost, final, ?_, hphysicalHalt, ?_, rfl⟩
  · rw [show 4 + runCost + haltCost = 4 + (runCost + haltCost) by omega,
      run_add, hstart, Option.bind_some, run_add, hrun, Option.bind_some, hhaltRun]
  · rw [hfinalOutput, houtput]

end Lax759944Proofs.TapeRamVirtualSimulation
end

section
-- Lax759944Proofs.TapeRamBufferedCompiler
namespace Lax759944Proofs.TapeRamBufferedCompiler

open Lax808846.Ram TapeRamVirtualCompiler

/-- Snapshot storage starts at odd address 65, above all adapter registers. -/
def bufferBase : Nat := 32

def lengthRegister : Nat := 13
def cursorRegister : Nat := 15
def remainingRegister : Nat := 17
def temporaryRegister : Nat := 19
def baseRegister : Nat := 21
def oneRegister : Nat := 23
def zeroRegister : Nat := 25
def headerRegister : Nat := 27

def location (pc : Nat) : Nat := 20 + 18 * pc

/-- The supplied nonempty input begins with `h` and has length `h + extra`.
For native length-prefixed input `extra=1`; for natural-list arenas `extra=4`.
The loop snapshots the entire original list, including its first word. -/
def initializationCode (extra : Nat) : Program := TapeRamVirtualCompiler.initializationCode ++
  [.set oneRegister 1,
   .set baseRegister 65,
   .set zeroRegister 0,
   .read headerRegister,
   .set lengthRegister extra,
   .add lengthRegister headerRegister lengthRegister,
   .set cursorRegister 0,
   .store baseRegister headerRegister,
   .set temporaryRegister 67,
   .sub remainingRegister lengthRegister oneRegister,
   .jzero remainingRegister (location 0),
   .read resultRegister,
   .store temporaryRegister resultRegister,
   .add temporaryRegister temporaryRegister twoRegister,
   .sub remainingRegister remainingRegister oneRegister,
   .jump 14]

/-- All logical sequential reads come from the protected snapshot. -/
def readBody (programLength target : Nat) : Program :=
  [.sub resultRegister lengthRegister cursorRegister,
   .jzero resultRegister (location programLength),
   .mul addressRegister cursorRegister twoRegister,
   .add addressRegister addressRegister baseRegister,
   .load resultRegister addressRegister,
   .add cursorRegister cursorRegister oneRegister] ++ writeCell target

/-- Indexed reads check the source word index against the original length;
the index is sampled before writing the virtual destination. -/
def inputLoadBody (pc target index : Nat) : Program :=
  readCell resultRegister index ++
  [.sub temporaryRegister lengthRegister resultRegister,
   .jzero temporaryRegister (location pc + 10),
   .mul addressRegister resultRegister twoRegister,
   .add addressRegister addressRegister baseRegister,
   .load resultRegister addressRegister,
   .jump (location pc + 11),
   .set resultRegister 0] ++ writeCell target

def body (programLength pc : Nat) : Instr → Program
  | .read target => readBody programLength target
  | .inputLength target => [.add resultRegister lengthRegister zeroRegister] ++ writeCell target
  | .inputLoad target index => inputLoadBody pc target index
  | .jeof _ => [.sub resultRegister lengthRegister cursorRegister]
  | instruction => TapeRamVirtualCompiler.body instruction

/-- Instructions whose body uses only the generic memory/output compiler. -/
def CoreInstruction : Instr → Prop
  | .read _ | .inputLength _ | .inputLoad _ _ | .jeof _ => False
  | _ => True

theorem body_eq_of_core (programLength pc : Nat) (instruction : Instr)
    (hcore : CoreInstruction instruction) :
    body programLength pc instruction = TapeRamVirtualCompiler.body instruction := by
  cases instruction <;> simp [CoreInstruction, body] at hcore ⊢

theorem body_length_le (programLength pc : Nat) (instruction : Instr) :
    (body programLength pc instruction).length ≤ 16 := by
  cases instruction <;> simp [body, readBody, inputLoadBody, TapeRamVirtualCompiler.body,
    readCell, writeCell]

def paddedBody (programLength pc : Nat) (instruction : Instr) : Program :=
  body programLength pc instruction ++
    List.replicate (16 - (body programLength pc instruction).length) (.set 5 0)

theorem paddedBody_eq_of_core (programLength pc : Nat) (instruction : Instr)
    (hcore : CoreInstruction instruction) :
    paddedBody programLength pc instruction = TapeRamVirtualCompiler.paddedBody instruction := by
  simp [paddedBody, TapeRamVirtualCompiler.paddedBody,
    body_eq_of_core programLength pc instruction hcore]

@[simp] theorem paddedBody_length (programLength pc : Nat) (instruction : Instr) :
    (paddedBody programLength pc instruction).length = 16 := by
  simp only [paddedBody, List.length_append, List.length_replicate]
  have := body_length_le programLength pc instruction
  omega

def branch (pc : Nat) : Instr → Program
  | .halt => [.halt, .halt]
  | .jump target => [.jump (location target), .halt]
  | .jzero _ target | .jeof target =>
      [.jzero resultRegister (location target), .jump (location (pc + 1))]
  | _ => [.jump (location (pc + 1)), .halt]

def block (programLength pc : Nat) (instruction : Instr) : Program :=
  paddedBody programLength pc instruction ++ branch pc instruction

def blocks (programLength pc : Nat) : Program → Program
  | [] => []
  | instruction :: rest =>
      block programLength pc instruction ++ blocks programLength (pc + 1) rest

/-- This program uses only legacy instructions. The final halt also serves
as the target of a logical read from an exhausted snapshot. -/
def compile (extra : Nat) (program : Program) : Program :=
  initializationCode extra ++ blocks program.length 0 program ++ [.halt]

@[simp] theorem initializationCode_length (extra : Nat) : (initializationCode extra).length = 20 := by rfl

@[simp] theorem branch_length (pc : Nat) (instruction : Instr) :
    (branch pc instruction).length = 2 := by cases instruction <;> rfl

@[simp] theorem block_length (programLength pc : Nat) (instruction : Instr) :
    (block programLength pc instruction).length = 18 := by simp [block]

@[simp] theorem blocks_length (programLength pc : Nat) (program : Program) :
    (blocks programLength pc program).length = 18 * program.length := by
  induction program generalizing pc with
  | nil => rfl
  | cons instruction rest ih =>
      simp only [blocks, List.length_append, block_length, ih, List.length_cons]
      omega

@[simp] theorem compile_length (extra : Nat) (program : Program) :
    (compile extra program).length = location program.length + 1 := by
  simp [compile, location, Nat.add_assoc]

theorem blocks_get (program : Program) (programLength base pc offset : Nat)
    (hoffset : offset < 18) :
    (blocks programLength base program)[18 * pc + offset]? =
      program[pc]?.bind (fun instruction =>
        (block programLength (base + pc) instruction)[offset]?) := by
  induction program generalizing base pc with
  | nil => simp [blocks]
  | cons instruction rest ih =>
      cases pc with
      | zero => simp [blocks, List.getElem?_append, hoffset]
      | succ pc =>
          have hlarge : ¬18 * (pc + 1) + offset < 18 := by omega
          simp only [blocks, List.getElem?_append, block_length, hlarge,
            ↓reduceIte, List.getElem?_cons_succ]
          rw [show 18 * (pc + 1) + offset - 18 = 18 * pc + offset by omega, ih]
          simp [Nat.add_comm, Nat.add_left_comm]

theorem compile_get (extra : Nat) (program : Program) (pc offset : Nat)
    (hpc : pc < program.length) (hoffset : offset < 18) :
    (compile extra program)[location pc + offset]? =
      program[pc]?.bind (fun instruction =>
        (block program.length pc instruction)[offset]?) := by
  have hprefix : location pc + offset < (initializationCode extra ++ blocks program.length 0 program).length := by
    simp only [List.length_append, initializationCode_length, blocks_length, location]
    omega
  have hlarge : ¬location pc + offset < (initializationCode extra).length := by
    simp only [initializationCode_length, location]
    omega
  simp only [compile, List.getElem?_append, hprefix, hlarge, ↓reduceIte]
  have hsub : location pc + offset - (initializationCode extra).length = 18 * pc + offset := by
    simp only [initializationCode_length, location]
    omega
  rw [hsub, blocks_get program program.length 0 pc offset hoffset, Nat.zero_add]

theorem compile_get_paddedBody (extra : Nat) (program : Program) (pc : Nat)
    (instruction : Instr) (hfetch : program[pc]? = some instruction)
    (offset : Nat) (hoffset : offset < 16) :
    (compile extra program)[location pc + offset]? =
      (paddedBody program.length pc instruction)[offset]? := by
  have hpc := (List.getElem?_eq_some_iff.mp hfetch).choose
  rw [compile_get extra program pc offset hpc (by omega), hfetch]
  simp [block, List.getElem?_append, hoffset]

theorem compile_get_branch (extra : Nat) (program : Program) (pc : Nat)
    (instruction : Instr) (hfetch : program[pc]? = some instruction)
    (offset : Nat) (hoffset : offset < 2) :
    (compile extra program)[location pc + 16 + offset]? =
      (branch pc instruction)[offset]? := by
  have hpc := (List.getElem?_eq_some_iff.mp hfetch).choose
  rw [show location pc + 16 + offset = location pc + (16 + offset) by omega,
    compile_get extra program pc (16 + offset) hpc (by omega), hfetch]
  simp [block, List.getElem?_append, hoffset]

@[simp] theorem compile_get_halt (extra : Nat) (program : Program) :
    (compile extra program)[location program.length]? = some .halt := by
  simp [compile, List.getElem?_append, location]

theorem compile_get_outside (extra : Nat) (program : Program) (pc : Nat)
    (hpc : program.length < pc) :
    (compile extra program)[location pc]? = none := by
  apply List.getElem?_eq_none
  simp only [compile_length, location]
  omega

end Lax759944Proofs.TapeRamBufferedCompiler
end

section
-- Lax759944Proofs.TapeRamBufferedState
namespace Lax759944Proofs.TapeRamBufferedState

open Lax808846.Ram TapeRamVirtualMemory TapeRamVirtualMacros
open TapeRamBufferedCompiler

/-- Every original input word is retained in the protected odd-addressed snapshot. -/
def BufferStored (values : List Nat) (scratch : Nat → Nat) : Prop :=
  ∀ (index : Nat) (hindex : index < values.length),
    scratch (bufferBase + index) = values[index]'hindex

structure AdapterScratch (v : Nat) (values : List Nat) (cursor : Nat)
    (scratch : Nat → Nat) : Prop where
  compiler : CompilerScratch v scratch
  length_eq : scratch 6 = values.length
  cursor_eq : scratch 7 = cursor
  base_eq : scratch 10 = 65
  one_eq : scratch 11 = 1
  zero_eq : scratch 12 = 0
  cursor_le : cursor ≤ values.length
  buffer : BufferStored values scratch

theorem BufferStored.preserve {values : List Nat} {before after : Nat → Nat}
    (hbefore : BufferStored values before)
    (hhigh : ScratchPreservedFrom 32 before after) : BufferStored values after := by
  intro index hindex
  rw [hhigh (bufferBase + index) (by simp [bufferBase])]
  exact hbefore index hindex

theorem AdapterScratch.preserve {v : Nat} {values : List Nat} {cursor : Nat}
    {before after : Nat → Nat} (hbefore : AdapterScratch v values cursor before)
    (hcompiler : CompilerScratch v after)
    (hhigh : ScratchPreservedFrom 6 before after) : AdapterScratch v values cursor after := by
  refine ⟨hcompiler, ?_, ?_, ?_, ?_, ?_, hbefore.cursor_le, ?_⟩
  · rw [hhigh 6 (by omega)]; exact hbefore.length_eq
  · rw [hhigh 7 (by omega)]; exact hbefore.cursor_eq
  · rw [hhigh 10 (by omega)]; exact hbefore.base_eq
  · rw [hhigh 11 (by omega)]; exact hbefore.one_eq
  · rw [hhigh 12 (by omega)]; exact hbefore.zero_eq
  · apply hbefore.buffer.preserve
    intro index hindex
    exact hhigh index (by omega)

theorem buffer_address_lt {v : Nat} {values : List Nat} {index : Nat}
    (hcapacity : values.length + 32 < 2 ^ v) (hindex : index < values.length) :
    65 + 2 * index < 2 ^ (v + 1) := by
  rw [Nat.pow_succ]
  omega

theorem length_lt {v : Nat} {values : List Nat}
    (hcapacity : values.length + 32 < 2 ^ v) : values.length < 2 ^ v := by omega

/-- Branch data comes from a virtual memory cell or the logical EOF test. -/
def BranchReady (v : Nat) (instruction : Instr) (source : State)
    (scratch : Nat → Nat) : Prop :=
  match instruction with
  | .jzero address _ => scratch 5 = source.mem (address % 2 ^ v)
  | .jeof _ => (scratch 5 = 0 ↔ source.inp = [])
  | _ => True

def Simulates (v : Nat) (values : List Nat) (source physical : State) : Prop :=
  ∃ cursor scratch,
    source.input = values ∧ source.inp = values.drop cursor ∧
    Normalized v source.mem ∧ AdapterScratch v values cursor scratch ∧
    physical = state values (location source.pc) source.mem scratch [] source.out

end Lax759944Proofs.TapeRamBufferedState
end

section
-- Lax759944Proofs.TapeRamBufferedInputs
namespace Lax759944Proofs.TapeRamBufferedInputs

open Lax808846.Ram TapeRamVirtualMemory TapeRamVirtualMacros
open TapeRamBufferedCompiler TapeRamBufferedState

theorem large_capacity {v : Nat} {values : List Nat}
    (hcapacity : values.length + 32 < 2 ^ v) : 64 < 2 ^ (v + 1) := by
  rw [Nat.pow_succ]
  omega

/-- Complete the straight-line padding after an adapter body. -/
theorem pad_run {v extra cursor : Nat} {values : List Nat} {program : Program}
    {instruction : Instr} {source next : State} {before bodyScratch : Nat → Nat}
    (hcapacity : 16 ≤ 2 ^ (v + 1)) (hfetch : program[source.pc]? = some instruction)
    (hadapter : AdapterScratch v values cursor bodyScratch)
    (hready : BranchReady v instruction source bodyScratch)
    (hlinear : ∀ i ∈ body program.length source.pc instruction, StraightLine i)
    (hbody : execute (v + 1) (body program.length source.pc instruction)
      (state values (location source.pc) source.mem before [] source.out) =
        some (state values (location source.pc + (body program.length source.pc instruction).length)
          next.mem bodyScratch [] next.out)) :
    ∃ nextScratch,
      AdapterScratch v values cursor nextScratch ∧ BranchReady v instruction source nextScratch ∧
      run (v + 1) (compile extra program) 16
        (state values (location source.pc) source.mem before [] source.out) =
        some (state values (location source.pc + 16) next.mem nextScratch [] next.out) := by
  rcases padding_execute v (16 - (body program.length source.pc instruction).length)
      (location source.pc + (body program.length source.pc instruction).length)
      next.mem bodyScratch [] next.out hcapacity hadapter.compiler with
    ⟨nextScratch, hcompiler, hfive, hhigh, hpadding⟩
  refine ⟨nextScratch, hadapter.preserve hcompiler hhigh, ?_, ?_⟩
  · cases instruction <;> simp only [BranchReady] at hready ⊢
    all_goals try trivial
    all_goals rw [hfive]; exact hready
  · have hall : ∀ i ∈ paddedBody program.length source.pc instruction, StraightLine i := by
      intro i hi
      simp only [paddedBody, List.mem_append, List.mem_replicate] at hi
      rcases hi with hi | ⟨_, rfl⟩
      · exact hlinear i hi
      · trivial
    have hprefix : ∀ k, k < (paddedBody program.length source.pc instruction).length →
        (compile extra program)[(state values (location source.pc) source.mem before [] source.out).pc + k]? =
          (paddedBody program.length source.pc instruction)[k]? := by
      intro k hk
      exact compile_get_paddedBody extra program source.pc instruction hfetch k (by simpa using hk)
    rw [show 16 = (paddedBody program.length source.pc instruction).length by simp,
      run_eq_execute _ _ _ _ hall hprefix, paddedBody, execute_append, hbody,
      Option.bind_some, hpadding]
    congr 2
    simp only [List.length_append, List.length_replicate]
    have := body_length_le program.length source.pc instruction
    omega

theorem inputLength_body {v pc cursor programLength address : Nat} {values : List Nat}
    {memory scratch : Nat → Nat} {output : List Nat}
    (hcapacity : values.length + 32 < 2 ^ v)
    (hscratch : AdapterScratch v values cursor scratch) :
    ∃ nextScratch,
      AdapterScratch v values cursor nextScratch ∧
      execute (v + 1) (body programLength pc (.inputLength address))
        (state values pc memory scratch [] output) =
        some (state values (pc + 6) (setCell v memory address values.length)
          nextScratch [] output) := by
  have hlarge := large_capacity hcapacity
  rcases TapeRamVirtualSimulation.body_set (original := values) v pc address values.length
      memory scratch [] output (by omega) hscratch.compiler with
    ⟨nextScratch, hcompiler, hhigh, hbody⟩
  refine ⟨nextScratch, hscratch.preserve hcompiler hhigh, ?_⟩
  have h13 : 13 % 2 ^ (v + 1) = 13 := Nat.mod_eq_of_lt (by omega)
  have h25 : 25 % 2 ^ (v + 1) = 25 := Nat.mod_eq_of_lt (by omega)
  have hlength : merge memory scratch 13 = values.length := by
    simpa only [hscratch.length_eq] using merge_odd memory scratch 6
  have hzero : merge memory scratch 25 = 0 := by
    simpa only [hscratch.zero_eq] using merge_odd memory scratch 12
  have hlen : (TapeRamVirtualCompiler.body (.set address values.length)).length = 6 := rfl
  rw [hlen] at hbody
  simpa only [body, TapeRamVirtualCompiler.body, List.singleton_append, execute,
    Instr.effect, state, lengthRegister, zeroRegister, TapeRamVirtualCompiler.resultRegister,
    h13, h25, hlength, hzero, Nat.add_zero] using hbody

theorem inputLength_run {v extra cursor address : Nat} {values : List Nat} {program : Program}
    {source : State} {scratch : Nat → Nat}
    (hcapacity : values.length + 32 < 2 ^ v)
    (hfetch : program[source.pc]? = some (.inputLength address))
    (hscratch : AdapterScratch v values cursor scratch) :
    ∃ nextScratch,
      AdapterScratch v values cursor nextScratch ∧
      run (v + 1) (compile extra program) 16
        (state values (location source.pc) source.mem scratch [] source.out) =
        some (state values (location source.pc + 16)
          (setCell v source.mem address values.length) nextScratch [] source.out) := by
  rcases inputLength_body (pc := location source.pc) (programLength := program.length)
      (address := address) (memory := source.mem) (output := source.out) hcapacity hscratch with
    ⟨bodyScratch, hadapter, hbody⟩
  let next : State := { source with mem := setCell v source.mem address values.length }
  have hlarge := large_capacity hcapacity
  rcases pad_run (extra := extra) (next := next) (by omega) hfetch hadapter
      (by trivial) (by simp [body, TapeRamVirtualCompiler.writeCell, StraightLine])
      (by simpa [next, body, TapeRamVirtualCompiler.writeCell] using hbody) with
    ⟨nextScratch, hnext, _, hrun⟩
  exact ⟨nextScratch, hnext, hrun⟩

theorem jeof_run {v extra cursor target : Nat} {values : List Nat} {program : Program}
    {source : State} {scratch : Nat → Nat}
    (hcapacity : values.length + 32 < 2 ^ v)
    (hfetch : program[source.pc]? = some (.jeof target))
    (hinput : source.inp = values.drop cursor)
    (hscratch : AdapterScratch v values cursor scratch) :
    ∃ nextScratch,
      AdapterScratch v values cursor nextScratch ∧
      BranchReady v (.jeof target) source nextScratch ∧
      run (v + 1) (compile extra program) 16
        (state values (location source.pc) source.mem scratch [] source.out) =
        some (state values (location source.pc + 16) source.mem nextScratch [] source.out) := by
  have hlarge := large_capacity hcapacity
  have hgap : values.length - cursor < 2 ^ (v + 1) := by
    have := length_lt hcapacity
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show v ≤ v + 1 by omega)
    omega
  let after := put scratch 5 (values.length - cursor)
  have hafter : AdapterScratch v values cursor after := hscratch.preserve
    (compilerScratch_put v scratch hscratch.compiler 5 _ (by omega))
    (scratchPreservedFrom_put 6 scratch 5 _ (by omega))
  have hready : BranchReady v (.jeof target) source after := by
    simp [BranchReady, after, hinput, Nat.sub_eq_zero_iff_le, List.drop_eq_nil_iff]
  have hbody : execute (v + 1) (body program.length source.pc (.jeof target))
      (state values (location source.pc) source.mem scratch [] source.out) =
      some (state values (location source.pc + 1) source.mem after [] source.out) := by
    simpa only [body, TapeRamVirtualCompiler.resultRegister, lengthRegister,
      cursorRegister, BinaryKind.instruction, BinaryKind.value, hscratch.length_eq,
      hscratch.cursor_eq, Nat.mod_eq_of_lt hgap] using
      (binaryRegister_execute (original := values) .sub v (location source.pc) 5 6 7
        source.mem scratch [] source.out (by omega) (by omega) (by omega))
  exact pad_run (extra := extra) (next := source) (by omega) hfetch hafter hready
    (by simp [body, StraightLine]) (by simpa [body] using hbody)

end Lax759944Proofs.TapeRamBufferedInputs
end

section
-- Lax759944Proofs.TapeRamBufferedRead
namespace Lax759944Proofs.TapeRamBufferedRead

open Lax808846.Ram TapeRamVirtualMemory TapeRamVirtualMacros
open TapeRamBufferedCompiler TapeRamBufferedState TapeRamBufferedInputs

theorem run_one_of_execute {w : Nat} {program : Program} {instruction : Instr}
    {source next : State} (hfetch : program[source.pc]? = some instruction)
    (heffect : execute w [instruction] source = some next) :
    run w program 1 source = some next := by
  simpa only [run, step, hfetch, Option.bind_some, execute, Option.bind_fun_some] using heffect

/-- Six instructions find the next snapshot word and advance the logical cursor. -/
theorem read_prefix {v extra cursor address : Nat} {values : List Nat} {program : Program}
    {pc : Nat} {memory scratch : Nat → Nat} {output : List Nat}
    (hcapacity : values.length + 32 < 2 ^ v)
    (hfit : ∀ value ∈ values, value < 2 ^ v)
    (hfetch : program[pc]? = some (.read address))
    (hscratch : AdapterScratch v values cursor scratch) (hcursor : cursor < values.length) :
    ∃ nextScratch,
      AdapterScratch v values (cursor + 1) nextScratch ∧
      nextScratch 5 = values[cursor]'hcursor ∧
      run (v + 1) (compile extra program) 6
        (state values (location pc) memory scratch [] output) =
        some (state values (location pc + 6) memory nextScratch [] output) := by
  let gap := values.length - cursor
  let value := values[cursor]'hcursor
  let s1 := put scratch 5 gap
  let s3 := put s1 2 (2 * cursor)
  let s4 := put s3 2 (65 + 2 * cursor)
  let s5 := put s4 5 value
  let s6 := put s5 7 (cursor + 1)
  have hlarge := large_capacity hcapacity
  have hgap : gap < 2 ^ (v + 1) := by
    dsimp [gap]
    have := length_lt hcapacity
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show v ≤ v + 1 by omega)
    omega
  have hgapZero : gap ≠ 0 := by dsimp [gap]; omega
  have hdouble : 2 * cursor < 2 ^ (v + 1) := by rw [Nat.pow_succ]; omega
  have haddress := buffer_address_lt hcapacity hcursor
  have hsum : 2 * cursor + 65 < 2 ^ (v + 1) := by omega
  have hnextCursor : cursor + 1 < 2 ^ (v + 1) := by
    have := length_lt hcapacity
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show v ≤ v + 1 by omega)
    omega
  have hvalue : value < 2 ^ v := hfit value (List.getElem_mem hcursor)
  have hvaluePhysical : value < 2 ^ (v + 1) :=
    hvalue.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have h13 : 13 % 2 ^ (v + 1) = 13 := Nat.mod_eq_of_lt (by omega)
  have h15 : 15 % 2 ^ (v + 1) = 15 := Nat.mod_eq_of_lt (by omega)
  have h11 : 11 % 2 ^ (v + 1) = 11 := Nat.mod_eq_of_lt (by omega)
  have h5 : 5 % 2 ^ (v + 1) = 5 := Nat.mod_eq_of_lt (by omega)
  have hf0 : (compile extra program)[location pc + 0]? = some (.sub 11 13 15) := by
    simpa [paddedBody, body, readBody, TapeRamVirtualCompiler.writeCell,
      TapeRamVirtualCompiler.resultRegister, TapeRamVirtualCompiler.addressRegister,
      TapeRamVirtualCompiler.twoRegister, lengthRegister, cursorRegister,
      baseRegister, oneRegister] using
      compile_get_paddedBody extra program pc (.read address) hfetch 0 (by omega)
  have hf1 : (compile extra program)[location pc + 1]? = some (.jzero 11 (location program.length)) := by
    simpa [paddedBody, body, readBody, TapeRamVirtualCompiler.writeCell,
      TapeRamVirtualCompiler.resultRegister, TapeRamVirtualCompiler.addressRegister,
      TapeRamVirtualCompiler.twoRegister, lengthRegister, cursorRegister,
      baseRegister, oneRegister] using
      compile_get_paddedBody extra program pc (.read address) hfetch 1 (by omega)
  have hf2 : (compile extra program)[location pc + 2]? = some (.mul 5 15 3) := by
    simpa [paddedBody, body, readBody, TapeRamVirtualCompiler.writeCell,
      TapeRamVirtualCompiler.resultRegister, TapeRamVirtualCompiler.addressRegister,
      TapeRamVirtualCompiler.twoRegister, lengthRegister, cursorRegister,
      baseRegister, oneRegister] using
      compile_get_paddedBody extra program pc (.read address) hfetch 2 (by omega)
  have hf3 : (compile extra program)[location pc + 3]? = some (.add 5 5 21) := by
    simpa [paddedBody, body, readBody, TapeRamVirtualCompiler.writeCell,
      TapeRamVirtualCompiler.resultRegister, TapeRamVirtualCompiler.addressRegister,
      TapeRamVirtualCompiler.twoRegister, lengthRegister, cursorRegister,
      baseRegister, oneRegister] using
      compile_get_paddedBody extra program pc (.read address) hfetch 3 (by omega)
  have hf4 : (compile extra program)[location pc + 4]? = some (.load 11 5) := by
    simpa [paddedBody, body, readBody, TapeRamVirtualCompiler.writeCell,
      TapeRamVirtualCompiler.resultRegister, TapeRamVirtualCompiler.addressRegister,
      TapeRamVirtualCompiler.twoRegister, lengthRegister, cursorRegister,
      baseRegister, oneRegister] using
      compile_get_paddedBody extra program pc (.read address) hfetch 4 (by omega)
  have hf5 : (compile extra program)[location pc + 5]? = some (.add 15 15 23) := by
    simpa [paddedBody, body, readBody, TapeRamVirtualCompiler.writeCell,
      TapeRamVirtualCompiler.resultRegister, TapeRamVirtualCompiler.addressRegister,
      TapeRamVirtualCompiler.twoRegister, lengthRegister, cursorRegister,
      baseRegister, oneRegister] using
      compile_get_paddedBody extra program pc (.read address) hfetch 5 (by omega)
  have h0 : execute (v + 1) [.sub 11 13 15]
      (state values (location pc) memory scratch [] output) =
      some (state values (location pc + 1) memory s1 [] output) := by
    have hsub := binaryRegister_execute (original := values) .sub v (location pc) 5 6 7
      memory scratch [] output (by omega) (by omega) (by omega)
    simp only [BinaryKind.instruction, BinaryKind.value, hscratch.length_eq,
      hscratch.cursor_eq] at hsub
    rw [Nat.mod_eq_of_lt (show values.length - cursor < 2 ^ (v + 1) from hgap)] at hsub
    exact hsub
  have h1 : execute (v + 1) [.jzero 11 (location program.length)]
      (state values (location pc + 1) memory s1 [] output) =
      some (state values (location pc + 2) memory s1 [] output) := by
    have hread : merge memory s1 11 = gap := by simpa [s1] using merge_odd memory s1 5
    simp [execute, Instr.effect, state, h11, hread, hgapZero]
  have h2 : execute (v + 1) [.mul 5 15 3]
      (state values (location pc + 2) memory s1 [] output) =
      some (state values (location pc + 3) memory s3 [] output) := by
    have hmul := binaryRegister_execute (original := values) .mul v (location pc + 2) 2 7 1
      memory s1 [] output (by omega) (by omega) (by omega)
    simp only [BinaryKind.instruction, BinaryKind.value] at hmul
    rw [show s1 7 = cursor by simp [s1, put, hscratch.cursor_eq],
      show s1 1 = 2 by simp [s1, put, hscratch.compiler.2],
      Nat.mul_comm cursor 2, Nat.mod_eq_of_lt hdouble] at hmul
    exact hmul
  have h3 : execute (v + 1) [.add 5 5 21]
      (state values (location pc + 3) memory s3 [] output) =
      some (state values (location pc + 4) memory s4 [] output) := by
    have hadd := binaryRegister_execute (original := values) .add v (location pc + 3) 2 2 10
      memory s3 [] output (by omega) (by omega) (by omega)
    simp only [BinaryKind.instruction, BinaryKind.value] at hadd
    rw [show s3 2 = 2 * cursor by simp [s3],
      show s3 10 = 65 by simp [s3, s1, put, hscratch.base_eq],
      Nat.mod_eq_of_lt hsum, Nat.add_comm (2 * cursor) 65] at hadd
    exact hadd
  have h4 : execute (v + 1) [.load 11 5]
      (state values (location pc + 4) memory s4 [] output) =
      some (state values (location pc + 5) memory s5 [] output) := by
    have hpointer : merge memory s4 5 = 65 + 2 * cursor := by
      simpa [s4] using merge_odd memory s4 2
    have hbuffer : merge memory s4 (65 + 2 * cursor) = value := by
      rw [show 65 + 2 * cursor = 2 * (bufferBase + cursor) + 1 by simp [bufferBase]; omega,
        merge_odd]
      simpa [s4, s3, s1, put, bufferBase, value,
        show 32 + cursor ≠ 2 by omega, show 32 + cursor ≠ 5 by omega] using
        hscratch.buffer cursor hcursor
    have hset := set_odd v memory s4 11 value (by decide) (by omega)
    simp only [execute, Instr.effect, state, h5, hpointer,
      Nat.mod_eq_of_lt haddress, hbuffer, hset, Option.bind_some]
    simpa [s5, Nat.mod_eq_of_lt hvaluePhysical]
  have h5run : execute (v + 1) [.add 15 15 23]
      (state values (location pc + 5) memory s5 [] output) =
      some (state values (location pc + 6) memory s6 [] output) := by
    simpa [BinaryKind.instruction, BinaryKind.value, s1, s3, s4, s5, s6, put,
      hscratch.cursor_eq, hscratch.one_eq, Nat.mod_eq_of_lt hnextCursor] using
      (binaryRegister_execute (original := values) .add v (location pc + 5) 7 7 11
        memory s5 [] output (by omega) (by omega) (by omega))
  have hsix : AdapterScratch v values (cursor + 1) s6 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_⟩
    · constructor <;> simp [s6, s5, s4, s3, s1, put, hscratch.compiler.1, hscratch.compiler.2]
    · simp [s6, s5, s4, s3, s1, put, hscratch.length_eq]
    · simp [s6, put]
    · simp [s6, s5, s4, s3, s1, put, hscratch.base_eq]
    · simp [s6, s5, s4, s3, s1, put, hscratch.one_eq]
    · simp [s6, s5, s4, s3, s1, put, hscratch.zero_eq]
    · apply hscratch.buffer.preserve
      intro index hindex
      simp [s6, s5, s4, s3, s1, put, show index ≠ 7 by omega,
        show index ≠ 5 by omega, show index ≠ 2 by omega]
  refine ⟨s6, hsix, by simp [s6, s5, put, value], ?_⟩
  have hr0 := run_one_of_execute (by simpa only [state, Nat.add_zero] using hf0) h0
  have hr1 := run_one_of_execute (by simpa only [state] using hf1) h1
  have hr2 := run_one_of_execute (by simpa only [state] using hf2) h2
  have hr3 := run_one_of_execute (by simpa only [state] using hf3) h3
  have hr4 := run_one_of_execute (by simpa only [state] using hf4) h4
  have hr5 := run_one_of_execute (by simpa only [state] using hf5) h5run
  rw [show 6 = 1 + (1 + (1 + (1 + (1 + 1)))) by decide,
    run_add, hr0, Option.bind_some, run_add, hr1, Option.bind_some,
    run_add, hr2, Option.bind_some, run_add, hr3, Option.bind_some,
    run_add, hr4, Option.bind_some, hr5]

theorem read_run {v extra cursor address : Nat} {values : List Nat} {program : Program}
    {pc : Nat} {memory scratch : Nat → Nat} {output : List Nat}
    (hcapacity : values.length + 32 < 2 ^ v)
    (hfit : ∀ value ∈ values, value < 2 ^ v)
    (hfetch : program[pc]? = some (.read address))
    (hscratch : AdapterScratch v values cursor scratch) (hcursor : cursor < values.length) :
    ∃ nextScratch,
      AdapterScratch v values (cursor + 1) nextScratch ∧
      run (v + 1) (compile extra program) 16
        (state values (location pc) memory scratch [] output) =
        some (state values (location pc + 16)
          (setCell v memory address (values[cursor]'hcursor)) nextScratch [] output) := by
  rcases read_prefix (extra := extra) (memory := memory) (output := output) hcapacity hfit hfetch hscratch hcursor with
    ⟨prefixScratch, hprefixAdapter, hvalue, hprefixRun⟩
  let value := values[cursor]'hcursor
  let afterWrite := put (put prefixScratch 2 (2 * (address % 2 ^ v))) 5 value
  have hword : value < 2 ^ v := hfit value (List.getElem_mem hcursor)
  have hlarge := large_capacity hcapacity
  have hwriteCompiler : CompilerScratch v afterWrite := compilerScratch_put v _
    (compilerScratch_put v prefixScratch hprefixAdapter.compiler 2 _ (by omega)) 5 _ (by omega)
  have hwriteAdapter : AdapterScratch v values (cursor + 1) afterWrite :=
    hprefixAdapter.preserve hwriteCompiler (by
      intro index hindex
      simp [afterWrite, put, show index ≠ 2 by omega, show index ≠ 5 by omega])
  rcases padding_execute (original := values) v 5 (location pc + 11)
      (setCell v memory address value) afterWrite [] output (by omega) hwriteCompiler with
    ⟨nextScratch, hnextCompiler, _, hnextHigh, hpadding⟩
  refine ⟨nextScratch, hwriteAdapter.preserve hnextCompiler hnextHigh, ?_⟩
  let suffix : Program := TapeRamVirtualCompiler.writeCell address ++ List.replicate 5 (.set 5 0)
  let prefixCode : Program :=
    [.sub 11 13 15, .jzero 11 (location program.length), .mul 5 15 3,
      .add 5 5 21, .load 11 5, .add 15 15 23]
  have hdecomp : paddedBody program.length pc (.read address) = prefixCode ++ suffix := by rfl
  have hprefixLength : prefixCode.length = 6 := rfl
  have hsuffixLength : suffix.length = 10 := rfl
  have hlinear : ∀ i ∈ suffix, StraightLine i := by
    simp [suffix, TapeRamVirtualCompiler.writeCell, StraightLine]
  have hsuffixFetch : ∀ k, k < suffix.length →
      (compile extra program)[(state values (location pc + 6) memory prefixScratch [] output).pc + k]? =
        suffix[k]? := by
    intro k hk
    change (compile extra program)[location pc + 6 + k]? = _
    rw [show location pc + 6 + k = location pc + (6 + k) by omega,
      compile_get_paddedBody extra program pc (.read address) hfetch (6 + k)
        (by rw [hsuffixLength] at hk; omega), hdecomp]
    simp [List.getElem?_append, hprefixLength, show ¬6 + k < 6 by omega]
  have hsuffixExecute : execute (v + 1) suffix
      (state values (location pc + 6) memory prefixScratch [] output) =
      some (state values (location pc + 16) (setCell v memory address value) nextScratch [] output) := by
    simp only [suffix]
    rw [execute_append, writeCell_execute v (location pc + 6) address
      memory prefixScratch [] output (by omega) hprefixAdapter.compiler.1 hprefixAdapter.compiler.2]
    simp only [Option.bind_some, hvalue,
      Nat.mod_eq_of_lt (show values[cursor] < 2 ^ v from hword)]
    exact hpadding
  have hsuffixRun : run (v + 1) (compile extra program) 10
      (state values (location pc + 6) memory prefixScratch [] output) =
      some (state values (location pc + 16) (setCell v memory address value) nextScratch [] output) := by
    rw [← hsuffixLength, run_eq_execute _ _ _ _ hlinear hsuffixFetch]
    exact hsuffixExecute
  rw [show 16 = 6 + 10 by decide, run_add, hprefixRun, Option.bind_some, hsuffixRun]

/-- A read past the snapshot branches to the shared terminal instruction. -/
theorem read_exhausted {v extra address : Nat} {values : List Nat} {program : Program}
    {pc : Nat} {memory scratch : Nat → Nat} {output : List Nat}
    (hcapacity : values.length + 32 < 2 ^ v)
    (hfetch : program[pc]? = some (.read address))
    (hscratch : AdapterScratch v values values.length scratch) :
    ∃ final,
      run (v + 1) (compile extra program) 2
        (state values (location pc) memory scratch [] output) = some final ∧
      step (v + 1) (compile extra program) final = none ∧ final.out = output := by
  have hlarge := large_capacity hcapacity
  let after := put scratch 5 0
  have hsub : execute (v + 1) [.sub 11 13 15]
      (state values (location pc) memory scratch [] output) =
      some (state values (location pc + 1) memory after [] output) := by
    simpa [BinaryKind.instruction, BinaryKind.value, hscratch.length_eq, hscratch.cursor_eq, after] using
      (binaryRegister_execute (original := values) .sub v (location pc) 5 6 7
        memory scratch [] output (by omega) (by omega) (by omega))
  have hbranch : execute (v + 1) [.jzero 11 (location program.length)]
      (state values (location pc + 1) memory after [] output) =
      some (state values (location program.length) memory after [] output) := by
    have h11 : 11 % 2 ^ (v + 1) = 11 := Nat.mod_eq_of_lt (by omega)
    have hzero : merge memory after 11 = 0 := by simpa [after] using merge_odd memory after 5
    simp [execute, Instr.effect, state, h11, hzero]
  have hf0 : (compile extra program)[location pc]? = some (.sub 11 13 15) := by
    simpa [paddedBody, body, readBody, TapeRamVirtualCompiler.writeCell,
      TapeRamVirtualCompiler.resultRegister, lengthRegister, cursorRegister] using
      compile_get_paddedBody extra program pc (.read address) hfetch 0 (by omega)
  have hf1 : (compile extra program)[location pc + 1]? =
      some (.jzero 11 (location program.length)) := by
    simpa [paddedBody, body, readBody, TapeRamVirtualCompiler.writeCell,
      TapeRamVirtualCompiler.resultRegister] using
      compile_get_paddedBody extra program pc (.read address) hfetch 1 (by omega)
  refine ⟨state values (location program.length) memory after [] output, ?_, ?_, rfl⟩
  · have hr0 := run_one_of_execute (by simpa only [state] using hf0) hsub
    have hr1 := run_one_of_execute (by simpa only [state] using hf1) hbranch
    rw [show 2 = 1 + 1 by decide, run_add, hr0, Option.bind_some, hr1]
  · simp only [step, state, compile_get_halt, Option.bind_some, Instr.effect]

end Lax759944Proofs.TapeRamBufferedRead
end

section
-- Lax759944Proofs.TapeRamBufferedIndexed
namespace Lax759944Proofs.TapeRamBufferedIndexed

open Lax808846.Ram TapeRamVirtualMemory TapeRamVirtualMacros
open TapeRamBufferedCompiler TapeRamBufferedState

private theorem put_low {v cursor : Nat} {values : List Nat} {scratch : Nat → Nat}
    (h : AdapterScratch v values cursor scratch) (i value : Nat)
    (hi : 2 ≤ i) (hi' : i < 6) : AdapterScratch v values cursor (put scratch i value) :=
  h.preserve (compilerScratch_put v scratch h.compiler i value hi)
    (scratchPreservedFrom_put 6 scratch i value hi')

private theorem put_temporary {v cursor : Nat} {values : List Nat} {scratch : Nat → Nat}
    (h : AdapterScratch v values cursor scratch) (value : Nat) :
    AdapterScratch v values cursor (put scratch 9 value) := by
  refine ⟨compilerScratch_put v scratch h.compiler 9 value (by omega),
    ?_, ?_, ?_, ?_, ?_, h.cursor_le, ?_⟩
  · simpa using h.length_eq
  · simpa using h.cursor_eq
  · simpa using h.base_eq
  · simpa using h.one_eq
  · simpa using h.zero_eq
  · exact h.buffer.preserve (scratchPreservedFrom_put 32 scratch 9 value (by omega))

theorem inputLoad_fetch {extra pc address index offset : Nat} {program : Program}
    (hfetch : program[pc]? = some (.inputLoad address index)) (hoffset : offset < 16) :
    (compile extra program)[location pc + offset]? =
      (inputLoadBody pc address index)[offset]? := by
  rw [compile_get_paddedBody extra program pc (.inputLoad address index) hfetch offset hoffset]
  simp [paddedBody, body, inputLoadBody, TapeRamVirtualCompiler.readCell,
    TapeRamVirtualCompiler.writeCell]

/-- The shared five-instruction prefix samples the virtual index and computes
the nonnegative gap from the original input length. -/
theorem inputLoad_head {v extra cursor address index : Nat} {values : List Nat}
    {program : Program} {source : State} {scratch : Nat → Nat}
    (hcapacity : values.length + 32 < 2 ^ v)
    (hfetch : program[source.pc]? = some (.inputLoad address index))
    (hnormal : Normalized v source.mem) (hscratch : AdapterScratch v values cursor scratch) :
    let offset := source.mem (index % 2 ^ v)
    let after := put (put (put scratch 2 (2 * (index % 2 ^ v))) 5 offset)
      9 (values.length - offset)
    AdapterScratch v values cursor after ∧
      run (v + 1) (compile extra program) 5
        (state values (location source.pc) source.mem scratch [] source.out) =
        some (state values (location source.pc + 5) source.mem after [] source.out) := by
  dsimp only
  let offset := source.mem (index % 2 ^ v)
  let loaded := put (put scratch 2 (2 * (index % 2 ^ v))) 5 offset
  let after := put loaded 9 (values.length - offset)
  have hlarge : 64 < 2 ^ (v + 1) := by rw [Nat.pow_succ]; omega
  have hloaded : AdapterScratch v values cursor loaded :=
    put_low (put_low hscratch 2 _ (by omega) (by omega)) 5 _ (by omega) (by omega)
  refine ⟨put_temporary hloaded _, ?_⟩
  let code := TapeRamVirtualCompiler.readCell 11 index ++ [.sub 19 13 11]
  have hcode : code.length = 5 := rfl
  have hlinear : ∀ i ∈ code, StraightLine i := by
    simp [code, TapeRamVirtualCompiler.readCell, StraightLine]
  have hprefix : ∀ k, k < code.length →
      (compile extra program)[(state values (location source.pc) source.mem scratch [] source.out).pc + k]? =
        code[k]? := by
    intro k hk
    have hk' : k < 5 := by simpa [hcode] using hk
    change (compile extra program)[location source.pc + k]? = code[k]?
    rw [inputLoad_fetch hfetch (by omega)]
    interval_cases k <;> simp [code, inputLoadBody, TapeRamVirtualCompiler.readCell, TapeRamVirtualCompiler.resultRegister, TapeRamVirtualCompiler.addressRegister, TapeRamVirtualCompiler.twoRegister, temporaryRegister, lengthRegister, baseRegister]
  rw [← hcode, run_eq_execute _ _ _ _ hlinear hprefix]
  dsimp only [code]
  rw [execute_append]
  rw [readCell_execute v (location source.pc) index 5 source.mem scratch [] source.out
    (by omega) (by omega) hscratch.compiler.1 hscratch.compiler.2 hnormal]
  simp only [Option.bind_some]
  have hgap : values.length - offset < 2 ^ (v + 1) := by
    rw [Nat.pow_succ]
    omega
  have hsub := binaryRegister_execute (original := values) .sub v (location source.pc + 4)
    9 6 5 source.mem loaded [] source.out (by omega) (by omega) (by omega)
  simpa [loaded, after, offset, BinaryKind.instruction, BinaryKind.value,
    hscratch.length_eq, Nat.mod_eq_of_lt hgap, Nat.add_assoc, TapeRamVirtualCompiler.readCell] using hsub

/-- The write suffix begins at code offset eleven on either lookup branch. -/
theorem inputLoad_write {v extra cursor address index : Nat} {values : List Nat}
    {program : Program} {source : State} {scratch : Nat → Nat}
    (hcapacity : values.length + 32 < 2 ^ v)
    (hfetch : program[source.pc]? = some (.inputLoad address index))
    (hscratch : AdapterScratch v values cursor scratch) :
    ∃ nextScratch, AdapterScratch v values cursor nextScratch ∧
      run (v + 1) (compile extra program) 5
        (state values (location source.pc + 11) source.mem scratch [] source.out) =
        some (state values (location source.pc + 16)
          (setCell v source.mem address (scratch 5)) nextScratch [] source.out) := by
  have hlarge : 64 < 2 ^ (v + 1) := by rw [Nat.pow_succ]; omega
  let next := put (put scratch 2 (2 * (address % 2 ^ v))) 5 (scratch 5 % 2 ^ v)
  refine ⟨next, put_low (put_low hscratch 2 _ (by omega) (by omega))
    5 _ (by omega) (by omega), ?_⟩
  have hlinear : ∀ i ∈ TapeRamVirtualCompiler.writeCell address, StraightLine i := by
    simp [TapeRamVirtualCompiler.writeCell, StraightLine]
  have hprefix : ∀ k, k < (TapeRamVirtualCompiler.writeCell address).length →
      (compile extra program)[(state values (location source.pc + 11) source.mem scratch [] source.out).pc + k]? =
        (TapeRamVirtualCompiler.writeCell address)[k]? := by
    intro k hk
    have hk' : k < 5 := hk
    change (compile extra program)[location source.pc + 11 + k]? = _
    rw [Nat.add_assoc, inputLoad_fetch hfetch (by omega)]
    interval_cases k <;> simp [inputLoadBody, TapeRamVirtualCompiler.readCell,
      TapeRamVirtualCompiler.writeCell]
  change run (v + 1) (compile extra program) (TapeRamVirtualCompiler.writeCell address).length _ = _
  rw [run_eq_execute _ _ _ _ hlinear hprefix]
  simpa [next, Nat.add_assoc] using writeCell_execute (original := values)
    v (location source.pc + 11) address source.mem scratch [] source.out
    (by omega) hscratch.compiler.1 hscratch.compiler.2

/-- Follow the in-range branch and load the protected snapshot word. -/
theorem inputLoad_hit {v extra cursor address index offset : Nat} {values : List Nat}
    {program : Program} {source : State} {scratch : Nat → Nat}
    (hcapacity : values.length + 32 < 2 ^ v)
    (hfetch : program[source.pc]? = some (.inputLoad address index))
    (hscratch : AdapterScratch v values cursor scratch)
    (hindex : scratch 5 = offset) (hgap : scratch 9 = values.length - offset)
    (hhit : offset < values.length) :
    ∃ after, AdapterScratch v values cursor after ∧
      after 5 = (values[offset]'hhit) % 2 ^ (v + 1) ∧
      run (v + 1) (compile extra program) 5
        (state values (location source.pc + 5) source.mem scratch [] source.out) =
        some (state values (location source.pc + 11) source.mem after [] source.out) := by
  have hlarge : 64 < 2 ^ (v + 1) := by rw [Nat.pow_succ]; omega
  have hbufferBound := buffer_address_lt hcapacity hhit
  have hdoubleBound : 2 * offset < 2 ^ (v + 1) := by omega
  let after := put (put scratch 2 (65 + 2 * offset)) 5 (values[offset] % 2 ^ (v + 1))
  refine ⟨after, put_low (put_low hscratch 2 _ (by omega) (by omega))
    5 _ (by omega) (by omega), by simp [after], ?_⟩
  have h5 : (compile extra program)[location source.pc + 5]? =
      some (.jzero 19 (location source.pc + 10)) := by
    simpa [inputLoadBody, TapeRamVirtualCompiler.readCell, TapeRamVirtualCompiler.resultRegister, TapeRamVirtualCompiler.addressRegister, TapeRamVirtualCompiler.twoRegister, temporaryRegister, lengthRegister, baseRegister] using
      (inputLoad_fetch hfetch (offset := 5) (by omega))
  have h6 : (compile extra program)[location source.pc + 6]? = some (.mul 5 11 3) := by
    simpa [inputLoadBody, TapeRamVirtualCompiler.readCell, TapeRamVirtualCompiler.resultRegister, TapeRamVirtualCompiler.addressRegister, TapeRamVirtualCompiler.twoRegister, temporaryRegister, lengthRegister, baseRegister] using
      (inputLoad_fetch hfetch (offset := 6) (by omega))
  have h7 : (compile extra program)[location source.pc + 7]? = some (.add 5 5 21) := by
    simpa [inputLoadBody, TapeRamVirtualCompiler.readCell, TapeRamVirtualCompiler.resultRegister, TapeRamVirtualCompiler.addressRegister, TapeRamVirtualCompiler.twoRegister, temporaryRegister, lengthRegister, baseRegister] using
      (inputLoad_fetch hfetch (offset := 7) (by omega))
  have h8 : (compile extra program)[location source.pc + 8]? = some (.load 11 5) := by
    simpa [inputLoadBody, TapeRamVirtualCompiler.readCell, TapeRamVirtualCompiler.resultRegister, TapeRamVirtualCompiler.addressRegister, TapeRamVirtualCompiler.twoRegister, temporaryRegister, lengthRegister, baseRegister] using
      (inputLoad_fetch hfetch (offset := 8) (by omega))
  have h9 : (compile extra program)[location source.pc + 9]? =
      some (.jump (location source.pc + 11)) := by
    simpa [inputLoadBody, TapeRamVirtualCompiler.readCell, TapeRamVirtualCompiler.resultRegister, TapeRamVirtualCompiler.addressRegister, TapeRamVirtualCompiler.twoRegister, temporaryRegister, lengthRegister, baseRegister] using
      (inputLoad_fetch hfetch (offset := 9) (by omega))
  have hmod3 : 3 % 2 ^ (v + 1) = 3 := Nat.mod_eq_of_lt (by omega)
  have hmod5 : 5 % 2 ^ (v + 1) = 5 := Nat.mod_eq_of_lt (by omega)
  have hmod11 : 11 % 2 ^ (v + 1) = 11 := Nat.mod_eq_of_lt (by omega)
  have hmod19 : 19 % 2 ^ (v + 1) = 19 := Nat.mod_eq_of_lt (by omega)
  have hmod21 : 21 % 2 ^ (v + 1) = 21 := Nat.mod_eq_of_lt (by omega)
  have hset5 (sc : Nat → Nat) (value : Nat) :
      setCell (v + 1) (merge source.mem sc) 5 value =
        merge source.mem (put sc 2 (value % 2 ^ (v + 1))) :=
    set_odd v source.mem sc 5 value (by decide) (by omega)
  have hset11 (sc : Nat → Nat) (value : Nat) :
      setCell (v + 1) (merge source.mem sc) 11 value =
        merge source.mem (put sc 5 (value % 2 ^ (v + 1))) :=
    set_odd v source.mem sc 11 value (by decide) (by omega)
  have hread3 (sc : Nat → Nat) : merge source.mem sc 3 = sc 1 := by simp [merge]
  have hread5 (sc : Nat → Nat) : merge source.mem sc 5 = sc 2 := by simp [merge]
  have hread11 (sc : Nat → Nat) : merge source.mem sc 11 = sc 5 := by simp [merge]
  have hread19 (sc : Nat → Nat) : merge source.mem sc 19 = sc 9 := by simp [merge]
  have hread21 (sc : Nat → Nat) : merge source.mem sc 21 = sc 10 := by simp [merge]
  have hreadBuffer (sc : Nat → Nat) : merge source.mem sc (65 + 2 * offset) =
      sc (32 + offset) := by
    convert merge_odd source.mem sc (32 + offset) using 1 <;> congr 1 <;> omega
  have hbuffer : scratch (32 + offset) = values[offset] := hscratch.buffer offset hhit
  have hpositive : values.length - offset ≠ 0 := by omega
  have haddr : 2 * offset + 65 = 65 + 2 * offset := by omega
  have hhigh2 : 32 + offset ≠ 2 := by omega
  have hhigh5 : 32 + offset ≠ 5 := by omega
  simp [run, step, state, h5, h6, h7, h8, h9, Instr.effect,
    hmod3, hmod5, hmod11, hmod19, hmod21, hread3, hread5, hread11,
    hread19, hread21, hset5, hset11, hgap, hpositive, hindex,
    hscratch.compiler.2, hscratch.base_eq, Nat.mul_comm offset 2,
    Nat.mod_eq_of_lt hdoubleBound, Nat.mod_eq_of_lt hbufferBound,
    hreadBuffer, put, hbuffer, after, Nat.add_assoc, haddr, hhigh2, hhigh5]

/-- The out-of-range path stores zero without accessing the snapshot. -/
theorem inputLoad_miss {v extra cursor address index offset : Nat} {values : List Nat}
    {program : Program} {source : State} {scratch : Nat → Nat}
    (hcapacity : values.length + 32 < 2 ^ v)
    (hfetch : program[source.pc]? = some (.inputLoad address index))
    (hscratch : AdapterScratch v values cursor scratch)
    (hgap : scratch 9 = values.length - offset) (hmiss : values.length ≤ offset) :
    ∃ after, AdapterScratch v values cursor after ∧ after 5 = 0 ∧
      run (v + 1) (compile extra program) 2
        (state values (location source.pc + 5) source.mem scratch [] source.out) =
        some (state values (location source.pc + 11) source.mem after [] source.out) := by
  have hlarge : 64 < 2 ^ (v + 1) := by rw [Nat.pow_succ]; omega
  refine ⟨put scratch 5 0, put_low hscratch 5 0 (by omega) (by omega), by simp, ?_⟩
  have h5 : (compile extra program)[location source.pc + 5]? =
      some (.jzero 19 (location source.pc + 10)) := by
    simpa [inputLoadBody, TapeRamVirtualCompiler.readCell, TapeRamVirtualCompiler.resultRegister, TapeRamVirtualCompiler.addressRegister, TapeRamVirtualCompiler.twoRegister, temporaryRegister, lengthRegister, baseRegister] using
      (inputLoad_fetch hfetch (offset := 5) (by omega))
  have h10 : (compile extra program)[location source.pc + 10]? = some (.set 11 0) := by
    simpa [inputLoadBody, TapeRamVirtualCompiler.readCell, TapeRamVirtualCompiler.resultRegister, TapeRamVirtualCompiler.addressRegister, TapeRamVirtualCompiler.twoRegister, temporaryRegister, lengthRegister, baseRegister] using
      (inputLoad_fetch hfetch (offset := 10) (by omega))
  have hmod19 : 19 % 2 ^ (v + 1) = 19 := Nat.mod_eq_of_lt (by omega)
  have hread19 : merge source.mem scratch 19 = scratch 9 := by simp [merge]
  have hset := set_odd v source.mem scratch 11 0 (by decide) (by omega)
  simp [run, step, state, h5, h10, Instr.effect, hmod19, hread19, hgap,
    Nat.sub_eq_zero_of_le hmiss, hset, Nat.add_assoc]

/-- Indexed input is implemented entirely through the protected snapshot.
Both branch paths finish at the common slot sixteen, before program control
is advanced by the compiler's final branch instructions. -/
theorem inputLoad_run {v extra cursor address index : Nat} {values : List Nat}
    {program : Program} {source : State} {scratch : Nat → Nat}
    (hcapacity : values.length + 32 < 2 ^ v)
    (hfetch : program[source.pc]? = some (.inputLoad address index))
    (hnormal : Normalized v source.mem) (hscratch : AdapterScratch v values cursor scratch) :
    ∃ steps ≤ 16, ∃ nextScratch,
      AdapterScratch v values cursor nextScratch ∧
      run (v + 1) (compile extra program) steps
        (state values (location source.pc) source.mem scratch [] source.out) =
        some (state values (location source.pc + 16)
          (setCell v source.mem address ((values[source.mem (index % 2 ^ v)]?).getD 0))
          nextScratch [] source.out) := by
  let offset := source.mem (index % 2 ^ v)
  let after := put (put (put scratch 2 (2 * (index % 2 ^ v))) 5 offset)
    9 (values.length - offset)
  obtain ⟨hafter, hhead⟩ := inputLoad_head (extra := extra) hcapacity hfetch hnormal hscratch
  change AdapterScratch v values cursor after at hafter
  change run (v + 1) (compile extra program) 5
    (state values (location source.pc) source.mem scratch [] source.out) =
    some (state values (location source.pc + 5) source.mem after [] source.out) at hhead
  have hindex : after 5 = offset := by simp [after]
  have hgap : after 9 = values.length - offset := by simp [after]
  by_cases hhit : offset < values.length
  · obtain ⟨loaded, hloaded, hvalue, hmiddle⟩ :=
      inputLoad_hit (extra := extra) hcapacity hfetch hafter hindex hgap hhit
    obtain ⟨nextScratch, hnext, hwrite⟩ :=
      inputLoad_write (extra := extra) hcapacity hfetch hloaded
    refine ⟨15, by omega, nextScratch, hnext, ?_⟩
    have hmem : setCell v source.mem address (loaded 5) =
        setCell v source.mem address ((values[offset]?).getD 0) := by
      rw [hvalue]
      funext a
      simp [setCell, hhit, mod_physical_virtual]
    rw [show 15 = 5 + (5 + 5) by omega, run_add, hhead, Option.bind_some,
      run_add, hmiddle, Option.bind_some, hwrite]
    simp only [hmem, offset]
  · obtain ⟨loaded, hloaded, hvalue, hmiddle⟩ :=
      inputLoad_miss (extra := extra) hcapacity hfetch hafter hgap (by omega)
    obtain ⟨nextScratch, hnext, hwrite⟩ :=
      inputLoad_write (extra := extra) hcapacity hfetch hloaded
    refine ⟨12, by omega, nextScratch, hnext, ?_⟩
    have hmem : setCell v source.mem address (loaded 5) =
        setCell v source.mem address ((values[offset]?).getD 0) := by
      simp [hvalue, List.getElem?_eq_none (by omega : values.length ≤ offset)]
    rw [show 12 = 5 + (2 + 5) by omega, run_add, hhead, Option.bind_some,
      run_add, hmiddle, Option.bind_some, hwrite]
    simp only [hmem, offset]

end Lax759944Proofs.TapeRamBufferedIndexed
end

section
-- Lax759944Proofs.TapeRamBufferedPrelude
namespace Lax759944Proofs.TapeRamBufferedPrelude

open Lax808846.Ram TapeRamVirtualMemory TapeRamVirtualMacros
open TapeRamBufferedCompiler

theorem execute_cons (w : Nat) (instruction : Instr) (rest : Program) (s : State) :
    execute w (instruction :: rest) s =
      (execute w [instruction] s).bind (execute w rest) :=
  execute_append w [instruction] rest s

/-- The adapter registers initialized before the snapshot loop. -/
def CoreScratch (v : Nat) (values : List Nat) (scratch : Nat → Nat) : Prop :=
  CompilerScratch v scratch ∧ scratch 6 = values.length ∧ scratch 7 = 0 ∧
    scratch 10 = 65 ∧ scratch 11 = 1 ∧ scratch 12 = 0

def initialCode (extra : Nat) : Program := TapeRamVirtualCompiler.initializationCode ++
  [.set oneRegister 1, .set baseRegister 65, .set zeroRegister 0,
   .read headerRegister, .set lengthRegister extra,
   .add lengthRegister headerRegister lengthRegister, .set cursorRegister 0,
   .store baseRegister headerRegister, .set temporaryRegister 67,
   .sub remainingRegister lengthRegister oneRegister]

def initialScratch (v header : Nat) (tail : List Nat) : Nat → Nat :=
  put (put (put (put (put (put (put (put (put (put (put
    (fun _ => 0) 1 2) 0 (2 ^ v - 1)) 11 1) 10 65) 12 0) 13 header)
    6 (header :: tail).length) 7 0) 32 header) 9 67) 8 tail.length

theorem initialScratch_core (v header : Nat) (tail : List Nat) :
    CoreScratch v (header :: tail) (initialScratch v header tail) := by
  simp [CoreScratch, CompilerScratch, initialScratch, put]

theorem initialScratch_buffer (v header : Nat) (tail : List Nat) :
    TapeRamBufferedState.BufferStored [header] (initialScratch v header tail) := by
  intro index hindex
  have hi : index = 0 := by simpa using hindex
  subst index
  simp [initialScratch, put, bufferBase]

/-- A store through one odd register writes an odd snapshot cell. -/
theorem storeRegister_execute (v pc addressRegister valueRegister target : Nat)
    (memory scratch : Nat → Nat) (original input output : List Nat)
    (ha : 2 * addressRegister + 1 < 2 ^ (v + 1))
    (hv : 2 * valueRegister + 1 < 2 ^ (v + 1))
    (ht : 2 * target + 1 < 2 ^ (v + 1))
    (haddress : scratch addressRegister = 2 * target + 1) :
    execute (v + 1) [.store (2 * addressRegister + 1) (2 * valueRegister + 1)]
      (state original pc memory scratch input output) =
      some (state original (pc + 1) memory
        (put scratch target (scratch valueRegister % 2 ^ (v + 1))) input output) := by
  have hs := set_odd v memory scratch (2 * target + 1) (scratch valueRegister) (by omega) ht
  simp only [execute, Instr.effect, state, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hv,
    merge_odd, haddress, hs, Option.bind_some]
  simpa [Nat.add_div, Nat.mul_div_right]

theorem addRegister_execute (v pc target left right : Nat) {original : List Nat}
    (memory scratch : Nat → Nat) (input output : List Nat)
    (htarget : 2 * target + 1 < 2 ^ (v + 1))
    (hleft : 2 * left + 1 < 2 ^ (v + 1))
    (hright : 2 * right + 1 < 2 ^ (v + 1)) :
    execute (v + 1) [.add (2 * target + 1) (2 * left + 1) (2 * right + 1)]
      (state original pc memory scratch input output) =
      some (state original (pc + 1) memory
        (put scratch target ((scratch left + scratch right) % 2 ^ (v + 1)))
        input output) := by
  simpa only [BinaryKind.instruction, BinaryKind.value] using
    (binaryRegister_execute .add v pc target left right memory scratch input output
      htarget hleft hright (original := original))

theorem subRegister_execute (v pc target left right : Nat) {original : List Nat}
    (memory scratch : Nat → Nat) (input output : List Nat)
    (htarget : 2 * target + 1 < 2 ^ (v + 1))
    (hleft : 2 * left + 1 < 2 ^ (v + 1))
    (hright : 2 * right + 1 < 2 ^ (v + 1)) :
    execute (v + 1) [.sub (2 * target + 1) (2 * left + 1) (2 * right + 1)]
      (state original pc memory scratch input output) =
      some (state original (pc + 1) memory
        (put scratch target ((scratch left - scratch right) % 2 ^ (v + 1)))
        input output) := by
  simpa only [BinaryKind.instruction, BinaryKind.value] using
    (binaryRegister_execute .sub v pc target left right memory scratch input output
      htarget hleft hright (original := original))

theorem initialCode_execute (v extra header : Nat) (tail : List Nat)
    (hcapacity : (header :: tail).length + 32 < 2 ^ v)
    (hlength : (header :: tail).length = header + extra)
    (hwords : ∀ value ∈ header :: tail, value < 2 ^ v) :
    execute (v + 1) (initialCode extra) (initState (header :: tail)) =
      some (state (header :: tail) 14 (fun _ => 0)
        (initialScratch v header tail) tail []) := by
  have hpow : 2 ^ (v + 1) = 2 ^ v * 2 := Nat.pow_succ _ _
  have hnonempty : 0 < (header :: tail).length := by simp
  have hh : header < 2 ^ v := hwords header (by simp)
  have hsmall : 16 ≤ 2 ^ (v + 1) := by omega
  have hinitial : initState (header :: tail) =
      state (header :: tail) 0 (fun _ => 0) (fun _ => 0) (header :: tail) [] := by
    simp only [initState, state]
    congr 1
    funext address
    simp [merge]
  rw [hinitial, initialCode, execute_append,
    initializationCode_execute v 0 (fun _ => 0) (fun _ => 0) (header :: tail) [] hsmall]
  simp only [Option.bind_some]
  simp only [oneRegister, baseRegister, zeroRegister, headerRegister, lengthRegister,
    cursorRegister, temporaryRegister, remainingRegister, Nat.zero_add]
  rw [execute_cons, setRegister_execute v 4 11 1 _ _ _ _ (by omega), Option.bind_some]
  rw [execute_cons, setRegister_execute v 5 10 65 _ _ _ _ (by omega), Option.bind_some]
  rw [execute_cons, setRegister_execute v 6 12 0 _ _ _ _ (by omega), Option.bind_some]
  rw [execute_cons, readRegister_execute v 7 13 header tail _ _ _ (by omega), Option.bind_some]
  rw [execute_cons, setRegister_execute v 8 6 extra _ _ _ _ (by omega), Option.bind_some]
  rw [execute_cons, addRegister_execute v 9 6 13 6 _ _ _ _
    (by omega) (by omega) (by omega), Option.bind_some]
  rw [execute_cons, setRegister_execute v 10 7 0 _ _ _ _ (by omega), Option.bind_some]
  rw [execute_cons, storeRegister_execute v 11 10 13 32 _ _ _ _ _
    (by omega) (by omega) (by omega) (by
      simp (disch := omega) [put, Nat.mod_eq_of_lt]), Option.bind_some]
  rw [execute_cons, setRegister_execute v 12 9 67 _ _ _ _ (by omega), Option.bind_some]
  rw [execute_cons, subRegister_execute v 13 8 6 11 _ _ _ _
    (by omega) (by omega) (by omega), Option.bind_some]
  simp (disch := omega) only [execute, BinaryKind.value, put_same, put_other,
    Nat.mod_eq_of_lt, Nat.zero_mod, put_overwrite]
  simpa only [initialScratch, ← hlength, List.length_cons, Nat.add_sub_cancel]



theorem compile_get_initializationCode (extra : Nat) (program : Program) (index : Nat)
    (hindex : index < 20) :
    (compile extra program)[index]? = (initializationCode extra)[index]? := by
  have hprefix : index < (initializationCode extra ++ blocks program.length 0 program).length := by
    simp only [List.length_append, initializationCode_length, blocks_length]
    omega
  simp only [compile, List.getElem?_append, hprefix, initializationCode_length, hindex, ↓reduceIte]

theorem initialCode_run (v extra header : Nat) (tail : List Nat) (program : Program)
    (hcapacity : (header :: tail).length + 32 < 2 ^ v)
    (hlength : (header :: tail).length = header + extra)
    (hwords : ∀ value ∈ header :: tail, value < 2 ^ v) :
    run (v + 1) (compile extra program) 14 (initState (header :: tail)) =
      some (state (header :: tail) 14 (fun _ => 0)
        (initialScratch v header tail) tail []) := by
  have hlinear : ∀ instruction ∈ initialCode extra, StraightLine instruction := by
    simp [initialCode, TapeRamVirtualCompiler.initializationCode, StraightLine]
  have hfetch : ∀ index, index < (initialCode extra).length →
      (compile extra program)[(initState (header :: tail)).pc + index]? =
        (initialCode extra)[index]? := by
    intro index hindex
    have hi : index < 14 := by simpa [initialCode, TapeRamVirtualCompiler.initializationCode] using hindex
    interval_cases index <;> rfl
  change run (v + 1) (compile extra program) (initialCode extra).length _ = _
  rw [run_eq_execute _ _ _ _ hlinear hfetch]
  exact initialCode_execute v extra header tail hcapacity hlength hwords

theorem CoreScratch.put {v : Nat} {values : List Nat} {scratch : Nat → Nat}
    (hcore : CoreScratch v values scratch) (index value : Nat)
    (hindex : index = 5 ∨ index = 8 ∨ index = 9 ∨ 32 ≤ index) :
    CoreScratch v values (put scratch index value) := by
  rcases hcore with ⟨⟨hmask, htwo⟩, hlength, hcursor, hbase, hone, hzero⟩
  rcases hindex with rfl | rfl | rfl | hindex <;>
    simp (disch := omega) [CoreScratch, CompilerScratch, put,
      hmask, htwo, hlength, hcursor, hbase, hone, hzero]

theorem buffer_put_low {consumed : List Nat} {scratch : Nat → Nat}
    (hbuffer : TapeRamBufferedState.BufferStored consumed scratch)
    (index value : Nat) (hindex : index < 32) :
    TapeRamBufferedState.BufferStored consumed (put scratch index value) :=
  hbuffer.preserve (scratchPreservedFrom_put 32 scratch index value hindex)

theorem buffer_snoc {consumed : List Nat} {scratch : Nat → Nat}
    (hbuffer : TapeRamBufferedState.BufferStored consumed scratch) (value : Nat) :
    TapeRamBufferedState.BufferStored (consumed ++ [value])
      (put scratch (32 + consumed.length) value) := by
  intro index hindex
  by_cases hprefix : index < consumed.length
  · rw [List.getElem_append_left hprefix]
    simpa [put, bufferBase, show index ≠ consumed.length by omega] using
      hbuffer index hprefix
  · have hi : index = consumed.length := by simp only [List.length_append, List.length_singleton] at hindex; omega
    subst index
    simp [put, bufferBase]

def loopCode : Program :=
  [.read TapeRamVirtualCompiler.resultRegister,
   .store temporaryRegister TapeRamVirtualCompiler.resultRegister,
   .add temporaryRegister temporaryRegister TapeRamVirtualCompiler.twoRegister,
   .sub remainingRegister remainingRegister oneRegister]

def loopScratch (scratch : Nat → Nat) (consumed : List Nat) (value : Nat)
    (rest : List Nat) : Nat → Nat :=
  put (put (put (put scratch 5 value) (32 + consumed.length) value)
    9 (65 + 2 * (consumed.length + 1))) 8 rest.length

theorem loopCode_execute (v : Nat) (original consumed : List Nat) (value : Nat)
    (rest : List Nat) (scratch : Nat → Nat)
    (hcapacity : original.length + 32 < 2 ^ v)
    (hsplit : original = consumed ++ value :: rest)
    (hvalue : value < 2 ^ v)
    (hcore : CoreScratch v original scratch)
    (hremaining : scratch 8 = (value :: rest).length)
    (hpointer : scratch 9 = 65 + 2 * consumed.length) :
    execute (v + 1) loopCode
      (state original 15 (fun _ => 0) scratch (value :: rest) []) =
      some (state original 19 (fun _ => 0)
        (loopScratch scratch consumed value rest) rest []) := by
  have hpow : 2 ^ (v + 1) = 2 ^ v * 2 := Nat.pow_succ _ _
  have hlength : original.length = consumed.length + (rest.length + 1) := by simp [hsplit]
  rcases hcore with ⟨⟨hmask, htwo⟩, hlen, hcursor, hbase, hone, hzero⟩
  simp only [loopCode, TapeRamVirtualCompiler.resultRegister,
    TapeRamVirtualCompiler.twoRegister, temporaryRegister, remainingRegister, oneRegister]
  rw [execute_cons,
    readRegister_execute v 15 5 value rest _ _ _ (by omega), Option.bind_some]
  rw [execute_cons, storeRegister_execute v 16 9 5 (32 + consumed.length) _ _ _ _ _
    (by omega) (by omega) (by omega) (by simp [put, hpointer]; omega), Option.bind_some]
  rw [execute_cons, addRegister_execute v 17 9 9 1 _ _ _ _
    (by omega) (by omega) (by omega), Option.bind_some]
  rw [execute_cons, subRegister_execute v 18 8 8 11 _ _ _ _
    (by omega) (by omega) (by omega), Option.bind_some]
  simp (disch := omega) only [execute, BinaryKind.value, put_same, put_other,
    Nat.mod_eq_of_lt, hremaining, hpointer, htwo, hone, List.length_cons,
    Nat.add_sub_cancel]
  simp only [loopScratch, Nat.mul_add, Nat.mul_one, Nat.add_assoc]


theorem loop_iteration (v extra : Nat) (program : Program)
    (original consumed : List Nat) (value : Nat) (rest : List Nat) (scratch : Nat → Nat)
    (hcapacity : original.length + 32 < 2 ^ v)
    (hsplit : original = consumed ++ value :: rest)
    (hvalue : value < 2 ^ v)
    (hcore : CoreScratch v original scratch)
    (hremaining : scratch 8 = (value :: rest).length)
    (hpointer : scratch 9 = 65 + 2 * consumed.length) :
    run (v + 1) (compile extra program) 6
      (state original 14 (fun _ => 0) scratch (value :: rest) []) =
      some (state original 14 (fun _ => 0)
        (loopScratch scratch consumed value rest) rest []) := by
  have hpow : 2 ^ (v + 1) = 2 ^ v * 2 := Nat.pow_succ _ _
  have h17 : 17 < 2 ^ (v + 1) := by omega
  have h14 : (compile extra program)[14]? =
      some (.jzero remainingRegister (location 0)) := rfl
  have h19 : (compile extra program)[19]? = some (.jump 14) := rfl
  have hfirst : run (v + 1) (compile extra program) 1
      (state original 14 (fun _ => 0) scratch (value :: rest) []) =
      some (state original 15 (fun _ => 0) scratch (value :: rest) []) := by
    simp [run, step, state, h14, Instr.effect, remainingRegister,
      Nat.mod_eq_of_lt h17, merge, hremaining]
  have hbody : run (v + 1) (compile extra program) 4
      (state original 15 (fun _ => 0) scratch (value :: rest) []) =
      some (state original 19 (fun _ => 0)
        (loopScratch scratch consumed value rest) rest []) := by
    have hlinear : ∀ instruction ∈ loopCode, StraightLine instruction := by
      simp [loopCode, StraightLine]
    have hfetch : ∀ index, index < loopCode.length →
        (compile extra program)[(state original 15 (fun _ => 0) scratch
          (value :: rest) []).pc + index]? = loopCode[index]? := by
      intro index hindex
      have hi : index < 4 := by simpa [loopCode] using hindex
      interval_cases index <;> rfl
    change run (v + 1) (compile extra program) loopCode.length _ = _
    rw [run_eq_execute _ _ _ _ hlinear hfetch]
    exact loopCode_execute v original consumed value rest scratch
      hcapacity hsplit hvalue hcore hremaining hpointer
  have hlast : run (v + 1) (compile extra program) 1
      (state original 19 (fun _ => 0) (loopScratch scratch consumed value rest) rest []) =
      some (state original 14 (fun _ => 0) (loopScratch scratch consumed value rest) rest []) := by
    simp [run, step, state, h19, Instr.effect]
  rw [show 6 = 1 + (4 + 1) by rfl, run_add, hfirst, Option.bind_some,
    run_add, hbody, Option.bind_some, hlast]

theorem loop_runs (v extra : Nat) (program : Program) (original : List Nat)
    (consumed rest : List Nat) (scratch : Nat → Nat)
    (hcapacity : original.length + 32 < 2 ^ v)
    (hsplit : original = consumed ++ rest)
    (hwords : ∀ value ∈ original, value < 2 ^ v)
    (hcore : CoreScratch v original scratch)
    (hremaining : scratch 8 = rest.length)
    (hpointer : scratch 9 = 65 + 2 * consumed.length)
    (hbuffer : TapeRamBufferedState.BufferStored consumed scratch) :
    ∃ finalScratch,
      TapeRamBufferedState.AdapterScratch v original 0 finalScratch ∧
      run (v + 1) (compile extra program) (6 * rest.length + 1)
        (state original 14 (fun _ => 0) scratch rest []) =
        some (state original (location 0) (fun _ => 0) finalScratch [] []) := by
  induction rest generalizing consumed scratch with
  | nil =>
      rcases hcore with ⟨hcompiler, hlength, hcursor, hbase, hone, hzero⟩
      refine ⟨scratch, ⟨hcompiler, hlength, hcursor, hbase, hone, hzero,
        Nat.zero_le _, ?_⟩, ?_⟩
      · simpa [hsplit] using hbuffer
      · have hpow : 2 ^ (v + 1) = 2 ^ v * 2 := Nat.pow_succ _ _
        have h17 : 17 < 2 ^ (v + 1) := by omega
        have h14 : (compile extra program)[14]? =
            some (.jzero remainingRegister (location 0)) := rfl
        simp [run, step, state, h14, Instr.effect, remainingRegister,
          Nat.mod_eq_of_lt h17, merge, hremaining]
  | cons value rest ih =>
      have hvalue : value < 2 ^ v := hwords value (by simp [hsplit])
      let nextScratch := loopScratch scratch consumed value rest
      have hcoreNext : CoreScratch v original nextScratch :=
        (((hcore.put 5 value (by omega)).put (32 + consumed.length) value (by omega)).put
          9 (65 + 2 * (consumed.length + 1)) (by omega)).put 8 rest.length (by omega)
      have hremainingNext : nextScratch 8 = rest.length := by simp [nextScratch, loopScratch]
      have hpointerNext : nextScratch 9 = 65 + 2 * (consumed ++ [value]).length := by
        simp [nextScratch, loopScratch]
      have hbufferNext : TapeRamBufferedState.BufferStored (consumed ++ [value]) nextScratch :=
        buffer_put_low
          (buffer_put_low (buffer_snoc (buffer_put_low hbuffer 5 value (by omega)) value)
            9 (65 + 2 * (consumed.length + 1)) (by omega)) 8 rest.length (by omega)
      have hsplitNext : original = (consumed ++ [value]) ++ rest := by
        simpa only [List.append_assoc, List.singleton_append] using hsplit
      obtain ⟨finalScratch, hfinal, hrun⟩ := ih (consumed ++ [value]) nextScratch
        hsplitNext hcoreNext hremainingNext hpointerNext hbufferNext
      refine ⟨finalScratch, hfinal, ?_⟩
      rw [show 6 * (value :: rest).length + 1 = 6 + (6 * rest.length + 1) by
        simp only [List.length_cons]; omega, run_add,
        loop_iteration v extra program original consumed value rest scratch
          hcapacity hsplit hvalue hcore hremaining hpointer, Option.bind_some]
      exact hrun

/-- Snapshot the complete framed input, preserving zero virtual memory and
charging every initialization, copy, loop-control and final-test transition. -/
theorem compile_start (v extra header : Nat) (tail : List Nat) (program : Program)
    (hcapacity : (header :: tail).length + 32 < 2 ^ v)
    (hlength : (header :: tail).length = header + extra)
    (hwords : ∀ value ∈ header :: tail, value < 2 ^ v) :
    ∃ scratch,
      TapeRamBufferedState.AdapterScratch v (header :: tail) 0 scratch ∧
      run (v + 1) (compile extra program) (6 * (header :: tail).length + 9)
        (initState (header :: tail)) =
        some (state (header :: tail) (location 0) (fun _ => 0) scratch [] []) := by
  obtain ⟨scratch, hscratch, hloop⟩ := loop_runs v extra program (header :: tail)
    [header] tail (initialScratch v header tail) hcapacity rfl hwords
    (initialScratch_core v header tail) (by simp [initialScratch])
    (by simp [initialScratch]) (initialScratch_buffer v header tail)
  refine ⟨scratch, hscratch, ?_⟩
  rw [show 6 * (header :: tail).length + 9 = 14 + (6 * tail.length + 1) by
    simp only [List.length_cons]; omega, run_add,
    initialCode_run v extra header tail program hcapacity hlength hwords, Option.bind_some]
  exact hloop

end Lax759944Proofs.TapeRamBufferedPrelude
end

section
-- Lax759944Proofs.TapeRamBufferedSimulation
namespace Lax759944Proofs.TapeRamBufferedSimulation

open Lax808846.Ram TapeRamVirtualMemory TapeRamVirtualMacros
open TapeRamBufferedCompiler TapeRamBufferedState

/-- Input snapshots are immutable under every source instruction. -/
theorem effect_input {v : Nat} {instruction : Instr} {source next : State}
    (heffect : instruction.effect v source = some next) : next.input = source.input := by
  cases instruction <;> simp only [Instr.effect] at heffect
  all_goals try { cases heffect; rfl }
  case halt => cases heffect
  case read address =>
    cases hinput : source.inp with
    | nil => simp [hinput] at heffect
    | cons value rest => simp [hinput] at heffect; cases heffect; rfl

def withoutCursor (source : State) : State := { source with inp := [] }

theorem core_effect_withoutCursor {v : Nat} {instruction : Instr} {source next : State}
    (hcore : CoreInstruction instruction)
    (heffect : instruction.effect v source = some next) :
    instruction.effect v (withoutCursor source) = some (withoutCursor next) := by
  cases instruction <;> simp only [CoreInstruction] at hcore
  all_goals try contradiction
  all_goals simp only [Instr.effect] at heffect ⊢
  all_goals try { cases heffect; rfl }
  all_goals contradiction

theorem core_run_paddedBody {v extra : Nat} {values : List Nat} {program : Program}
    {instruction : Instr} {source next : State} {scratch : Nat → Nat} {cursor : Nat}
    (hcapacity : 16 ≤ 2 ^ (v + 1)) (hfetch : program[source.pc]? = some instruction)
    (hcore : CoreInstruction instruction) (hinput : source.input = values)
    (hscratch : AdapterScratch v values cursor scratch)
    (hnormal : Normalized v source.mem)
    (heffect : instruction.effect v source = some next) :
    ∃ nextScratch,
      AdapterScratch v values cursor nextScratch ∧ BranchReady v instruction source nextScratch ∧
      run (v + 1) (compile extra program) 16
        (state values (location source.pc) source.mem scratch [] source.out) =
        some (state values (location source.pc + 16) next.mem nextScratch [] next.out) := by
  have hnextInput := (effect_input heffect).trans hinput
  have heffect' := core_effect_withoutCursor hcore heffect
  rcases TapeRamVirtualSimulation.paddedBody_effect (physicalPc := location source.pc)
      (source := withoutCursor source) (next := withoutCursor next) hcapacity hscratch.compiler hnormal heffect' with
    ⟨nextScratch, hcompiler, hready, hhigh, hbody⟩
  refine ⟨nextScratch, hscratch.preserve hcompiler hhigh, ?_, ?_⟩
  · cases instruction <;> simp only [CoreInstruction] at hcore
    all_goals try contradiction
    all_goals simpa only [BranchReady, TapeRamVirtualSimulation.BranchReady, withoutCursor] using hready
  · have hlinear : ∀ i ∈ TapeRamVirtualCompiler.paddedBody instruction, StraightLine i := by
      intro i hi
      simp only [TapeRamVirtualCompiler.paddedBody, List.mem_append, List.mem_replicate] at hi
      rcases hi with hi | ⟨_, rfl⟩
      · exact body_straightLine instruction i hi
      · trivial
    have hprefix : ∀ k, k < (TapeRamVirtualCompiler.paddedBody instruction).length →
        (compile extra program)[(state values (location source.pc) source.mem scratch [] source.out).pc + k]? =
          (TapeRamVirtualCompiler.paddedBody instruction)[k]? := by
      intro k hk
      rw [← paddedBody_eq_of_core program.length source.pc instruction hcore]
      exact compile_get_paddedBody extra program source.pc instruction hfetch k (by simpa using hk)
    rw [show 16 = (TapeRamVirtualCompiler.paddedBody instruction).length by simp,
      run_eq_execute _ _ _ _ hlinear hprefix]
    simpa only [withoutCursor, hinput, hnextInput, TapeRamVirtualCompiler.paddedBody_length] using hbody

theorem run_branch {v extra : Nat} {values remaining : List Nat} {program : Program} {i : Instr}
    {source next : State} {scratch : Nat → Nat}
    (hcapacity : 16 ≤ 2 ^ (v + 1)) (hfetch : program[source.pc]? = some i)
    (hready : BranchReady v i source scratch)
    (heffect : i.effect v source = some next) :
    ∃ cost, 1 ≤ cost ∧ cost ≤ 2 ∧
      run (v + 1) (compile extra program) cost
        (state values (location source.pc + 16) next.mem scratch remaining next.out) =
        some (state values (location next.pc) next.mem scratch remaining next.out) := by
  have hfirst := compile_get_branch extra program source.pc i hfetch 0 (by omega)
  have hsecond := compile_get_branch extra program source.pc i hfetch 1 (by omega)
  have h11 : 11 % 2 ^ (v + 1) = 11 := Nat.mod_eq_of_lt (by omega)
  cases i with
  | set address value =>
      simp only [Instr.effect] at heffect
      cases heffect
      refine ⟨1, by omega, by omega, ?_⟩
      simp [run, step, hfirst, branch, Instr.effect, state]
  | load target addressCell =>
      simp only [Instr.effect] at heffect
      cases heffect
      refine ⟨1, by omega, by omega, ?_⟩
      simp [run, step, hfirst, branch, Instr.effect, state]
  | store addressCell valueCell =>
      simp only [Instr.effect] at heffect
      cases heffect
      refine ⟨1, by omega, by omega, ?_⟩
      simp [run, step, hfirst, branch, Instr.effect, state]
  | add target left right =>
      simp only [Instr.effect] at heffect
      cases heffect
      refine ⟨1, by omega, by omega, ?_⟩
      simp [run, step, hfirst, branch, Instr.effect, state]
  | sub target left right =>
      simp only [Instr.effect] at heffect
      cases heffect
      refine ⟨1, by omega, by omega, ?_⟩
      simp [run, step, hfirst, branch, Instr.effect, state]
  | mul target left right =>
      simp only [Instr.effect] at heffect
      cases heffect
      refine ⟨1, by omega, by omega, ?_⟩
      simp [run, step, hfirst, branch, Instr.effect, state]
  | div target left right =>
      simp only [Instr.effect] at heffect
      cases heffect
      refine ⟨1, by omega, by omega, ?_⟩
      simp [run, step, hfirst, branch, Instr.effect, state]
  | and target left right =>
      simp only [Instr.effect] at heffect
      cases heffect
      refine ⟨1, by omega, by omega, ?_⟩
      simp [run, step, hfirst, branch, Instr.effect, state]
  | shiftl target left right =>
      simp only [Instr.effect] at heffect
      cases heffect
      refine ⟨1, by omega, by omega, ?_⟩
      simp [run, step, hfirst, branch, Instr.effect, state]
  | not target sourceCell =>
      simp only [Instr.effect] at heffect
      cases heffect
      refine ⟨1, by omega, by omega, ?_⟩
      simp [run, step, hfirst, branch, Instr.effect, state]
  | jump target =>
      simp only [Instr.effect] at heffect
      cases heffect
      refine ⟨1, by omega, by omega, ?_⟩
      simp [run, step, hfirst, branch, Instr.effect, state]
  | jzero address target =>
      simp only [Instr.effect] at heffect
      cases heffect
      simp only [BranchReady] at hready
      have htest : merge source.mem scratch 11 = source.mem (address % 2 ^ v) := by
        calc
          merge source.mem scratch 11 = scratch 5 := by
            simpa using merge_odd source.mem scratch 5
          _ = source.mem (address % 2 ^ v) := hready
      by_cases hzero : source.mem (address % 2 ^ v) = 0
      · refine ⟨1, by omega, by omega, ?_⟩
        simp [run, step, hfirst, branch, Instr.effect, state, h11, htest, hzero,
          TapeRamVirtualCompiler.resultRegister]
      · refine ⟨2, by omega, by omega, ?_⟩
        simp [run, step, hfirst, hsecond, branch, Instr.effect, state, h11,
          htest, hzero, TapeRamVirtualCompiler.resultRegister]
  | jeof target =>
      simp only [Instr.effect] at heffect
      cases heffect
      simp only [BranchReady] at hready
      have htest : merge source.mem scratch 11 = scratch 5 := by
        exact merge_odd source.mem scratch 5
      by_cases hempty : source.inp = []
      · have hzero := hready.mpr hempty
        refine ⟨1, by omega, by omega, ?_⟩
        simp [run, step, hfirst, branch, Instr.effect, state,
          TapeRamVirtualCompiler.resultRegister, h11, htest, hzero, hempty]
      · have hzero : scratch 5 ≠ 0 := fun h => hempty (hready.mp h)
        refine ⟨2, by omega, by omega, ?_⟩
        simp [run, step, hfirst, hsecond, branch, Instr.effect, state,
          TapeRamVirtualCompiler.resultRegister, h11, htest, hzero, hempty]
  | inputLength address =>
      simp only [Instr.effect] at heffect
      cases heffect
      refine ⟨1, by omega, by omega, ?_⟩
      simp [run, step, hfirst, branch, Instr.effect, state]
  | inputLoad target addressCell =>
      simp only [Instr.effect] at heffect
      cases heffect
      refine ⟨1, by omega, by omega, ?_⟩
      simp [run, step, hfirst, branch, Instr.effect, state]
  | halt =>
      simp only [Instr.effect] at heffect
      contradiction
  | read address =>
      simp only [Instr.effect] at heffect
      cases hinput : source.inp with
      | nil => simp [hinput] at heffect
      | cons value rest =>
          simp [hinput] at heffect
          cases heffect
          refine ⟨1, by omega, by omega, ?_⟩
          simp [run, step, hfirst, branch, Instr.effect, state]
  | write address =>
      simp only [Instr.effect] at heffect
      cases heffect
      refine ⟨1, by omega, by omega, ?_⟩
      simp [run, step, hfirst, branch, Instr.effect, state]


theorem core_effect_inp {v : Nat} {instruction : Instr} {source next : State}
    (hcore : CoreInstruction instruction)
    (heffect : instruction.effect v source = some next) : next.inp = source.inp := by
  cases instruction <;> simp only [CoreInstruction] at hcore
  all_goals try contradiction
  all_goals simp only [Instr.effect] at heffect
  all_goals try { cases heffect; rfl }
  all_goals contradiction

/-- Finish a translated source step after its body has reached branch slot 16. -/
theorem finish_step {v extra bodyCost cursor : Nat} {values : List Nat} {program : Program}
    {instruction : Instr} {source next : State} {scratch nextScratch : Nat → Nat}
    (hcapacity : 16 ≤ 2 ^ (v + 1)) (hfetch : program[source.pc]? = some instruction)
    (heffect : instruction.effect v source = some next)
    (hnormal : Normalized v source.mem) (hinput : next.input = values)
    (hseq : next.inp = values.drop cursor) (hadapter : AdapterScratch v values cursor nextScratch)
    (hready : BranchReady v instruction source nextScratch) (hcost : bodyCost ≤ 16)
    (hbody : run (v + 1) (compile extra program) bodyCost
      (state values (location source.pc) source.mem scratch [] source.out) =
        some (state values (location source.pc + 16) next.mem nextScratch [] next.out)) :
    ∃ cost nextPhysical,
      cost ≤ 18 ∧
      run (v + 1) (compile extra program) cost
        (state values (location source.pc) source.mem scratch [] source.out) = some nextPhysical ∧
      Simulates v values next nextPhysical := by
  rcases run_branch (extra := extra) (values := values) (remaining := []) hcapacity hfetch hready heffect with
    ⟨branchCost, _, hbranchCost, hbranch⟩
  let nextPhysical := state values (location next.pc) next.mem nextScratch [] next.out
  refine ⟨bodyCost + branchCost, nextPhysical, by omega, ?_, ?_⟩
  · rw [run_add, hbody, Option.bind_some, hbranch]
  · exact ⟨cursor, nextScratch, hinput, hseq,
      TapeRamVirtualSimulation.normalized_effect hnormal heffect, hadapter, rfl⟩

/-- Every source instruction has an at-most-eighteen-step buffered simulation. -/
theorem simulation_step {v extra : Nat} {values : List Nat} {program : Program}
    {source next physical : State}
    (hcapacity : values.length + 32 < 2 ^ v)
    (hfit : ∀ value ∈ values, value < 2 ^ v)
    (hsimulates : Simulates v values source physical)
    (hstep : step v program source = some next) :
    ∃ cost nextPhysical,
      cost ≤ 18 ∧ run (v + 1) (compile extra program) cost physical = some nextPhysical ∧
      Simulates v values next nextPhysical := by
  rcases hsimulates with ⟨cursor, scratch, hinput, hseq, hnormal, hadapter, rfl⟩
  have hlarge := TapeRamBufferedInputs.large_capacity hcapacity
  simp only [step] at hstep
  cases hfetch : program[source.pc]? with
  | none => simp [hfetch] at hstep
  | some instruction =>
      rw [hfetch] at hstep
      simp only [Option.bind_some] at hstep
      have hnextInput := (effect_input hstep).trans hinput
      by_cases hcore : CoreInstruction instruction
      · rcases core_run_paddedBody (extra := extra) (by omega) hfetch hcore hinput hadapter
          hnormal hstep with ⟨nextScratch, hnextAdapter, hready, hbody⟩
        exact finish_step (by omega) hfetch hstep hnormal hnextInput
          ((core_effect_inp hcore hstep).trans hseq) hnextAdapter hready (by omega) hbody
      · cases instruction <;> simp only [CoreInstruction] at hcore
        all_goals try contradiction
        case read address =>
          have hnonempty : source.inp ≠ [] := by
            intro hnil
            simp [Instr.effect, hnil] at hstep
          have hcursor : cursor < values.length := by
            by_contra h
            exact hnonempty (hseq.trans (List.drop_eq_nil_iff.mpr (by omega)))
          have hsourceSeq := hseq.trans (List.drop_eq_getElem_cons hcursor)
          have hsaved := hstep
          simp only [Instr.effect, hsourceSeq, List.head?_cons, Option.map_some, List.tail_cons] at hstep
          cases hstep
          rcases TapeRamBufferedRead.read_run (extra := extra) (memory := source.mem)
              (output := source.out) hcapacity hfit hfetch hadapter hcursor with
            ⟨nextScratch, hnextAdapter, hbody⟩
          exact finish_step (by omega) hfetch hsaved hnormal hnextInput rfl
            hnextAdapter (by trivial) (by omega) hbody
        case inputLength address =>
          have hsaved := hstep
          simp only [Instr.effect] at hstep
          cases hstep
          rcases TapeRamBufferedInputs.inputLength_run (extra := extra)
              hcapacity hfetch hadapter with ⟨nextScratch, hnextAdapter, hbody⟩
          apply finish_step (bodyCost := 16) (by omega) hfetch hsaved hnormal hnextInput hseq
            hnextAdapter (by trivial) (by omega)
          simpa only [hinput] using hbody
        case inputLoad address index =>
          have hsaved := hstep
          simp only [Instr.effect] at hstep
          cases hstep
          rcases TapeRamBufferedIndexed.inputLoad_run (extra := extra)
              hcapacity hfetch hnormal hadapter with
            ⟨bodyCost, hbodyCost, nextScratch, hnextAdapter, hbody⟩
          apply finish_step (by omega) hfetch hsaved hnormal hnextInput hseq
            hnextAdapter (by trivial) hbodyCost
          simpa only [hinput, Nat.mod_eq_of_lt (hnormal _)] using hbody
        case jeof target =>
          have hsaved := hstep
          simp only [Instr.effect] at hstep
          cases hstep
          rcases TapeRamBufferedInputs.jeof_run (extra := extra)
              hcapacity hfetch hseq hadapter with ⟨nextScratch, hnextAdapter, hready, hbody⟩
          exact finish_step (by omega) hfetch hsaved hnormal hnextInput hseq
            hnextAdapter hready (by omega) hbody

/-- Compose any finite run without weakening the source instruction set. -/
theorem simulation_run {v extra time : Nat} {values : List Nat} {program : Program}
    {source next physical : State} (hcapacity : values.length + 32 < 2 ^ v)
    (hfit : ∀ value ∈ values, value < 2 ^ v)
    (hsimulates : Simulates v values source physical)
    (hrun : run v program time source = some next) :
    ∃ cost nextPhysical,
      cost ≤ 18 * time ∧ run (v + 1) (compile extra program) cost physical = some nextPhysical ∧
      Simulates v values next nextPhysical := by
  induction time generalizing source next physical with
  | zero =>
      simp only [run] at hrun
      cases hrun
      exact ⟨0, physical, by omega, by simp [run], hsimulates⟩
  | succ time ih =>
      simp only [run] at hrun
      cases hfirst : step v program source with
      | none => simp [hfirst] at hrun
      | some middle =>
          rw [hfirst] at hrun
          simp only [Option.bind_some] at hrun
          rcases simulation_step (extra := extra) hcapacity hfit hsimulates hfirst with
            ⟨firstCost, middlePhysical, hfirstCost, hfirstRun, hmiddle⟩
          rcases ih hmiddle hrun with ⟨restCost, nextPhysical, hrestCost, hrestRun, hnext⟩
          refine ⟨firstCost + restCost, nextPhysical, by omega, ?_, hnext⟩
          rw [run_add, hfirstRun, Option.bind_some, hrestRun]

/-- Termination is matched after at most sixteen successful preparation steps. -/
theorem simulation_halt {v extra : Nat} {values : List Nat} {program : Program}
    {source physical : State} (hcapacity : values.length + 32 < 2 ^ v)
    (hsimulates : Simulates v values source physical)
    (hhalt : step v program source = none) :
    ∃ cost final,
      cost ≤ 16 ∧ run (v + 1) (compile extra program) cost physical = some final ∧
      step (v + 1) (compile extra program) final = none ∧ final.out = source.out := by
  rcases hsimulates with ⟨cursor, scratch, hinput, hseq, hnormal, hadapter, rfl⟩
  have hlarge := TapeRamBufferedInputs.large_capacity hcapacity
  simp only [step] at hhalt
  cases hfetch : program[source.pc]? with
  | none =>
      have hpc : program.length ≤ source.pc := List.getElem?_eq_none_iff.mp hfetch
      refine ⟨0, state values (location source.pc) source.mem scratch [] source.out,
        by omega, by simp [run], ?_, rfl⟩
      by_cases hequal : source.pc = program.length
      · simp only [step, state, hequal, compile_get_halt, Option.bind_some, Instr.effect]
      · have houtside := compile_get_outside extra program source.pc (by omega)
        simp only [step, state, houtside, Option.bind_none]
  | some instruction =>
      rw [hfetch] at hhalt
      simp only [Option.bind_some] at hhalt
      cases instruction with
      | halt =>
          let padding : Program := List.replicate 16 (.set 5 0)
          have hpaddingDef : paddedBody program.length source.pc Instr.halt = padding := rfl
          have hlinear : ∀ i ∈ padding, StraightLine i := by
            simp [padding, StraightLine]
          have hprefix : ∀ k, k < padding.length →
              (compile extra program)[location source.pc + k]? = padding[k]? := by
            intro k hk
            rw [← hpaddingDef]
            exact compile_get_paddedBody extra program source.pc Instr.halt hfetch k
              (by simpa [padding] using hk)
          rcases padding_execute (original := values) v 16 (location source.pc) source.mem scratch
              [] source.out (by omega) hadapter.compiler with
            ⟨nextScratch, _, _, _, hpadding⟩
          let final := state values (location source.pc + 16) source.mem nextScratch [] source.out
          have hrun : run (v + 1) (compile extra program) 16
              (state values (location source.pc) source.mem scratch [] source.out) = some final := by
            rw [show 16 = padding.length by simp [padding],
              run_eq_execute _ _ _ _ hlinear hprefix]
            exact hpadding
          have hbranch := compile_get_branch extra program source.pc Instr.halt hfetch 0 (by omega)
          simp only [Nat.add_zero, branch, List.getElem?_cons_zero] at hbranch
          refine ⟨16, final, by omega, hrun, ?_, rfl⟩
          simp only [step, final, state, hbranch, Option.bind_some, Instr.effect]
      | read address =>
          cases hremaining : source.inp with
          | nil =>
              have hcursor : cursor = values.length := by
                have hle := List.drop_eq_nil_iff.mp (hseq.symm.trans hremaining)
                have := hadapter.cursor_le
                omega
              subst cursor
              rcases TapeRamBufferedRead.read_exhausted (extra := extra) (memory := source.mem)
                  (output := source.out) hcapacity hfetch hadapter with
                ⟨final, hrun, hterminal, houtput⟩
              exact ⟨2, final, by omega, hrun, hterminal, houtput⟩
          | cons value rest => simp [Instr.effect, hremaining] at hhalt
      | set address value => simp [Instr.effect] at hhalt
      | load target addressCell => simp [Instr.effect] at hhalt
      | store addressCell valueCell => simp [Instr.effect] at hhalt
      | add target left right => simp [Instr.effect] at hhalt
      | sub target left right => simp [Instr.effect] at hhalt
      | mul target left right => simp [Instr.effect] at hhalt
      | div target left right => simp [Instr.effect] at hhalt
      | and target left right => simp [Instr.effect] at hhalt
      | shiftl target left right => simp [Instr.effect] at hhalt
      | not target sourceCell => simp [Instr.effect] at hhalt
      | jump target => simp [Instr.effect] at hhalt
      | jzero address target => simp [Instr.effect] at hhalt
      | write address => simp [Instr.effect] at hhalt
      | jeof target => simp [Instr.effect] at hhalt
      | inputLength address => simp [Instr.effect] at hhalt
      | inputLoad target addressCell => simp [Instr.effect] at hhalt

/-- Snapshot framed input once, then simulate every instruction of the full
Lax808846 machine using only the legacy instructions in the emitted program. -/
theorem runsTo_compile {v extra header time : Nat} {program : Program}
    {tail output : List Nat}
    (hlength : (header :: tail).length = header + extra)
    (hfit : ∀ value ∈ header :: tail, value < 2 ^ v)
    (hcapacity : (header :: tail).length + 32 < 2 ^ v)
    (hrun : RunsTo v program (header :: tail) output time) :
    ∃ physicalTime ≤ 18 * time + 6 * (header :: tail).length + 26,
      RunsTo (v + 1) (compile extra program) (header :: tail) output physicalTime := by
  rcases hrun with ⟨sourceSteps, sourceFinal, hsourceRun, hsourceHalt, houtput, htime⟩
  rcases TapeRamBufferedPrelude.compile_start v extra header tail program hcapacity hlength hfit with
    ⟨scratch, hadapter, hstart⟩
  let start := state (header :: tail) (location 0) (fun _ => 0) scratch [] []
  have hsimulates : Simulates v (header :: tail) (initState (header :: tail)) start := by
    refine ⟨0, scratch, rfl, by simp [initState], ?_, hadapter, rfl⟩
    exact TapeRamVirtualSimulation.normalized_init v (header :: tail)
  rcases simulation_run (extra := extra) hcapacity hfit hsimulates hsourceRun with
    ⟨runCost, runFinal, hrunCost, hsimulatedRun, hfinalSimulates⟩
  rcases simulation_halt (extra := extra) hcapacity hfinalSimulates hsourceHalt with
    ⟨haltCost, final, hhaltCost, hhaltRun, hterminal, hfinalOutput⟩
  have hterminalCost : terminalCost (compile extra program) final ≤ 1 := by
    unfold terminalCost
    split <;> omega
  let steps := 6 * (header :: tail).length + 9 + runCost + haltCost
  refine ⟨steps + terminalCost (compile extra program) final, by dsimp [steps]; omega,
    steps, final, ?_, hterminal, hfinalOutput.trans houtput, rfl⟩
  change run (v + 1) (compile extra program)
    (6 * (header :: tail).length + 9 + runCost + haltCost)
    (initState (header :: tail)) = some final
  rw [show 6 * (header :: tail).length + 9 + runCost + haltCost =
      (6 * (header :: tail).length + 9) + (runCost + haltCost) by omega,
    run_add, hstart, Option.bind_some, run_add, hsimulatedRun, Option.bind_some, hhaltRun]

end Lax759944Proofs.TapeRamBufferedSimulation
end

section
-- Lax759944Proofs.Legacy.RamComputes
-- Adapted 2026-09-15 from word-ram-v4-33 at 0aa87e1f6e6add4abe4f4e0aff8fe4a28950b2ea.
-- Namespace relocated for use as a proof-only intermediate; semantics unchanged.

/-!
A word RAM program computes a function of words within a time bound *T*
on a set *D* of admissible inputs if, started on any input *x* in *D* at
word length *w*, it halts after at most *T(x)* steps having written the
value of the function at *x* to its output tape. The bound is a function
of the input, so that bounds like "linear in the length of the input"
are stated by instantiating *T*.

# Formalization notes

The number of steps is the machine's own step count, so a time bound is
a statement about the *program*: nothing is annotated onto the program
and then trusted. Only inputs in `D` are constrained; a program is free
to do anything at all on malformed input, which is what a statement
about an algorithm on encoded objects should say.

The bound is stated elementarily — an explicit `T` that the step count
does not exceed — rather than through asymptotic notation. Asymptotics
would require a filter on inputs and would obscure, rather than clarify,
a statement that quantifies over encodings of every graph; a linear
bound is spelled out at the point of use as `c * (x.length + 1)` with an
explicit constant, a fixed-parameter bound as
`c * 2 ^ k * (x.length + 1)` with the parameter dependence written in,
the `+ 1` making both meaningful for the empty input as well.

The word length `w` is an explicit argument, and statements built on
this notion quantify it visibly, in the order
`∃ p, ∀ …, ∀ w, (word-length hypothesis) → ComputesInTime w p D f T`.
The program is quantified *before* the word length: one program that
works at every sufficiently large word length, so that `w` cannot
smuggle advice into the machine — a program chosen after `w` could hide
an arbitrary amount of information in its literals. This is the same
uniformity discipline the quantifier order enforces for the parameter of
a fixed-parameter bound.

Word-length hypotheses are written as explicit inequalities against
`2 ^ w` — `c * (x.length + 1) ≤ 2 ^ w`, or "every entry of `x` is less
than `2 ^ w`" — never through logarithms. This keeps the no-asymptotics
style of the surrounding statements and says exactly what a proof needs:
that the quantities the program manipulates fit into a word. Where
honesty requires it, the same fitting conditions appear in the
admissible set `D` itself, alongside the well-formedness conditions of
the encoding, since the machine reduces oversized input entries modulo
`2 ^ w` rather than rejecting them.

Only the timed notion is defined: every statement built on this machine
carries a bound, and plain computability is the special case in which
`T` is unconstrained.
-/

namespace Lax759944Proofs.Legacy.RamComputes

open Lax759944Proofs.Legacy.Ram

/-- At word length `w`, on every admissible input `x`, the program halts
within `T x` steps with output `f x`. -/
def ComputesInTime (w : ℕ) (p : Program) (D : Set (List ℕ))
    (f : List ℕ → List ℕ) (T : List ℕ → ℕ) : Prop :=
  ∀ x ∈ D, ∃ t ≤ T x, RunsTo w p x (f x) t

end Lax759944Proofs.Legacy.RamComputes
end

section
-- Lax808846.RamComputes
/-!
---
title: Computing a function within a time bound
type: definition
---
A word RAM program computes a function of words within a time bound *T*
on a set *D* of admissible inputs if, started on any input *x* in *D* at
word length *w*, it halts after at most *T(x)* instructions having written the
value of the function at *x* to its output tape. The bound is a function
of the input, so that bounds like "linear in the length of the input"
are stated by instantiating *T*.

# Formalization notes

The count includes explicit `halt` and exhausted `read`, but charges
nothing for an out-of-range program counter. Input is the supplied raw
list: there is no implicit header or marker. EOF testing and indexed
read-only input access, with original length metadata, are available
at unit cost, as specified in `Ram`. No initial input-loading scan is
charged. The complete append-only output must equal the function value.

The number of instructions comes from the machine semantics, so a time bound is
a statement about the *program*: nothing is annotated onto the program
and then trusted. Only inputs in `D` are constrained; a program is free
to do anything at all on malformed input, which is what a statement
about an algorithm on encoded objects should say.

The bound is stated elementarily — an explicit `T` that the step count
does not exceed — rather than through asymptotic notation. Asymptotics
would require a filter on inputs and would obscure, rather than clarify,
a statement that quantifies over encodings of every graph; a linear
bound is spelled out at the point of use as `c * (x.length + 1)` with an
explicit constant, a fixed-parameter bound as
`c * 2 ^ k * (x.length + 1)` with the parameter dependence written in,
the `+ 1` making both meaningful for the empty input as well.

The word length `w` is an explicit argument, and statements built on
this notion quantify it visibly, in the order
`∃ p, ∀ …, ∀ w, (word-length hypothesis) → ComputesInTime w p D f T`.
The program is quantified *before* the word length: one program that
works at every sufficiently large word length, so that `w` cannot
smuggle advice into the machine — a program chosen after `w` could hide
an arbitrary amount of information in its literals. This is the same
uniformity discipline the quantifier order enforces for the parameter of
a fixed-parameter bound.

Word-length hypotheses are written as explicit inequalities against
`2 ^ w` — `c * (x.length + 1) ≤ 2 ^ w`, or "every entry of `x` is less
than `2 ^ w`" — never through logarithms. This keeps the no-asymptotics
style of the surrounding statements and says exactly what a proof needs:
that the quantities the program manipulates fit into a word. Where
honesty requires it, the same fitting conditions appear in the
admissible set `D` itself, alongside the well-formedness conditions of
the encoding, since the machine reduces oversized input entries modulo
`2 ^ w` rather than rejecting them.

Only the timed notion is defined: every statement built on this machine
carries a bound, and plain computability is the special case in which
`T` is unconstrained.
-/

namespace Lax808846.RamComputes

open Lax808846.Ram

/-- At word length `w`, on every admissible input `x`, the program halts
within `T x` executed instructions with output `f x`. -/
def ComputesInTime (w : ℕ) (p : Program) (D : Set (List ℕ))
    (f : List ℕ → List ℕ) (T : List ℕ → ℕ) : Prop :=
  ∀ x ∈ D, ∃ t ≤ T x, RunsTo w p x (f x) t

end Lax808846.RamComputes
end

section
-- Lax759944Proofs.LegacyRamBridge
/-!
Checked embedding of the legacy sequential-input RAM into the RAM with
immutable indexed input and a separate output tape. This bridge lets existing
compiler implementations remain proof-internal while their generated programs
execute on `Lax808846.Ram`.

Every legacy instruction retains its meaning and program counter. The original
input is carried unchanged in the additional state field. The supplied list is
unchanged: this embedding adds no framing and performs no initial input scan.

The legacy `RunsTo` counts successful transitions. The current model also
charges an explicit `halt` or an exhausted `read`, so the current execution
cost is the legacy cost or one more. This distinction includes empty programs,
which still cost zero. No word-length or address-space enlargement is needed.
-/

namespace Lax759944Proofs.LegacyRamBridge

/-- Preserve each legacy instruction in the extended instruction set. -/
def embedInstr : Lax759944Proofs.Legacy.Ram.Instr → Lax808846.Ram.Instr
  | .set a n => .set a n
  | .load a b => .load a b
  | .store a b => .store a b
  | .add a b c => .add a b c
  | .sub a b c => .sub a b c
  | .mul a b c => .mul a b c
  | .div a b c => .div a b c
  | .and a b c => .and a b c
  | .shiftl a b c => .shiftl a b c
  | .not a b => .not a b
  | .jump l => .jump l
  | .jzero a l => .jzero a l
  | .halt => .halt
  | .read a => .read a
  | .write a => .write a

/-- Embed a program without changing instruction positions. -/
def embedProgram (p : Lax759944Proofs.Legacy.Ram.Program) : Lax808846.Ram.Program :=
  p.map embedInstr

/-- Add the immutable original input to a legacy state. -/
def embedState (input : List ℕ) (s : Lax759944Proofs.Legacy.Ram.State) :
    Lax808846.Ram.State where
  pc := s.pc
  mem := s.mem
  input := input
  inp := s.inp
  out := s.out

@[simp] theorem embedProgram_length (p : Lax759944Proofs.Legacy.Ram.Program) :
    (embedProgram p).length = p.length := by
  simp [embedProgram]

@[simp] theorem embed_initState (input : List ℕ) :
    embedState input (Lax759944Proofs.Legacy.Ram.initState input) =
      Lax808846.Ram.initState input := rfl

/-- One instruction preserves the state embedding, including input storage. -/
theorem effect_embed (w : ℕ) (i : Lax759944Proofs.Legacy.Ram.Instr)
    (input : List ℕ) (s : Lax759944Proofs.Legacy.Ram.State) :
    (embedInstr i).effect w (embedState input s) =
      (i.effect w s).map (embedState input) := by
  cases i <;> try rfl
  case read a =>
    cases hinp : s.inp <;>
      simp [embedInstr, embedState, Lax759944Proofs.Legacy.Ram.Instr.effect,
        Lax808846.Ram.Instr.effect, hinp]
    rfl

/-- Instruction fetch commutes with the embedding at every program counter. -/
theorem step_embed (w : ℕ) (p : Lax759944Proofs.Legacy.Ram.Program)
    (input : List ℕ) (s : Lax759944Proofs.Legacy.Ram.State) :
    Lax808846.Ram.step w (embedProgram p) (embedState input s) =
      (Lax759944Proofs.Legacy.Ram.step w p s).map (embedState input) := by
  simp only [Lax808846.Ram.step, embedProgram, embedState,
    List.getElem?_map, Lax759944Proofs.Legacy.Ram.step]
  cases hfetch : p[s.pc]? with
  | none => rfl
  | some i => exact effect_embed w i input s

/-- Successful transitions are preserved exactly at the same word length. -/
theorem run_embed (w : ℕ) (p : Lax759944Proofs.Legacy.Ram.Program)
    (t : ℕ) (input : List ℕ) (s : Lax759944Proofs.Legacy.Ram.State) :
    Lax808846.Ram.run w (embedProgram p) t (embedState input s) =
      (Lax759944Proofs.Legacy.Ram.run w p t s).map (embedState input) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
      simp only [Lax808846.Ram.run, Lax759944Proofs.Legacy.Ram.run, step_embed]
      cases hstep : Lax759944Proofs.Legacy.Ram.step w p s with
      | none => rfl
      | some s' => exact ih s'

/-- A legacy computation incurs at most one additional terminal instruction. -/
theorem runsTo {w t : ℕ} {p : Lax759944Proofs.Legacy.Ram.Program}
    {input output : List ℕ}
    (h : Lax759944Proofs.Legacy.Ram.RunsTo w p input output t) :
    ∃ u, t ≤ u ∧ u ≤ t + 1 ∧
      Lax808846.Ram.RunsTo w (embedProgram p) input output u := by
  obtain ⟨s, hrun, hhalt, hout⟩ := h
  let cost := Lax808846.Ram.terminalCost (embedProgram p) (embedState input s)
  have hcost : cost ≤ 1 := by
    simp only [cost, Lax808846.Ram.terminalCost]
    split <;> omega
  refine ⟨t + cost, by omega, by omega, t, embedState input s, ?_, ?_, hout, rfl⟩
  · simpa [hrun] using run_embed w p t input (Lax759944Proofs.Legacy.Ram.initState input)
  · simpa [hhalt] using step_embed w p input s

/-- Transfer a time bound to the current RAM, including its terminal cost. -/
theorem computesInTime {w : ℕ} {p : Lax759944Proofs.Legacy.Ram.Program}
    {D : Set (List ℕ)} {f : List ℕ → List ℕ} {T : List ℕ → ℕ}
    (h : Lax759944Proofs.Legacy.RamComputes.ComputesInTime w p D f T) :
    Lax808846.RamComputes.ComputesInTime w (embedProgram p) D f
      (fun input => T input + 1) := by
  intro input hinput
  obtain ⟨t, ht, hrun⟩ := h input hinput
  obtain ⟨u, _, hu, hnew⟩ := runsTo hrun
  exact ⟨u, by change u ≤ T input + 1; omega, hnew⟩

end Lax759944Proofs.LegacyRamBridge
end

section
-- Lax759944Proofs.LegacyRamProjection
/-!
Projection of executions using only the historical instruction set.
The restriction applies to a compiler's generated code, never to a public
computability predicate. It is intended for input-buffer compilers that
implement indexed input and EOF with ordinary memory operations.
-/

namespace Lax759944Proofs.LegacyRamProjection

open LegacyRamBridge

/-- Exactly the instructions represented by the internal sequential machine. -/
def IsLegacy : Lax808846.Ram.Instr → Prop
  | .jeof _ | .inputLength _ | .inputLoad _ _ => False
  | _ => True

/-- Project instruction syntax. Unsupported cases are never used under
`IsLegacy`; they are mapped to halt to keep this function total. -/
def eraseInstr : Lax808846.Ram.Instr → Legacy.Ram.Instr
  | .set a n => .set a n
  | .load a b => .load a b
  | .store a b => .store a b
  | .add a b c => .add a b c
  | .sub a b c => .sub a b c
  | .mul a b c => .mul a b c
  | .div a b c => .div a b c
  | .and a b c => .and a b c
  | .shiftl a b c => .shiftl a b c
  | .not a b => .not a b
  | .jump l => .jump l
  | .jzero a l => .jzero a l
  | .halt => .halt
  | .read a => .read a
  | .write a => .write a
  | .jeof _ | .inputLength _ | .inputLoad _ _ => .halt

def eraseProgram (p : Lax808846.Ram.Program) : Legacy.Ram.Program :=
  p.map eraseInstr

theorem embed_erase_instr {i : Lax808846.Ram.Instr} (hi : IsLegacy i) :
    embedInstr (eraseInstr i) = i := by
  cases i <;> simp_all [IsLegacy, eraseInstr, embedInstr]

theorem embed_erase_program {p : Lax808846.Ram.Program}
    (hp : ∀ i ∈ p, IsLegacy i) : embedProgram (eraseProgram p) = p := by
  simp only [embedProgram, eraseProgram, List.map_map]
  calc
    p.map (embedInstr ∘ eraseInstr) = p.map id :=
      List.map_congr_left (fun i hi => embed_erase_instr (hp i hi))
    _ = p := List.map_id p

/-- An execution of an embedded program projects to a legacy execution.
Only the optional final terminal charge is removed. -/
theorem runsTo_embed {w t : ℕ} {p : Legacy.Ram.Program}
    {input output : List ℕ}
    (h : Lax808846.Ram.RunsTo w (embedProgram p) input output t) :
    ∃ k ≤ t, Legacy.Ram.RunsTo w p input output k := by
  obtain ⟨k, s, hr, hh, ho, ht⟩ := h
  have hr' := run_embed w p k input (Legacy.Ram.initState input)
  rw [embed_initState] at hr'
  cases he : Legacy.Ram.run w p k (Legacy.Ram.initState input) with
  | none => simp [he, hr] at hr'
  | some q =>
      have hs : embedState input q = s := by
        simpa [he, hr] using hr'.symm
      subst s
      refine ⟨k, by omega, q, he, ?_, ho⟩
      have hh' := step_embed w p input q
      rw [hh] at hh'
      cases hs : Legacy.Ram.step w p q with
      | none => rfl
      | some q' => simp [hs] at hh'

/-- The full new machine may execute the generated code; the compiler's
syntactic invariant suffices to recover a checked legacy execution. -/
theorem runsTo_erase {w t : ℕ} {p : Lax808846.Ram.Program}
    {input output : List ℕ} (hp : ∀ i ∈ p, IsLegacy i)
    (h : Lax808846.Ram.RunsTo w p input output t) :
    ∃ k ≤ t, Legacy.Ram.RunsTo w (eraseProgram p) input output k := by
  apply runsTo_embed
  simpa [embed_erase_program hp] using h

end Lax759944Proofs.LegacyRamProjection
end

section
-- Lax759944Proofs.TapeRamBufferedLegacy
namespace Lax759944Proofs.TapeRamBufferedLegacy

open Lax808846.Ram LegacyRamProjection TapeRamBufferedCompiler

theorem initializationCode_isLegacy (extra : Nat) :
    ∀ i ∈ initializationCode extra, IsLegacy i := by
  simp [initializationCode, TapeRamVirtualCompiler.initializationCode, IsLegacy]

theorem body_isLegacy (programLength pc : Nat) (instruction : Instr) :
    ∀ i ∈ body programLength pc instruction, IsLegacy i := by
  cases instruction <;>
    simp [body, readBody, inputLoadBody, TapeRamVirtualCompiler.body,
      TapeRamVirtualCompiler.readCell, TapeRamVirtualCompiler.writeCell, IsLegacy]

theorem paddedBody_isLegacy (programLength pc : Nat) (instruction : Instr) :
    ∀ i ∈ paddedBody programLength pc instruction, IsLegacy i := by
  intro i hi
  rcases List.mem_append.mp hi with hi | hi
  · exact body_isLegacy programLength pc instruction i hi
  · have heq := (List.mem_replicate.mp hi).2
    subst i
    trivial

theorem branch_isLegacy (pc : Nat) (instruction : Instr) :
    ∀ i ∈ branch pc instruction, IsLegacy i := by
  cases instruction <;> simp [branch, IsLegacy]

theorem blocks_isLegacy (programLength pc : Nat) (program : Program) :
    ∀ i ∈ blocks programLength pc program, IsLegacy i := by
  induction program generalizing pc with
  | nil => simp [blocks]
  | cons instruction rest ih =>
      intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · rcases List.mem_append.mp hi with hi | hi
        · exact paddedBody_isLegacy programLength pc instruction i hi
        · exact branch_isLegacy pc instruction i hi
      · exact ih (pc + 1) i hi

/-- The buffer compiler eliminates all extended input instructions. -/
theorem compile_isLegacy (extra : Nat) (program : Program) :
    ∀ i ∈ compile extra program, IsLegacy i := by
  intro i hi
  rcases List.mem_append.mp hi with hi | hi
  · rcases List.mem_append.mp hi with hi | hi
    · exact initializationCode_isLegacy extra i hi
    · exact blocks_isLegacy program.length 0 program i hi
  · have heq : i = .halt := by simpa using hi
    subst i
    trivial

/-- The internal program implementing the buffered extended RAM. -/
def lower (extra : Nat) (program : Program) : Legacy.Ram.Program :=
  eraseProgram (compile extra program)

theorem embed_lower (extra : Nat) (program : Program) :
    LegacyRamBridge.embedProgram (lower extra program) = compile extra program :=
  embed_erase_program (compile_isLegacy extra program)

theorem runsTo_lower {extra w t : Nat} {program : Program} {input output : List Nat}
    (h : RunsTo w (compile extra program) input output t) :
    ∃ k ≤ t, Legacy.Ram.RunsTo w (lower extra program) input output k :=
  runsTo_erase (compile_isLegacy extra program) h

end Lax759944Proofs.TapeRamBufferedLegacy
end

section
-- Lax759944Proofs.TapeRamNativeLowering
namespace Lax759944Proofs.TapeRamNativeLowering

/-- Lower every instruction of the current RAM on the native length-prefixed
input convention to the verified sequential-machine implementation. -/
def lower (program : Lax808846.Ram.Program) : Legacy.Ram.Program :=
  TapeRamBufferedLegacy.lower 1 program

/-- The complete native-input lowerer contract, including the counted input
snapshot and the one-bit enlargement separating virtual and scratch cells. -/
theorem runsTo (program : Lax808846.Ram.Program) (v : Nat)
    (input output : List Nat) (time : Nat)
    (hfit : ∀ value ∈ input.length :: input, value < 2 ^ v)
    (hcapacity : input.length + 33 < 2 ^ v)
    (hrun : Lax808846.Ram.RunsTo v program (input.length :: input) output time) :
    ∃ legacyTime ≤ 18 * time + 6 * (input.length + 1) + 26,
      Legacy.Ram.RunsTo (v + 1) (lower program)
        (input.length :: input) output legacyTime := by
  obtain ⟨physicalTime, htime, hphysical⟩ :=
    TapeRamBufferedSimulation.runsTo_compile (extra := 1)
      (header := input.length) (tail := input) (by simp) hfit (by simpa [Nat.add_assoc] using hcapacity) hrun
  obtain ⟨legacyTime, hlegacyTime, hlegacy⟩ := TapeRamBufferedLegacy.runsTo_lower hphysical
  exact ⟨legacyTime, hlegacyTime.trans htime, hlegacy⟩

end Lax759944Proofs.TapeRamNativeLowering
end

open Lax759944.BinaryWordEncoding Polynomial Turing
open Lax759944Proofs

theorem solution
    (program : Lax808846.Ram.Program) (wordBound : Polynomial ℕ) :
    ∃ (H : TM2ComputableAux Symbol Symbol)
        (widthOverhead timeOverhead : Polynomial ℕ),
      (∀ n, wordBound.eval n ≤ widthOverhead.eval n) ∧
        ∀ (input output : List ℕ) (time : ℕ),
          Lax759944.RamPolytime.FitsInWords (wordBound.eval (bitSize input))
              ((input.length :: input) ++ output) →
            Lax808846.Ram.RunsTo (widthOverhead.eval (bitSize input)) program
                (input.length :: input) output time →
              Nonempty (TM2OutputsInTime H.tm
                (List.map H.inputAlphabet.invFun (encode input))
                (some (List.map H.outputAlphabet.invFun (encode output)))
                (timeOverhead.eval (bitSize input + time))) := by
  have length_le (x : List ℕ) : x.length ≤ bitSize x := by
    induction x with
    | nil => simp [bitSize,encode]
    | cons a x ih =>
      have hc : bitSize (a::x) = a.bits.length + 1 + bitSize x := by
        simp [bitSize,encode,encodeNat,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      rw [hc,List.length_cons];omega
  obtain ⟨H,W,_,hw,run⟩ := TapeRamGenericTime.genericTime_of_lowering_finite_explicit
    TapeRamNativeLowering.lower TapeRamNativeLowering.runsTo length_le program wordBound
  exact ⟨H,W,_,hw,run⟩
