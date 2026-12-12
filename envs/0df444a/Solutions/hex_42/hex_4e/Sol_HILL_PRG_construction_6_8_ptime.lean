-- Prove2me | solution 1 for HILL.PRG.construction_6_8_ptime
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T01:23:49.543414+00:00
-- url     : https://prove2.me/submissions/fab30b84-317a-45d4-8191-dc2e55d8a0c3

import Theorems.hex_f5.hex_51.Thm_HILL_PRG_batch_calls_polytime
import Definitions.hex_b6.hex_13.Def_HILL_PRG_Constructions
import Definitions.hex_fd.hex_67.Def_HILL_PRG_Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Definitions.hex_49.hex_f4.Def_PricingWithTips3DM_0b2f8d1d07e5b5a6b6ac84b8
import Definitions.hex_81.hex_a1.Def_PricingWithTips3DM_693ce23dec6dc45ed34c4fb1
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.List.Induction
import Mathlib.Data.List.TakeDrop
import Definitions.hex_46.hex_07.Def_PricingWithTips3DM_d8886977e67d59ff4f35de9d
import Definitions.hex_91.hex_23.Def_PricingWithTips3DM_3799fd79c9b0b4d68c438353
import Definitions.hex_23.hex_d5.Def_PricingWithTips3DM_4901b5edb9039a7b71dab674
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-
TM2 word codecs, composition helpers, arithmetic and formatter adapted from
kmehltretter82, Prove2Me submission 60ed1103-ce11-4840-9993-39c0c8f7a32d
for HILL.PRG.false_entropy_to_pseudoentropy_with_gap (Apache-2.0).
The indexed mapper below modifies the affine-row formatter to emit successively
longer unary row indices together with the same arbitrary binary input.
-/
namespace HILL.PRG.MachineContracts

/-- Escape data bits so a zero at a token boundary terminates a word. -/
def quoteBits (w : Bits) : Bits :=
  w.flatMap (fun b => [true, b])

/-- Every word, including an empty word, pays for one delimiter. -/
def encodeWords (ws : List Bits) : Bits :=
  ws.flatMap (fun w => quoteBits w ++ [false])

/-- A new word-level subroutine compiler; not a finite-alphabet symbol map. -/
def BatchCallsContract : Prop :=
  ∀ (M : Bits → Bits), PolyTimeComputable M →
    ∃ B : Bits → Bits, PolyTimeComputable B ∧
      ∀ (n a : ℕ) (xs : List Bits),
        B (encAdvice n a (encodeWords xs)) =
          encodeWords (xs.map (fun x => M (encAdvice n a x)))

end HILL.PRG.MachineContracts
section HILL416_WordCodecs

namespace HILL.PRG.WordCodecs

open MachineContracts CLRS.Chapter34.Turing.PolyBuilder

private def unquoteSpec : StatefulFlatMapSpec Bool Bool Bool where
  initial := false
  action dataBit bit := if dataBit then ([bit], false) else ([], bit)
  finish _ := []

/-- Drop word separators and undo the bit escaping in a framed stream. -/
def unquoteWords : Bits → Bits := rewriteStatefulFlatMap unquoteSpec

theorem unquoteWords_polytime : PolyTimeComputable unquoteWords :=
  ⟨statefulFlatMap_computableInPolyTime unquoteSpec⟩

private theorem unquote_quote (w suffix : Bits) :
    rewriteStatefulFlatMapFrom unquoteSpec false (quoteBits w ++ suffix) =
      w ++ rewriteStatefulFlatMapFrom unquoteSpec false suffix := by
  induction w with
  | nil => rfl
  | cons b rest ih =>
    change b :: rewriteStatefulFlatMapFrom unquoteSpec false (quoteBits rest ++ suffix) = _
    rw [ih]
    rfl

theorem unquoteWords_encodeWords (w : List Bits) :
    unquoteWords (encodeWords w) = w.flatten := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [show encodeWords (x :: xs) = quoteBits x ++ false :: encodeWords xs by
      simp [encodeWords, List.append_assoc]]
    change rewriteStatefulFlatMapFrom unquoteSpec false
      (quoteBits x ++ false :: encodeWords xs) = x ++ xs.flatten
    rw [unquote_quote]
    exact congrArg (x ++ ·) ih

private def parameterSpec : StatefulFlatMapSpec Bool Bool Bool where
  initial := true
  action active bit := if active && bit then ([true], true) else ([], false)
  finish _ := []

/-- Read the first unary field. -/
def unaryParameter : Bits → Bits := rewriteStatefulFlatMap parameterSpec

theorem unaryParameter_polytime : PolyTimeComputable unaryParameter :=
  ⟨statefulFlatMap_computableInPolyTime parameterSpec⟩

private theorem parameterSpec_inactive (w : Bits) :
    rewriteStatefulFlatMapFrom parameterSpec false w = [] := by
  induction w with
  | nil => rfl
  | cons b rest ih => exact ih

private theorem parameterSpec_replicate (n : ℕ) (w : Bits) :
    rewriteStatefulFlatMapFrom parameterSpec true (List.replicate n true ++ w) =
      List.replicate n true ++ rewriteStatefulFlatMapFrom parameterSpec true w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    exact congrArg (true :: ·) ih

theorem unaryParameter_replicate (n : ℕ) (w : Bits) :
    unaryParameter (List.replicate n true ++ false :: w) = List.replicate n true := by
  unfold unaryParameter rewriteStatefulFlatMap
  change rewriteStatefulFlatMapFrom parameterSpec true
    (List.replicate n true ++ false :: _) = _
  rw [parameterSpec_replicate]
  change List.replicate n true ++ rewriteStatefulFlatMapFrom parameterSpec false _ = _
  simp [parameterSpec_inactive]

theorem unaryParameter_encAdvice (n a : ℕ) (w : Bits) :
    unaryParameter (encAdvice n a w) = List.replicate n true :=
  unaryParameter_replicate n (List.replicate a true ++ false :: w)

private def headerSpec (preserve : Bool) : StatefulFlatMapSpec (Fin 3) Bool Bool where
  initial := 0
  action mode bit :=
    if mode = 2 then (if preserve then [] else [bit], mode)
    else (if preserve then [bit] else [], if bit then mode else mode + 1)
  finish _ := []

/-- Keep one side of the split after the second unary field. -/
def splitAdviceHeader (preserve : Bool) : Bits → Bits :=
  rewriteStatefulFlatMap (headerSpec preserve)

theorem splitAdviceHeader_polytime (preserve : Bool) :
    PolyTimeComputable (splitAdviceHeader preserve) :=
  ⟨statefulFlatMap_computableInPolyTime (headerSpec preserve)⟩

private theorem headerSpec_replicate (preserve : Bool) (mode : Fin 3) (hn : mode ≠ 2)
    (n : ℕ) (w : Bits) :
    rewriteStatefulFlatMapFrom (headerSpec preserve) mode (List.replicate n true ++ w) =
      (if preserve then List.replicate n true else []) ++
        rewriteStatefulFlatMapFrom (headerSpec preserve) mode w := by
  induction n with
  | zero => cases preserve <;> rfl
  | succ n ih =>
    cases preserve <;>
      simp [List.replicate_succ, rewriteStatefulFlatMapFrom, headerSpec, hn] at ih ⊢ <;>
      rw [ih]

private theorem headerSpec_payload (preserve : Bool) (w : Bits) :
    rewriteStatefulFlatMapFrom (headerSpec preserve) 2 w = if preserve then [] else w := by
  induction w with
  | nil => cases preserve <;> rfl
  | cons b rest ih =>
    cases preserve <;>
      simp [rewriteStatefulFlatMapFrom, headerSpec] at ih ⊢ <;>
      rw [ih]

theorem splitAdviceHeader_encAdvice (preserve : Bool) (n a : ℕ) (w : Bits) :
    splitAdviceHeader preserve (encAdvice n a w) = if preserve then encAdvice n a [] else w := by
  unfold splitAdviceHeader rewriteStatefulFlatMap
  change rewriteStatefulFlatMapFrom (headerSpec preserve) 0
    (List.replicate n true ++ false :: (List.replicate a true ++ false :: w)) = _
  rw [headerSpec_replicate preserve 0 (by decide)]
  have hOne :
      rewriteStatefulFlatMapFrom (headerSpec preserve) 0
        (false :: (List.replicate a true ++ false :: w)) =
      (if preserve then [false] else []) ++
        rewriteStatefulFlatMapFrom (headerSpec preserve) 1 (List.replicate a true ++ false :: w) := by
    cases preserve <;> rfl
  have hTwo : rewriteStatefulFlatMapFrom (headerSpec preserve) 1 (false :: w) =
      (if preserve then [false] else []) ++
        rewriteStatefulFlatMapFrom (headerSpec preserve) 2 w := by
    cases preserve <;> rfl
  rw [hOne, headerSpec_replicate preserve 1 (by decide), hTwo, headerSpec_payload]
  cases preserve <;> simp [encAdvice, enc]

/-- Serial calls with the encoded inputs and unframed concatenated outputs. -/
theorem plainBatchCalls_of_batchCalls (hBatch : BatchCallsContract)
    (M : Bits → Bits) (hM : PolyTimeComputable M) :
    ∃ Q : Bits → Bits, PolyTimeComputable Q ∧
      ∀ n a (xs : List Bits),
        Q (encAdvice n a (encodeWords xs)) =
          (xs.map fun x => M (encAdvice n a x)).flatten := by
  obtain ⟨B, ⟨hB⟩, hEq⟩ := hBatch M hM
  obtain ⟨hU⟩ := unquoteWords_polytime
  refine ⟨unquoteWords ∘ B, Turing.TM2Comp.TM2ComputableInPolyTime.comp_scratch hB hU, ?_⟩
  intro n a ws
  rw [Function.comp_apply, hEq n a ws, unquoteWords_encodeWords]

end HILL.PRG.WordCodecs

end HILL416_WordCodecs

section HILL416_RepeatInput

namespace HILL.PRG

open CLRS.Chapter34.Turing.PolyBuilder WordCodecs
open Turing.TM2Comp

private def bitToFrame (b : Bool) : UnaryFrameSym := if b then .tick else .separator
private def frameToBit (s : UnaryFrameSym) : Bool := s == .tick

private theorem frameToBit_bitToFrame (b : Bool) : frameToBit (bitToFrame b) = b := by
  cases b <;> rfl

private def symbolMap {A B : Type} (f : A → B) : LoopBody A B :=
  ⟨fun x => [f x], fun _ => 1, fun _ => by simp⟩

private theorem symbolMap_apply {A B : Type} (f : A → B) (xs : List A) :
    xs.flatMap (symbolMap f).emit = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (f x :: ·) ih

/-- Concatenate two complete outputs by running both evaluators on the same input. -/
theorem polytime_append {f g : Bits → Bits} (hf : PolyTimeComputable f)
    (hg : PolyTimeComputable g) : PolyTimeComputable (fun w => f w ++ g w) := by
  obtain ⟨F⟩ := hf
  obtain ⟨G⟩ := hg
  let encoder := boundedLoop_computableInPolyTime (symbolMap bitToFrame)
  let decoder := boundedLoop_computableInPolyTime (symbolMap frameToBit)
  let left := Classical.choice (TM2ComputableInPolyTime.comp_scratch F encoder)
  let right := Classical.choice (TM2ComputableInPolyTime.comp_scratch G encoder)
  let pair := unaryFrameSameInputConcat_computableInPolyTime left right
  have full := TM2ComputableInPolyTime.comp_scratch pair decoder
  have hRound (w : Bits) : (w.map bitToFrame).map frameToBit = w := by
    simp [List.map_map, Function.comp_def, frameToBit_bitToFrame]
  simpa only [Levin2003.PolyTimeComputable, Function.comp_def, symbolMap_apply, List.map_append, hRound]
    using full

theorem polytime_comp {f g : Bits → Bits} (hf : PolyTimeComputable f)
    (hg : PolyTimeComputable g) : PolyTimeComputable (g ∘ f) := by
  obtain ⟨F⟩ := hf
  obtain ⟨G⟩ := hg
  exact TM2ComputableInPolyTime.comp_scratch F G

end HILL.PRG
end HILL416_RepeatInput
section HILL416_BlockFormatter

set_option backward.isDefEq.respectTransparency.types false

namespace HILL.PRG.BlockFormatter

open Turing StateTransition MachineContracts

noncomputable section

inductive Tape
  | input | widthA | widthB | count | outRev | output
  deriving DecidableEq, Fintype

inductive HeaderField
  | width | count | parameter | advice
  deriving DecidableEq, Fintype

inductive Label
  | read (field : HeaderField)
  | next (side : Bool)
  | block (side : Bool)
  | clearInput | clearA | clearB | reverseOutput
  deriving DecidableEq, Fintype

private abbrev Γ : Tape → Type := fun _ => Bool
private abbrev Stmt := TM2.Stmt Γ Label (Option Bool)
private abbrev Cfg := TM2.Cfg Γ Label (Option Bool)

private def jump (label : Label) : Stmt := .load (fun _ => none) (.goto (fun _ => label))

private def write (t : Tape) (b : Bool) (next : Stmt) : Stmt := .push t (fun _ => b) next

private def pop (t : Tape) (empty : Stmt) (bit : Bool → Stmt) : Stmt :=
  .pop t (fun _ b => b)
    (.branch Option.isSome (.branch (fun b => b.getD false) (bit true) (bit false)) empty)

private def has (t : Tape) (empty item : Stmt) : Stmt := pop t empty (fun _ => item)

private def active (side : Bool) : Tape := if side then .widthB else .widthA

private def afterHeader : HeaderField → Label
  | .width => .read .count
  | .count => .read .parameter
  | .parameter => .read .advice
  | .advice => .next false

private def readTrue : HeaderField → Stmt
  | .width => write .widthA true (jump (.read .width))
  | .count => write .count true (jump (.read .count))
  | .parameter => write .outRev true (jump (.read .parameter))
  | .advice => write .outRev true (jump (.read .advice))

private def readEnd (field : HeaderField) : Stmt :=
  match field with
  | .width | .count => jump (afterHeader field)
  | .parameter | .advice => write .outRev false (jump (afterHeader field))

private def emitBit (b : Bool) (next : Stmt) : Stmt :=
  write .outRev true (write .outRev b next)

private def program : Label → Stmt
  | .read field => pop .input (readEnd field) (fun b => if b then readTrue field else readEnd field)
  | .next s => has .count (jump .clearInput) (jump (.block s))
  | .block s =>
    has (active s) (write .outRev false (jump (.next !s)))
      (write (active !s) true
        (pop .input (emitBit false (jump (.block s))) (fun b => emitBit b (jump (.block s)))))
  | .clearInput => has .input (jump .clearA) (jump .clearInput)
  | .clearA => has .widthA (jump .clearB) (jump .clearA)
  | .clearB => has .widthB (jump .reverseOutput) (jump .clearB)
  | .reverseOutput =>
    pop .outRev (.load (fun _ => none) .halt) (fun b => write .output b (jump .reverseOutput))

private abbrev step := TM2.step program

private def stk (input a b count rev out : Bits) : Tape → Bits
  | .input => input
  | .widthA => a
  | .widthB => b
  | .count => count
  | .outRev => rev
  | .output => out

private def cfg (l : Label) (input a b count rev out : Bits) : Cfg :=
  ⟨some l, none, stk input a b count rev out⟩

private def done (out : Bits) : Cfg := ⟨none, none, stk [] [] [] [] [] out⟩

private def bankCfg (l : Label) (side : Bool) (input live spare count rev : Bits) : Cfg :=
  if side then cfg l input spare live count rev [] else cfg l input live spare count rev []

private def machine : FinTM2 where
  K := Tape
  k₀ := .input
  k₁ := .output
  Γ := Γ
  Λ := Label
  main := .read .width
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := program

private abbrev Run (x y : Cfg) (n : ℕ) := EvalsToInTime step x (some y) n

private def one {x y : Cfg} (h : step x = some y) : Run x y 1 :=
  ⟨⟨1, h⟩, le_rfl⟩

private def seq {a b c : Cfg} {m n : ℕ} (x : Run a b m) (y : Run b c n) : Run a c (m+n) :=
  ⟨(EvalsToInTime.trans _ _ _ _ _ _ x y).toEvalsTo,
    (Nat.add_le_add y.steps_le_m x.steps_le_m).trans_eq (Nat.add_comm _ _)⟩

private def relax {a b : Cfg} {m n : ℕ} (h : Run a b m) (hle : m ≤ n) : Run a b n :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hle⟩

private theorem read_width (xs a b count rev out : Bits) :
    step (cfg (.read .width) (true :: xs) a b count rev out) =
      some (cfg (.read .width) xs (true :: a) b count rev out) := by
  (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem read_count (xs a b count rev out : Bits) :
    step (cfg (.read .count) (true :: xs) a b count rev out) =
      some (cfg (.read .count) xs a b (true :: count) rev out) := by
  (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem copy_header (field : HeaderField) (hf : field = .parameter ∨ field = .advice)
    (xs a b count rev out : Bits) :
    step (cfg (.read field) (true :: xs) a b count rev out) =
      some (cfg (.read field) xs a b count (true :: rev) out) := by
  rcases hf with rfl | rfl <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem finish_header (field : HeaderField) (xs a b count rev out : Bits) :
    step (cfg (.read field) (false :: xs) a b count rev out) =
      some (cfg (afterHeader field) xs a b count
        (if field = .parameter ∨ field = .advice then false :: rev else rev) out) := by
  cases field <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem finish_missing_header (field : HeaderField) (a b count rev out : Bits) :
    step (cfg (.read field) [] a b count rev out) =
      some (cfg (afterHeader field) [] a b count
        (if field = .parameter ∨ field = .advice then false :: rev else rev) out) := by
  cases field <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem start_block (side : Bool) (input activeWidth inactiveWidth count rev : Bits) :
    step (bankCfg (.next side) side input activeWidth inactiveWidth (true :: count) rev) =
      some (bankCfg (.block side) side input activeWidth inactiveWidth count rev) := by
  cases side <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem emit_block_bit (side : Bool) (input live spare count rev : Bits) :
    step (bankCfg (.block side) side input (true :: live) spare count rev) =
      some (bankCfg (.block side) side input.tail live (true :: spare) count (input.headD false :: true :: rev)) := by
  cases side <;> cases input with
  | nil => (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))
  | cons b xs => cases b <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem end_block (side : Bool) (input spare count rev : Bits) :
    step (bankCfg (.block side) side input [] spare count rev) =
      some (bankCfg (.next !side) (!side) input spare [] count (false :: rev)) := by
  cases side <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private def unary : Bits → ℕ × Bits
  | [] => (0, [])
  | false :: xs => (0, xs)
  | true :: xs => let q := unary xs; (q.1 + 1, q.2)

private theorem unary_size (x : Bits) : (unary x).1 + (unary x).2.length ≤ x.length := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    cases b <;> simp [unary]
    omega

private theorem unary_field (t : ℕ) (x : Bits) :
    unary (List.replicate t true ++ false :: x) = (t, x) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [List.replicate_succ, unary, ih]

private theorem move_true (n : ℕ) (tail : Bits) :
    List.replicate n true ++ true :: tail = true :: (List.replicate n true ++ tail) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

private def readWidthRun (xs a b count rev out : Bits) :
    let q := unary xs
    Run (cfg (.read .width) xs a b count rev out)
      (cfg (.read .count) q.2 (List.replicate q.1 true ++ a) b count rev out) (q.1+1) := by
  induction xs generalizing a with
  | nil => exact one (finish_missing_header .width a b count rev out)
  | cons bit xs ih =>
    cases bit with
    | false => exact one (finish_header .width xs a b count rev out)
    | true =>
      simpa only [unary, List.replicate_succ, List.cons_append, move_true, Nat.add_comm 1 ((unary xs).1+1)] using
        seq (one (read_width xs a b count rev out)) (ih (true :: a))

private def readCountRun (xs a b count rev out : Bits) :
    let q := unary xs
    Run (cfg (.read .count) xs a b count rev out)
      (cfg (.read .parameter) q.2 a b (List.replicate q.1 true ++ count) rev out) (q.1+1) := by
  induction xs generalizing count with
  | nil => exact one (finish_missing_header .count a b count rev out)
  | cons bit xs ih =>
    cases bit with
    | false => exact one (finish_header .count xs a b count rev out)
    | true =>
      simpa only [unary, List.replicate_succ, List.cons_append, move_true, Nat.add_comm 1 ((unary xs).1+1)] using
        seq (one (read_count xs a b count rev out)) (ih (true :: count))

private def copyHeaderRun (field : HeaderField) (hf : field = .parameter ∨ field = .advice)
    (xs a b count rev out : Bits) :
    let q := unary xs
    Run (cfg (.read field) xs a b count rev out)
      (cfg (afterHeader field) q.2 a b count (false :: (List.replicate q.1 true ++ rev)) out) (q.1+1) := by
  induction xs generalizing rev with
  | nil => simpa [unary, hf] using one (finish_missing_header field a b count rev out)
  | cons bit xs ih =>
    cases bit with
    | false => simpa [unary, hf] using one (finish_header field xs a b count rev out)
    | true =>
      simpa only [unary, List.replicate_succ, List.cons_append, move_true, Nat.add_comm 1 ((unary xs).1+1)] using
        seq (one (copy_header field hf xs a b count rev out)) (ih (true :: rev))

/-- Take exactly `width` bits, supplying zeroes when a malformed input ends early. -/
private def readBlock : ℕ → Bits → Bits × Bits
  | 0, xs => ([], xs)
  | n + 1, xs =>
    let remaining := readBlock n xs.tail
    (xs.headD false :: remaining.1, remaining.2)

private theorem readBlock_length (n : ℕ) (xs : Bits) : (readBlock n xs).1.length = n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => simp [readBlock, ih]

private theorem readBlock_rest_length (n : ℕ) (xs : Bits) : (readBlock n xs).2.length ≤ xs.length := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    exact (ih xs.tail).trans (by cases xs <;> simp)

private theorem readBlock_append (xs tail : Bits) :
    readBlock xs.length (xs ++ tail) = (xs, tail) := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [readBlock, ih]

private def blockRun (side : Bool) (n : ℕ) (xs spare count rev : Bits) :
    let q := readBlock n xs
    Run (bankCfg (.block side) side xs (List.replicate n true) spare count rev)
      (bankCfg (.next !side) (!side) q.2 (List.replicate n true ++ spare) [] count
        (false :: (quoteBits q.1).reverse ++ rev)) (n+1) := by
  induction n generalizing xs spare rev with
  | zero => exact one (end_block side xs spare count rev)
  | succ n ih =>
    simpa [readBlock, quoteBits, List.flatMap_cons, List.reverse_append, List.replicate_succ,
      move_true, List.append_assoc, Nat.add_comm, Nat.add_left_comm] using
      seq (one (emit_block_bit side xs (List.replicate n true) spare count rev))
        (ih xs.tail (true :: spare) (xs.headD false :: true :: rev))

private def drainInput (xs a b acc : Bits) :
    Run (cfg .clearInput xs a b [] acc []) (cfg .clearA [] a b [] acc []) (xs.length+1) := by
  induction xs with
  | nil => exact one (by (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update])))
  | cons bit xs ih =>
    have h : step (cfg .clearInput (bit::xs) a b [] acc []) =
        some (cfg .clearInput xs a b [] acc []) := by cases bit <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))
    simpa [Nat.add_comm, Nat.add_left_comm] using seq (one h) ih

private def drainA (a b acc : Bits) :
    Run (cfg .clearA [] a b [] acc []) (cfg .clearB [] [] b [] acc []) (a.length+1) := by
  induction a with
  | nil => exact one (by (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update])))
  | cons bit xs ih =>
    have h : step (cfg .clearA [] (bit::xs) b [] acc []) =
        some (cfg .clearA [] xs b [] acc []) := by cases bit <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))
    simpa [Nat.add_comm, Nat.add_left_comm] using seq (one h) ih

private def drainB (b acc : Bits) :
    Run (cfg .clearB [] [] b [] acc []) (cfg .reverseOutput [] [] [] [] acc []) (b.length+1) := by
  induction b with
  | nil => exact one (by (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update])))
  | cons bit xs ih =>
    have h : step (cfg .clearB [] [] (bit::xs) [] acc []) =
        some (cfg .clearB [] [] xs [] acc []) := by cases bit <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))
    simpa [Nat.add_comm, Nat.add_left_comm] using seq (one h) ih

private def finalize (acc out : Bits) :
    Run (cfg .reverseOutput [] [] [] [] acc out) (done (acc.reverse ++ out)) (acc.length+1) := by
  induction acc generalizing out with
  | nil => exact one (by (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update])))
  | cons bit xs ih =>
    have h : step (cfg .reverseOutput [] [] [] [] (bit::xs) out) =
        some (cfg .reverseOutput [] [] [] [] xs (bit::out)) := by cases bit <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm] using
      seq (one h) (ih (bit::out))

private def noMoreBlocks (side : Bool) (n : ℕ) (xs acc : Bits) :
    Run (bankCfg (.next side) side xs (List.replicate n true) [] [] acc)
      (done acc.reverse) (xs.length + n + acc.length + 5) := by
  cases side with
  | false =>
    let w := List.replicate n true
    have h : step (cfg (.next false) xs w [] [] acc []) =
        some (cfg .clearInput xs w [] [] acc []) := by (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))
    simpa [bankCfg, w, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      seq (seq (seq (seq (one h) (drainInput xs w [] acc)) (drainA w [] acc))
        (drainB [] acc)) (finalize acc [])
  | true =>
    let w := List.replicate n true
    have h : step (cfg (.next true) xs [] w [] acc []) =
        some (cfg .clearInput xs [] w [] acc []) := by (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))
    simpa [bankCfg, w, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      seq (seq (seq (seq (one h) (drainInput xs [] w acc)) (drainA [] w acc))
        (drainB w acc)) (finalize acc [])

private def blocks (width : ℕ) : ℕ → Bits → List Bits
  | 0, _ => []
  | count + 1, xs =>
    let q := readBlock width xs
    q.1 :: blocks width count q.2

private theorem blocks_flatten (width : ℕ) (ws : List Bits)
    (h : ∀ x ∈ ws, x.length = width) :
    blocks width ws.length ws.flatten = ws := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    have hRead := readBlock_append x xs.flatten
    rw [hx] at hRead
    simp [blocks, hRead, ht]

private theorem quote_length (w : Bits) : (quoteBits w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons b rest ih =>
    simp [quoteBits, Nat.mul_succ, Nat.add_comm]
    omega

private def blocksRun (side : Bool) (width count : ℕ) (xs acc : Bits) :
    Run (bankCfg (.next side) side xs (List.replicate width true) []
        (List.replicate count true) acc)
      (done (acc.reverse ++ encodeWords (blocks width count xs)))
      (count * (3*width+3) + xs.length + width + acc.length + 5) := by
  induction count generalizing side xs acc with
  | zero => simpa [blocks, encodeWords] using noMoreBlocks side width xs acc
  | succ count ih =>
    let q := readBlock width xs
    let acc' := false :: (quoteBits q.1).reverse ++ acc
    let counter := List.replicate count true
    have first := one (start_block side xs (List.replicate width true) [] counter acc)
    have middle : Run (bankCfg (.block side) side xs (List.replicate width true) [] counter acc)
        (bankCfg (.next !side) (!side) q.2 (List.replicate width true) [] counter acc') (width+1) := by
      simpa only [List.append_nil] using blockRun side width xs [] counter acc
    have hSize : acc'.length = acc.length + 2*width + 1 := by
      simp [acc', q, quote_length, readBlock_length, Nat.add_comm]
    have hOut : acc'.reverse = acc.reverse ++ quoteBits q.1 ++ [false] := by
      simp [acc', List.reverse_cons, List.reverse_append]
    have hRest : q.2.length ≤ xs.length := readBlock_rest_length width xs
    have hb :
        (1 + (width + 1)) + (count * (3*width+3) + q.2.length + width + acc'.length + 5) ≤
          (count+1) * (3*width+3) + xs.length + width + acc.length + 5 := by
      rw [Nat.add_mul, Nat.one_mul, hSize]
      omega
    simpa [blocks, encodeWords, counter, q, hOut, List.append_assoc, List.replicate_succ] using
      relax (seq (seq first middle) (ih (!side) q.2 acc')) hb


/-- Frame a fixed number of fixed-width seed words. The first two unary fields
give the width and count, and the next two are passed to the batch evaluator. -/
def format : Bits → Bits := fun w =>
  let t := unary w
  let k := unary t.2
  let n := unary k.2
  let a := unary n.2
  encAdvice n.1 a.1 (encodeWords (blocks t.1 k.1 a.2))

private def time : Polynomial ℕ :=
  ((Polynomial.X : Polynomial ℕ) + 1) * (Polynomial.C 3 * Polynomial.X + Polynomial.C 12)

set_option maxHeartbeats 1500000 in
private def formatRun (w : Bits) :
    Run (cfg (.read .width) w [] [] [] [] []) (done (format w)) (time.eval w.length) := by
  let T := unary w
  let K := unary T.2
  let N := unary K.2
  let A := unary N.2
  let revN := false :: List.replicate N.1 true
  let revA := false :: (List.replicate A.1 true ++ revN)
  have r₁ : Run (cfg (.read .width) w [] [] [] [] [])
      (cfg (.read .count) T.2 (List.replicate T.1 true) [] [] [] []) (T.1+1) := by
    simpa only [List.append_nil] using readWidthRun w [] [] [] [] []
  have r₂ : Run (cfg (.read .count) T.2 (List.replicate T.1 true) [] [] [] [])
      (cfg (.read .parameter) K.2 (List.replicate T.1 true) [] (List.replicate K.1 true) [] [])
      (K.1+1) := by
    simpa only [List.append_nil] using readCountRun T.2 (List.replicate T.1 true) [] [] [] []
  have r₃ : Run (cfg (.read .parameter) K.2 (List.replicate T.1 true) [] (List.replicate K.1 true) [] [])
      (cfg (.read .advice) N.2 (List.replicate T.1 true) [] (List.replicate K.1 true) revN [])
      (N.1+1) := by
    simpa only [afterHeader, N, revN, List.append_nil] using copyHeaderRun .parameter (Or.inl rfl)
      K.2 (List.replicate T.1 true) [] (List.replicate K.1 true) [] []
  have r₄ : Run (cfg (.read .advice) N.2 (List.replicate T.1 true) [] (List.replicate K.1 true) revN [])
      (bankCfg (.next false) false A.2 (List.replicate T.1 true) [] (List.replicate K.1 true) revA)
      (A.1+1) :=
    copyHeaderRun .advice (Or.inr rfl) N.2 (List.replicate T.1 true) [] (List.replicate K.1 true) revN []
  have hAppend (out : Bits) : revA.reverse ++ out = encAdvice N.1 A.1 out := by
    simp [encAdvice, enc, revA, revN, List.reverse_cons, List.reverse_append, List.append_assoc]
  have r₅ : Run (bankCfg (.next false) false A.2 (List.replicate T.1 true) []
        (List.replicate K.1 true) revA)
      (done (format w)) (K.1*(3*T.1+3) + A.2.length + T.1 + revA.length + 5) := by
    simpa only [format, T, K, N, A, hAppend] using blocksRun false T.1 K.1 A.2 revA
  have hT : T.1 + T.2.length ≤ w.length := unary_size w
  have hK : K.1 + K.2.length ≤ T.2.length := unary_size T.2
  have hN : N.1 + N.2.length ≤ K.2.length := unary_size K.2
  have hA : A.1 + A.2.length ≤ N.2.length := unary_size N.2
  have hLen : revA.length = N.1 + A.1 + 2 := by
    simp [revA, revN, Nat.add_comm]
    omega
  have hProd : K.1*(3*T.1+3) ≤ w.length*(3*w.length+3) :=
    Nat.mul_le_mul (by omega) (by omega)
  refine relax (seq (seq (seq (seq r₁ r₂) r₃) r₄) r₅) ?_
  simp only [time, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_C]
  calc
    _ ≤ w.length * (3*w.length+3) + 4*w.length + 11 := by omega
    _ ≤ _ := by nlinarith

private theorem cfg_eq {c d : Cfg} (hl : c.l = d.l) (hv : c.var = d.var)
    (hs : ∀ t, c.stk t = d.stk t) : c = d := by
  have he := funext hs
  cases c
  cases d
  cases hl
  cases hv
  cases he
  rfl

private theorem init_eq (w : Bits) : initList machine w = cfg (.read .width) w [] [] [] [] [] := by
  refine cfg_eq (c := initList machine w) (d := cfg (.read .width) w [] [] [] [] []) rfl rfl ?_
  intro t
  cases t <;> simp [machine, initList, cfg, stk]

private theorem halt_eq (w : Bits) : haltList machine w = done w := by
  refine cfg_eq (c := haltList machine w) (d := done w) rfl rfl ?_
  intro t
  cases t <;> simp [machine, haltList, done, stk]

theorem format_polytime : PolyTimeComputable format := by
  refine ⟨{
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := time
    outputsFun := ?_ }⟩
  intro w
  change Run (initList machine (w.map id)) (haltList machine ((format w).map id))
    (time.eval w.length)
  simpa only [List.map_id, init_eq, halt_eq] using formatRun w

theorem format_encAdvice (t n a : ℕ) (ws : List Bits)
    (hLen : ∀ w ∈ ws, w.length = t) :
    format (encAdvice t ws.length (encAdvice n a ws.flatten)) =
      encAdvice n a (encodeWords ws) := by
  simp only [format, encAdvice, enc, unary_field]
  rw [blocks_flatten t ws hLen]

/-- A single-block request keeps the requested prefix and drops the surplus bits. -/
theorem format_prefix (t n a : ℕ) (w : Bits) (h : t ≤ w.length) :
    format (encAdvice t 1 (encAdvice n a w)) =
      encAdvice n a (encodeWords [w.take t]) := by
  simp only [format, encAdvice, enc, unary_field, blocks]
  have ht : (w.take t).length = t := by simp [List.length_take, Nat.min_eq_left h]
  have hRead := readBlock_append (w.take t) (w.drop t)
  rw [ht, List.take_append_drop] at hRead
  rw [hRead]

end

end HILL.PRG.BlockFormatter

end HILL416_BlockFormatter

namespace HILL.PRG

open WordCodecs CLRS.Chapter34.Turing.PolyBuilder

private def constantWordSpec (xs : Bits) : StatefulFlatMapSpec Unit Bool Bool where
  initial := ()
  action _ _ := ([], ())
  finish _ := xs

private theorem constantWord_apply (xs w : Bits) :
    rewriteStatefulFlatMap (constantWordSpec xs) w = xs := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

theorem polytime_constWord (xs : Bits) : PolyTimeComputable (fun _ : Bits => xs) :=
  (funext (constantWord_apply xs)) ▸ ⟨statefulFlatMap_computableInPolyTime (constantWordSpec xs)⟩

theorem polytime_idWord : PolyTimeComputable (id : Bits → Bits) :=
  ⟨Turing.idComputableInPolyTime id⟩

/-- Remove one terminated unary field. -/
def dropUnary (w : Bits) : Bits := splitAdviceHeader false (false :: w)

theorem dropUnary_polytime : PolyTimeComputable dropUnary :=
  polytime_comp (polytime_append (polytime_constWord [false]) polytime_idWord)
    (splitAdviceHeader_polytime false)

theorem dropUnary_replicate (p : ℕ) (w : Bits) :
    dropUnary (List.replicate p true ++ false :: w) = w :=
  splitAdviceHeader_encAdvice false 0 p w

theorem dropUnary_encAdvice (n a : ℕ) (w : Bits) :
    dropUnary (encAdvice n a w) = List.replicate a true ++ false :: w :=
  dropUnary_replicate n (List.replicate a true ++ false :: w)

/-- Keep the requested number of bits of the payload, with the width in the first field. -/
def takeUnary (w : Bits) : Bits :=
  unquoteWords (splitAdviceHeader false
    (BlockFormatter.format (unaryParameter w ++ [false, true, false, false, false] ++ dropUnary w)))

theorem takeUnary_polytime : PolyTimeComputable takeUnary :=
  polytime_comp (polytime_comp (polytime_comp
    (polytime_append (polytime_append unaryParameter_polytime
      (polytime_constWord [false, true, false, false, false])) dropUnary_polytime)
    BlockFormatter.format_polytime) (splitAdviceHeader_polytime false)) unquoteWords_polytime

theorem takeUnary_replicate (j : ℕ) (w : Bits) (h : j ≤ w.length) :
    takeUnary (List.replicate j true ++ false :: w) = w.take j := by
  simp only [takeUnary, unaryParameter_replicate, dropUnary_replicate]
  rw [show List.replicate j true ++ [false, true, false, false, false] ++ w =
    encAdvice j 1 (encAdvice 0 0 w) by simp [encAdvice, enc, List.append_assoc]]
  rw [BlockFormatter.format_prefix j 0 0 w h]
  simp only [splitAdviceHeader_encAdvice, Bool.false_eq_true, if_false,
    unquoteWords_encodeWords, List.flatten_cons, List.flatten_nil, List.append_nil]

open MachineContracts Turing.TM2Comp
private def tagBody (tag : UnaryFrameSym) : LoopBody Bool UnaryFrameSym :=
  ⟨fun _ => [tag], fun _ => 1, fun _ => by simp⟩

private def addBody : LoopBody UnaryFrameSym Bool :=
  ⟨fun _ => [true], fun _ => 1, fun _ => by decide⟩

private def mulBody : LoopBody (UnaryFrameSym × UnaryFrameSym) Bool where
  emit q := if q.1 = .tick ∧ q.2 = .separator then [true] else []
  cost _ := 1
  emit_length_le_cost q := by split <;> decide

private theorem addBody_runs (u v : ℕ) :
    ((List.replicate u .tick ++ List.replicate v .separator) :
      List UnaryFrameSym).flatMap addBody.emit = List.replicate (u+v) true := by
  simp [addBody, List.flatMap_append, List.flatMap_replicate]

private theorem mulBody_runs (u v : ℕ) :
    nestedLoopOutput mulBody (List.replicate u .tick ++ List.replicate v .separator) =
      List.replicate (u*v) true := by
  simp [nestedLoopOutput, mulBody, List.flatMap_append, List.flatMap_replicate]

private theorem tagBody_runs (tag : UnaryFrameSym) (w : Bits) :
    w.flatMap (tagBody tag).emit = List.replicate w.length tag := by
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg (tag :: ·) ih

/-- Multiply two lengths computed from the same input, returning the result in unary. -/
theorem polytime_unary_product {f g : Bits → Bits}
    (hf : PolyTimeComputable f) (hg : PolyTimeComputable g) :
    PolyTimeComputable (fun w => List.replicate ((f w).length * (g w).length) true) := by
  obtain ⟨F⟩ := hf
  obtain ⟨G⟩ := hg
  let left := Classical.choice (TM2ComputableInPolyTime.comp_scratch F
    (boundedLoop_computableInPolyTime (tagBody .tick)))
  let right := Classical.choice (TM2ComputableInPolyTime.comp_scratch G
    (boundedLoop_computableInPolyTime (tagBody .separator)))
  let both := unaryFrameSameInputConcat_computableInPolyTime left right
  have h := TM2ComputableInPolyTime.comp_scratch both (nestedLoop_computableInPolyTime mulBody)
  simpa only [Levin2003.PolyTimeComputable, Function.comp_def, tagBody_runs, mulBody_runs] using h

private def quoteBody : LoopBody Bool Bool where
  emit b := [true,b]
  cost _ := 2
  emit_length_le_cost _ := by simp

theorem quoteBits_polytime : PolyTimeComputable quoteBits :=
  ⟨boundedLoop_computableInPolyTime quoteBody⟩

theorem reverseWord_polytime : PolyTimeComputable (List.reverse : Bits → Bits) :=
  ⟨reverse_computableInPolyTime (Γ := Bool)⟩

end HILL.PRG
section HILL416_DropPrefix

set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSimpArgs false

namespace HILL.PRG.DropPrefix

open Turing StateTransition WordCodecs

noncomputable section

inductive Tape
  | input | width | outRev | output
  deriving DecidableEq, Fintype

inductive Label
  | readWidth | skip | copy | reverseOutput
  deriving DecidableEq, Fintype

private abbrev Γ : Tape → Type := fun _ => Bool
private abbrev Stmt := TM2.Stmt Γ Label (Option Bool)
private abbrev Cfg := TM2.Cfg Γ Label (Option Bool)

private def jump (l : Label) : Stmt := .load (fun _ => none) (.goto (fun _ => l))

private def push (t : Tape) (b : Bool) (next : Stmt) : Stmt := .push t (fun _ => b) next

private def pop (t : Tape) (empty : Stmt) (bit : Bool → Stmt) : Stmt :=
  .pop t (fun _ b => b)
    (.branch Option.isSome (.branch (fun b => b.getD false) (bit true) (bit false)) empty)

private def program : Label → Stmt
  | .readWidth => pop .input (jump .skip) (fun b =>
    if b then push .width true (jump .readWidth) else jump .skip)
  | .skip => pop .width (jump .copy) (fun _ => pop .input (jump .skip) (fun _ => jump .skip))
  | .copy => pop .input (jump .reverseOutput) (fun b => push .outRev b (jump .copy))
  | .reverseOutput =>
    pop .outRev (.load (fun _ => none) .halt) (fun b => push .output b (jump .reverseOutput))

private def stk (input width rev out : Bits) : Tape → Bits
  | .input => input
  | .width => width
  | .outRev => rev
  | .output => out

private def cfg (l : Label) (input width rev out : Bits) : Cfg :=
  ⟨some l, none, stk input width rev out⟩

private def done (out : Bits) : Cfg := ⟨none, none, stk [] [] [] out⟩

private def machine : FinTM2 where
  K := Tape
  k₀ := .input
  k₁ := .output
  Γ := Γ
  Λ := Label
  main := .readWidth
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := program

private abbrev step := TM2.step program
private abbrev Run (x y : Cfg) (n : ℕ) := EvalsToInTime step x (some y) n

private def one {x y : Cfg} (h : step x = some y) : Run x y 1 :=
  ⟨⟨1, h⟩, le_rfl⟩

private def seq {a b c : Cfg} {m n : ℕ} (x : Run a b m) (y : Run b c n) : Run a c (m+n) :=
  ⟨(EvalsToInTime.trans _ _ _ _ _ _ x y).toEvalsTo,
    (Nat.add_le_add y.steps_le_m x.steps_le_m).trans_eq (Nat.add_comm _ _)⟩

private def relax {a b : Cfg} {m n : ℕ} (h : Run a b m) (hle : m ≤ n) : Run a b n :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hle⟩

private def fields : Bits → ℕ × Bits
  | [] => (0, [])
  | false :: xs => (0, xs)
  | true :: xs => ((fields xs).1 + 1, (fields xs).2)

private theorem fields_spec (n : ℕ) (w : Bits) :
    fields (List.replicate n true ++ false :: w) = (n, w) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, fields, ih]

private theorem fields_bound (w : Bits) : (fields w).1 + (fields w).2.length ≤ w.length := by
  induction w with
  | nil => rfl
  | cons b xs ih =>
    cases b with
    | false => simp [fields]
    | true => simp only [fields, List.length_cons]; omega

def run (w : Bits) : Bits := (fields w).2.drop (fields w).1

theorem run_replicate (n : ℕ) (w : Bits) :
    run (List.replicate n true ++ false :: w) = w.drop n := by
  simp only [run, fields_spec]

private theorem readTrue (xs a rev out : Bits) :
    step (cfg .readWidth (true :: xs) a rev out) = some (cfg .readWidth xs (true :: a) rev out) := by
  (simp [cfg, done, program, pop, push, jump, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem readEnd (xs a rev out : Bits) :
    step (cfg .readWidth (false :: xs) a rev out) = some (cfg .skip xs a rev out) := by
  (simp [cfg, done, program, pop, push, jump, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem readEmpty (a rev out : Bits) :
    step (cfg .readWidth [] a rev out) = some (cfg .skip [] a rev out) := by
  (simp [cfg, done, program, pop, push, jump, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private def readRun (w a rev out : Bits) :
    let p := fields w
    Run (cfg .readWidth w a rev out)
      (cfg .skip p.2 (List.replicate p.1 true ++ a) rev out) (p.1 + 1) := by
  induction w generalizing a with
  | nil => exact one (readEmpty a rev out)
  | cons b xs ih =>
    cases b with
    | false => exact one (readEnd xs a rev out)
    | true =>
      have hrepr (n : ℕ) : List.replicate n true ++ true :: a =
          List.replicate (n+1) true ++ a := by
        rw [List.replicate_add]
        simp [List.append_assoc]
      simpa only [fields, hrepr, Nat.add_comm 1 ((fields xs).1 + 1)] using
        seq (one (readTrue xs a rev out)) (ih (true :: a))

private theorem skipStep (w width rev out : Bits) :
    step (cfg .skip w (true :: width) rev out) = some (cfg .skip w.tail width rev out) := by
  cases w with
  | nil => (simp [cfg, done, program, pop, push, jump, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))
  | cons b xs => cases b <;> (simp [cfg, done, program, pop, push, jump, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem skipEnd (w rev out : Bits) :
    step (cfg .skip w [] rev out) = some (cfg .copy w [] rev out) := by
  (simp [cfg, done, program, pop, push, jump, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private def skipRun (w : Bits) (n : ℕ) (rev out : Bits) :
    Run (cfg .skip w (List.replicate n true) rev out)
      (cfg .copy (w.drop n) [] rev out) (n + 1) := by
  induction n generalizing w with
  | zero => exact one (skipEnd w rev out)
  | succ n ih =>
    have hd : w.drop (n + 1) = w.tail.drop n := by cases w <;> simp
    simpa only [hd, List.replicate_succ, Nat.add_comm 1 (n + 1)] using
      seq (one (skipStep w (List.replicate n true) rev out)) (ih w.tail)

private theorem copyStep (b : Bool) (xs rev out : Bits) :
    step (cfg .copy (b :: xs) [] rev out) = some (cfg .copy xs [] (b :: rev) out) := by
  cases b <;> (simp [cfg, done, program, pop, push, jump, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem copyEnd (rev out : Bits) :
    step (cfg .copy [] [] rev out) = some (cfg .reverseOutput [] [] rev out) := by
  (simp [cfg, done, program, pop, push, jump, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private def copyRun (w rev out : Bits) :
    Run (cfg .copy w [] rev out)
      (cfg .reverseOutput [] [] (w.reverse ++ rev) out) (w.length + 1) := by
  induction w generalizing rev with
  | nil => exact one (copyEnd rev out)
  | cons b xs ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (xs.length + 1)] using seq (one (copyStep b xs rev out)) (ih (b :: rev))

private theorem emitStep (b : Bool) (w out : Bits) :
    step (cfg .reverseOutput [] [] (b :: w) out) = some (cfg .reverseOutput [] [] w (b :: out)) := by
  cases b <;> (simp [cfg, done, program, pop, push, jump, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem emitEnd (out : Bits) :
    step (cfg .reverseOutput [] [] [] out) = some (done out) := by
  (simp [cfg, done, program, pop, push, jump, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private def emitRun (rev out : Bits) :
    Run (cfg .reverseOutput [] [] rev out) (done (rev.reverse ++ out)) (rev.length + 1) := by
  induction rev generalizing out with
  | nil => exact one (emitEnd out)
  | cons b xs ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (xs.length + 1)] using seq (one (emitStep b xs out)) (ih (b :: out))

private def runTime (w : Bits) :
    Run (cfg .readWidth w [] [] []) (done (run w)) (2 * w.length + 4) := by
  let p := fields w
  let tail := p.2.drop p.1
  have hread : Run (cfg .readWidth w [] [] []) (cfg .skip p.2 (List.replicate p.1 true) [] []) (p.1 + 1) := by
    simpa only [List.append_nil] using readRun w [] [] []
  have hcopy : Run (cfg .copy tail [] [] [])
      (cfg .reverseOutput [] [] tail.reverse []) (tail.length + 1) := by
    simpa only [List.append_nil] using copyRun tail [] []
  have hemit : Run (cfg .reverseOutput [] [] tail.reverse []) (done tail) (tail.length + 1) := by
    simpa only [List.append_nil, List.reverse_reverse, List.length_reverse] using emitRun tail.reverse []
  have hb : p.1 + p.2.length ≤ w.length := fields_bound w
  have ht : tail.length ≤ p.2.length := by simp [tail]
  exact relax (seq (seq (seq hread (skipRun p.2 p.1 [] [])) hcopy) hemit) (by omega)

private theorem cfg_eq {c d : Cfg} (hl : c.l = d.l) (hv : c.var = d.var)
    (hs : ∀ t, c.stk t = d.stk t) : c = d := by
  have he := funext hs
  cases c
  cases d
  cases hl
  cases hv
  cases he
  rfl

private theorem init_eq (w : Bits) : initList machine w = cfg .readWidth w [] [] [] := by
  refine cfg_eq (c := initList machine w) (d := cfg .readWidth w [] [] []) rfl rfl ?_
  intro t
  cases t <;> simp [machine, initList, cfg, stk]

private theorem halt_eq (w : Bits) : haltList machine w = done w := by
  refine cfg_eq (c := haltList machine w) (d := done w) rfl rfl ?_
  intro t
  cases t <;> simp [machine, haltList, done, stk]

theorem run_polytime : PolyTimeComputable run := by
  let time : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 4
  refine ⟨{
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := time
    outputsFun := ?_ }⟩
  intro w
  change Run (initList machine (w.map id)) (haltList machine ((run w).map id))
    (time.eval w.length)
  simpa only [List.map_id, init_eq, halt_eq, time, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X] using runTime w

end

end HILL.PRG.DropPrefix

end HILL416_DropPrefix

set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace HILL.PRG.EnumRowsMachine

open Turing StateTransition MachineContracts

noncomputable section

inductive Tape
  | input | count | seed | scratch | outRev | output
  deriving DecidableEq, Fintype

inductive Label
  | count | seedTag | seedBit | nextRow | row | restore | clearInput | clearSeed | emit
  deriving DecidableEq, Fintype

private abbrev Γ : Tape → Type := fun _ => Bool
private abbrev Stmt := TM2.Stmt Γ Label (Option Bool)
private abbrev Cfg := TM2.Cfg Γ Label (Option Bool)

private def jump (l : Label) : Stmt := .load (fun _ => none) (.goto (fun _ => l))
private def push (t : Tape) (b : Bool) (next : Stmt) : Stmt := .push t (fun _ => b) next
private def pop (t : Tape) (empty : Stmt) (bit : Bool → Stmt) : Stmt :=
  .pop t (fun _ b => b)
    (.branch Option.isSome (.branch (fun b => b.getD false) (bit true) (bit false)) empty)

private def emitBit (b : Bool) (next : Stmt) : Stmt :=
  push .outRev true (push .outRev b next)

private def program : Label → Stmt
  | .count => pop .input (jump .seedTag) (fun b =>
    if b then push .count true (jump .count) else jump .seedTag)
  | .seedTag => pop .input (jump .nextRow) (fun b =>
    if b then jump .seedBit else jump .nextRow)
  | .seedBit => pop .input (jump .nextRow) (fun b => push .seed b (jump .seedTag))

  | .nextRow => pop .count (jump .clearInput) (fun _ => jump .row)
  | .row => pop .seed (push .outRev false (jump .restore))
    (fun b => emitBit b (push .scratch b (jump .row)))
  | .restore => pop .scratch (push .seed true (jump .nextRow))
    (fun b => push .seed b (jump .restore))
  | .clearInput => pop .input (jump .clearSeed) (fun _ => jump .clearInput)
  | .clearSeed => pop .seed (jump .emit) (fun _ => jump .clearSeed)
  | .emit => pop .outRev (.load (fun _ => none) .halt) (fun b => push .output b (jump .emit))

private def stk (r c x s rev out : Bits) : Tape → Bits
  | .input => r
  | .count => c
  | .seed => x
  | .scratch => s
  | .outRev => rev
  | .output => out

private def cfg (l : Label) (r c x s rev out : Bits) : Cfg := ⟨some l, none, stk r c x s rev out⟩
private def done (out : Bits) : Cfg := ⟨none, none, stk [] [] [] [] [] out⟩

private def machine : FinTM2 where
  K := Tape
  k₀ := .input
  k₁ := .output
  Γ := Γ
  Λ := Label
  main := .count
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := program

private abbrev step := TM2.step program
private abbrev Run (x y : Cfg) (n : ℕ) := EvalsToInTime step x (some y) n
private def one {x y : Cfg} (h : step x = some y) : Run x y 1 := ⟨⟨1, h⟩, le_rfl⟩
private def seq {a b c : Cfg} {m n : ℕ} (x : Run a b m) (y : Run b c n) : Run a c (m+n) :=
  ⟨(EvalsToInTime.trans _ _ _ _ _ _ x y).toEvalsTo,
    (Nat.add_le_add y.steps_le_m x.steps_le_m).trans_eq (Nat.add_comm _ _)⟩

private def relax {a b : Cfg} {m n : ℕ} (h : Run a b m) (hle : m ≤ n) : Run a b n :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hle⟩

private def readCount : Bits → ℕ × Bits
  | [] => (0, [])
  | false :: xs => (0, xs)
  | true :: xs => ((readCount xs).1 + 1, (readCount xs).2)

private theorem readCount_size (w : Bits) : (readCount w).1 + (readCount w).2.length ≤ w.length := by
  induction w with
  | nil => rfl
  | cons b xs ih =>
    cases b with
    | false => simp [readCount]
    | true => simp only [readCount, List.length_cons]; omega

private theorem readCount_spec (j : ℕ) (w : Bits) :
    readCount (enc j w) = (j, w) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change ((readCount (enc j w)).1 + 1, (readCount (enc j w)).2) = (j+1, w)
    rw [ih]

private def readSeed : Bits → Bits × Bits
  | true :: b :: xs => ((readSeed xs).1 ++ [b], (readSeed xs).2)
  | false :: xs => ([], xs)
  | _ => ([], [])

private theorem readSeed_size (w : Bits) : 2 * (readSeed w).1.length + (readSeed w).2.length ≤ w.length := by
  induction w using List.twoStepInduction with
  | nil => rfl
  | singleton b => cases b <;> decide
  | cons_cons a b xs ih _ =>
    cases a with
    | false => simp [readSeed]
    | true => simp only [readSeed, List.length_append, List.length_singleton, List.length_cons, List.length_nil]; omega

private theorem readSeed_spec (x r : Bits) :
    readSeed (quoteBits x ++ false :: r) = (x.reverse, r) := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    change ((readSeed (quoteBits xs ++ false :: r)).1 ++ [b],
      (readSeed (quoteBits xs ++ false :: r)).2) = (List.reverse (b :: xs), r)
    rw [ih, List.reverse_cons]


private def rows (x : Bits) : ℕ → List Bits
  | 0 => []
  | j + 1 => x :: rows (true :: x) j

private def formatted (x : Bits) (j : ℕ) : Bits :=
  encodeWords (rows x j)

def format (w : Bits) : Bits :=
  let c := readCount w
  let q := readSeed c.2
  formatted q.1 c.1

private theorem countTrue (w c : Bits) :
    step (cfg .count (true :: w) c [] [] [] []) = some (cfg .count w (true :: c) [] [] [] []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem countFalse (w c : Bits) :
    step (cfg .count (false :: w) c [] [] [] []) = some (cfg .seedTag w c [] [] [] []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem countEnd (c : Bits) :
    step (cfg .count [] c [] [] [] []) = some (cfg .seedTag [] c [] [] [] []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private def countRun (w c : Bits) :
    let p := readCount w
    Run (cfg .count w c [] [] [] [])
      (cfg .seedTag p.2 (List.replicate p.1 true ++ c) [] [] [] []) (p.1 + 1) := by
  induction w generalizing c with
  | nil => exact one (countEnd c)
  | cons b w ih =>
    cases b with
    | false => exact one (countFalse w c)
    | true =>
      have hr (n : ℕ) : List.replicate n true ++ true :: c =
          List.replicate (n+1) true ++ c := by rw [List.replicate_add]; simp [List.append_assoc]
      simpa only [readCount, hr, Nat.add_comm 1 ((readCount w).1 + 1)] using
        seq (one (countTrue w c)) (ih (true :: c))

private theorem seedTagTrue (w c x : Bits) :
    step (cfg .seedTag (true :: w) c x [] [] []) = some (cfg .seedBit w c x [] [] []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem seedTagFalse (w c x : Bits) :
    step (cfg .seedTag (false :: w) c x [] [] []) = some (cfg .nextRow w c x [] [] []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem seedTagEnd (c x : Bits) :
    step (cfg .seedTag [] c x [] [] []) = some (cfg .nextRow [] c x [] [] []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem seedValue (b : Bool) (w c x : Bits) :
    step (cfg .seedBit (b :: w) c x [] [] []) = some (cfg .seedTag w c (b :: x) [] [] []) := by
  cases b <;> (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem seedValueEnd (c x : Bits) :
    step (cfg .seedBit [] c x [] [] []) = some (cfg .nextRow [] c x [] [] []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private def seedRun (w c x : Bits) :
    let p := readSeed w
    Run (cfg .seedTag w c x [] [] [])
      (cfg .nextRow p.2 c (p.1 ++ x) [] [] []) (2 * p.1.length + 2) := by
  induction w using List.twoStepInduction generalizing x with
  | nil => exact relax (one (seedTagEnd c x)) (by decide)
  | singleton b =>
    cases b with
    | false => exact relax (one (seedTagFalse [] c x)) (by decide)
    | true =>
      change Run (cfg .seedTag [true] c x [] [] []) (cfg .nextRow [] c x [] [] []) (1 + 1)
      exact seq (one (seedTagTrue [] c x)) (one (seedValueEnd c x))
  | cons_cons a b xs ih _ =>
    cases a with
    | false =>
      change Run (cfg .seedTag (false :: b :: xs) c x [] [] [])
        (cfg .nextRow (b :: xs) c x [] [] []) 2
      exact relax (one (seedTagFalse (b :: xs) c x)) (by decide)
    | true =>
      have h := seq (seq (one (seedTagTrue (b :: xs) c x)) (one (seedValue b xs c x))) (ih (b :: x))
      have ht : 2 * ((readSeed xs).1 ++ [b]).length + 2 = 1+1+(2*(readSeed xs).1.length+2) := by
        simp only [List.length_append, List.length_singleton]; omega
      simpa only [readSeed, ht, List.append_assoc, List.singleton_append] using h


private theorem startRow (r c x rev : Bits) :
    step (cfg .nextRow r (true :: c) x [] rev []) =
      some (cfg .row r c x [] rev []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem endRows (r x rev : Bits) :
    step (cfg .nextRow r [] x [] rev []) = some (cfg .clearInput r [] x [] rev []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))


private theorem pairStep (b : Bool) (r c x s rev : Bits) :
    step (cfg .row r c (b :: x) s rev []) =
      some (cfg .row r c x (b :: s) (b :: true :: rev) []) := by
  cases b <;> (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem endPairs (r c s rev : Bits) :
    step (cfg .row r c [] s rev []) = some (cfg .restore r c [] s (false :: rev) []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))


private def pairRun (r c x s rev : Bits) :
    Run (cfg .row r c x s rev [])
      (cfg .restore r c [] (x.reverse ++ s)
        (false :: ((quoteBits x).reverse ++ rev)) []) (x.length+1) := by
  induction x generalizing s rev with
  | nil => exact one (endPairs r c s rev)
  | cons b x ih =>
    simpa only [quoteBits, List.flatMap_cons, List.cons_append, List.nil_append,
      List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (x.length + 1)] using
      seq (one (pairStep b r c x s rev)) (ih (b :: s) (b :: true :: rev))

private theorem restoreStep (b : Bool) (r c x s rev : Bits) :
    step (cfg .restore r c x (b :: s) rev []) =
      some (cfg .restore r c (b :: x) s rev []) := by
  cases b <;> (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem restoreEnd (r c x rev : Bits) :
    step (cfg .restore r c x [] rev []) = some (cfg .nextRow r c (true :: x) [] rev []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private def restoreRun (r c x s rev : Bits) :
    Run (cfg .restore r c x s rev [])
      (cfg .nextRow r c (true :: (s.reverse ++ x)) [] rev []) (s.length+1) := by
  induction s generalizing x with
  | nil => exact one (restoreEnd r c x rev)
  | cons b s ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (s.length + 1)] using seq (one (restoreStep b r c x s rev)) (ih (b :: x))


private def rowsRun (r x rev : Bits) (j : ℕ) :
    Run (cfg .nextRow r (List.replicate j true) x [] rev [])
      (cfg .clearInput r [] (List.replicate j true ++ x) [] ((formatted x j).reverse ++ rev) [])
      (j * (2*x.length + 2 + j) + 1) := by
  induction j generalizing x rev with
  | zero =>
    simpa only [Nat.zero_mul, Nat.zero_add, formatted, rows, encodeWords,
      List.flatMap_nil, List.reverse_nil, List.nil_append, List.replicate_zero] using one (endRows r x rev)
  | succ j ih =>
    let c := List.replicate j true
    let suf := false :: ((quoteBits x).reverse ++ rev)
    have hRestore :
        Run (cfg .restore r c [] x.reverse suf [])
          (cfg .nextRow r c (true :: x) [] suf []) (x.length+1) := by
      simpa only [List.length_reverse, List.reverse_reverse, List.append_nil] using
        restoreRun r c [] x.reverse suf
    have hp :
        Run (cfg .row r c x [] rev [])
          (cfg .restore r c [] x.reverse suf []) (x.length+1) := by
      simpa only [List.append_nil, suf] using pairRun r c x [] rev
    have h := seq (seq (seq (one (startRow r c x rev)) hp) hRestore) (ih (true :: x) suf)
    have hTime : 1 + (x.length+1) + (x.length+1) + (j*(2*(x.length+1)+2+j)+1) =
        (j+1)*(2*x.length+2+(j+1))+1 := by ring
    have happ : List.replicate j true ++ true :: x = true :: (List.replicate j true ++ x) := by
      rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ', List.replicate_succ, List.cons_append]
    simpa only [c, suf, List.length_cons, List.replicate_succ, hTime, happ,
      formatted, rows, encodeWords, List.flatMap_cons, List.reverse_append, quoteBits,
      List.cons_append, List.nil_append, List.reverse_cons, List.reverse_singleton,
      List.append_assoc, List.singleton_append] using h

private theorem clearInputStep (b : Bool) (r x rev : Bits) :
    step (cfg .clearInput (b :: r) [] x [] rev []) =
      some (cfg .clearInput r [] x [] rev []) := by
  cases b <;> (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem clearInputEnd (x rev : Bits) :
    step (cfg .clearInput [] [] x [] rev []) = some (cfg .clearSeed [] [] x [] rev []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private def clearInputRun (r x rev : Bits) :
    Run (cfg .clearInput r [] x [] rev []) (cfg .clearSeed [] [] x [] rev []) (r.length+1) := by
  induction r with
  | nil => exact one (clearInputEnd x rev)
  | cons b r ih =>
    simpa only [List.length_cons, Nat.add_comm 1 (r.length + 1)] using
      seq (one (clearInputStep b r x rev)) ih

private theorem clearSeedStep (b : Bool) (x rev : Bits) :
    step (cfg .clearSeed [] [] (b :: x) [] rev []) = some (cfg .clearSeed [] [] x [] rev []) := by
  cases b <;> (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem clearSeedEnd (rev : Bits) :
    step (cfg .clearSeed [] [] [] [] rev []) = some (cfg .emit [] [] [] [] rev []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private def clearSeedRun (x rev : Bits) :
    Run (cfg .clearSeed [] [] x [] rev []) (cfg .emit [] [] [] [] rev []) (x.length+1) := by
  induction x with
  | nil => exact one (clearSeedEnd rev)
  | cons b x ih =>
    simpa only [List.length_cons, Nat.add_comm 1 (x.length + 1)] using
      seq (one (clearSeedStep b x rev)) ih

private theorem emitStep (b : Bool) (rev out : Bits) :
    step (cfg .emit [] [] [] [] (b :: rev) out) = some (cfg .emit [] [] [] [] rev (b :: out)) := by
  cases b <;> (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem emitEnd (out : Bits) :
    step (cfg .emit [] [] [] [] [] out) = some (done out) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private def emitRun (rev out : Bits) :
    Run (cfg .emit [] [] [] [] rev out) (done (rev.reverse ++ out)) (rev.length+1) := by
  induction rev generalizing out with
  | nil => exact one (emitEnd out)
  | cons b rev ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (rev.length + 1)] using seq (one (emitStep b rev out)) (ih (b :: out))

private theorem quoteBits_length (x : Bits) : (quoteBits x).length = 2 * x.length := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    change (true :: b :: quoteBits xs).length = _
    simp only [List.length_cons, ih]
    omega


private theorem formatted_length (x : Bits) (j : ℕ) :
    (formatted x j).length = j * (2*x.length+j) := by
  induction j generalizing x with
  | zero => simp [formatted, rows, encodeWords]
  | succ j ih =>
    change ((quoteBits x ++ [false]) ++ formatted (true :: x) j).length = _
    simp only [List.length_append, List.length_singleton, quoteBits_length, ih, List.length_cons, List.length_nil]
    ring

private def formatRun (w : Bits) :
    Run (cfg .count w [] [] [] [] []) (done (format w))
      ((w.length+1)*(10*w.length+10)) := by
  let p := readCount w
  let q := readSeed p.2
  let x := q.1
  let r := q.2
  let rest := List.replicate p.1 true ++ x
  let rev := (formatted x p.1).reverse
  have h1 : Run (cfg .count w [] [] [] [] [])
      (cfg .seedTag p.2 (List.replicate p.1 true) [] [] [] []) (p.1+1) := by
    simpa only [List.append_nil] using countRun w []
  have h2 : Run (cfg .seedTag p.2 (List.replicate p.1 true) [] [] [] [])
      (cfg .nextRow r (List.replicate p.1 true) x [] [] []) (2*x.length+2) := by
    simpa only [List.append_nil] using seedRun p.2 (List.replicate p.1 true) []

  have h3 : Run (cfg .nextRow r (List.replicate p.1 true) x [] [] [])
      (cfg .clearInput r [] rest [] rev []) (p.1*(2*x.length+2+p.1)+1) := by
    simpa only [List.append_nil] using rowsRun r x [] p.1
  have h6 : Run (cfg .emit [] [] [] [] rev []) (done (format w))
      (p.1*(2*x.length+p.1)+1) := by
    simpa only [rev, format, p, q, x, r, List.reverse_reverse, List.append_nil,
      List.length_reverse, formatted_length] using emitRun rev []
  have hp : p.1 + p.2.length ≤ w.length := readCount_size w
  have hq : 2*x.length + r.length ≤ p.2.length := readSeed_size p.2
  have hRest : rest.length = p.1 + x.length := by simp [rest]
  have hRowCost : p.1*(2*x.length+2+p.1) ≤ w.length*(3*w.length+2) :=
    Nat.mul_le_mul (by omega) (by omega)
  exact relax (seq (seq (seq (seq (seq h1 h2) h3) (clearInputRun r rest rev))
    (clearSeedRun rest rev)) h6) (by nlinarith)

private theorem cfg_eq {c d : Cfg} (hl : c.l = d.l) (hv : c.var = d.var)
    (hs : ∀ t, c.stk t = d.stk t) : c = d := by
  have he := funext hs
  cases c
  cases d
  cases hl
  cases hv
  cases he
  rfl

private theorem init_eq (w : Bits) : initList machine w = cfg .count w [] [] [] [] [] := by
  refine cfg_eq (c := initList machine w) (d := cfg .count w [] [] [] [] []) rfl rfl ?_
  intro t
  cases t <;> simp [machine, initList, cfg, stk]

private theorem halt_eq (w : Bits) : haltList machine w = done w := by
  refine cfg_eq (c := haltList machine w) (d := done w) rfl rfl ?_
  intro t
  cases t <;> simp [machine, haltList, done, stk]

/-- Frame all indexed inputs while copying the shared seed once per row. -/
theorem format_polytime : PolyTimeComputable format := by
  let p : Polynomial ℕ :=
    (Polynomial.X + 1) * (Polynomial.C 10 * Polynomial.X + Polynomial.C 10)
  refine ⟨{
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := p
    outputsFun := ?_ }⟩
  intro w
  change Run (initList machine (w.map id)) (haltList machine ((format w).map id))
    (p.eval w.length)
  simpa only [List.map_id, init_eq, halt_eq, p, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C] using formatRun w


private theorem rows_eq (w : Bits) (k j : ℕ) :
    rows (enc j w) k = (List.range k).map (fun i => enc (j+i) w) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [rows, show true :: enc j w = enc (j+1) w by rfl, ih, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Function.comp_def, Nat.add_zero]
    congr 2
    funext i
    rw [show j + 1 + i = j + i.succ by omega]

theorem format_spec (j : ℕ) (w : Bits) :
    format (enc j (quoteBits (enc 0 w).reverse ++ [false])) =
      encodeWords ((List.finRange j).map (fun i => enc i.val w)) := by
  simp only [format, readCount_spec, readSeed_spec _ [], List.reverse_reverse, formatted,
    rows_eq, Nat.zero_add]
  rw [show (fun i : Fin j => enc i.val w) = (fun i => enc i w) ∘ Fin.val from rfl,
    ← List.map_map, show (List.finRange j).map Fin.val = List.range j by
      apply List.ext_getElem <;> simp]

end
end HILL.PRG.EnumRowsMachine


namespace HILL.PRG.Realizes

open MachineContracts WordCodecs CLRS.Chapter34.Turing.PolyBuilder

variable {α β : Type} {i x y : α → Bits} {m n k : α → ℕ}

/-- A uniform TM2 certificate over a structured, possibly dependent input domain. -/
def R (i x : α → Bits) : Prop :=
  ∃ M : Bits → Bits, PolyTimeComputable M ∧ ∀ a, M (i a) = x a

def N (i : α → Bits) (n : α → ℕ) : Prop :=
  R i (fun a => List.replicate (n a) true)

theorem R.congr (h : R i x) (e : ∀ a, x a = y a) : R i y :=
  (funext e : x = y) ▸ h

theorem N.congr (h : N i m) (e : ∀ a, m a = n a) : N i n :=
  (funext e : m = n) ▸ h

theorem R.input (i : α → Bits) : R i i :=
  ⟨id,polytime_idWord,fun _ => rfl⟩

theorem R.const (i : α → Bits) (v : Bits) : R i (fun _ => v) :=
  ⟨_,polytime_constWord v,fun _ => rfl⟩

theorem N.const (i : α → Bits) (c : ℕ) : N i (fun _ => c) :=
  R.const i (List.replicate c true)

theorem R.run (h : R i x) {M : Bits → Bits} (hM : PolyTimeComputable M) :
    R i (fun a => M (x a)) := by
  obtain ⟨A,hA,he⟩ := h
  exact ⟨_,polytime_comp hA hM,fun a => congrArg M (he a)⟩

theorem R.append (hx : R i x) (hy : R i y) : R i (fun a => x a ++ y a) := by
  obtain ⟨A,hA,he⟩ := hx
  obtain ⟨B,hB,hf⟩ := hy
  exact ⟨_,polytime_append hA hB,fun a => congrArg₂ (· ++ ·) (he a) (hf a)⟩

theorem R.bind {p q : β → Bits} (h : R p q) (f : α → β) (hp : R i (fun a => p (f a))) :
    R i (fun a => q (f a)) := by
  obtain ⟨A,hA,he⟩ := h
  exact (hp.run hA).congr fun a => he _

theorem R.len (h : R i x) : N i (fun a => (x a).length) := by
  obtain ⟨A,hA,he⟩ := h
  refine ⟨_,polytime_unary_product hA (polytime_constWord [true]),fun a => ?_⟩
  simp [he]

theorem N.word (h : N i n) : R i (fun a => List.replicate (n a) true) := h

theorem N.add (hm : N i m) (hn : N i n) : N i (fun a => m a + n a) :=
  (hm.word.append hn.word).congr (fun _ => (List.replicate_add ..).symm)

theorem N.mul (hm : N i m) (hn : N i n) : N i (fun a => m a * n a) := by
  obtain ⟨A,hA,he⟩ := hm
  obtain ⟨B,hB,hf⟩ := hn
  refine ⟨_,polytime_unary_product hA hB,fun a => ?_⟩
  simp only [he,hf,List.length_replicate]

theorem N.enc (hn : N i n) (hx : R i x) : R i (fun a => HILL.PRG.enc (n a) (x a)) :=
  hn.word.append ((R.const i [false]).append hx)

theorem N.encA (hn : N i n) (hm : N i m) (hx : R i x) :
    R i (fun a => encAdvice (n a) (m a) (x a)) :=
  hn.enc (hm.enc hx)

theorem R.first (h : R i (fun a => enc (n a) (x a))) : N i n :=
  (h.run unaryParameter_polytime).congr (fun _ => unaryParameter_replicate _ _)

theorem R.rest (h : R i (fun a => enc (n a) (x a))) : R i x :=
  (h.run dropUnary_polytime).congr (fun _ => dropUnary_replicate _ _)

theorem R.drop (hx : R i x) (hn : N i n) : R i (fun a => (x a).drop (n a)) :=
  ((hn.enc hx).run DropPrefix.run_polytime).congr (fun _ => DropPrefix.run_replicate _ _)

theorem R.take (hx : R i x) (hn : N i n) (hle : ∀ a, n a ≤ (x a).length) :
    R i (fun a => (x a).take (n a)) :=
  ((hn.enc hx).run takeUnary_polytime).congr (fun a => takeUnary_replicate _ _ (hle a))

theorem N.sub (hm : N i m) (hn : N i n) : N i (fun a => m a - n a) :=
  (hm.word.drop hn).len.congr (by simp)

theorem R.bit (hx : R i x) (hn : N i n) (hlt : ∀ a, n a < (x a).length) :
    R i (fun a => [(x a)[n a]'(hlt a)]) := by
  refine ((hx.drop hn).take (N.const i 1) (fun a => ?_)).congr (fun a => ?_)
  · simp only [List.length_drop]; have := hlt a; omega
  · rw [List.drop_eq_getElem_cons (hlt a)]; rfl

abbrev Row (k : α → ℕ) := Σ a, Fin (k a)
def rowIn (i : α → Bits) (k : α → ℕ) (p : Row k) := enc p.2.val (i p.1)

theorem R.lift (h : R i x) (k : α → ℕ) :
    R (rowIn i k) (fun p => x p.1) :=
  h.bind Sigma.fst ((R.input (rowIn i k)).run dropUnary_polytime |>.congr fun p =>
    dropUnary_replicate p.2.val (i p.1))

theorem N.lift (h : N i n) (k : α → ℕ) :
    N (rowIn i k) (fun p => n p.1) := h.word.lift k

theorem N.index (i : α → Bits) (k : α → ℕ) :
    N (rowIn i k) (fun p => p.2.val) :=
  ((R.input (rowIn i k)).run unaryParameter_polytime).congr (fun p =>
    unaryParameter_replicate p.2.val (i p.1))

/-- Run a uniform machine on every indexed copy of the input and concatenate its outputs. -/
theorem R.flat {f : (a : α) → Fin (k a) → Bits} (hk : N i k)
    (hf : R (rowIn i k) (fun a => f a.1 a.2)) :
    R i (fun a => (List.finRange (k a)).flatMap (f a)) := by
  obtain ⟨M,hM,he⟩ := hf
  have hb : BatchCallsContract := batch_calls_polytime
  obtain ⟨B,hB,hbe⟩ := plainBatchCalls_of_batchCalls hb
    (M ∘ splitAdviceHeader false) (polytime_comp (splitAdviceHeader_polytime false) hM)
  have hx := (((N.const i 0).enc (R.input i)).run reverseWord_polytime).run quoteBits_polytime
  have hr := (hk.enc (hx.append (R.const i [false]))).run EnumRowsMachine.format_polytime
  refine (((N.const i 0).encA (N.const i 0) hr).run hB).congr (fun a => ?_)
  rw [EnumRowsMachine.format_spec, hbe, List.map_map]
  simp only [Function.comp_def, splitAdviceHeader_encAdvice, Bool.false_eq_true, if_false]
  have hh : (fun j : Fin (k a) => M (enc j.val (i a))) = f a :=
    funext fun j => he ⟨a,j⟩
  rw [hh, List.flatMap_def]

end HILL.PRG.Realizes

namespace HILL.PRG.Realizes

open MachineContracts WordCodecs CLRS.Chapter34.Turing.PolyBuilder
open scoped Classical

variable {α : Type} {i x y : α → Bits} {m n k : α → ℕ} {P Q : α → Prop}

def Test (i : α → Bits) (P : α → Prop) : Prop :=
  N i (fun a => if P a then 1 else 0)

theorem N.sum {f : (a : α) → Fin (k a) → ℕ} (hk : N i k)
    (hf : N (rowIn i k) (fun a => f a.1 a.2)) :
    N i (fun a => ∑ j, f a j) := by
  refine (R.flat (f := fun a j => List.replicate (f a j) true) hk hf.word).len.congr ?_
  intro a
  rw [List.length_flatMap, ← List.ofFn_eq_map, List.sum_ofFn]
  simp only [List.length_replicate]

theorem Test.num (h : Test i P) :
    N i (fun a => if P a then 1 else 0) := h

theorem Test.congr (h : Test i P) (e : ∀ a, P a ↔ Q a) : Test i Q :=
  (funext fun a => propext (e a) : P = Q) ▸ h

theorem Test.not (hp : Test i P) : Test i (fun a => ¬P a) :=
  ((N.const i 1).sub hp.num).congr (by intro a; by_cases h : P a <;> simp [h])

theorem Test.and (hp : Test i P) (hq : Test i Q) : Test i (fun a => P a ∧ Q a) :=
  (hp.num.mul hq.num).congr (by intro a; by_cases h : P a <;> simp [h])

theorem Test.ex {p : (a : α) → Fin (k a) → Prop} (hk : N i k)
    (hp : Test (rowIn i k) (fun a => p a.1 a.2)) : Test i (fun a => ∃ j, p a j) := by
  have h := N.sum (f := fun a j => if p a j then 1 else 0) hk hp.num
  have h0 : Test i (fun a => ¬ ∃ j, p a j) := by
    refine ((N.const i 1).sub h).congr ?_
    intro a
    by_cases h : ∃ j, p a j
    · rw [if_neg (not_not.mpr h)]
      obtain ⟨j,hj⟩ := h
      exact Nat.sub_eq_zero_of_le ((show 1 ≤ if p a j then 1 else 0 by simp [hj]).trans
        (Finset.single_le_sum (f := fun j => if p a j then 1 else 0) (fun j _ => Nat.zero_le _)
          (Finset.mem_univ j)))
    · simp [show ∀ j, ¬ p a j from not_exists.mp h]
  exact h0.not.congr (fun a => not_not)

theorem N.eq_zero (hm : N i m) : Test i (fun a => m a = 0) :=
  ((N.const i 1).sub hm).congr (by intro a; split <;> omega)

theorem N.le (hm : N i m) (hn : N i n) : Test i (fun a => m a ≤ n a) :=
  (hm.sub hn).eq_zero.congr (fun _ => Nat.sub_eq_zero_iff_le)

theorem N.eq (hm : N i m) (hn : N i n) : Test i (fun a => m a = n a) :=
  ((hm.le hn).and (hn.le hm)).congr (fun _ => le_antisymm_iff.symm)

theorem N.dvd (hm : N i m) (hn : N i n) : Test i (fun a => m a ∣ n a) := by
  let l := fun a => n a + 1
  have hl : N i l := hn.add (N.const i 1)
  have he := Test.ex (p := fun a j => n a = m a * j.val) hl
    ((hn.lift l).eq ((hm.lift l).mul (N.index i l)))
  refine he.congr ?_
  intro a
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j.val,hj⟩
  · rintro ⟨j,hj⟩
    by_cases h : n a = 0
    · exact ⟨⟨0,Nat.succ_pos _⟩,by simp [h]⟩
    · have h' : m a ≠ 0 := fun e => h (by simp [hj,e])
      have hj' : j ≤ n a := hj ▸ Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h')
      exact ⟨⟨j,Nat.lt_succ_of_le hj'⟩,hj⟩

/-- Recognize powers of two by excluding divisors greater than one that are odd. -/
theorem N.powTwo (hn : N i n) : Test i (fun a => ∃ j : ℕ, n a = 2^j) := by
  let l := fun a => n a + 1
  have hl : N i l := hn.add (N.const i 1)
  have d := N.index i l
  have he := Test.ex (p := fun a j => (2 ≤ j.val ∧ j.val ∣ n a) ∧ ¬ 2 ∣ j.val) hl
    ((((N.const _ 2).le d).and (d.dvd (hn.lift l))).and ((N.const _ 2).dvd d).not)
  refine (hn.eq_zero.not.and he.not).congr ?_
  intro a
  constructor
  · rintro ⟨ha,hno⟩
    refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd ha ?_⟩
    intro q hq hd
    apply (hq.dvd_iff_eq (by decide : 2 ≠ 1)).mp
    exact of_not_not fun h => hno ⟨⟨q,Nat.lt_succ_of_le
      (Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hd)⟩,⟨hq.two_le,hd⟩,h⟩
  · rintro ⟨j,hj⟩
    refine ⟨by rw [hj]; positivity, ?_⟩
    rintro ⟨d,⟨hd,hd'⟩,hd2⟩
    rw [hj] at hd'
    obtain ⟨b,_,hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd'
    cases b with
    | zero => simp [hb] at hd
    | succ b => exact hd2 (by rw [hb,pow_succ]; exact dvd_mul_left _ _)

theorem countPowers (n : ℕ) :
    (∑ j : Fin n, if ∃ a : ℕ, j.val = 2^a then 1 else 0) = Nat.clog 2 n := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  symm
  rw [← Finset.card_range (Nat.clog 2 n)]
  refine Finset.card_bij (fun j hj => ⟨2^j,
    Nat.pow_lt_of_lt_clog (Finset.mem_range.mp hj)⟩) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,rfl⟩
  · intro j hj k hk he
    exact (pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)).injective (congrArg Fin.val he)
  · intro d hd
    obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hd).2
    have he : 2^j < n := hj ▸ d.isLt
    exact ⟨j, Finset.mem_range.mpr ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr he),
      Fin.ext hj.symm⟩

/-- The number of powers of two strictly below a unary bound is its ceiling logarithm. -/
theorem N.clog (hn : N i n) : N i (fun a => Nat.clog 2 (n a)) :=
  (N.sum (f := fun _a j => if ∃ b : ℕ, j.val = 2^b then 1 else 0) hn
    (N.index i n).powTwo.num).congr (fun _ => countPowers _)

theorem R.mask (hp : Test i P) (hx : R i x) : R i (fun a => if P a then x a else []) := by
  refine (hx.take (hp.num.mul hx.len) (fun a => ?_)).congr (fun a => ?_)
  · by_cases h : P a <;> simp [h]
  · by_cases h : P a <;> simp [h]

theorem R.ite (hp : Test i P) (hx : R i x) (hy : R i y) :
    R i (fun a => if P a then x a else y a) :=
  ((R.mask hp hx).append (R.mask hp.not hy)).congr (by intro a; by_cases h : P a <;> simp [h])

theorem R.and {f g : α → Bool} (hf : R i (fun a => [f a])) (hg : R i (fun a => [g a])) :
    R i (fun a => [f a && g a]) := by
  have hp := (hf.append (R.const i [false])).run unaryParameter_polytime
  have ht : Test i (fun a => f a = true) :=
    hp.len.congr (fun a => by cases e : f a <;> simp only [e, Bool.false_eq_true, if_true, if_false] <;> rfl)
  exact (R.ite ht hg (R.const i [false])).congr (by intro a; cases e : f a <;> simp [e])

end HILL.PRG.Realizes


namespace HILL.PRG

theorem mem_cube_iff_length {x : Bits} {T : ℕ} : x ∈ cube T ↔ x.length = T := by
  unfold cube Levin2003.cube
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, rfl⟩
    simp
  · intro h
    subst T
    exact ⟨fun i => x[i.val], List.ofFn_getElem⟩

namespace Blocks

def flatten {k : ℕ} (xs : Fin k → Bits) : Bits := (List.ofFn xs).flatten

def block {k : ℕ} (T : ℕ) (x : Bits) (i : Fin k) : Bits :=
  (x.drop (i.val * T)).take T

theorem flatten_length {k T : ℕ} (xs : Fin k → Bits)
    (hx : ∀ i, (xs i).length = T) : (flatten xs).length = k * T := by
  induction k with
  | zero => simp [flatten]
  | succ k ih =>
    simp only [flatten, List.ofFn_succ, List.flatten_cons, List.length_append, hx]
    rw [← flatten, ih _ (fun i => hx i.succ), Nat.succ_mul, Nat.add_comm]

theorem block_length {k T : ℕ} {x : Bits} (h : x.length = k * T) (i : Fin k) :
    (block T x i).length = T := by
  have hbound : (i.val + 1) * T ≤ k * T := Nat.mul_le_mul_right T i.isLt
  rw [Nat.add_mul, one_mul] at hbound
  simpa [block, h] using (Nat.min_eq_left (show T ≤ k * T - i.val * T by omega))

theorem block_flatten {k T : ℕ} (xs : Fin k → Bits)
    (hx : ∀ i, (xs i).length = T) (i : Fin k) : block T (flatten xs) i = xs i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [block, flatten, List.ofFn_succ] using
        List.take_left' (l₂ := flatten (fun i : Fin k => xs i.succ)) (hx 0)
    · have hdrop : (flatten xs).drop T = flatten (fun i : Fin k => xs i.succ) := by
        simpa [flatten, List.ofFn_succ] using
          List.drop_left' (l₂ := flatten (fun i : Fin k => xs i.succ)) (hx 0)
      change ((flatten xs).drop ((j.val + 1) * T)).take T = xs j.succ
      rw [Nat.add_mul, one_mul, Nat.add_comm (j.val * T) T, ← List.drop_drop, hdrop]
      exact ih _ (fun i => hx i.succ) j

end Blocks
namespace Realizes

open MachineContracts WordCodecs CLRS.Chapter34.Turing.PolyBuilder
open scoped Classical

variable {α : Type} {i x y : α → Bits} {m n k : α → ℕ} {P : α → Prop}

theorem R.cases (hp : Test i P)
    (ht : R (fun a : {a // P a} => i a) (fun a => x a))
    (hf : R (fun a : {a // ¬ P a} => i a) (fun a => x a)) : R i x := by
  obtain ⟨A,hA,eA⟩ := ht
  obtain ⟨B,hB,eB⟩ := hf
  refine (R.ite hp ((R.input i).run hA) ((R.input i).run hB)).congr ?_
  intro a
  split
  · next h => exact eA ⟨a,h⟩
  · next h => exact eB ⟨a,h⟩

theorem R.wordTest (hx : R i x) (v : Bits) : Test i (fun a => x a = v) := by
  induction v generalizing x with
  | nil => exact hx.len.eq_zero.congr (fun _ => List.length_eq_zero_iff)
  | cons b v ih =>
    have hp := (hx.run unaryParameter_polytime).len.eq_zero
    have htail := ih (hx.drop (N.const i 1))
    have hhead (w : Bits) :
        (unaryParameter w).length = 0 ↔ w.head? ≠ some true := by
      cases w with
      | nil => simp [unaryParameter,rewriteStatefulFlatMap,rewriteStatefulFlatMapFrom]; rfl
      | cons c w =>
        cases c with
        | false =>
          rw [show unaryParameter (false :: w) = [] from unaryParameter_replicate 0 w]
          simp
        | true =>
          change (true :: _).length = 0 ↔ _
          simp
    cases b with
    | false =>
      refine ((hx.len.eq_zero.not.and hp).and htail).congr ?_
      intro a
      rw [hhead]
      cases x a with
      | nil => simp
      | cons b xs => cases b <;> simp
    | true =>
      refine (hp.not.and htail).congr ?_
      intro a
      rw [hhead]
      cases x a with
      | nil => simp
      | cons b xs => cases b <;> simp

theorem R.table (s : Finset Bits) (f : Bits → Bits) :
    ∃ M : Bits → Bits, PolyTimeComputable M ∧ ∀ w ∈ s, M w = f w := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨id,polytime_idWord,fun w hw => False.elim (Finset.notMem_empty _ hw)⟩
  | @insert v s hv ih =>
    obtain ⟨M,hM,he⟩ := ih
    obtain ⟨A,hA,h⟩ := R.ite ((R.input (id : Bits → Bits)).wordTest v)
      (R.const _ (f v)) ((R.input _).run hM)
    refine ⟨A,hA,fun w hw => ?_⟩
    change A (id w) = f w
    rw [h]
    simp only [id_eq]
    split
    · next h => rw [h]
    · next h => exact he w ((Finset.mem_insert.mp hw).resolve_left h)

theorem R.finite (x : α → Bits) (d : ℕ) (hd : ∀ a, (i a).length = d)
    (hinj : Function.Injective i) : R i x := by
  classical
  let table := fun w => if h : ∃ a, i a = w then x h.choose else []
  obtain ⟨M,hM,he⟩ := R.table (cube d) table
  refine ⟨M,hM,fun a => ?_⟩
  rw [he _ (mem_cube_iff_length.mpr (hd a))]
  have ha : ∃ b, i b = i a := ⟨a,rfl⟩
  simp only [table, dif_pos ha, hinj ha.choose_spec]

theorem R.split (h : R i (fun a => x a ++ y a)) (hn : N i n)
    (hx : ∀ a, (x a).length = n a) : R i x ∧ R i y := by
  refine ⟨(h.take hn ?_).congr (fun a => List.take_left' (hx a)),
    (h.drop hn).congr (fun a => List.drop_left' (hx a))⟩
  simp [hx]

def join {k : ℕ} (g : Fin k → Bits) : Bits := (List.finRange k).flatMap g

theorem join_eq {k : ℕ} (g : Fin k → Bits) : join g = Blocks.flatten g := by
  rw [join, List.flatMap_def, Blocks.flatten, List.ofFn_eq_map]

theorem join_len {k n : ℕ} (g : Fin k → Bits) (hg : ∀ j, (g j).length = n) :
    (join g).length = k*n := by
  rw [join_eq]; exact Blocks.flatten_length g hg

theorem R.chunk {g : (a : α) → Fin (k a) → Bits} (h : R i (fun a => join (g a)))
    (hn : N i n) (hg : ∀ a j, (g a j).length = n a) :
    R (rowIn i k) (fun p => g p.1 p.2) := by
  have hl := (h.lift k).drop ((N.index i k).mul (hn.lift k))
  refine (hl.take (hn.lift k) ?_).congr ?_
  · intro p
    rw [List.length_drop, join_len _ (hg p.1)]
    have := Nat.mul_le_mul_right (n p.1) p.2.isLt
    rw [Nat.succ_mul] at this
    omega
  · intro p
    rw [join_eq]
    exact Blocks.block_flatten (g p.1) (hg p.1) p.2

theorem R.ofFn {f : (a : α) → Fin (k a) → Bool} (hk : N i k)
    (hf : R (rowIn i k) (fun a => [f a.1 a.2])) :
    R i (fun a => List.ofFn (f a)) := by
  refine (R.flat (f := fun a j => [f a j]) hk hf).congr ?_
  intro a
  rw [List.ofFn_eq_map]
  induction List.finRange (k a) with
  | nil => rfl
  | cons b l ih => simp [ih]

theorem N.repeatFalse (hn : N i n) : R i (fun a => List.replicate (n a) false) := by
  refine (R.flat (f := fun _ _ => [false]) hn (R.const _ [false])).congr ?_
  intro a
  generalize h : List.finRange (n a) = l
  have he : l.length = n a := by rw [← h]; simp
  conv_rhs => rw [← he]
  clear h he
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.flatMap_cons, List.singleton_append, List.length_cons, List.replicate_succ]
    rw [ih]

theorem R.pad (h : R i x) (hn : N i n) (hle : ∀ a, (x a).length ≤ n a) :
    R i (fun a => padTo (x a) (n a)) := by
  refine (h.append (hn.sub h.len).repeatFalse).congr ?_
  intro a
  rw [padTo, List.take_of_length_le (hle a)]

theorem R.ofFnBit {f : (a : α) → Fin (k a) → Bool} (hf : R i (fun a => List.ofFn (f a))) :
    R (rowIn i k) (fun p => [f p.1 p.2]) := by
  refine ((hf.lift k).bit (N.index i k) (by intro p; simp)).congr ?_
  intro p
  simp

theorem countIP {k : ℕ} (f g : Fin k → Bool) :
    (∑ j, if f j && g j then 1 else 0) =
    (((List.ofFn f).zip (List.ofFn g)).filter (fun z => z.1 && z.2)).length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ, List.ofFn_succ, List.ofFn_succ, List.zip_cons_cons, List.filter_cons]
    rw [ih (fun j => f j.succ) (fun j => g j.succ)]
    split <;> simp_all [Nat.add_comm]

theorem R.ip {f g : (a : α) → Fin (k a) → Bool} (hk : N i k)
    (hf : R i (fun a => List.ofFn (f a))) (hg : R i (fun a => List.ofFn (g a))) :
    R i (fun a => [HILL.PRG.ip (List.ofFn (f a)) (List.ofFn (g a))]) := by
  have hc := hf.ofFnBit.and hg.ofFnBit
  have ht := hc.wordTest [true]
  have hh := N.sum (f := fun a j => if f a j && g a j then 1 else 0) hk
    (ht.num.congr (by intro p; simp))
  refine (R.ite ((N.const i 2).dvd hh) (R.const i [false]) (R.const i [true])).congr ?_
  intro a
  rw [HILL.PRG.ip, countIP, Nat.dvd_iff_mod_eq_zero]
  split
  · next h => simp [h]
  · next h =>
    simp only [List.cons.injEq, and_true, eq_comm (a := true), beq_iff_eq]
    omega

end Realizes
end HILL.PRG


namespace HILL.PRG.Realizes

open WordCodecs
open scoped Classical
set_option maxHeartbeats 1500000

variable {α : Type} {i x y : α → Bits} {n d : α → ℕ}

theorem N.param {t : ℕ → ℕ} (hn : N i n) (ht : PTimeParam t) : N i (fun a => t (n a)) :=
  (hn.word.run ht.2).congr (by simp)

theorem N.keyLen {h : HashFamily} (hn : N i n) (hh : h.PTime)
    (hd : N i (fun a => h.outLen (n a))) : N i (fun a => h.keyLen (n a)) := by
  obtain ⟨K,I,hK,hI,hki⟩ := hh.2.2.2.1
  exact ((hn.encA hd (R.const i [])).run hK).congr (fun a => (hki _).1)

theorem R.hash {h : HashFamily} (hn : N i n) (hh : h.PTime)
    (hd : N i (fun a => h.outLen (n a))) (hx : R i x) (hy : R i y)
    (hxl : ∀ a, (x a).length = h.keyLen (n a))
    (hyl : ∀ a, (y a).length = h.inLen (n a)) :
    R i (fun a => h.eval (n a) (x a) (y a)) ∧
    ∀ a, (h.eval (n a) (x a) (y a)).length = h.outLen (n a) := by
  obtain ⟨M,hM,e⟩ := hh.2.2.2.2
  have he := fun a => e _ _ _ (mem_cube_iff_length.mpr (hxl a)) (mem_cube_iff_length.mpr (hyl a))
  exact ⟨((hn.encA hd (hx.append hy)).run hM).congr (fun a => (he a).1), fun a => (he a).2⟩

theorem R.eval {F : FunEns} (hn : N i n) (hF : F.PTime (fun _ => 0))
    (hx : R i x) (hxl : ∀ a, (x a).length = F.t (n a)) :
    R i (fun a => padTo (F.f 0 (n a) (x a)) (F.ℓ (n a))) := by
  obtain ⟨M,hM,e⟩ := hF.2.2.2
  have he := fun a => e _ _ (mem_cube_iff_length.mpr (hxl a))
  have hr : R i (fun a => F.f 0 (n a) (x a)) :=
    ((hn.encA (N.const i 0) hx).run hM).congr (fun a => (he a).1)
  exact hr.pad (hn.param hF.2.1) (fun a => (he a).2.le)

theorem index_len {m : ℕ} (j : Fin m) : (indexBits j).length = m := by
  simp only [indexBits, List.length_append, List.length_replicate, List.length_singleton]
  omega

theorem R.index_val {j : (a : α) → Fin (n a)} (h : R i (fun a => indexBits (j a))) :
    N i (fun a => (j a).val) :=
  (h.run unaryParameter_polytime).congr (by
    intro a
    simp only [indexBits, List.append_assoc, List.singleton_append, unaryParameter_replicate])

theorem makeRow (F : FunEns) (hf : ∀ n, F.t n = n) (hF : F.PTime (fun _ => 0))
    (h : HashFamily) (hh : h.PTime)
    (hin : ∀ n, 1 ≤ n → h.inLen n = n)
    (hout : ∀ n, 1 ≤ n → h.outLen n = n + Nat.clog 2 (2 * n))
    (hn : N i n) (hpos : ∀ a, 1 ≤ n a)
    (X : (a : α) → Fin (n a) → Bool) (J : (a : α) → Fin (n a))
    (K : (a : α) → Fin (h.keyLen (n a)) → Bool)
    (hX : R i (fun a => List.ofFn (X a))) (hJ : R i (fun a => indexBits (J a)))
    (hK : R i (fun a => List.ofFn (K a))) :
    R i (fun a =>
      let q := fPrime64 F h (n a) (X a) (J a) (K a)
      padTo q.1 (F.ℓ (n a)) ++ padTo q.2.1 (h.outLen (n a)) ++
      indexBits q.2.2.1 ++ padTo q.2.2.2 (h.keyLen (n a))) := by
  have hc := ((N.const i 2).mul hn).clog
  have hd : N i (fun a => h.outLen (n a)) :=
    (hn.add hc).congr (fun a => (hout _ (hpos a)).symm)
  have he := R.eval hn hF hX (fun a => by rw [List.length_ofFn,hf])
  obtain ⟨hr,hrl⟩ := R.hash hn hh hd hK hX (fun _ => List.length_ofFn)
    (fun a => by rw [List.length_ofFn,hin _ (hpos a)])
  have ht := hr.take (hJ.index_val.add hc) (fun a => by
    rw [hrl,hout _ (hpos a)]; exact Nat.add_le_add_right (J a).isLt.le _)
  have hp := ht.pad hd (fun a => by simp [hrl])
  have hkp := hK.pad (hn.keyLen hh hd) (fun a => by simp)
  exact ((he.append hp).append hJ).append hkp

abbrev Seed (k : ℕ → ℕ) (h hp : HashFamily) (n : ℕ) :=
  Seed64 n (k n) (h.keyLen n) (hp.keyLen n)

theorem split_seed (k : ℕ → ℕ) (h hp : HashFamily)
    (hk : N i (fun a => k (n a))) (hn : N i n)
    (hr : N i (fun a => h.keyLen (n a))) (hu : N i (fun a => hp.keyLen (n a)))
    (s : (a : α) → Seed k h hp (n a)) (tail : α → Bits)
    (hs : R i (fun a => encodeSeed64 (s a) ++ tail a)) :
    R i (fun a => join (fun j => List.ofFn ((s a).X j))) ∧
    R i (fun a => join (fun j => indexBits ((s a).I j))) ∧
    R i (fun a => join (fun j => List.ofFn ((s a).R j))) ∧
    R i (fun a => List.ofFn (s a).U) ∧
    R i (fun a => join (fun j => List.ofFn ((s a).Y j))) ∧ R i tail := by
  let X := fun a => join (fun j => List.ofFn ((s a).X j))
  let I := fun a => join (fun j => indexBits ((s a).I j))
  let K := fun a => join (fun j => List.ofFn ((s a).R j))
  let U := fun a => List.ofFn (s a).U
  let Y := fun a => join (fun j => List.ofFn ((s a).Y j))
  have he : R i (fun a => X a ++ (I a ++ (K a ++ (U a ++ (Y a ++ tail a))))) :=
    hs.congr (by intro a; simp only [encodeSeed64, List.append_assoc, X,I,K,U,Y,join,indexBits])
  obtain ⟨h1,h2⟩ := he.split (hk.mul hn) (fun _ => join_len _ (fun _ => List.length_ofFn))
  obtain ⟨h3,h4⟩ := h2.split (hk.mul hn) (fun _ => join_len _ (fun _ => index_len _))
  obtain ⟨h5,h6⟩ := h4.split (hk.mul hr) (fun _ => join_len _ (fun _ => List.length_ofFn))
  obtain ⟨h7,h8⟩ := h6.split hu (fun _ => List.length_ofFn)
  exact ⟨h1,h3,h5,h7,h8.split (hk.mul hn) (fun _ => join_len _ (fun _ => List.length_ofFn))⟩

def rowsOut (F : FunEns) (k : ℕ → ℕ) (h hp : HashFamily)
    (m : ℕ) (s : Seed k h hp m) (w : Bits) : Bits :=
  padTo w (hp.outLen m) ++
  join (fun j =>
    let q := fPrime64 F h m (s.X j) (s.I j) (s.R j)
    padTo q.1 (F.ℓ m) ++ padTo q.2.1 (h.outLen m) ++
      indexBits q.2.2.1 ++ padTo q.2.2.2 (h.keyLen m)) ++
  padTo (List.ofFn s.U) (hp.keyLen m) ++ join (fun j => List.ofFn (s.Y j))

def firstD (k : ℕ → ℕ) (h hp : HashFamily)
    (m : ℕ) (s : Seed k h hp m) : Bits :=
  hp.eval m (List.ofFn s.U)
    (List.ofFn (fun j : Fin (k m) => HILL.PRG.ip (List.ofFn (s.X j)) (List.ofFn (s.Y j))))

/-- Assemble both laws with arbitrary trailing data of at most the advised length. -/
theorem positive (F : FunEns) (hf : ∀ n, F.t n = n)
    (hF : F.PTime (fun _ => 0)) (k : ℕ → ℕ) (hkpt : PTimeParam k)
    (h hp : HashFamily) (hh : h.PTime) (hhp : hp.PTime)
    (hin : ∀ n, 1 ≤ n → h.inLen n = n)
    (hout : ∀ n, 1 ≤ n → h.outLen n = n + Nat.clog 2 (2 * n))
    (hpin : ∀ n, 1 ≤ n → hp.inLen n = k n)
    (hpout : ∀ n, 1 ≤ n → hp.outLen n = m64 F k n)
    (hpos : ∀ a, 1 ≤ n a)
    (s : (a : α) → Seed k h hp (n a)) (tail : α → Bits)
    (ht : ∀ a, (tail a).length ≤ m64 F k (n a))
    (he : R i (fun a => encAdvice (n a) (m64 F k (n a)) (encodeSeed64 (s a) ++ tail a))) :
    R i (fun a => rowsOut F k h hp (n a) (s a) (firstD k h hp (n a) (s a))) ∧
    R i (fun a => rowsOut F k h hp (n a) (s a) (tail a)) := by
  have hn : N i n := he.first
  have hm : N i (fun a => hp.outLen (n a)) :=
    he.rest.first.congr (fun a => (hpout _ (hpos a)).symm)
  have hd : N i (fun a => h.outLen (n a)) :=
    (hn.add ((N.const i 2).mul hn).clog).congr (fun a => (hout _ (hpos a)).symm)
  have hK := hn.keyLen hh hd
  have hU := hn.keyLen hhp hm
  have hk := hn.param hkpt
  obtain ⟨hx,hj,hr,hu,hy,htail⟩ := split_seed k h hp hk hn hK hU s tail he.rest.rest
  have hx' := hx.chunk hn (fun _ _ => List.length_ofFn)
  have hj' := hj.chunk hn (fun _ _ => index_len _)
  have hr' := hr.chunk hK (fun _ _ => List.length_ofFn)
  have hy' := hy.chunk hn (fun _ _ => List.length_ofFn)
  let K := fun a => k (n a)
  have hn' := hn.lift K
  have row := makeRow F hf hF h hh hin hout hn' (fun a => hpos a.1)
    (fun a => (s a.1).X a.2) (fun a => (s a.1).I a.2) (fun a => (s a.1).R a.2) hx' hj' hr'
  have rows := R.flat (f := fun a j =>
    let q := fPrime64 F h (n a) ((s a).X j) ((s a).I j) ((s a).R j)
    padTo q.1 (F.ℓ (n a)) ++ padTo q.2.1 (h.outLen (n a)) ++
      indexBits q.2.2.1 ++ padTo q.2.2.2 (h.keyLen (n a))) hk row
  have hips := R.ofFn (f := fun a j =>
    HILL.PRG.ip (List.ofFn ((s a).X j)) (List.ofFn ((s a).Y j))) hk (R.ip hn' hx' hy')
  obtain ⟨hhash,hlen⟩ := R.hash hn hhp hm hu hips (fun _ => List.length_ofFn)
    (fun a => by rw [List.length_ofFn, hpin _ (hpos a)])
  have hup := hu.pad hU (fun a => by simp)
  have houtD := hhash.pad hm (fun a => (hlen a).le)
  have houtE := htail.pad hm (fun a => by rw [hpout _ (hpos a)]; exact ht a)
  exact ⟨((houtD.append rows).append hup).append hy,
    ((houtE.append rows).append hup).append hy⟩

theorem seed_zero {q r u : ℕ} (s : Seed64 0 q r u) :
    encodeSeed64 s = List.ofFn s.U := by
  have he : q = 0 := Nat.eq_zero_of_not_pos (fun h => Fin.elim0 (s.I ⟨0,h⟩))
  subst q
  simp [encodeSeed64]

theorem seed_zero_injective {q r u : ℕ} :
    Function.Injective (@encodeSeed64 0 q r u) := by
  intro s t he
  rw [seed_zero,seed_zero] at he
  have hu := List.ofFn_injective he
  have hq : q = 0 := Nat.eq_zero_of_not_pos (fun h => Fin.elim0 (s.I ⟨0,h⟩))
  subst q
  cases s with
  | mk x j r' u' y =>
    cases t with
    | mk xx jj rr uu yy =>
      change u' = uu at hu
      subst uu
      congr 1 <;> funext a <;> exact Fin.elim0 a

/-- Extend a uniform positive-parameter evaluator by a finite table at zero.
Hash domain and range compatibility were imposed only at positive parameters. -/
theorem addZero {S : ℕ → Type} (a : ℕ → ℕ)
    (w o : (m : ℕ) → S m → Bits) (d : ℕ)
    (h0 : ∀ s, (w 0 s).length = d) (hi : Function.Injective (w 0))
    (hpos : R (fun p : {p : Σ m, S m // p.1 ≠ 0} => encAdvice p.val.1 (a p.val.1)
        (w p.val.1 p.val.2)) (fun p => o p.val.1 p.val.2)) :
    ∃ M : Bits → Bits, PolyTimeComputable M ∧
      ∀ m s, M (encAdvice m (a m) (w m s)) = o m s := by
  let input := fun p : Σ m, S m => encAdvice p.1 (a p.1) (w p.1 p.2)
  have hn : N input Sigma.fst :=
    ((R.input input).run unaryParameter_polytime).congr (fun p => unaryParameter_encAdvice _ _ _)
  have rz := R.finite (i := w 0) (o 0) d h0 hi
  obtain ⟨M,hM,he⟩ := rz
  have rz' : R (fun p : {p : Σ m, S m // p.1 = 0} => input p.val)
      (fun p => o p.val.1 p.val.2) := by
    refine (((R.input _).run (splitAdviceHeader_polytime false)).run hM).congr ?_
    rintro ⟨⟨m,s⟩,hm⟩
    change m = 0 at hm
    subst m
    simpa only [input, splitAdviceHeader_encAdvice, Bool.false_eq_true, if_false] using he s
  have hr : R input (fun p => o p.1 p.2) := R.cases hn.eq_zero rz' hpos
  obtain ⟨A,hA,h⟩ := hr
  exact ⟨A,hA,fun m s => h ⟨m,s⟩⟩

end HILL.PRG.Realizes

open HILL.PRG HILL.PRG.Realizes
set_option maxHeartbeats 2000000

theorem solution (F : FunEns) (hf : ∀ n, F.t n = n)
    (hF : F.PTime (fun _ => 0)) (k : ℕ → ℕ) (hkpt : PTimeParam k)
    (h hp : HashFamily) (hh : h.PTime) (hhp : hp.PTime)
    (hin : ∀ n, 1 ≤ n → h.inLen n = n)
    (hout : ∀ n, 1 ≤ n → h.outLen n = n + Nat.clog 2 (2 * n))
    (hpin : ∀ n, 1 ≤ n → hp.inLen n = k n)
    (hpout : ∀ n, 1 ≤ n → hp.outLen n = m64 F k n) :
    (∃ M : Bits → Bits, PolyTimeComputable M ∧
      ∀ n, ∀ seed : Seed64 n (k n) (h.keyLen n) (hp.keyLen n),
        M (encAdvice n (m64 F k n) (encodeSeed64 seed)) =
          encodeOut64 F h hp n (k n) (outD64 F h hp n (k n) seed)) ∧
    (∃ M : Bits → Bits, PolyTimeComputable M ∧
      ∀ n, ∀ seed : Seed64 n (k n) (h.keyLen n) (hp.keyLen n),
      ∀ z : Fin (m64 F k n) → Bool,
        M (encAdvice n (m64 F k n) (encodeSeed64 seed ++ List.ofFn z)) =
          encodeOut64 F h hp n (k n)
            (outE64 F h hp n (k n) (m64 F k n) seed z)) := by
  constructor
  · refine addZero (S := Seed k h hp) (m64 F k) (fun _ s => encodeSeed64 s)
      (fun n s => rowsOut F k h hp n s (firstD k h hp n s)) (hp.keyLen 0)
      (fun s => by rw [seed_zero,List.length_ofFn]) seed_zero_injective ?_
    let A := {p : Σ m, Seed k h hp m // p.1 ≠ 0}
    let n : A → ℕ := fun p => p.val.1
    let s : (p : A) → Seed k h hp (n p) := fun p => p.val.2
    let i : A → Bits := fun p => encAdvice (n p) (m64 F k (n p)) (encodeSeed64 (s p))
    exact (positive (i := i) (n := n) F hf hF k hkpt h hp hh hhp hin hout hpin hpout
      (fun p => Nat.pos_of_ne_zero p.property) s (fun _ => []) (fun _ => Nat.zero_le _)
      ((R.input i).congr (by intro p; rw [List.append_nil]))).1
  · let S := fun n => Seed k h hp n × (Fin (m64 F k n) → Bool)
    have he : Function.Injective (fun p : S 0 => encodeSeed64 p.1 ++ List.ofFn p.2) := by
      intro p q he
      obtain ⟨h1,h2⟩ := List.append_inj he (by rw [seed_zero, seed_zero, List.length_ofFn, List.length_ofFn])
      exact Prod.ext (seed_zero_injective h1) (List.ofFn_injective h2)
    have hr := addZero (S := S) (m64 F k)
      (fun _ p => encodeSeed64 p.1 ++ List.ofFn p.2)
      (fun n p => rowsOut F k h hp n p.1 (List.ofFn p.2)) (hp.keyLen 0 + m64 F k 0)
      (fun p => by rw [List.length_append,seed_zero,List.length_ofFn,List.length_ofFn]) he
    let A := {p : Σ m, S m // p.1 ≠ 0}
    let n : A → ℕ := fun p => p.val.1
    let s : (p : A) → Seed k h hp (n p) := fun p => p.val.2.1
    let t : A → Bits := fun p => List.ofFn p.val.2.2
    let i : A → Bits := fun p => encAdvice (n p) (m64 F k (n p)) (encodeSeed64 (s p) ++ t p)
    obtain ⟨M,hM,h⟩ := hr ((positive (i := i) (n := n) F hf hF k hkpt h hp hh hhp
      hin hout hpin hpout (fun p => Nat.pos_of_ne_zero p.property) s t
      (fun p => List.length_ofFn.le) (R.input i)).2)
    exact ⟨M,hM,fun n seed z => h n (seed,z)⟩
