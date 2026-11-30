-- Prove2me | solution 2 for ArcKayles192.PSPACE.theorem_1_membership
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:04:23.576843+00:00
-- url     : https://prove2.me/submissions/320a8c56-b935-4397-ac72-738a9b7dce9a

import Definitions.hex_03.hex_77.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Internal_ResourceFacts
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_33.hex_5f.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_TapeLemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.GetD
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Definitions.hex_3c.hex_01.Def_OptimalQueuingComplexity_Restless_PSPACEComplete
import Definitions.hex_d8.hex_5d.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_ResourceBounds_Polynomial
import Definitions.hex_a1.hex_1a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Bool
import Definitions.hex_22.hex_a6.Def_Cslib_254e30e_Computability_Machines_Turing_MultiTape_Deterministic
import Definitions.hex_a9.hex_9c.Def_ArcKayles192_PSPACE_Game
import Definitions.hex_39.hex_ac.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Pair
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_b2.hex_86.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Option
import Definitions.hex_07.hex_e0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Unary
import Definitions.hex_c3.hex_10.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime
import Definitions.hex_9d.hex_ff.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Basic
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_5f.hex_13.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Div
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_9d.hex_22.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Combinators_IterateWhile
import Definitions.hex_ab.hex_e5.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Combinators_Comp
import Definitions.hex_fa.hex_ea.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Combinators_Ite
import Definitions.hex_23.hex_25.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Combinators_Encoding
import Definitions.hex_3b.hex_96.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Plumbing_Tidy_Basic

set_option linter.all false
set_option maxHeartbeats 4000000

namespace Turing.TM2

def stepTotal {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → Stmt Γ Λ σ) (cfg : Cfg Γ Λ σ) : Cfg Γ Λ σ :=
  cfg.l.elim cfg (fun l => stepAux (M l) cfg.var cfg.stk)

end Turing.TM2

namespace Turing.MultiTapeTM.ToTM2

@[ext]
structure Input (Symbol : Type) where

  left : List Symbol

  right : List Symbol

  atLeft : Bool
deriving Inhabited

namespace Input

variable {Symbol : Type}

def init (input : List Symbol) : Input Symbol := ⟨[], input, false⟩

def read (z : Input Symbol) : Option Symbol :=
  if z.atLeft then none else z.right.head?

def moveLeft (z : Input Symbol) : Input Symbol :=
  if z.atLeft then z else
    match z.left with
    | [] => { z with atLeft := true }
    | a :: l => ⟨l, a :: z.right, false⟩

def moveRight (z : Input Symbol) : Input Symbol :=
  if z.atLeft then { z with atLeft := false } else
    match z.right with
    | [] => z
    | a :: r => ⟨a :: z.left, r, false⟩

def move (z : Input Symbol) : SignType → Input Symbol
  | .neg => z.moveLeft
  | .zero => z
  | .pos => z.moveRight

structure Represents (z : Input Symbol) (input : List Symbol)
    (pos : Fin (input.length + 2)) : Prop where

  contents : z.left.reverse ++ z.right = input

  left_nil : z.atLeft = true → z.left = []

  pos_eq : pos.val = if z.atLeft then 0 else z.left.length + 1

theorem represents_init (input : List Symbol) :
    (init input).Represents input ⟨1, by omega⟩ := by
  constructor <;> simp [init]

namespace Represents

variable {z : Input Symbol} {input : List Symbol} {pos : Fin (input.length + 2)}

theorem length_eq (h : z.Represents input pos) :
    z.left.length + z.right.length = input.length := by
  simpa only [List.length_append, List.length_reverse] using congrArg List.length h.contents

theorem read_eq_getElem? (h : z.Represents input pos) :
    z.read = if pos.val = 0 then none else input[pos.val - 1]? := by
  rcases z with ⟨l, r, b⟩
  cases b with
  | false =>
    have hp : pos.val = l.length + 1 := h.pos_eq
    have hi : input = l.reverse ++ r := h.contents.symm
    simp [read, hp, hi, List.getElem?_append_right, List.head?_eq_getElem?]
  | true => simp [read, h.pos_eq]

theorem read_eq_inputSymbol {k : ℕ} {State : Type*} {cfg : Cfg k Symbol State input}
    (h : z.Represents input cfg.inputPos) : z.read = cfg.inputSymbol := by
  rw [h.read_eq_getElem?]
  unfold Cfg.inputSymbol
  have := cfg.inputPos.isLt
  split_ifs <;> grind

theorem moveLeft (h : z.Represents input pos) :
    z.moveLeft.Represents input (moveInputPos pos .neg) := by
  have hm := val_moveInputPos_eq pos .neg
  simp only [SignType.cast] at hm
  rcases z with ⟨l, r, b⟩
  cases b with
  | true =>
    refine ⟨h.contents, h.left_nil, ?_⟩
    have hp : pos.val = 0 := h.pos_eq
    change (moveInputPos pos .neg).val = 0
    omega
  | false =>
    cases l with
    | nil =>
      refine ⟨h.contents, ?_, ?_⟩
      · simp [Input.moveLeft]
      · have hp : pos.val = 1 := h.pos_eq
        change (moveInputPos pos .neg).val = 0
        omega
    | cons a l =>
      refine ⟨?_, ?_, ?_⟩
      · simpa [Input.moveLeft, List.reverse_cons, List.append_assoc] using h.contents
      · simp [Input.moveLeft]
      · have hp : pos.val = (a :: l).length + 1 := h.pos_eq
        simp only [List.length_cons] at hp
        change (moveInputPos pos .neg).val = l.length + 1
        omega

theorem moveRight (h : z.Represents input pos) :
    z.moveRight.Represents input (moveInputPos pos .pos) := by
  have hm := val_moveInputPos_eq pos .pos
  simp only [SignType.cast] at hm
  have hlen := h.length_eq
  rcases z with ⟨l, r, b⟩
  change l.length + r.length = input.length at hlen
  cases b with
  | true =>
    have hl : l = [] := h.left_nil rfl
    subst l
    refine ⟨h.contents, ?_, ?_⟩
    · simp [Input.moveRight]
    · have hp : pos.val = 0 := h.pos_eq
      change (moveInputPos pos .pos).val = 1
      omega
  | false =>
    cases r with
    | nil =>
      refine ⟨h.contents, h.left_nil, ?_⟩
      have hp : pos.val = l.length + 1 := h.pos_eq
      simp only [List.length_nil, Nat.add_zero] at hlen
      change (moveInputPos pos .pos).val = l.length + 1
      omega
    | cons a r =>
      refine ⟨?_, ?_, ?_⟩
      · simpa [Input.moveRight, List.reverse_cons, List.append_assoc] using h.contents
      · simp [Input.moveRight]
      · have hp : pos.val = l.length + 1 := h.pos_eq
        simp only [List.length_cons] at hlen
        change (moveInputPos pos .pos).val = l.length + 1 + 1
        omega

theorem move (h : z.Represents input pos) (d : SignType) :
    (z.move d).Represents input (moveInputPos pos d) := by
  cases d with
  | neg => exact h.moveLeft
  | zero =>
    change z.Represents input (moveInputPos pos 0)
    rwa [moveInputPos_zero]
  | pos => exact h.moveRight

end Represents
end Input
end Turing.MultiTapeTM.ToTM2

namespace Turing.MultiTapeTM.ToTM2

@[ext] structure RawTape (Symbol : Type*) where

  head : Option Symbol

  left : List (Option Symbol)

  right : List (Option Symbol)
  deriving DecidableEq

namespace RawTape

variable {Symbol : Type*}

def init : RawTape Symbol := ⟨none, [], []⟩

instance : Inhabited (RawTape Symbol) := ⟨init⟩

def write (t : RawTape Symbol) (w : Option (Option Symbol)) : RawTape Symbol :=
  { t with head := w.getD t.head }

@[simp] theorem write_none (t : RawTape Symbol) : t.write none = t := rfl

@[simp] theorem head_write (t : RawTape Symbol) (w : Option (Option Symbol)) :
    (t.write w).head = w.getD t.head := rfl

def moveLeft (t : RawTape Symbol) : RawTape Symbol :=
  ⟨t.left.headD none, t.left.tail, t.head :: t.right⟩

def moveRight (t : RawTape Symbol) : RawTape Symbol :=
  ⟨t.right.headD none, t.head :: t.left, t.right.tail⟩

def step (t : RawTape Symbol) (a : Option (Option Symbol) × SignType) : RawTape Symbol :=
  match a.2 with
  | .neg => (t.write a.1).moveLeft
  | .zero => t.write a.1
  | .pos => (t.write a.1).moveRight

def read (t : RawTape Symbol) : ℤ → Option Symbol
  | .ofNat 0 => t.head
  | .ofNat (n + 1) => t.right.getD n none
  | .negSucc n => t.left.getD n none

def Represents (t : RawTape Symbol) (native : ℤ → Option Symbol) (pos : ℤ) : Prop :=
  ∀ z, t.read z = native (pos + z)

@[simp] theorem read_zero (t : RawTape Symbol) : t.read 0 = t.head := by simp [read]

@[simp] theorem read_init (z : ℤ) : (init : RawTape Symbol).read z = none := by
  cases z with
  | ofNat n => cases n <;> simp [read, init]
  | negSucc n => simp [read, init]

theorem read_write (t : RawTape Symbol) (w : Option (Option Symbol)) (z : ℤ) :
    (t.write w).read z = if z = 0 then w.getD t.head else t.read z := by
  cases z with
  | ofNat n => cases n <;> simp [read, write, add_eq_zero_iff_eq_neg]
  | negSucc n => simp [read, write]

theorem read_moveLeft (t : RawTape Symbol) (z : ℤ) :
    t.moveLeft.read z = t.read (z - 1) := by
  rcases t with ⟨h, l, r⟩
  cases z with
  | ofNat n =>
    cases n with
    | zero => cases l <;> rfl
    | succ n =>
      have he : (Int.ofNat (n + 1) : ℤ) - 1 = Int.ofNat n := by
        simp only [Int.ofNat_eq_natCast]
        omega
      rw [he]
      cases n <;> rfl
  | negSucc n =>
    have he : Int.negSucc n - 1 = Int.negSucc (n + 1) := by omega
    rw [he]
    cases l <;> rfl

theorem read_moveRight (t : RawTape Symbol) (z : ℤ) :
    t.moveRight.read z = t.read (z + 1) := by
  rcases t with ⟨h, l, r⟩
  cases z with
  | ofNat n =>
    have he : (Int.ofNat n : ℤ) + 1 = Int.ofNat (n + 1) := by
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [he]
    cases n <;> cases r <;> rfl
  | negSucc n =>
    cases n with
    | zero => rfl
    | succ n =>
      have he : Int.negSucc (n + 1) + 1 = Int.negSucc n := by omega
      rw [he]
      rfl

theorem Represents.head {t : RawTape Symbol} {native : ℤ → Option Symbol} {pos : ℤ}
    (h : t.Represents native pos) : t.head = native pos := by
  simpa using h 0

theorem Represents.init : (init : RawTape Symbol).Represents (fun _ => none) 0 := by
  intro z
  exact read_init z

theorem Represents.write {t : RawTape Symbol} {native : ℤ → Option Symbol} {pos : ℤ}
    (h : t.Represents native pos) (w : Option (Option Symbol)) :
    (t.write w).Represents (match w with
      | none => native
      | some s => Function.update native pos s) pos := by
  intro z
  rw [read_write]
  cases w with
  | none =>
    by_cases hz : z = 0
    · subst z; simpa using h 0
    · simpa [hz] using h z
  | some s =>
    by_cases hz : z = 0
    · subst z; simp
    · simpa [hz, show pos + z ≠ pos by omega] using h z

theorem Represents.moveLeft {t : RawTape Symbol} {native : ℤ → Option Symbol} {pos : ℤ}
    (h : t.Represents native pos) : t.moveLeft.Represents native (pos - 1) := by
  intro z
  rw [read_moveLeft, h]
  congr 1
  omega

theorem Represents.moveRight {t : RawTape Symbol} {native : ℤ → Option Symbol} {pos : ℤ}
    (h : t.Represents native pos) : t.moveRight.Represents native (pos + 1) := by
  intro z
  rw [read_moveRight, h]
  congr 1
  omega

theorem Represents.step {t : RawTape Symbol} {native : ℤ → Option Symbol} {pos : ℤ}
    (h : t.Represents native pos) (a : Option (Option Symbol) × SignType) :
    (t.step a).Represents (match a.1 with
      | none => native
      | some s => Function.update native pos s) (pos + a.2) := by
  rcases a with ⟨w, d⟩
  cases w <;> cases d
  · simpa only [RawTape.step, SignType.cast, add_zero] using h.write none
  · simpa only [RawTape.step, SignType.cast, sub_eq_add_neg] using (h.write none).moveLeft
  · simpa only [RawTape.step, SignType.cast] using (h.write none).moveRight
  · simpa only [RawTape.step, SignType.cast, add_zero] using h.write (some _)
  · simpa only [RawTape.step, SignType.cast, sub_eq_add_neg] using (h.write (some _)).moveLeft
  · simpa only [RawTape.step, SignType.cast] using (h.write (some _)).moveRight

@[simp] theorem left_write (t : RawTape Symbol) (w : Option (Option Symbol)) :
    (t.write w).left = t.left := rfl

@[simp] theorem right_write (t : RawTape Symbol) (w : Option (Option Symbol)) :
    (t.write w).right = t.right := rfl

@[simp] theorem length_left_moveLeft (t : RawTape Symbol) :
    t.moveLeft.left.length = t.left.length - 1 := by simp [moveLeft]

@[simp] theorem length_right_moveLeft (t : RawTape Symbol) :
    t.moveLeft.right.length = t.right.length + 1 := rfl

@[simp] theorem length_left_moveRight (t : RawTape Symbol) :
    t.moveRight.left.length = t.left.length + 1 := rfl

@[simp] theorem length_right_moveRight (t : RawTape Symbol) :
    t.moveRight.right.length = t.right.length - 1 := by simp [moveRight]

theorem length_left_step (t : RawTape Symbol) (a : Option (Option Symbol) × SignType) :
    (t.step a).left.length = match a.2 with
      | .neg => t.left.length - 1
      | .zero => t.left.length
      | .pos => t.left.length + 1 := by
  rcases a with ⟨w, d⟩
  cases d <;> simp only [step, length_left_moveLeft, length_left_moveRight, left_write]

theorem length_right_step (t : RawTape Symbol) (a : Option (Option Symbol) × SignType) :
    (t.step a).right.length = match a.2 with
      | .neg => t.right.length + 1
      | .zero => t.right.length
      | .pos => t.right.length - 1 := by
  rcases a with ⟨w, d⟩
  cases d <;> simp only [step, length_right_moveLeft, length_right_moveRight, right_write]

def span (t : RawTape Symbol) : ℕ := t.left.length + t.right.length + 1

@[simp] theorem span_init : (init : RawTape Symbol).span = 1 := rfl

@[simp] theorem span_write (t : RawTape Symbol) (w : Option (Option Symbol)) :
    (t.write w).span = t.span := rfl

theorem span_step (t : RawTape Symbol) (a : Option (Option Symbol) × SignType) :
    (t.step a).span = t.span +
      if (a.2 = .neg ∧ t.left = []) ∨ (a.2 = .pos ∧ t.right = []) then 1 else 0 := by
  rcases a with ⟨w, d⟩
  cases d <;> cases hl : t.left <;> cases hr : t.right <;>
    simp [span, length_left_step, length_right_step, hl, hr,
      Nat.add_comm, Nat.add_left_comm]

theorem span_step_le (t : RawTape Symbol) (a : Option (Option Symbol) × SignType) :
    (t.step a).span ≤ t.span + 1 := by
  rw [span_step]
  split_ifs <;> omega

end RawTape

end Turing.MultiTapeTM.ToTM2

namespace Turing.TM2

open Stmt

variable {K : Type} {Γ : K → Type} {Λ State : Type}

def selectList [DecidableEq State] (values : List State)
    (table : State → Stmt Γ Λ State) : Stmt Γ Λ State :=
  values.foldr (fun value rest => TM2.Stmt.branch (fun state => decide (state = value)) (table value) rest)
    halt

theorem stepAux_selectList [DecidableEq State] [DecidableEq K]
    (values : List State) (table : State → Stmt Γ Λ State)
    (state : State) (store : ∀ s, List (Γ s)) (h : state ∈ values) :
    stepAux (selectList values table) state store = stepAux (table state) state store := by
  induction values with
  | nil => simp at h
  | cons value values ih =>
    simp only [selectList, List.foldr_cons, stepAux]
    by_cases heq : state = value
    · subst value
      simp
    · simp only [heq, decide_false, Bool.cond_false]
      exact ih (List.mem_of_ne_of_mem heq h)

open scoped Classical in

noncomputable def select [Fintype State] (table : State → Stmt Γ Λ State) : Stmt Γ Λ State :=
  selectList (Finset.univ.toList) table

theorem stepAux_select [Fintype State] [DecidableEq K]
    (table : State → Stmt Γ Λ State)
    (state : State) (store : ∀ s, List (Γ s)) :
    stepAux (select table) state store = stepAux (table state) state store := by
  classical
  exact stepAux_selectList _ _ _ _ (by simp)

end Turing.TM2

namespace Turing.MultiTapeTM.ToTM2

noncomputable section

variable {k : ℕ} {State : Type}

inductive Stack (k : ℕ) where
  | input | before | output | reversed
  | work (tape : Fin k) (right : Bool)
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack k → Type
  | .work _ _ => Option Bool
  | _ => Bool

instance (s : Stack k) : Fintype (Alphabet s) := by
  cases s <;> unfold Alphabet <;> infer_instance

inductive Label where
  | run | clean | reverse
  deriving DecidableEq

instance : Fintype Label := ⟨{.run, .clean, .reverse}, by intro l; cases l <;> simp⟩

@[ext] structure Control (k : ℕ) (State : Type) where

  state : Option State

  atLeft : Bool

  head : Fin k → Option Bool

  symbol : Option Bool

  busy : Bool
  deriving Fintype

def initialControl (q : State) : Control k State :=
  ⟨some q, false, fun _ => none, none, false⟩

abbrev Statement (k : ℕ) (State : Type) :=
  TM2.Stmt (Alphabet (k := k)) Label (Control k State)

open TM2.Stmt

def writeWork (i : Fin k) (write : Option (Option Bool)) (next : Statement k State) :
    Statement k State :=
  load (fun v => { v with head := Function.update v.head i (write.getD (v.head i)) }) next

def moveWork (i : Fin k) (direction : SignType) (next : Statement k State) :
    Statement k State :=
  match direction with
  | .zero => next
  | .neg => push (.work i true) (fun v => v.head i)
      (pop (.work i false) (fun v a => { v with head := Function.update v.head i (a.getD none) })
        next)
  | .pos => push (.work i false) (fun v => v.head i)
      (pop (.work i true) (fun v a => { v with head := Function.update v.head i (a.getD none) })
        next)

def workAction (i : Fin k) (action : Option (Option Bool) × SignType)
    (next : Statement k State) : Statement k State :=
  writeWork i action.1 (moveWork i action.2 next)

def moveInput (direction : SignType) (next : Statement k State) : Statement k State :=
  match direction with
  | .zero => next
  | .neg => TM2.Stmt.branch (fun v => v.atLeft) next
      (pop .before (fun v a => { v with symbol := a })
        (TM2.Stmt.branch (fun v => v.symbol.isSome)
          (push .input (fun v => v.symbol.getD false) next)
          (load (fun v => { v with atLeft := true }) next)))
  | .pos => TM2.Stmt.branch (fun v => v.atLeft) (load (fun v => { v with atLeft := false }) next)
      (pop .input (fun v a => { v with symbol := a })
        (TM2.Stmt.branch (fun v => v.symbol.isSome)
          (push .before (fun v => v.symbol.getD false) next) next))

def action (a : Turing.Action k Bool State) : Statement k State :=
  (List.finRange k).foldr (fun i next => workAction i (a.workTapes i) next)
    (moveInput a.inputTape
      (a.output.elim id (fun b => push .reversed (fun _ => b))
        (load (fun v => { v with state := a.state, symbol := none, busy := false })
          (goto (fun _ => .run)))))

def auxiliaries (k : ℕ) : List (Stack k) :=
  [.input, .before] ++ (List.finRange k).flatMap (fun i => [.work i false, .work i true])

def discard (s : Stack k) (next : Statement k State) : Statement k State :=
  pop s (fun v a => { v with busy := v.busy || a.isSome }) next

def clean : Statement k State :=
  load (fun v => { v with busy := false })
    ((auxiliaries k).foldr discard
      (TM2.Stmt.branch (fun v => v.busy) (goto (fun _ => .clean)) (goto (fun _ => .reverse))))

def program [Fintype State] (q₀ : State)
    (transition : State → Option Bool → (Fin k → Option Bool) → Turing.Action k Bool State) :
    Label → Statement k State
  | .run => peek .input (fun v a => { v with symbol := a })
      (TM2.select fun v => match v.state with
        | none => goto (fun _ => .clean)
        | some q => action (transition q (if v.atLeft then none else v.symbol) v.head))
  | .clean => clean
  | .reverse => pop .reversed (fun v a => { v with symbol := a })
      (TM2.Stmt.branch (fun v => v.symbol.isSome)
        (push .output (fun v => v.symbol.getD false) (goto (fun _ => .reverse)))
        (load (fun _ => initialControl q₀) halt))

abbrev machine [Fintype State] (q₀ : State)
    (transition : State → Option Bool → (Fin k → Option Bool) → Turing.Action k Bool State) :
    FinTM2 where
  K := Stack k
  k₀ := .input
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .run
  σ := Control k State
  initialState := initialControl q₀
  m := program q₀ transition

end

end Turing.MultiTapeTM.ToTM2

namespace Turing.MultiTapeTM.ToTM2

@[ext]
structure Data (k : ℕ) (State : Type) where

  state : Option State

  input : Input Bool

  work : Fin k → RawTape Bool

  output : List Bool

namespace Data

variable {k : ℕ} {State : Type}

def init (q₀ : State) (input : List Bool) : Data k State :=
  ⟨some q₀, Input.init input, fun _ => RawTape.init, []⟩

def step (d : Data k State) (a : Action k Bool State) : Data k State where
  state := a.state
  input := d.input.move a.inputTape
  work i := (d.work i).step (a.workTapes i)
  output := d.output ++ a.output.toList

noncomputable def totalStep (tm : MultiTapeTM k Bool State) (d : Data k State) : Data k State :=
  match d.state with
  | none => d
  | some q => d.step (tm.tr q d.input.read (fun i => (d.work i).head))

noncomputable def runFrom (tm : MultiTapeTM k Bool State) (d : Data k State) (t : ℕ) :
    Data k State :=
  (totalStep tm)^[t] d

noncomputable def run (tm : MultiTapeTM k Bool State) (input : List Bool) (t : ℕ) :
    Data k State :=
  runFrom tm (init tm.q₀ input) t

structure Represents (d : Data k State) {sourceInput : List Bool}
    (cfg : Cfg k Bool State sourceInput) : Prop where

  state : d.state = cfg.state

  input : d.input.Represents sourceInput cfg.inputPos

  work : ∀ i, (d.work i).Represents (cfg.workTapes i) (cfg.workTapePos i)

  output : d.output = cfg.output

@[simp]
theorem runFrom_zero (tm : MultiTapeTM k Bool State) (d : Data k State) :
    runFrom tm d 0 = d := by rfl

theorem runFrom_succ (tm : MultiTapeTM k Bool State) (d : Data k State) (t : ℕ) :
    runFrom tm d (t + 1) = totalStep tm (runFrom tm d t) := by
  exact Function.iterate_succ_apply' _ _ _

@[simp]
theorem run_zero (tm : MultiTapeTM k Bool State) (input : List Bool) :
    run tm input 0 = init tm.q₀ input := by rfl

theorem run_succ (tm : MultiTapeTM k Bool State) (input : List Bool) (t : ℕ) :
    run tm input (t + 1) = totalStep tm (run tm input t) := by
  exact runFrom_succ _ _ _

theorem totalStep_of_halt (tm : MultiTapeTM k Bool State) {d : Data k State}
    (h : d.state = none) : totalStep tm d = d := by
  rw [totalStep, h]

theorem totalStep_of_state (tm : MultiTapeTM k Bool State) {d : Data k State} {q : State}
    (h : d.state = some q) :
    totalStep tm d = d.step (tm.tr q d.input.read (fun i => (d.work i).head)) := by
  rw [totalStep, h]

namespace Represents

variable {d : Data k State} {sourceInput : List Bool} {cfg : Cfg k Bool State sourceInput}

theorem init (q₀ : State) (input : List Bool) :
    (Data.init (k := k) q₀ input).Represents (Cfg.init q₀ input) :=
  ⟨rfl, Input.represents_init input, fun _ => RawTape.Represents.init, rfl⟩

theorem step (h : d.Represents cfg) (a : Action k Bool State) :
    (d.step a).Represents (a.apply cfg) :=
  ⟨rfl, h.input.move a.inputTape, fun i => (h.work i).step (a.workTapes i),
    congrArg (· ++ a.output.toList) h.output⟩

theorem totalStep (h : d.Represents cfg) (tm : MultiTapeTM k Bool State) :
    (Data.totalStep tm d).Represents (tm.step cfg) := by
  cases hs : d.state with
  | none =>
    rw [Data.totalStep_of_halt tm hs, tm.step_of_halt (h.state.symm.trans hs)]
    exact h
  | some q =>
    rw [Data.totalStep_of_state tm hs, tm.step_of_state (h.state.symm.trans hs)]
    have hi : d.input.read = cfg.inputSymbol := h.input.read_eq_inputSymbol
    have hw : (fun i => (d.work i).head) = cfg.workTapeSymbols :=
      funext fun i => (h.work i).head
    rw [hi, hw]
    exact h.step _

theorem runFrom (h : d.Represents cfg) (tm : MultiTapeTM k Bool State) (t : ℕ) :
    (Data.runFrom tm d t).Represents (tm.runFrom cfg t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [Data.runFrom_succ, MultiTapeTM.runFrom, Function.iterate_succ_apply',
      ← MultiTapeTM.runFrom]
    exact ih.totalStep tm

end Represents

theorem represents_run (tm : MultiTapeTM k Bool State) (input : List Bool) (t : ℕ) :
    (run tm input t).Represents (tm.runFrom (tm.initCfg input) t) :=
  (Represents.init tm.q₀ input).runFrom tm t

theorem input_length_run (tm : MultiTapeTM k Bool State) (input : List Bool) (t : ℕ) :
    (run tm input t).input.left.length + (run tm input t).input.right.length = input.length :=
  (represents_run tm input t).input.length_eq

theorem output_run (tm : MultiTapeTM k Bool State) (input : List Bool) (t : ℕ) :
    (run tm input t).output = (tm.runFrom (tm.initCfg input) t).output :=
  (represents_run tm input t).output

theorem state_run (tm : MultiTapeTM k Bool State) (input : List Bool) (t : ℕ) :
    (run tm input t).state = (tm.runFrom (tm.initCfg input) t).state :=
  (represents_run tm input t).state

theorem output_prefix_step (d : Data k State) (a : Action k Bool State) :
    d.output <+: (d.step a).output :=
  ⟨a.output.toList, rfl⟩

theorem output_prefix_totalStep (tm : MultiTapeTM k Bool State) (d : Data k State) :
    d.output <+: (totalStep tm d).output := by
  cases hs : d.state with
  | none => rw [totalStep_of_halt tm hs]
  | some q => rw [totalStep_of_state tm hs]; exact output_prefix_step _ _

theorem output_prefix_run (tm : MultiTapeTM k Bool State) (input : List Bool)
    {t u : ℕ} (h : t ≤ u) : (run tm input t).output <+: (run tm input u).output := by
  induction u, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ u _ ih =>
    rw [run_succ]
    exact ih.trans (output_prefix_totalStep tm _)

theorem output_length_run_mono (tm : MultiTapeTM k Bool State) (input : List Bool) :
    Monotone (fun t => (run tm input t).output.length) :=
  fun _ _ h => (output_prefix_run tm input h).length_le

theorem run_eq_of_halt (tm : MultiTapeTM k Bool State) (input : List Bool) {t u : ℕ}
    (hle : t ≤ u) (hhalt : (run tm input t).state = none) :
    run tm input u = run tm input t := by
  induction u, hle using Nat.le_induction with
  | base => rfl
  | succ u _ ih => rw [run_succ, ih, totalStep_of_halt tm hhalt]

theorem output_length_run_le_of_halt (tm : MultiTapeTM k Bool State) (input : List Bool)
    {t : ℕ} (hhalt : (run tm input t).state = none) (u : ℕ) :
    (run tm input u).output.length ≤ (run tm input t).output.length := by
  rcases le_total u t with h | h
  · exact output_length_run_mono tm input h
  · rw [run_eq_of_halt tm input h hhalt]

theorem output_prefix_run_of_computes {tm : MultiTapeTM k Bool State}
    {input output : List Bool} (h : tm.Computes input output) (t : ℕ) :
    (run tm input t).output <+: output := by
  obtain ⟨u, hhalt, hout⟩ := h
  have hraw : (run tm input u).output = output := (output_run tm input u).trans hout
  rcases le_total t u with h | h
  · exact hraw ▸ output_prefix_run tm input h
  · rw [run_eq_of_halt tm input h ((state_run tm input u).trans hhalt), hraw]

theorem output_length_run_le_of_computes {tm : MultiTapeTM k Bool State}
    {input output : List Bool} (h : tm.Computes input output) (t : ℕ) :
    (run tm input t).output.length ≤ output.length :=
  (output_prefix_run_of_computes h t).length_le

end Data
end Turing.MultiTapeTM.ToTM2

namespace Turing.MultiTapeTM.ToTM2

noncomputable section

variable {k : ℕ} {State : Type}

def control (d : Data k State) (symbol : Option Bool := none) (busy : Bool := false) :
    Control k State := ⟨d.state, d.input.atLeft, fun i => (d.work i).head, symbol, busy⟩

def store (d : Data k State) : (s : Stack k) → List (Alphabet s)
  | .input => d.input.right
  | .before => d.input.left
  | .output => []
  | .reversed => d.output.reverse
  | .work i false => (d.work i).left
  | .work i true => (d.work i).right

def encode (d : Data k State) : TM2.Cfg (Alphabet (k := k)) Label (Control k State) :=
  ⟨some .run, control d, store d⟩

end

end Turing.MultiTapeTM.ToTM2

namespace Turing.MultiTapeTM.ToTM2

noncomputable section

variable {k : ℕ} {State : Type}

def inputSymbol (d : Data k State) (direction : SignType) (scratch : Option Bool) : Option Bool :=
  if d.input.atLeft then scratch else
    match direction with
    | .zero => scratch
    | .neg => d.input.left.head?
    | .pos => d.input.right.head?

theorem stepAux_moveInput (d : Data k State) (direction : SignType)
    (next : Statement k State) (scratch : Option Bool) (busy : Bool) :
    TM2.stepAux (moveInput direction next) (control d scratch busy) (store d) =
      TM2.stepAux next
        (control { d with input := d.input.move direction } (inputSymbol d direction scratch) busy)
        (store { d with input := d.input.move direction }) := by
  classical
  rcases d with ⟨state, ⟨left, right, atLeft⟩, work, output⟩
  cases direction <;> cases atLeft
  all_goals try rfl
  all_goals cases left <;> cases right
  all_goals
    simp only [moveInput, TM2.stepAux, control, store, inputSymbol, Input.move, Input.moveLeft,
      Input.moveRight]
  all_goals simp only [Alphabet, List.head?_nil, List.head?_cons, List.tail_nil, List.tail_cons,
    Option.isSome_none, Option.isSome_some, Bool.cond_true, Bool.cond_false,
    Option.getD_some, Bool.false_eq_true, ↓reduceIte]
  all_goals
    congr 1
    funext s
    cases s with
    | work i side => cases side <;> simp [Function.update, store]
    | output => simp only [Function.update, store]; rfl
    | _ => simp [Function.update, store]

theorem stepAux_finish (d : Data k State) (state : Option State) (output : Option Bool)
    (scratch : Option Bool) (busy : Bool) :
    TM2.stepAux
      (output.elim id (fun b => TM2.Stmt.push .reversed (fun _ => b))
        (TM2.Stmt.load (fun v => { v with state := state, symbol := none, busy := false })
          (TM2.Stmt.goto (fun _ => .run))))
      (control d scratch busy) (store d) =
      encode { d with state := state, output := d.output ++ output.toList } := by
  classical
  cases output with
  | none =>
    simp only [Option.elim, encode, Option.toList_none, List.append_nil]
    congr 1
  | some b =>
    simp only [Option.elim, TM2.stepAux, encode, Option.toList_some]
    congr 1
    funext s
    cases s with
    | work i side => cases side <;> simp [Function.update, store]
    | output => simp only [Function.update, store]; rfl
    | _ => simp [Function.update, store]

end

end Turing.MultiTapeTM.ToTM2

namespace Turing.MultiTapeTM.ToTM2

noncomputable section

variable {k : ℕ} {State : Type}

private theorem control_write (d : Data k State) (i : Fin k) (w : Option (Option Bool))
    (symbol : Option Bool) (busy : Bool) :
    { control d symbol busy with
      head := (Function.update (control d symbol busy).head i
        (w.getD ((control d symbol busy).head i))) }
      = control { d with work := Function.update d.work i ((d.work i).write w) } symbol busy := by
  apply Control.ext <;> try rfl
  funext j
  by_cases h : j = i <;> simp [Function.update, control, RawTape.write, h]

private theorem store_write (d : Data k State) (i : Fin k) (w : Option (Option Bool)) :
    store { d with work := Function.update d.work i ((d.work i).write w) } = store d := by
  funext s
  cases s with
  | work j side =>
    by_cases h : j = i <;> cases side <;> simp [store, RawTape.write, h]
  | _ => rfl

private theorem stepAux_writeWork (d : Data k State) (i : Fin k) (w : Option (Option Bool))
    (next : Statement k State) (symbol : Option Bool) (busy : Bool) :
    TM2.stepAux (writeWork i w next) (control d symbol busy) (store d) =
      TM2.stepAux next
        (control { d with work := Function.update d.work i ((d.work i).write w) } symbol busy)
        (store { d with work := Function.update d.work i ((d.work i).write w) }) := by
  simp only [writeWork, TM2.stepAux, control_write, store_write]

private theorem control_moveLeft (d : Data k State) (i : Fin k)
    (symbol : Option Bool) (busy : Bool) :
    { control d symbol busy with head := (Function.update (control d symbol busy).head i
      (((store d (.work i false)).head?).getD none)) } =
      control { d with work := Function.update d.work i (d.work i).moveLeft } symbol busy := by
  apply Control.ext <;> try rfl
  funext j
  by_cases h : j = i
  · subst j
    simp only [control, store, RawTape.moveLeft, List.headD_eq_head?_getD, Function.update_self]
  · simp only [control, store, RawTape.moveLeft, List.headD_eq_head?_getD, Function.update_of_ne h]

private theorem store_moveLeft (d : Data k State) (i : Fin k) :
    Function.update
      (Function.update (store d) (.work i true) ((d.work i).head :: (d.work i).right))
      (.work i false) (d.work i).left.tail =
      store { d with work := Function.update d.work i (d.work i).moveLeft } := by
  funext s
  cases s with
  | work j side =>
    by_cases h : j = i
    · subst j; cases side <;> simp [Function.update, store, RawTape.moveLeft]
    · cases side <;> simp [Function.update, store, h]
  | _ => rfl

private theorem control_moveRight (d : Data k State) (i : Fin k)
    (symbol : Option Bool) (busy : Bool) :
    { control d symbol busy with head := (Function.update (control d symbol busy).head i
      (((store d (.work i true)).head?).getD none)) } =
      control { d with work := Function.update d.work i (d.work i).moveRight } symbol busy := by
  apply Control.ext <;> try rfl
  funext j
  by_cases h : j = i
  · subst j
    simp only [control, store, RawTape.moveRight, List.headD_eq_head?_getD, Function.update_self]
  · simp only [control, store, RawTape.moveRight, List.headD_eq_head?_getD, Function.update_of_ne h]

private theorem store_moveRight (d : Data k State) (i : Fin k) :
    Function.update
      (Function.update (store d) (.work i false) ((d.work i).head :: (d.work i).left))
      (.work i true) (d.work i).right.tail =
      store { d with work := Function.update d.work i (d.work i).moveRight } := by
  funext s
  cases s with
  | work j side =>
    by_cases h : j = i
    · subst j; cases side <;> simp [Function.update, store, RawTape.moveRight]
    · cases side <;> simp [Function.update, store, h]
  | _ => rfl

private theorem stepAux_moveWork (d : Data k State) (i : Fin k) (direction : SignType)
    (next : Statement k State) (symbol : Option Bool) (busy : Bool) :
    TM2.stepAux (moveWork i direction next) (control d symbol busy) (store d) =
      TM2.stepAux next
        (control { d with work := Function.update d.work i ((d.work i).step (none, direction)) }
          symbol busy)
        (store
          { d with work := Function.update d.work i ((d.work i).step (none, direction)) }) := by
  cases direction with
  | zero => simp [moveWork, RawTape.step, RawTape.write, Function.update_eq_self]
  | neg =>
    simp only [moveWork, TM2.stepAux]
    rw [Function.update_of_ne (by simp : Stack.work i false ≠ Stack.work i true)]
    change TM2.stepAux next
      { control d symbol busy with head := (Function.update (control d symbol busy).head i
        (((store d (.work i false)).head?).getD none)) }
      (Function.update
        (Function.update (store d) (.work i true) ((d.work i).head :: (d.work i).right))
        (.work i false) (d.work i).left.tail) = _
    rw [control_moveLeft, store_moveLeft]
    rfl
  | pos =>
    simp only [moveWork, TM2.stepAux]
    rw [Function.update_of_ne (by simp : Stack.work i true ≠ Stack.work i false)]
    change TM2.stepAux next
      { control d symbol busy with head := (Function.update (control d symbol busy).head i
        (((store d (.work i true)).head?).getD none)) }
      (Function.update
        (Function.update (store d) (.work i false) ((d.work i).head :: (d.work i).left))
        (.work i true) (d.work i).right.tail) = _
    rw [control_moveRight, store_moveRight]
    rfl

private theorem stepAux_workAction (d : Data k State) (i : Fin k)
    (a : Option (Option Bool) × SignType) (next : Statement k State)
    (symbol : Option Bool) (busy : Bool) :
    TM2.stepAux (workAction i a next) (control d symbol busy) (store d) =
      TM2.stepAux next
        (control { d with work := Function.update d.work i ((d.work i).step a) } symbol busy)
        (store { d with work := Function.update d.work i ((d.work i).step a) }) := by
  rw [workAction, stepAux_writeWork, stepAux_moveWork]
  cases a with | mk w direction =>
    cases direction <;> simp [RawTape.step, RawTape.write, Function.update_idem]

private def applyWorks (d : Data k State)
    (a : Fin k → Option (Option Bool) × SignType) (indices : List (Fin k)) : Data k State :=
  indices.foldl (fun d i => { d with work := Function.update d.work i ((d.work i).step (a i)) }) d

private theorem stepAux_workActions (indices : List (Fin k))
    (a : Fin k → Option (Option Bool) × SignType) (d : Data k State)
    (next : Statement k State) (symbol : Option Bool) (busy : Bool) :
    TM2.stepAux (indices.foldr (fun i next => workAction i (a i) next) next)
      (control d symbol busy) (store d) =
      TM2.stepAux next (control (applyWorks d a indices) symbol busy)
        (store (applyWorks d a indices)) := by
  induction indices generalizing d with
  | nil => rfl
  | cons i indices ih =>
    rw [List.foldr_cons, stepAux_workAction, ih]
    rfl

private theorem applyWorks_eq (indices : List (Fin k)) (h : indices.Nodup)
    (a : Fin k → Option (Option Bool) × SignType) (d : Data k State) :
    applyWorks d a indices =
      { d with work := fun i => if i ∈ indices then (d.work i).step (a i) else d.work i } := by
  induction indices generalizing d with
  | nil => simp [applyWorks]
  | cons i indices ih =>
    rw [List.nodup_cons] at h
    change applyWorks { d with work := Function.update d.work i ((d.work i).step (a i)) }
      a indices = _
    rw [ih h.2]
    apply Data.ext <;> try rfl
    funext j
    by_cases hj : j = i
    · subst j
      simp [h.1]
    · by_cases hmem : j ∈ indices <;> simp [hj, hmem]

private theorem stepAux_allWork (a : Fin k → Option (Option Bool) × SignType) (d : Data k State)
    (next : Statement k State) (symbol : Option Bool) (busy : Bool) :
    TM2.stepAux ((List.finRange k).foldr (fun i next => workAction i (a i) next) next)
      (control d symbol busy) (store d) =
      TM2.stepAux next (control { d with work := fun i => (d.work i).step (a i) } symbol busy)
        (store { d with work := fun i => (d.work i).step (a i) }) := by
  rw [stepAux_workActions, applyWorks_eq _ (List.nodup_finRange k)]
  simp only [List.mem_finRange, ↓reduceIte]

theorem stepAux_action (d : Data k State) (a : Turing.Action k Bool State)
    (symbol : Option Bool) (busy : Bool) :
    TM2.stepAux (action a) (control d symbol busy) (store d) = encode (d.step a) := by
  rw [action, stepAux_allWork, stepAux_moveInput, stepAux_finish]
  rfl

theorem step_encode [Fintype State] (tm : MultiTapeTM k Bool State) (d : Data k State)
    {q : State} (hq : d.state = some q) :
    TM2.step (program tm.q₀ tm.tr) (encode d) = some (encode (Data.totalStep tm d)) := by
  simp only [encode, TM2.step, program, TM2.stepAux]
  rw [TM2.stepAux_select]
  change some (TM2.stepAux
    (match d.state with
    | none => TM2.Stmt.goto (fun _ => .clean)
    | some q => action (tm.tr q (if d.input.atLeft then none else d.input.right.head?)
        (fun i => (d.work i).head)))
    (control d d.input.right.head? false) (store d)) = _
  rw [hq, stepAux_action, Data.totalStep_of_state tm hq]
  rfl

theorem step_encode_halt [Fintype State] (tm : MultiTapeTM k Bool State) (d : Data k State)
    (hq : d.state = none) :
    TM2.step (program tm.q₀ tm.tr) (encode d) =
      some ⟨some .clean, control d d.input.right.head? false, store d⟩ := by
  simp only [encode, TM2.step, program, TM2.stepAux]
  rw [TM2.stepAux_select]
  simp only [control, hq, TM2.stepAux, store]

theorem encode_init [Fintype State] (tm : MultiTapeTM k Bool State) (input : List Bool) :
    encode (Data.init tm.q₀ input) = initList (machine tm.q₀ tm.tr) input := by
  apply congrArg (fun s =>
    (⟨some .run, initialControl tm.q₀, s⟩ : TM2.Cfg (Alphabet (k := k)) Label (Control k State)))
  funext s
  cases s with
  | work i b => cases b <;> rfl
  | _ => rfl

end

end Turing.MultiTapeTM.ToTM2

namespace Turing.MultiTapeTM.ToTM2

noncomputable section

variable {k : ℕ} {State : Type} [Fintype State]

private theorem stepTotal_encode (tm : MultiTapeTM k Bool State) (d : Data k State)
    {q : State} (hq : d.state = some q) :
    TM2.stepTotal (program tm.q₀ tm.tr) (encode d) = encode (Data.totalStep tm d) :=
  Option.some.inj (step_encode tm d hq)

theorem stepTotal_encode_halt (tm : MultiTapeTM k Bool State) (d : Data k State)
    (hq : d.state = none) :
    TM2.stepTotal (program tm.q₀ tm.tr) (encode d) =
      ⟨some .clean, control d d.input.right.head? false, store d⟩ :=
  Option.some.inj (step_encode_halt tm d hq)

theorem iterate_encode (tm : MultiTapeTM k Bool State) (input : List Bool) {t : ℕ}
    (ht : tm.HaltsAt (tm.initCfg input) t) {i : ℕ} (hi : i ≤ t) :
    (TM2.stepTotal (program tm.q₀ tm.tr))^[i] (initList (machine tm.q₀ tm.tr) input) =
      encode (Data.run tm input i) := by
  induction i with
  | zero =>
    rw [Data.run_zero]
    exact (encode_init tm input).symm
  | succ i ih =>
    have hstep :
        (TM2.stepTotal (program tm.q₀ tm.tr))^[i + 1] (initList (machine tm.q₀ tm.tr) input) =
          TM2.stepTotal (program tm.q₀ tm.tr)
            ((TM2.stepTotal (program tm.q₀ tm.tr))^[i] (initList (machine tm.q₀ tm.tr) input)) :=
      Function.iterate_succ_apply' _ i _
    rw [hstep, ih (by omega)]
    have hn : (Data.run tm input i).state ≠ none := by
      rw [Data.state_run]
      exact ht.not_halted (by omega)
    cases hq : (Data.run tm input i).state with
    | none => exact False.elim (hn hq)
    | some q => rw [stepTotal_encode tm _ hq, Data.run_succ]

private theorem partial_iterate_encode (tm : MultiTapeTM k Bool State) (input : List Bool)
    {t : ℕ} (ht : tm.HaltsAt (tm.initCfg input) t) {i : ℕ} (hi : i ≤ t) :
    (fun c => c.bind (machine tm.q₀ tm.tr).step)^[i]
      (some (initList (machine tm.q₀ tm.tr) input)) = some (encode (Data.run tm input i)) := by
  induction i with
  | zero =>
    rw [Data.run_zero]
    exact congrArg some (encode_init tm input).symm
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hn : (Data.run tm input i).state ≠ none := by
      rw [Data.state_run]
      exact ht.not_halted (by omega)
    cases hq : (Data.run tm input i).state with
    | none => exact False.elim (hn hq)
    | some q =>
      change TM2.step (program tm.q₀ tm.tr) (encode (Data.run tm input i)) = _
      rw [step_encode tm _ hq, Data.run_succ]

def prefixEvals (tm : MultiTapeTM k Bool State) (input : List Bool) {t : ℕ}
    (ht : tm.HaltsAt (tm.initCfg input) t) {i : ℕ} (hi : i ≤ t) :
    StateTransition.EvalsToInTime (machine tm.q₀ tm.tr).step
      (initList (machine tm.q₀ tm.tr) input) (some (encode (Data.run tm input i))) i :=
  ⟨⟨i, partial_iterate_encode tm input ht hi⟩, le_rfl⟩

end

end Turing.MultiTapeTM.ToTM2

namespace StateTransition.EvalsToInTime

def cons {α : Type} {f : α → Option α} {a b c : α} {n : ℕ}
    (hs : f a = some b) (h : EvalsToInTime f b (some c) n) :
    EvalsToInTime f a (some c) (n + 1) where
  steps := h.steps + 1
  evals_in_steps := by
    rw [Function.iterate_succ_apply]
    change (flip bind f)^[h.steps] (f a) = some c
    rw [hs]
    exact h.evals_in_steps
  steps_le_m := Nat.add_le_add_right h.steps_le_m 1

def mono {α : Type} {f : α → Option α} {a c : α} {m n : ℕ}
    (h : EvalsToInTime f a (some c) m) (hmn : m ≤ n) :
    EvalsToInTime f a (some c) n :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hmn⟩

end StateTransition.EvalsToInTime

namespace Turing.MultiTapeTM.ToTM2

noncomputable section

variable {k : ℕ} {State : Type}

@[simp] theorem mem_auxiliaries (s : Stack k) :
    s ∈ auxiliaries k ↔ s ≠ .output ∧ s ≠ .reversed := by
  cases s with
  | work i b => cases b <;> simp [auxiliaries]
  | _ => simp [auxiliaries]

theorem auxiliaries_nodup (k : ℕ) : (auxiliaries k).Nodup := by
  have hp : List.Pairwise (Function.onFun List.Disjoint
      (fun i : Fin k => [Stack.work i false, Stack.work i true])) (List.finRange k) := by
    apply (List.nodup_finRange k).imp
    intro i j hij
    simp [Function.onFun, List.disjoint_left, hij]
  simpa [auxiliaries, List.nodup_append, List.nodup_flatMap, List.disjoint_left] using hp

private def poppedStore (ss : List (Stack k)) (store : ∀ s : Stack k, List (Alphabet s)) :
    ∀ s : Stack k, List (Alphabet s) :=
  fun s => if s ∈ ss then (store s).tail else store s

private theorem poppedStore_cons (s : Stack k) (ss : List (Stack k))
    (store : ∀ s : Stack k, List (Alphabet s)) (h : s ∉ ss) :
    poppedStore ss (Function.update store s (store s).tail) = poppedStore (s :: ss) store := by
  funext t
  by_cases ht : t = s
  · subst t
    simp [poppedStore, h]
  · simp [poppedStore, ht]

private theorem any_update (s : Stack k) (ss : List (Stack k))
    (store : ∀ s : Stack k, List (Alphabet s)) (h : s ∉ ss) :
    ss.any (fun t => ((Function.update store s (store s).tail) t).head?.isSome) =
      ss.any (fun t => (store t).head?.isSome) := by
  induction ss with
  | nil => rfl
  | cons t ss ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [List.any_cons, Function.update_of_ne (Ne.symm h.1), ih h.2]

private theorem stepAux_discard (ss : List (Stack k)) (hss : ss.Nodup)
    (next : Statement k State) (v : Control k State) (store : ∀ s : Stack k, List (Alphabet s)) :
    TM2.stepAux (ss.foldr discard next) v store =
      TM2.stepAux next
        { v with busy := v.busy || ss.any (fun s => (store s).head?.isSome) }
        (poppedStore ss store) := by
  induction ss generalizing v store with
  | nil =>
    have hs : poppedStore [] store = store := by funext s; simp [poppedStore]
    simp only [List.foldr_nil, List.any_nil, Bool.or_false, hs]
  | cons s ss ih =>
    rw [List.nodup_cons] at hss
    simp only [List.foldr_cons, discard, TM2.stepAux]
    rw [ih hss.2, poppedStore_cons s ss store hss.1, any_update s ss store hss.1]
    simp [Bool.or_assoc]

def auxiliaryLength (store : ∀ s : Stack k, List (Alphabet s)) : ℕ :=
  ∑ s : Stack k, if s ∈ auxiliaries k then (store s).length else 0

def totalStackLength (cfg : TM2.Cfg (Alphabet (k := k)) Label (Control k State)) : ℕ :=
  ∑ s : Stack k, (cfg.stk s).length

theorem totalStackLength_eq (cfg : TM2.Cfg (Alphabet (k := k)) Label (Control k State)) :
    totalStackLength cfg = auxiliaryLength cfg.stk +
      (cfg.stk .reversed).length + (cfg.stk .output).length := by
  classical
  calc
    _ = ∑ s : Stack k, ((if s ∈ auxiliaries k then (cfg.stk s).length else 0) +
        (if s = .reversed then (cfg.stk s).length else 0) +
        (if s = .output then (cfg.stk s).length else 0)) := by
      apply Finset.sum_congr rfl
      intro s hs
      cases s <;> simp
    _ = _ := by simp [auxiliaryLength, Finset.sum_add_distrib]

private def auxiliaryBusy (store : ∀ s : Stack k, List (Alphabet s)) : Bool :=
  (auxiliaries k).any (fun s => (store s).head?.isSome)

private theorem stepAux_clean (v : Control k State) (store : ∀ s : Stack k, List (Alphabet s)) :
    TM2.stepAux clean v store =
      ⟨some (if auxiliaryBusy store then .clean else .reverse),
        { v with busy := auxiliaryBusy store }, poppedStore (auxiliaries k) store⟩ := by
  simp only [clean, TM2.stepAux]
  rw [stepAux_discard _ (auxiliaries_nodup k)]
  simp only [Bool.false_or, TM2.stepAux]
  simp only [auxiliaryBusy]
  by_cases hb : (auxiliaries k).any (fun s => (store s).head?.isSome) = true
  · simp only [hb, Bool.cond_true, ↓reduceIte]
  · have hf := Bool.eq_false_iff.mpr hb
    simp only [hf, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]

private theorem auxiliaryBusy_eq_false_iff (store : ∀ s : Stack k, List (Alphabet s)) :
    auxiliaryBusy store = false ↔ ∀ s ∈ auxiliaries k, store s = [] := by
  simp [auxiliaryBusy, List.any_eq_false]

theorem auxiliaryLength_eq_zero_iff (store : ∀ s : Stack k, List (Alphabet s)) :
    auxiliaryLength store = 0 ↔ ∀ s ∈ auxiliaries k, store s = [] := by
  simp [auxiliaryLength, Finset.sum_eq_zero_iff]

private theorem auxiliaryLength_popped_le (store : ∀ s : Stack k, List (Alphabet s)) :
    auxiliaryLength (poppedStore (auxiliaries k) store) ≤ auxiliaryLength store := by
  apply Finset.sum_le_sum
  intro s hs
  by_cases h : s ∈ auxiliaries k
  · simp only [poppedStore, h, ↓reduceIte, List.length_tail]
    exact Nat.sub_le _ _
  · simp [h]

private theorem auxiliaryLength_popped_lt (store : ∀ s : Stack k, List (Alphabet s))
    (hb : auxiliaryBusy store = true) :
    auxiliaryLength (poppedStore (auxiliaries k) store) < auxiliaryLength store := by
  have hex : ∃ s, s ∈ auxiliaries k ∧ store s ≠ [] := by
    by_contra! h
    have := (auxiliaryBusy_eq_false_iff store).2 h
    simp [hb] at this
  obtain ⟨s, hs, hne⟩ := hex
  apply Finset.sum_lt_sum
  · intro t ht
    by_cases h : t ∈ auxiliaries k
    · simp only [poppedStore, h, ↓reduceIte, List.length_tail]
      exact Nat.sub_le _ _
    · simp [h]
  · refine ⟨s, Finset.mem_univ s, ?_⟩
    simp only [poppedStore, hs, ↓reduceIte, List.length_tail]
    have : 0 < (store s).length := List.length_pos_iff.mpr hne
    omega

private theorem poppedStore_eq_of_not_busy (store : ∀ s : Stack k, List (Alphabet s))
    (hb : auxiliaryBusy store = false) : poppedStore (auxiliaries k) store = store := by
  funext s
  by_cases h : s ∈ auxiliaries k
  · simp [poppedStore, h, (auxiliaryBusy_eq_false_iff store).mp hb s h]
  · simp [poppedStore, h]

variable [Fintype State] (q₀ : State)
    (transition : State → Option Bool → (Fin k → Option Bool) → Turing.Action k Bool State)

private theorem stepAux_reverse (v : Control k State) (store : ∀ s : Stack k, List (Alphabet s)) :
    TM2.stepAux (program q₀ transition .reverse) v store =
      match store .reversed with
      | [] => ⟨none, initialControl q₀, Function.update store .reversed []⟩
      | b :: bs => ⟨some .reverse, { v with symbol := some b },
          Function.update (Function.update store .reversed bs) .output (b :: store .output)⟩ := by
  cases h : store .reversed with
  | nil => simp [program, TM2.stepAux, h, Option.isSome, Option.getD]
  | cons b bs =>
    simp only [program, TM2.stepAux, h, List.head?_cons, List.tail_cons,
      Option.isSome, Bool.cond_true]
    rfl

private theorem stepAux_reverse_nil (v : Control k State) (store : ∀ s : Stack k, List (Alphabet s))
    (ha : ∀ s ∈ auxiliaries k, store s = []) (hr : store .reversed = []) :
    TM2.stepAux (program q₀ transition .reverse) v store =
      haltList (machine q₀ transition) (store .output) := by
  rw [stepAux_reverse, hr]
  change TM2.Cfg.mk none (initialControl q₀) _ = TM2.Cfg.mk none (initialControl q₀) _
  congr 1
  funext s
  cases s with
  | input => simp [machine, ha .input (by simp)]
  | before => simp [machine, ha .before (by simp)]
  | output => rfl
  | reversed => simp [machine]
  | work i b => simp [machine, ha (.work i b) (by simp)]

private def reverseEvals (v : Control k State) (store : ∀ s : Stack k, List (Alphabet s))
    (ha : ∀ s ∈ auxiliaries k, store s = []) :
    StateTransition.EvalsToInTime (TM2.step (program q₀ transition))
      ⟨some .reverse, v, store⟩
      (some (haltList (machine q₀ transition)
        (List.append (α := Bool) (store .reversed).reverse (store .output))))
      ((store .reversed).length + 1) := by
  cases hr : store .reversed with
  | nil =>
    have hs : (TM2.step (program q₀ transition)) ⟨some .reverse, v, store⟩ =
        some (haltList (machine q₀ transition) (store .output)) := by
      change some (TM2.stepAux (program q₀ transition .reverse) v store) = _
      exact congrArg some (stepAux_reverse_nil q₀ transition v store ha hr)
    change StateTransition.EvalsToInTime _ _
      (some (haltList (machine q₀ transition) (store .output))) 1
    exact .cons hs (.refl _ _)
  | cons b bs =>
    let store' := Function.update (Function.update store .reversed bs) .output (b :: store .output)
    have ha' : ∀ s ∈ auxiliaries k, store' s = [] := by
      intro s hs
      have hne := (mem_auxiliaries s).mp hs
      simpa only [store', Function.update_of_ne hne.1, Function.update_of_ne hne.2] using ha s hs
    have hs : (TM2.step (program q₀ transition)) ⟨some .reverse, v, store⟩ =
        some ⟨some .reverse, { v with symbol := some b }, store'⟩ := by
      change some (TM2.stepAux (program q₀ transition .reverse) v store) = _
      rw [stepAux_reverse, hr]
    have hrec := reverseEvals { v with symbol := some b } store' ha'
    have hrev : store' .reversed = bs := by simp [store']
    have hout : store' .output = b :: store .output := by
      dsimp only [store']
      exact Function.update_self _ _ _
    rw [hrev, hout] at hrec
    rw [List.reverse_cons]
    have hw : List.append (α := Bool) (bs.reverse ++ [b]) (store .output) =
        List.append (α := Bool) bs.reverse (b :: store .output) :=
      List.append_assoc (α := Bool) bs.reverse [b] (store .output)
    rw [hw]
    change StateTransition.EvalsToInTime _ _ _ (bs.length + 1 + 1)
    exact .cons hs hrec
termination_by (store .reversed).length
decreasing_by simp_wf; rw [hr]; exact Nat.lt_succ_self _

private def cleanEvals (v : Control k State) (store : ∀ s : Stack k, List (Alphabet s)) :
    StateTransition.EvalsToInTime (TM2.step (program q₀ transition))
      ⟨some .clean, v, store⟩
      (some (haltList (machine q₀ transition)
        (List.append (α := Bool) (store .reversed).reverse (store .output))))
      (auxiliaryLength store + (store .reversed).length + 2) := by
  cases hb : auxiliaryBusy store with
  | false =>
    have ha := (auxiliaryBusy_eq_false_iff store).mp hb
    have hs : (TM2.step (program q₀ transition)) ⟨some .clean, v, store⟩ =
        some ⟨some .reverse, { v with busy := false }, store⟩ := by
      change some (TM2.stepAux clean v store) = _
      rw [stepAux_clean, hb, poppedStore_eq_of_not_busy store hb]
      rfl
    exact (StateTransition.EvalsToInTime.cons hs (reverseEvals q₀ transition _ store ha)).mono
      (by omega)
  | true =>
    let store' := poppedStore (auxiliaries k) store
    have hrev : store' .reversed = store .reversed := by simp [store', poppedStore]
    have hout : store' .output = store .output := by simp [store', poppedStore]
    have hs : (TM2.step (program q₀ transition)) ⟨some .clean, v, store⟩ =
        some ⟨some .clean, { v with busy := true }, store'⟩ := by
      change some (TM2.stepAux clean v store) = _
      rw [stepAux_clean, hb]
      rfl
    have hrec := cleanEvals { v with busy := true } store'
    rw [hrev, hout] at hrec
    have hlt := auxiliaryLength_popped_lt store hb
    exact (StateTransition.EvalsToInTime.cons hs hrec).mono (by dsimp only [store'] at *; omega)
termination_by auxiliaryLength store
decreasing_by exact auxiliaryLength_popped_lt store hb

def cleanupEvals (cfg : (machine q₀ transition).Cfg) (hl : cfg.l = some .clean) :
    StateTransition.EvalsToInTime (machine q₀ transition).step cfg
      (some (haltList (machine q₀ transition)
        (List.append (α := Bool) (cfg.stk .reversed).reverse (cfg.stk .output))))
      (auxiliaryLength cfg.stk + (cfg.stk .reversed).length + 2) := by
  cases cfg with | mk l v store =>
    cases hl
    exact cleanEvals q₀ transition v store

end
end Turing.MultiTapeTM.ToTM2

namespace Turing.MultiTapeTM.ToTM2

noncomputable section

variable {k : ℕ} {State : Type}

private def stackEquiv (k : ℕ) : Stack k ≃ ((Bool ⊕ Bool) ⊕ Fin k × Bool) where
  toFun
    | .input => .inl (.inl false)
    | .before => .inl (.inl true)
    | .output => .inl (.inr false)
    | .reversed => .inl (.inr true)
    | .work i b => .inr (i, b)
  invFun
    | .inl (.inl false) => .input
    | .inl (.inl true) => .before
    | .inl (.inr false) => .output
    | .inl (.inr true) => .reversed
    | .inr (i, b) => .work i b
  left_inv s := by cases s with | work i b => cases b <;> rfl | _ => rfl
  right_inv s := by
    rcases s with ((b | b) | ⟨i, b⟩) <;> cases b <;> rfl

private theorem sum_stack (f : Stack k → ℕ) :
    ∑ s, f s = f .input + f .before + f .output + f .reversed +
      ∑ i, (f (.work i false) + f (.work i true)) := by
  rw [← (stackEquiv k).symm.sum_comp f]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, stackEquiv,
    Equiv.symm_mk, Equiv.coe_fn_mk]
  simp [add_comm, add_assoc]

private theorem totalStackLength_encode (d : Data k State) :
    totalStackLength (encode d) = d.input.left.length + d.input.right.length +
      (∑ i, ((d.work i).left.length + (d.work i).right.length)) + d.output.length := by
  rw [totalStackLength, sum_stack]
  simp only [encode, store, List.length_nil, List.length_reverse]
  omega

private theorem auxiliaryLength_store (d : Data k State) :
    auxiliaryLength (store d) = d.input.left.length + d.input.right.length +
      ∑ i, ((d.work i).left.length + (d.work i).right.length) := by
  have h := totalStackLength_encode d
  rw [totalStackLength_eq] at h
  simp only [encode, store, List.length_reverse, List.length_nil, Nat.add_zero] at h
  omega

private theorem auxiliaryLength_run_time_le (tm : MultiTapeTM k Bool State)
    (input : List Bool) (t : ℕ) :
    auxiliaryLength (store (Data.run tm input t)) ≤ input.length + k * (t + 1) := by
  rw [auxiliaryLength_store, Data.input_length_run]
  have hlocal (i : Fin k) : ((Data.run tm input t).work i).left.length +
      ((Data.run tm input t).work i).right.length ≤ t := by
    induction t with
    | zero => simp [Data.run_zero, Data.init, RawTape.init]
    | succ t ih =>
      rw [Data.run_succ]
      let q := Data.run tm input t
      change ((Data.totalStep tm q).work i).left.length +
        ((Data.totalStep tm q).work i).right.length ≤ t + 1
      cases hs : q.state with
      | none =>
        rw [Data.totalStep_of_halt tm hs]
        exact ih.trans (Nat.le_succ t)
      | some st =>
        rw [Data.totalStep_of_state tm hs]
        let a := tm.tr st q.input.read (fun i => (q.work i).head)
        have h := RawTape.span_step_le (q.work i) (a.workTapes i)
        change ((q.work i).step (a.workTapes i)).left.length +
          ((q.work i).step (a.workTapes i)).right.length ≤ t+1
        dsimp only [RawTape.span] at h
        change (q.work i).left.length + (q.work i).right.length ≤ t at ih
        omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlocal i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact Nat.add_le_add_left (hsum.trans (Nat.mul_le_mul_left k (Nat.le_succ t))) _

private theorem output_run_of_halt (tm : MultiTapeTM k Bool State) {input output : List Bool}
    (hc : tm.Computes input output) {t : ℕ} (ht : (Data.run tm input t).state = none) :
    (Data.run tm input t).output = output := by
  obtain ⟨u, hu, hout⟩ := hc
  have hou : (Data.run tm input u).output = output := (Data.output_run tm input u).trans hout
  rcases le_total t u with htu | hut
  · rwa [Data.run_eq_of_halt tm input htu ht] at hou
  · rw [Data.run_eq_of_halt tm input hut ((Data.state_run tm input u).trans hu), hou]

def outputsInTime [Fintype State] (tm : MultiTapeTM k Bool State)
    {input output : List Bool} {t : ℕ} (hc : tm.Computes input output)
    (ht : tm.RunsInTime input t) :
    TM2OutputsInTime (machine tm.q₀ tm.tr) input (some output)
      (input.length + (k + 1) * (t + 1) + output.length + 3) := by
  classical
  let hex := exists_haltsAt (runsInTime_iff_halted.mp ht)
  let u := hex.choose
  have hu := hex.choose_spec
  let d := Data.run tm input u
  have hd : d.state = none := (Data.state_run tm input u).trans hu.2.halted
  have ho : d.output = output := output_run_of_halt tm hc hd
  let cfg : (machine tm.q₀ tm.tr).Cfg :=
    ⟨some .clean, control d d.input.right.head? false, store d⟩
  have hstep : (machine tm.q₀ tm.tr).step (encode d) = some cfg := step_encode_halt tm d hd
  have hclean := cleanupEvals tm.q₀ tm.tr cfg rfl
  have htail := StateTransition.EvalsToInTime.cons hstep hclean
  change StateTransition.EvalsToInTime (machine tm.q₀ tm.tr).step (encode d)
    (some (haltList (machine tm.q₀ tm.tr) (d.output.reverse.reverse ++ [])))
    (auxiliaryLength (store d) + d.output.reverse.length + 2 + 1) at htail
  have htail' : StateTransition.EvalsToInTime (machine tm.q₀ tm.tr).step (encode d)
      (some (haltList (machine tm.q₀ tm.tr) output))
      (auxiliaryLength (store d) + d.output.length + 3) := by
    simpa only [cfg, store, List.reverse_reverse, List.append_nil, List.length_reverse,
      Nat.add_assoc, Nat.reduceAdd, ho] using htail
  have hresult := StateTransition.EvalsToInTime.trans (machine tm.q₀ tm.tr).step
    u (auxiliaryLength (store d) + d.output.length + 3) _ _ _
    (prefixEvals tm input hu.2 le_rfl) htail'
  refine hresult.mono ?_
  have ha := auxiliaryLength_run_time_le tm input u
  have hm : k * (u + 1) ≤ k * (t + 1) := Nat.mul_le_mul_left k (by omega)
  dsimp only [d] at *
  rw [ho]
  simp only [Nat.add_mul, Nat.one_mul]
  omega

def outputs [Fintype State] (tm : MultiTapeTM k Bool State) {input output : List Bool}
    (hc : tm.Computes input output) : TM2Outputs (machine tm.q₀ tm.tr) input (some output) :=
  (outputsInTime tm hc (runsInTime_iff_halted.mpr hc.choose_spec.1)).toTM2Outputs

end

end Turing.MultiTapeTM.ToTM2

namespace Turing.MultiTapeTM.ToTM2

namespace RawTape

variable {Symbol : Type*}

noncomputable def window (t : RawTape Symbol) (pos : ℤ) : Finset ℤ :=
  Finset.Icc (pos - t.left.length) (pos + t.right.length)

theorem card_window (t : RawTape Symbol) (pos : ℤ) :
    (t.window pos).card = t.span := by
  rw [window, Int.card_Icc]
  unfold span
  omega

theorem window_step (t : RawTape Symbol) (a : Option (Option Symbol) × SignType) (pos : ℤ) :
    (t.step a).window (pos + a.2) = insert (pos + a.2) (t.window pos) := by
  ext z
  simp only [window, Finset.mem_Icc, Finset.mem_insert]
  rcases a with ⟨w, d⟩
  cases d <;>
    simp only [length_left_step, length_right_step, SignType.cast, add_zero]
  all_goals omega

end RawTape

namespace Data

variable {k : ℕ} {State : Type}

theorem window_run (tm : MultiTapeTM k Bool State) (input : List Bool) (t : ℕ) (i : Fin k) :
    ((run tm input t).work i).window ((tm.runFrom (tm.initCfg input) t).workTapePos i) =
      (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg input) t).visitedByTapeHead i := by
  induction t with
  | zero =>
    ext z
    rw [MultiTapeNTM.RunPath.mem_visitedByTapeHead_ofDeterministic]
    simp [run, runFrom, init, RawTape.window, RawTape.init, MultiTapeTM.runFrom,
      MultiTapeNTM.initCfg, eq_comm]
  | succ t ih =>
    have hvis : (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg input) (t + 1)).visitedByTapeHead i =
        insert ((tm.runFrom (tm.initCfg input) (t + 1)).workTapePos i)
          ((MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg input) t).visitedByTapeHead i) := by
      ext z
      simp only [MultiTapeNTM.RunPath.mem_visitedByTapeHead_ofDeterministic, Finset.mem_insert]
      constructor
      · rintro ⟨m, hm, hz⟩
        by_cases h : m = t + 1
        · exact .inl (h ▸ hz).symm
        · exact .inr ⟨m, by omega, hz⟩
      · rintro (hz | ⟨m, hm, hz⟩)
        · exact ⟨t + 1, le_rfl, hz.symm⟩
        · exact ⟨m, by omega, hz⟩
    have hrf : tm.runFrom (tm.initCfg input) (t + 1) = tm.step (tm.runFrom (tm.initCfg input) t) :=
      Function.iterate_succ_apply' _ _ _
    rw [hvis, ← ih, run_succ]
    have hrep := represents_run tm input t
    set c := tm.runFrom (tm.initCfg input) t with hc
    set d := run tm input t with hd
    cases hs : d.state with
    | none =>
      rw [totalStep_of_halt tm hs, hrf, tm.step_of_halt (hrep.state.symm.trans hs)]
      ext z
      simp only [Finset.mem_insert]
      constructor
      · exact fun h => .inr h
      · rintro (rfl | h)
        · simp [RawTape.window]
        · exact h
    | some q =>
      rw [totalStep_of_state tm hs, hrf]
      have hq : c.state = some q := hrep.state.symm.trans hs
      rw [tm.step_workTapePos_of_state hq i]
      have hi : d.input.read = c.inputSymbol := hrep.input.read_eq_inputSymbol
      have hw : (fun i => (d.work i).head) = c.workTapeSymbols :=
        funext fun i => (hrep.work i).head
      rw [hi, hw]
      exact RawTape.window_step _ _ _

theorem sum_work_sides_run_le {tm : MultiTapeTM k Bool State} {input : List Bool} {s : ℕ}
    (hs : tm.RunsInSpace input s) (t : ℕ) :
    ∑ i, (((run tm input t).work i).left.length +
      ((run tm input t).work i).right.length) ≤ s := by
  have hspan : ∑ i, ((run tm input t).work i).span ≤ s := by
    have heq : ∑ i, ((run tm input t).work i).span =
        (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg input) t).space := by
      unfold MultiTapeNTM.RunPath.space MultiTapeNTM.RunPath.spaceUsedByTape
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← RawTape.card_window _ ((tm.runFrom (tm.initCfg input) t).workTapePos i), window_run]
    rw [heq]
    exact hs (MultiTapeNTM.ComputationPath.ofDeterministic tm input t)
  refine (Finset.sum_le_sum fun i _ => ?_).trans hspan
  unfold RawTape.span
  omega

end Data

noncomputable section

variable {k : ℕ} {State : Type}

theorem totalStackLength_run_le (tm : MultiTapeTM k Bool State) {input output : List Bool}
    {s : ℕ} (hc : tm.Computes input output) (hs : tm.RunsInSpace input s) (t : ℕ) :
    totalStackLength (encode (Data.run tm input t)) ≤ input.length + s + output.length := by
  rw [totalStackLength_encode]
  have hi := Data.input_length_run tm input t
  have hw := Data.sum_work_sides_run_le hs t
  have ho := Data.output_length_run_le_of_computes hc t
  omega

private theorem auxiliaryLength_congr' {store store' : ∀ s : Stack k, List (Alphabet s)}
    (h : ∀ s ∈ auxiliaries k, store' s = store s) :
    auxiliaryLength store' = auxiliaryLength store := by
  apply Finset.sum_congr rfl
  intro s hs
  by_cases hm : s ∈ auxiliaries k
  · simp only [hm, ↓reduceIte, h s hm]
  · simp [hm]

private theorem totalStackLength_clean_le (v : Control k State)
    (store : ∀ s : Stack k, List (Alphabet s)) :
    totalStackLength (TM2.stepAux clean v store) ≤ totalStackLength ⟨some .clean, v, store⟩ := by
  rw [stepAux_clean, totalStackLength_eq, totalStackLength_eq]
  have hrev : poppedStore (auxiliaries k) store .reversed = store .reversed := by
    simp [poppedStore]
  have hout : poppedStore (auxiliaries k) store .output = store .output := by
    simp [poppedStore]
  dsimp only
  rw [hrev, hout]
  exact Nat.add_le_add_right
    (Nat.add_le_add_right (auxiliaryLength_popped_le store) _) _

variable [Fintype State] (q₀ : State)
    (transition : State → Option Bool → (Fin k → Option Bool) → Turing.Action k Bool State)

private theorem totalStackLength_reverse (v : Control k State)
    (store : ∀ s : Stack k, List (Alphabet s)) :
    totalStackLength (TM2.stepAux (program q₀ transition .reverse) v store) =
      totalStackLength ⟨some .reverse, v, store⟩ := by
  rw [stepAux_reverse]
  cases hr : store .reversed with
  | nil =>
    have hs : Function.update store .reversed [] = store := by
      rw [← hr]
      exact Function.update_eq_self _ _
    simp only [hs, totalStackLength]
  | cons b bs =>
    let store' := Function.update (Function.update store .reversed bs) .output (b :: store .output)
    have haux : auxiliaryLength store' = auxiliaryLength store := by
      apply auxiliaryLength_congr'
      intro s hs
      have hne := (mem_auxiliaries s).mp hs
      simp only [store', Function.update_of_ne hne.1, Function.update_of_ne hne.2]
    have hrev : store' .reversed = bs := by simp [store']
    have hout : store' .output = b :: store .output := Function.update_self _ _ _
    change totalStackLength ⟨some .reverse, { v with symbol := some b }, store'⟩ = _
    rw [totalStackLength_eq, totalStackLength_eq]
    dsimp only
    rw [haux, hrev, hout, hr]
    change auxiliaryLength store + bs.length + ((store .output).length + 1) =
      auxiliaryLength store + (bs.length + 1) + (store .output).length
    omega

private theorem cleanup_step (cfg : TM2.Cfg (Alphabet (k := k)) Label (Control k State))
    (hl : cfg.l ≠ some .run) :
    (TM2.stepTotal (program q₀ transition) cfg).l ≠ some .run ∧
      totalStackLength (TM2.stepTotal (program q₀ transition) cfg) ≤ totalStackLength cfg := by
  cases cfg with | mk l v store =>
    cases l with
    | none => exact ⟨hl, le_rfl⟩
    | some l =>
      cases l with
      | run => exact False.elim (hl rfl)
      | clean =>
        constructor
        · change (TM2.stepAux clean v store).l ≠ some .run
          rw [stepAux_clean]
          by_cases hb : auxiliaryBusy store = true <;> simp [hb]
        · exact totalStackLength_clean_le v store
      | reverse =>
        constructor
        · change (TM2.stepAux (program q₀ transition .reverse) v store).l ≠ some .run
          rw [stepAux_reverse]
          cases store .reversed <;> simp
        · exact (totalStackLength_reverse q₀ transition v store).le

theorem cleanup_stack_bound (cfg : (machine q₀ transition).Cfg)
    (hl : cfg.l = some .clean) (i : ℕ) :
    totalStackLength ((TM2.stepTotal (machine q₀ transition).m)^[i] cfg) ≤
      totalStackLength cfg := by
  change TM2.Cfg (Alphabet (k := k)) Label (Control k State) at cfg
  change totalStackLength ((TM2.stepTotal (program q₀ transition))^[i] cfg) ≤ _
  have hinv (n : ℕ) :
      ((TM2.stepTotal (program q₀ transition))^[n] cfg).l ≠ some .run ∧
      totalStackLength ((TM2.stepTotal (program q₀ transition))^[n] cfg) ≤
        totalStackLength cfg := by
    induction n with
    | zero =>
      constructor
      · change cfg.l ≠ some .run
        rw [hl]
        intro h
        cases h
      · exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hs := cleanup_step q₀ transition _ ih.1
      exact ⟨hs.1, hs.2.trans ih.2⟩
  exact (hinv i).2

theorem reachable_stack_bound (tm : MultiTapeTM k Bool State)
    {input output : List Bool} {s : ℕ} (hc : tm.Computes input output)
    (hs : tm.RunsInSpace input s) (i : ℕ) :
    totalStackLength ((TM2.stepTotal (machine tm.q₀ tm.tr).m)^[i]
      (initList (machine tm.q₀ tm.tr) input)) ≤ input.length + s + output.length := by
  have hc' := hc
  obtain ⟨t, ht, _⟩ := hc'
  obtain ⟨u, _, hu⟩ := exists_haltsAt ht
  have hraw : (Data.run tm input u).state = none := (Data.state_run tm input u).trans hu.halted
  by_cases hi : i ≤ u
  · rw [show (TM2.stepTotal (machine tm.q₀ tm.tr).m) = TM2.stepTotal (program tm.q₀ tm.tr) from rfl,
      iterate_encode tm input hu hi]
    exact totalStackLength_run_le tm hc hs i
  · have heq : i = (i - (u + 1)) + (u + 1) := by omega
    have hadd :
        (TM2.stepTotal (machine tm.q₀ tm.tr).m)^[(i - (u + 1)) + (u + 1)]
            (initList (machine tm.q₀ tm.tr) input) =
          (TM2.stepTotal (machine tm.q₀ tm.tr).m)^[i - (u + 1)]
            (TM2.stepTotal (machine tm.q₀ tm.tr).m
              ((TM2.stepTotal (machine tm.q₀ tm.tr).m)^[u]
                (initList (machine tm.q₀ tm.tr) input))) :=
      (Function.iterate_add_apply _ (i - (u + 1)) (u + 1) _).trans
        (congrArg (TM2.stepTotal (machine tm.q₀ tm.tr).m)^[i - (u + 1)]
          (Function.iterate_succ_apply' _ u _))
    rw [heq, hadd]
    rw [show (TM2.stepTotal (machine tm.q₀ tm.tr).m)^[u] (initList (machine tm.q₀ tm.tr) input)
        = encode (Data.run tm input u) from iterate_encode tm input hu le_rfl]
    rw [show TM2.stepTotal (machine tm.q₀ tm.tr).m (encode (Data.run tm input u)) =
        ⟨some .clean, control (Data.run tm input u) (Data.run tm input u).input.right.head? false,
          store (Data.run tm input u)⟩ from stepTotal_encode_halt tm _ hraw]
    refine (cleanup_stack_bound tm.q₀ tm.tr _ rfl _).trans ?_
    have h2 := totalStackLength_run_le tm hc hs u
    have h3 : totalStackLength (⟨some .clean, control (Data.run tm input u)
        (Data.run tm input u).input.right.head? false, store (Data.run tm input u)⟩ :
          TM2.Cfg (Alphabet (k := k)) Label (Control k State)) =
        totalStackLength (encode (Data.run tm input u)) := rfl
    exact h3 ▸ h2

end

end Turing.MultiTapeTM.ToTM2

namespace ArcKayles192.PSPACE.MEM

open Turing.MultiTapeTM OptimalQueuingComplexity.Restless

theorem reaches_iterate_stepTotal {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → Turing.TM2.Stmt Γ Λ σ) {a b : Turing.TM2.Cfg Γ Λ σ}
    (h : StateTransition.Reaches (Turing.TM2.step M) a b) :
    ∃ i, b = (Turing.TM2.stepTotal M)^[i] a := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hbc ih =>
    obtain ⟨i, rfl⟩ := ih
    refine ⟨i + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    revert hbc
    generalize (Turing.TM2.stepTotal M)^[i] a = c
    rcases c with ⟨_ | l, v, S⟩ <;> intro hbc
    · simp [Turing.TM2.step] at hbc
    · simp only [Turing.TM2.step, Option.mem_def, Option.some.injEq] at hbc
      rw [← hbc]
      rfl

theorem inPSPACE_of_computableInTimeAndSpace {α : Type} {encIn : α ↪ List Bool} {f : α → Bool}
    {t s : α → ℕ} {P : α → Prop} (h : Turing.MultiTapeTM.ComputableInTimeAndSpace f encIn encBool t s)
    (hs : PolyBounded (fun a => (encIn a).length) s) (hP : ∀ a, f a = true ↔ P a) :
    InPSPACE (fun a => encIn a) P := by
  obtain ⟨k, State, hfinite, tm, htm⟩ := h
  let : Fintype State := Fintype.ofFinite State
  obtain ⟨c, d, hsd⟩ := hs.exists_le
  let target : Turing.TM2Computable (fun a => encIn a) (fun b : Bool => [b]) f := {
    tm := ToTM2.machine tm.q₀ tm.tr
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    outputsFun := fun a => by
      have hout := ToTM2.outputs tm (htm a).1
      rw [show List.map (Equiv.refl Bool).invFun (encIn a) = encIn a from List.map_id _,
        show List.map (Equiv.refl Bool).invFun [f a] = encBool (f a) from rfl]
      exact hout }
  refine ⟨f, target, Polynomial.X + Polynomial.C c * (Polynomial.X + 1) ^ d + 1, hP, ?_⟩
  intro a cfg hreach
  obtain ⟨i, rfl⟩ := reaches_iterate_stepTotal _ hreach
  have hmap : List.map target.inputAlphabet.invFun (encIn a) = encIn a := List.map_id _
  rw [hmap]
  have hbound := ToTM2.reachable_stack_bound tm (htm a).1 (htm a).2.2 i
  have hlen : (encBool (f a)).length = 1 := rfl
  have hsa := hsd a
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  refine le_trans (le_of_eq ?_) (hbound.trans (by omega))
  rfl

end ArcKayles192.PSPACE.MEM

namespace ArcKayles192.PSPACE.MEM

open Turing.MultiTapeTM

abbrev Frame := List Bool × ℕ

abbrev Data := List Bool × List Frame × Option Bool

abbrev State := Option Data

def nOf (w : List Bool) : ℕ := (w.takeWhile (fun b => b)).length

def adjOf (w : List Bool) (u v : ℕ) : Bool := w.getD (nOf w + 1 + u * nOf w + v) false

def legal (w S : List Bool) (e : ℕ) : Bool :=
  S.getD (e / nOf w) false && S.getD (e % nOf w) false && adjOf w (e / nOf w) (e % nOf w)

def child (w S : List Bool) (e : ℕ) : List Bool :=
  (S.set (e / nOf w) false).set (e % nOf w) false

def step : State → State
  | none => none
  | some (w, [], none) => some (w, [(w.takeWhile (fun b => b), 0)], none)
  | some (_, [], some _) => none
  | some (w, (S, e) :: rest, some b) =>
      if b then some (w, (S, e + 1) :: rest, none) else some (w, rest, some true)
  | some (w, (S, e) :: rest, none) =>
      if nOf w * nOf w ≤ e then some (w, rest, some false)
      else if legal w S e then some (w, (child w S e, 0) :: (S, e) :: rest, none)
      else some (w, (S, e + 1) :: rest, none)

def init (w : List Bool) : State := some (w, [], none)

def answer : State → Bool
  | some (_, _, some b) => b
  | _ => false

def encFrame : Frame ↪ List Bool := encPair encBits encUnary

def encData : Data ↪ List Bool := encPair encBits (encPair (encList encFrame) (encOption encBool))

def encState : State ↪ List Bool := encOption encData

@[simp] theorem encState_none : encState none = [] := rfl
theorem encState_some (d : Data) : encState (some d) = true :: encData d := rfl

theorem takeWhile_enc (I : GraphInstance) : I.enc.takeWhile (fun b => b) = List.replicate I.n true := by
  unfold GraphInstance.enc
  rw [List.append_assoc, List.takeWhile_append_of_pos (by simp)]
  simp

theorem flatten_getElem?_uniform {α : Type*} (n : ℕ) : ∀ (L : List (List α)), (∀ a ∈ L, a.length = n) →
    ∀ i j, j < n → L.flatten[i * n + j]? = (L[i]?).bind (fun a => a[j]?)
  | [], _, i, j, _ => by simp
  | a :: L, h, i, j, hj => by
    have ha : a.length = n := h a (by simp)
    rcases i with _ | i
    · simp only [List.flatten_cons, Nat.zero_mul, Nat.zero_add, List.getElem?_cons_zero, Option.bind_some]
      rw [List.getElem?_append_left (by omega)]
    · simp only [List.flatten_cons, List.getElem?_cons_succ]
      rw [List.getElem?_append_right (by rw [ha]; nlinarith), ha]
      have : (i + 1) * n + j - n = i * n + j := by rw [Nat.add_mul]; omega
      rw [this]
      exact flatten_getElem?_uniform n L (fun b hb => h b (by simp [hb])) i j hj

theorem enc_getD (I : GraphInstance) (i j : Fin I.n) :
    I.enc.getD (I.n + 1 + i.val * I.n + j.val) false = I.adj i j := by
  unfold GraphInstance.enc
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
  simp only [List.length_append, List.length_replicate, List.length_singleton]
  have : I.n + 1 + i.val * I.n + j.val - (I.n + 1) = i.val * I.n + j.val := by omega
  rw [this, List.flatMap_def, flatten_getElem?_uniform I.n _ (by simp) _ _ j.isLt]
  simp

theorem GraphInstance.enc_injective : Function.Injective GraphInstance.enc := by
  intro I J h
  have hn : I.n = J.n := by
    have := congrArg (fun w => (w.takeWhile (fun b => b)).length) h
    simpa [takeWhile_enc] using this
  obtain ⟨n, adj, s, ir⟩ := I
  obtain ⟨n', adj', s', ir'⟩ := J
  simp only at hn
  subst hn
  have hadj : adj = adj' := by
    funext i j
    have h1 := enc_getD ⟨n, adj, s, ir⟩ i j
    have h2 := enc_getD ⟨n, adj', s', ir'⟩ i j
    simp only at h1 h2
    rw [← h1, ← h2, h]
  subst hadj
  rfl

theorem nOf_enc (I : GraphInstance) : nOf I.enc = I.n := by
  simp [nOf, takeWhile_enc]

theorem adjOf_enc (I : GraphInstance) (i j : Fin I.n) : adjOf I.enc i.val j.val = I.adj i j := by
  unfold adjOf; rw [nOf_enc]; exact enc_getD I i j

def encGI : GraphInstance ↪ List Bool := ⟨GraphInstance.enc, GraphInstance.enc_injective⟩

end ArcKayles192.PSPACE.MEM

namespace ArcKayles192.PSPACE.MEM.CR

def toSet (I : GraphInstance) (S : List Bool) : Finset (Fin I.n) :=
  Finset.univ.filter fun i => S.getD i.val false = true

theorem mem_toSet (I : GraphInstance) (S : List Bool) (i : Fin I.n) :
    i ∈ toSet I S ↔ S.getD i.val false = true := by
  simp [toSet]

theorem getD_set_false (S : List Bool) (i j : ℕ) :
    (S.set i false).getD j false = if i = j then false else S.getD j false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h1 : i = j
  · subst h1; by_cases h2 : i < S.length <;> simp [h2]
  · simp [h1, List.getD_eq_getElem?_getD]

theorem toSet_set2 (I : GraphInstance) (S : List Bool) (u v : Fin I.n) :
    toSet I ((S.set u.val false).set v.val false) = toSet I S \ {u, v} := by
  ext i
  simp only [mem_toSet, getD_set_false, Finset.mem_sdiff, Finset.mem_insert,
    Finset.mem_singleton]
  by_cases hv : v.val = i.val
  · have : i = v := Fin.ext hv.symm
    simp [hv, this]
  · by_cases hu : u.val = i.val
    · have : i = u := Fin.ext hu.symm
      simp [hu, this]
    · have h1 : i ≠ u := fun h => hu (by rw [h])
      have h2 : i ≠ v := fun h => hv (by rw [h])
      simp [hu, hv, h1, h2]

theorem length_set2 (S : List Bool) (u v : ℕ) : ((S.set u false).set v false).length = S.length := by
  simp

theorem child_eq (I : GraphInstance) (S : List Bool) (e : ℕ) :
    child I.enc S e = (S.set (e / I.n) false).set (e % I.n) false := by
  unfold child; rw [nOf_enc]

theorem legal_eq (I : GraphInstance) (S : List Bool) (e : ℕ) :
    legal I.enc S e = (S.getD (e / I.n) false && S.getD (e % I.n) false &&
      adjOf I.enc (e / I.n) (e % I.n)) := by
  unfold legal; rw [nOf_enc]

theorem div_lt_of_lt_sq {n e : ℕ} (h : e < n * n) : e / n < n :=
  (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (by rintro rfl; simp at h))).2 h

theorem mod_lt_of_lt_sq {n e : ℕ} (h : e < n * n) : e % n < n :=
  Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; simp at h))

theorem toSet_child (I : GraphInstance) (S : List Bool) (e : ℕ) (he : e < I.n * I.n) :
    toSet I (child I.enc S e) =
      toSet I S \ {⟨e / I.n, div_lt_of_lt_sq he⟩, ⟨e % I.n, mod_lt_of_lt_sq he⟩} := by
  rw [child_eq]
  exact toSet_set2 I S ⟨e / I.n, div_lt_of_lt_sq he⟩ ⟨e % I.n, mod_lt_of_lt_sq he⟩

theorem legal_iff (I : GraphInstance) (S : List Bool) (e : ℕ) (he : e < I.n * I.n) :
    legal I.enc S e = true ↔
      (⟨e / I.n, div_lt_of_lt_sq he⟩ : Fin I.n) ∈ toSet I S ∧
      (⟨e % I.n, mod_lt_of_lt_sq he⟩ : Fin I.n) ∈ toSet I S ∧
      I.graph.Adj ⟨e / I.n, div_lt_of_lt_sq he⟩ ⟨e % I.n, mod_lt_of_lt_sq he⟩ := by
  rw [legal_eq, mem_toSet, mem_toSet]
  have := adjOf_enc I ⟨e / I.n, div_lt_of_lt_sq he⟩ ⟨e % I.n, mod_lt_of_lt_sq he⟩
  simp only at this
  rw [this]
  simp [GraphInstance.graph, Bool.and_eq_true, and_assoc]

theorem card_child_lt (I : GraphInstance) (S : List Bool) (e : ℕ) (he : e < I.n * I.n)
    (hl : legal I.enc S e = true) :
    (toSet I (child I.enc S e)).card < (toSet I S).card := by
  rw [toSet_child I S e he]
  apply Finset.card_lt_card
  refine ⟨Finset.sdiff_subset, fun h => ?_⟩
  have hu := ((legal_iff I S e he).1 hl).1
  have := h hu
  simp at this

theorem length_child (I : GraphInstance) (S : List Bool) (e : ℕ) :
    (child I.enc S e).length = S.length := by
  rw [child_eq]; simp

end ArcKayles192.PSPACE.MEM.CR

namespace ArcKayles192.PSPACE.MEM
namespace CR

def Reach (s s' : State) : Prop := ∃ t, (∀ m ≤ t, step^[m] s ≠ none) ∧ step^[t] s = s'

theorem Reach.refl {s : State} (h : s ≠ none) : Reach s s :=
  ⟨0, fun m hm => by
    have : m = 0 := by omega
    subst this; simpa using h, rfl⟩

theorem Reach.trans {a b c : State} (h1 : Reach a b) (h2 : Reach b c) : Reach a c := by
  obtain ⟨t1, h1n, h1e⟩ := h1
  obtain ⟨t2, h2n, h2e⟩ := h2
  refine ⟨t1 + t2, fun m hm => ?_, ?_⟩
  · by_cases hm1 : m ≤ t1
    · exact h1n m hm1
    · obtain ⟨k, rfl⟩ : ∃ k, m = t1 + k := ⟨m - t1, by omega⟩
      rw [add_comm, Function.iterate_add_apply, h1e]
      exact h2n k (by omega)
  · rw [add_comm, Function.iterate_add_apply, h1e, h2e]

theorem Reach.cons {a b c : State} (ha : a ≠ none) (hab : step a = b) (h : Reach b c) :
    Reach a c := by
  obtain ⟨t, hn, he⟩ := h
  refine ⟨t + 1, fun m hm => ?_, ?_⟩
  · rcases m with _ | k
    · simpa using ha
    · rw [Function.iterate_succ_apply, hab]; exact hn k (by omega)
  · rw [Function.iterate_succ_apply, hab, he]

def winMove (I : GraphInstance) (S : List Bool) (e : ℕ) : Prop :=
  legal I.enc S e = true ∧ ¬ FirstPlayerWins I.graph (toSet I (child I.enc S e))

theorem win_iff (I : GraphInstance) (S : List Bool) :
    FirstPlayerWins I.graph (toSet I S) ↔ ∃ e, e < I.n * I.n ∧ winMove I S e := by
  rw [FirstPlayerWins]
  constructor
  · rintro ⟨u, v, ⟨hu, hv, huv⟩, hnot⟩
    have hlt : u.val * I.n + v.val < I.n * I.n := by
      have := u.isLt; have := v.isLt
      calc u.val * I.n + v.val < u.val * I.n + I.n := by omega
        _ = (u.val + 1) * I.n := by ring
        _ ≤ I.n * I.n := Nat.mul_le_mul_right _ (by omega)
    have hpos : 0 < I.n := by have := u.isLt; omega
    have hdiv : (u.val * I.n + v.val) / I.n = u.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt v.isLt, zero_add]
    have hmod : (u.val * I.n + v.val) % I.n = v.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v.isLt]
    refine ⟨u.val * I.n + v.val, hlt, ?_, ?_⟩
    · rw [legal_iff I S _ hlt]
      have e1 : (⟨(u.val * I.n + v.val) / I.n, div_lt_of_lt_sq hlt⟩ : Fin I.n) = u := Fin.ext hdiv
      have e2 : (⟨(u.val * I.n + v.val) % I.n, mod_lt_of_lt_sq hlt⟩ : Fin I.n) = v := Fin.ext hmod
      rw [e1, e2]; exact ⟨hu, hv, huv⟩
    · rw [toSet_child I S _ hlt]
      have e1 : (⟨(u.val * I.n + v.val) / I.n, div_lt_of_lt_sq hlt⟩ : Fin I.n) = u := Fin.ext hdiv
      have e2 : (⟨(u.val * I.n + v.val) % I.n, mod_lt_of_lt_sq hlt⟩ : Fin I.n) = v := Fin.ext hmod
      rw [e1, e2]; exact hnot
  · rintro ⟨e, he, hl, hnot⟩
    rw [legal_iff I S e he] at hl
    rw [toSet_child I S e he] at hnot
    exact ⟨_, _, hl, hnot⟩

theorem frame_lemma (I : GraphInstance) : ∀ (k : ℕ) (S : List Bool), (toSet I S).card = k →
    ∀ (e : ℕ) (rest : List Frame), ∃ b : Bool,
      Reach (some (I.enc, (S, e) :: rest, none)) (some (I.enc, rest, some b)) ∧
      (b = true ↔ ∃ e', e ≤ e' ∧ e' < I.n * I.n ∧ winMove I S e') := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
  intro S hk

  suffices H : ∀ d e, I.n * I.n - e = d → ∀ rest : List Frame, ∃ b : Bool,
      Reach (some (I.enc, (S, e) :: rest, none)) (some (I.enc, rest, some b)) ∧
      (b = true ↔ ∃ e', e ≤ e' ∧ e' < I.n * I.n ∧ winMove I S e') from
    fun e rest => H _ e rfl rest
  intro d
  induction d with
  | zero =>
    intro e hd rest
    have hle : I.n * I.n ≤ e := by omega
    refine ⟨false, Reach.cons (by simp) ?_ (Reach.refl (by simp)), ?_⟩
    · show (if nOf I.enc * nOf I.enc ≤ e then _ else _) = _
      rw [nOf_enc, if_pos hle]
    · simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro e' h1 h2; omega
  | succ d ihd =>
    intro e hd rest
    have hlt : e < I.n * I.n := by omega
    have hd' : I.n * I.n - (e + 1) = d := by omega
    by_cases hl : legal I.enc S e = true
    ·
      have hc := card_child_lt I S e hlt hl
      obtain ⟨bc, hrc, hbc⟩ := IH _ (hk ▸ hc) (child I.enc S e) rfl 0 ((S, e) :: rest)
      have hstep : step (some (I.enc, (S, e) :: rest, none)) =
          some (I.enc, (child I.enc S e, 0) :: (S, e) :: rest, none) := by
        show (if nOf I.enc * nOf I.enc ≤ e then _ else _) = _
        rw [nOf_enc, if_neg (by omega)]
        show (if legal I.enc S e = true then _ else _) = _
        rw [if_pos hl]
      have hwc : bc = true ↔ FirstPlayerWins I.graph (toSet I (child I.enc S e)) := by
        rw [hbc, win_iff]; simp
      cases bc with
      | true =>

        obtain ⟨b, hr, hb⟩ := ihd (e + 1) hd' rest
        refine ⟨b, Reach.cons (by simp) hstep (Reach.trans hrc (Reach.cons (by simp) rfl hr)), ?_⟩
        rw [hb]
        constructor
        · rintro ⟨e', h1, h2, h3⟩; exact ⟨e', by omega, h2, h3⟩
        · rintro ⟨e', h1, h2, h3⟩
          rcases Nat.eq_or_lt_of_le h1 with rfl | h1
          · exact absurd (hwc.1 rfl) h3.2
          · exact ⟨e', by omega, h2, h3⟩
      | false =>
        refine ⟨true, Reach.cons (by simp) hstep (Reach.trans hrc (Reach.cons (by simp) rfl
          (Reach.refl (by simp [step])))), ?_⟩
        simp only [true_iff]
        refine ⟨e, le_rfl, hlt, hl, fun h => ?_⟩
        have := hwc.2 h; simp at this
    · obtain ⟨b, hr, hb⟩ := ihd (e + 1) hd' rest
      have hstep : step (some (I.enc, (S, e) :: rest, none)) =
          some (I.enc, (S, e + 1) :: rest, none) := by
        show (if nOf I.enc * nOf I.enc ≤ e then _ else _) = _
        rw [nOf_enc, if_neg (by omega)]
        show (if legal I.enc S e = true then _ else _) = _
        rw [if_neg hl]
      refine ⟨b, Reach.cons (by simp) hstep hr, ?_⟩
      rw [hb]
      constructor
      · rintro ⟨e', h1, h2, h3⟩; exact ⟨e', by omega, h2, h3⟩
      · rintro ⟨e', h1, h2, h3⟩
        rcases Nat.eq_or_lt_of_le h1 with rfl | h1
        · exact absurd h3.1 hl
        · exact ⟨e', by omega, h2, h3⟩

theorem toSet_replicate (I : GraphInstance) : toSet I (List.replicate I.n true) = Finset.univ := by
  ext i
  simp [mem_toSet, List.getD_eq_getElem?_getD, i.isLt]

end CR

open CR in
theorem run_correct (I : GraphInstance) :
    ∃ (r : ℕ) (b : Bool), (∀ m ≤ r, step^[m] (init I.enc) ≠ none) ∧
      step^[r] (init I.enc) = some (I.enc, [], some b) ∧ (b = true ↔ arcKayles I) := by
  obtain ⟨b, ⟨t, hn, he⟩, hb⟩ :=
    frame_lemma I _ (List.replicate I.n true) rfl 0 []
  have h1 : Reach (init I.enc) (some (I.enc, [], some b)) := by
    refine Reach.cons (by simp [init]) ?_ ⟨t, hn, he⟩
    show some (I.enc, [(I.enc.takeWhile (fun b => b), 0)], none) = _
    rw [takeWhile_enc]
  obtain ⟨r, hrn, hre⟩ := h1
  refine ⟨r, b, hrn, hre, ?_⟩
  rw [hb, arcKayles, ← toSet_replicate, win_iff]
  simp
end ArcKayles192.PSPACE.MEM

namespace ArcKayles192.PSPACE.MEM
namespace CR

open Turing.MultiTapeTM

def FramesOK (N : ℕ) : List Frame → Option Bool → Prop
  | [], _ => True
  | (_, e) :: rest, ret => (ret ≠ none → e < N) ∧ ∀ f ∈ rest, f.2 < N

def Inv (I : GraphInstance) : State → Prop
  | none => True
  | some (w, stack, ret) => w = I.enc ∧ (∀ f ∈ stack, f.1.length = I.n ∧ f.2 ≤ I.n * I.n) ∧
      FramesOK (I.n * I.n) stack ret ∧
      List.IsChain (fun a b : Frame => (toSet I a.1).card < (toSet I b.1).card) stack

theorem chain'_head_congr (I : GraphInstance) {S : List Bool} {e e' : ℕ} {rest : List Frame}
    (h : List.IsChain (fun a b : Frame => (toSet I a.1).card < (toSet I b.1).card) ((S, e) :: rest)) :
    List.IsChain (fun a b : Frame => (toSet I a.1).card < (toSet I b.1).card) ((S, e') :: rest) := by
  cases rest with
  | nil => exact List.isChain_singleton _
  | cons b l => rw [List.isChain_cons_cons] at h ⊢; exact h

theorem inv_step (I : GraphInstance) (s : State) (h : Inv I s) : Inv I (step s) := by
  rcases s with _ | ⟨w, stack, ret⟩
  · trivial
  obtain ⟨rfl, hlen, hok, hch⟩ := h
  rcases stack with _ | ⟨⟨S, e⟩, rest⟩
  · rcases ret with _ | b
    · show Inv I (some (I.enc, [(I.enc.takeWhile (fun b => b), 0)], none))
      rw [takeWhile_enc]
      refine ⟨rfl, ?_, ⟨fun h => absurd rfl h, by simp⟩, List.isChain_singleton _⟩
      intro f hf; simp at hf; subst hf; simp
    · trivial
  · have hS := hlen (S, e) (by simp)
    have hrest : ∀ f ∈ rest, f.1.length = I.n ∧ f.2 ≤ I.n * I.n := fun f hf => hlen f (by simp [hf])
    obtain ⟨hret, hrestlt⟩ := hok
    have hchr : List.IsChain (fun a b : Frame => (toSet I a.1).card < (toSet I b.1).card) rest :=
      hch.tail
    rcases ret with _ | b
    · show Inv I (if nOf I.enc * nOf I.enc ≤ e then some (I.enc, rest, some false)
        else if legal I.enc S e = true then some (I.enc, (child I.enc S e, 0) :: (S, e) :: rest, none)
        else some (I.enc, (S, e + 1) :: rest, none))
      rw [nOf_enc]
      split_ifs with h1 h2
      · refine ⟨rfl, hrest, ?_, hchr⟩
        rcases rest with _ | ⟨f, rest'⟩
        · trivial
        · exact ⟨fun _ => hrestlt f (by simp), fun g hg => hrestlt g (by simp [hg])⟩
      · have hlt : e < I.n * I.n := by omega
        refine ⟨rfl, ?_, ⟨fun h => absurd rfl h, ?_⟩, ?_⟩
        · intro f hf
          simp only [List.mem_cons] at hf
          rcases hf with rfl | rfl | hf
          · exact ⟨by rw [length_child]; exact hS.1, Nat.zero_le _⟩
          · exact hS
          · exact hrest f hf
        · intro f hf
          simp only [List.mem_cons] at hf
          rcases hf with rfl | hf
          · exact hlt
          · exact hrestlt f hf
        · rw [List.isChain_cons_cons]
          exact ⟨card_child_lt I S e hlt h2, hch⟩
      · refine ⟨rfl, ?_, ⟨fun h => absurd rfl h, hrestlt⟩, chain'_head_congr I hch⟩
        intro f hf
        simp only [List.mem_cons] at hf
        rcases hf with rfl | hf
        · exact ⟨hS.1, by omega⟩
        · exact hrest f hf
    · have he : e < I.n * I.n := hret (by simp)
      cases b with
      | true =>
        refine ⟨rfl, ?_, ⟨fun h => absurd rfl h, hrestlt⟩, chain'_head_congr I hch⟩
        intro f hf
        simp only [List.mem_cons] at hf
        rcases hf with rfl | hf
        · exact ⟨hS.1, by omega⟩
        · exact hrest f hf
      | false =>
        refine ⟨rfl, hrest, ?_, hchr⟩
        rcases rest with _ | ⟨f, rest'⟩
        · trivial
        · exact ⟨fun _ => hrestlt f (by simp), fun g hg => hrestlt g (by simp [hg])⟩

theorem inv_iter (I : GraphInstance) (m : ℕ) : Inv I (step^[m] (init I.enc)) := by
  induction m with
  | zero => exact ⟨rfl, by simp, trivial, List.isChain_nil⟩
  | succ m ih => rw [Function.iterate_succ_apply']; exact inv_step I _ ih

theorem chain_card_add_length (I : GraphInstance) : ∀ (a : Frame) (l : List Frame),
    List.IsChain (fun a b : Frame => (toSet I a.1).card < (toSet I b.1).card) (a :: l) →
    (toSet I a.1).card + l.length ≤ I.n
  | a, [], _ => by
    have := Finset.card_le_univ (toSet I a.1); simpa using this
  | a, b :: l, h => by
    rw [List.isChain_cons_cons] at h
    have := chain_card_add_length I b l h.2
    simp only [List.length_cons]; omega

theorem stack_length_le (I : GraphInstance) (l : List Frame)
    (h : List.IsChain (fun a b : Frame => (toSet I a.1).card < (toSet I b.1).card) l) :
    l.length ≤ I.n + 1 := by
  rcases l with _ | ⟨a, l⟩
  · simp
  · have := chain_card_add_length I a l h; simp only [List.length_cons]; omega

theorem length_encList_le (l : List Frame) (B : ℕ) (h : ∀ f ∈ l, (encFrame f).length ≤ B) :
    (encList encFrame l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp
  | cons f l ih =>
    rw [encList_cons, List.length_append, length_frame]
    have h1 := h f (by simp)
    have h2 := ih (fun g hg => h g (by simp [hg]))
    simp only [List.length_cons]
    nlinarith

theorem length_enc (I : GraphInstance) : I.enc.length = I.n + 1 + I.n * I.n := by
  simp [GraphInstance.enc, List.length_flatMap]; ring

end CR

open CR Turing.MultiTapeTM in
theorem run_space : ∃ c d : ℕ, ∀ (I : GraphInstance) (m : ℕ),
    (encState (step^[m] (init I.enc))).length ≤ c * ((I.enc).length + 1) ^ d := by
  refine ⟨30, 2, fun I m => ?_⟩
  have hinv := inv_iter I m
  generalize step^[m] (init I.enc) = s at hinv ⊢
  rcases s with _ | ⟨w, stack, ret⟩
  · simp
  obtain ⟨rfl, hlen, -, hch⟩ := hinv
  have hL := length_enc I
  set L := I.enc.length with hLdef
  set n := I.n
  have hdepth := stack_length_le I stack hch
  have hfr : ∀ f ∈ stack, (encFrame f).length ≤ 2 * n + 1 + n * n := by
    intro f hf
    obtain ⟨h1, h2⟩ := hlen f hf
    show (frame f.1 ++ List.replicate f.2 true).length ≤ _
    rw [List.length_append, length_frame, List.length_replicate, h1]; omega
  have hl := length_encList_le stack _ hfr
  have hret : (encOption encBool ret).length ≤ 2 := by
    rcases ret with _ | b <;> simp [encOption_none, encOption_some, encBool_apply]
  have hst : (encState (some (I.enc, stack, ret))).length =
      1 + (2 * L + 1 + (2 * (encList encFrame stack).length + 1 + (encOption encBool ret).length)) := by
    rw [encState_some]
    show (true :: (frame I.enc ++ (frame (encList encFrame stack) ++ encOption encBool ret))).length = _
    simp only [List.length_cons, List.length_append, length_frame]; omega
  rw [hst]
  have hA : stack.length * (2 * (2 * n + 1 + n * n) + 1) ≤ (n + 1) * (2 * (2 * n + 1 + n * n) + 1) :=
    Nat.mul_le_mul_right _ hdepth
  have hB : (n + 1) * (2 * (2 * n + 1 + n * n) + 1) ≤ 9 * (L + 1) ^ 2 := by
    rw [hL]; nlinarith
  nlinarith
end ArcKayles192.PSPACE.MEM

namespace ArcKayles192.PSPACE.MEM
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

section Helpers
variable {α : Type} {input : α ↪ List Bool}

theorem pt_add {f g : α → ℕ} (hf : ComputableTidilyInPolyTime f input encUnary)
    (hg : ComputableTidilyInPolyTime g input encUnary) :
    ComputableTidilyInPolyTime (fun a => f a + g a) input encUnary := unary_add.comp (hf.prod hg)
theorem pt_mul {f g : α → ℕ} (hf : ComputableTidilyInPolyTime f input encUnary)
    (hg : ComputableTidilyInPolyTime g input encUnary) :
    ComputableTidilyInPolyTime (fun a => f a * g a) input encUnary := unary_mul.comp (hf.prod hg)
theorem pt_div {f g : α → ℕ} (hf : ComputableTidilyInPolyTime f input encUnary)
    (hg : ComputableTidilyInPolyTime g input encUnary) :
    ComputableTidilyInPolyTime (fun a => f a / g a) input encUnary := unary_div.comp (hf.prod hg)
theorem pt_mod {f g : α → ℕ} (hf : ComputableTidilyInPolyTime f input encUnary)
    (hg : ComputableTidilyInPolyTime g input encUnary) :
    ComputableTidilyInPolyTime (fun a => f a % g a) input encUnary := unary_mod.comp (hf.prod hg)

theorem pt_nOf {w : α → List Bool} (hw : ComputableTidilyInPolyTime w input encBits) :
    ComputableTidilyInPolyTime (fun a => nOf (w a)) input encUnary := by
  have : ∀ l : List Bool, nOf l = l.idxOf false := by
    intro l; induction l with
    | nil => rfl
    | cons b l ih => cases b <;> simp_all [nOf]
  simp only [this]
  exact idxOfWithInput (encA := encBool) (bitsToList.comp hw) (const false)

theorem pt_adjOf {w : α → List Bool} {u v : α → ℕ} (hw : ComputableTidilyInPolyTime w input encBits)
    (hu : ComputableTidilyInPolyTime u input encUnary) (hv : ComputableTidilyInPolyTime v input encUnary) :
    ComputableTidilyInPolyTime (fun a => adjOf (w a) (u a) (v a)) input encBool := by
  unfold adjOf
  have hn := pt_nOf hw
  exact bitsGetDWithInput hw (pt_add (pt_add (pt_add hn (const 1)) (pt_mul hu hn)) hv) false

theorem pt_legal {w S : α → List Bool} {e : α → ℕ} (hw : ComputableTidilyInPolyTime w input encBits)
    (hS : ComputableTidilyInPolyTime S input encBits) (he : ComputableTidilyInPolyTime e input encUnary) :
    ComputableTidilyInPolyTime (fun a => legal (w a) (S a) (e a)) input encBool := by
  unfold legal
  have hn := pt_nOf hw
  have hq := pt_div he hn
  have hr := pt_mod he hn
  exact bool_and' (bool_and' (bitsGetDWithInput hS hq false) (bitsGetDWithInput hS hr false))
    (pt_adjOf hw hq hr)

theorem poly_set_eq_map (S : List Bool) (i : ℕ) :
    S.set i false = S.zipIdx.map (fun p => p.1 && !(p.2 == i)) := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_set, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

theorem pt_setFalse {S : α → List Bool} {i : α → ℕ} (hS : ComputableTidilyInPolyTime S input encBits)
    (hi : ComputableTidilyInPolyTime i input encUnary) :
    ComputableTidilyInPolyTime (fun a => (S a).set (i a) false) input encBits := by
  simp only [poly_set_eq_map]
  refine mapToBitsWithInput (enc := encPair encBool encUnary) ((zipIdx encBool).comp (bitsToList.comp hS)) ?_
  have h1 := snd input (encPair encBool encUnary)
  exact bool_and' h1.fst' (bool_not.comp (unary_beq h1.snd' (hi.comp (fst input _))))

theorem pt_child {w S : α → List Bool} {e : α → ℕ} (hw : ComputableTidilyInPolyTime w input encBits)
    (hS : ComputableTidilyInPolyTime S input encBits) (he : ComputableTidilyInPolyTime e input encUnary) :
    ComputableTidilyInPolyTime (fun a => child (w a) (S a) (e a)) input encBits := by
  unfold child
  have hn := pt_nOf hw
  exact pt_setFalse (pt_setFalse hS (pt_div he hn)) (pt_mod he hn)
end Helpers

end ArcKayles192.PSPACE.MEM

namespace ArcKayles192.PSPACE.MEM
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def polyStepD (d : Data) : State :=
  if d.2.1.isEmpty then
    (if d.2.2.isSome then none else some (d.1, [(List.replicate (nOf d.1) true, 0)], none))
  else if d.2.2.isSome then
    (if d.2.2.getD false then some (d.1, ((d.2.1.headD ([], 0)).1, (d.2.1.headD ([], 0)).2 + 1) :: d.2.1.tail, none)
     else some (d.1, d.2.1.tail, some true))
  else if nOf d.1 * nOf d.1 ≤ (d.2.1.headD ([], 0)).2 then some (d.1, d.2.1.tail, some false)
  else if legal d.1 (d.2.1.headD ([], 0)).1 (d.2.1.headD ([], 0)).2 then
    some (d.1, (child d.1 (d.2.1.headD ([], 0)).1 (d.2.1.headD ([], 0)).2, 0) :: d.2.1.headD ([], 0) :: d.2.1.tail, none)
  else some (d.1, ((d.2.1.headD ([], 0)).1, (d.2.1.headD ([], 0)).2 + 1) :: d.2.1.tail, none)

theorem poly_takeWhile_id (w : List Bool) : w.takeWhile (fun b => b) = List.replicate (nOf w) true := by
  unfold nOf
  apply List.eq_replicate_iff.mpr
  refine ⟨rfl, fun b hb => ?_⟩
  simpa using List.mem_takeWhile_imp hb

theorem poly_step_eq : step = fun s => s.elim none polyStepD := by
  funext s
  rcases s with _ | ⟨w, _ | ⟨⟨S, e⟩, rest⟩, _ | b⟩
  · rfl
  · simp [step, polyStepD, poly_takeWhile_id]
  · simp [step, polyStepD]
  · simp only [step, polyStepD, Option.elim]
    simp
  · cases b <;> simp [step, polyStepD]

theorem stepD_polyTime : ComputableTidilyInPolyTime polyStepD encData encState := by
  unfold polyStepD
  have hw := fst encBits (encPair (encList encFrame) (encOption encBool))
  have hrest := snd encBits (encPair (encList encFrame) (encOption encBool))
  have hstk : ComputableTidilyInPolyTime (fun d : Data => d.2.1) encData (encList encFrame) := hrest.fst'
  have hr : ComputableTidilyInPolyTime (fun d : Data => d.2.2) encData (encOption encBool) := hrest.snd'
  have hfr : ComputableTidilyInPolyTime (fun d : Data => d.2.1.headD ([], 0)) encData encFrame :=
    listHeadDWithInput _ hstk
  have hS : ComputableTidilyInPolyTime (fun d : Data => (d.2.1.headD ([], 0)).1) encData encBits :=
    (fst encBits encUnary).comp hfr
  have he : ComputableTidilyInPolyTime (fun d : Data => (d.2.1.headD ([], 0)).2) encData encUnary :=
    (snd encBits encUnary).comp hfr
  have htl : ComputableTidilyInPolyTime (fun d : Data => d.2.1.tail) encData (encList encFrame) :=
    (listTail encFrame).comp hstk
  have hn := pt_nOf hw
  have hleg := pt_legal hw hS he
  have hch := pt_child hw hS he
  have hsome : ∀ {f : Data → Data}, ComputableTidilyInPolyTime f encData encData →
      ComputableTidilyInPolyTime (fun d => some (f d)) encData encState :=
    fun h => (optionSome encData).comp h
  unfold encData at *
  unfold encState encData
  unfold encFrame at *
  fun_prop

end ArcKayles192.PSPACE.MEM

namespace ArcKayles192.PSPACE.MEM
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

theorem step_polyTime : ComputableTidilyInPolyTime step encState encState := by
  rw [poly_step_eq]
  exact optionElimWithInput (encB := encData) (id' (encIn := encState)) (const none)
    (stepD_polyTime.comp (snd encState encData))

end ArcKayles192.PSPACE.MEM

namespace ArcKayles192.PSPACE.MEM
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

theorem answer_polyTime : ComputableTidilyInPolyTime answer encState encBool := by
  have h : answer = fun s : State => s.elim false (fun d => d.2.2.getD false) := by
    funext s; rcases s with _ | ⟨w, stk, _ | b⟩ <;> rfl
  rw [h]
  unfold encState encData encFrame
  fun_prop

theorem init_polyTime : ComputableTidilyInPolyTime init encBits encState := by
  unfold init encState encData encFrame
  fun_prop

end ArcKayles192.PSPACE.MEM

namespace ArcKayles192.PSPACE.MEM

open Turing.MultiTapeTM OptimalQueuingComplexity.Restless

theorem step_iterate_none (j : ℕ) : step^[j] none = none := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply]; exact ih

def Reach (s : State) : Prop := ∃ (I : GraphInstance) (m : ℕ), s = step^[m] (init I.enc)

abbrev RS := {s : State // Reach s}

def encRS : RS ↪ List Bool := (Function.Embedding.subtype Reach).trans encState

def stepRS (s : RS) : RS :=
  ⟨step s.1, by
    obtain ⟨I, m, h⟩ := s.2
    exact ⟨I, m + 1, by rw [h, Function.iterate_succ_apply']⟩⟩

theorem stepRS_iterate (s : RS) (k : ℕ) : (stepRS^[k] s).1 = step^[k] s.1 := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]; rfl

def initRS (I : GraphInstance) : RS := ⟨init I.enc, I, 0, rfl⟩

theorem encRS_eq_nil (s : RS) : encRS s = [] ↔ s.1 = none := by
  obtain ⟨_ | d, _⟩ := s
  · simp [encRS]
  · simp [encRS, encState_some]

theorem reach_terminates (s : RS) : ∃ k, step^[k + 1] s.1 = none := by
  obtain ⟨I, m, hs⟩ := s.2
  obtain ⟨r, b, -, hr, -⟩ := run_correct I
  have hfin : step^[r + 1] (init I.enc) = none := by
    rw [Function.iterate_succ_apply', hr]; rfl
  by_cases hm : m ≤ r
  · refine ⟨r - m, ?_⟩
    rw [hs, ← Function.iterate_add_apply]
    have : r - m + 1 + m = r + 1 := by omega
    rw [this, hfin]
  · refine ⟨0, ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, m = j + (r + 1) := ⟨m - (r + 1), by omega⟩
    have hm' : step^[j + (r + 1)] (init I.enc) = none := by
      rw [Function.iterate_add_apply, hfin, step_iterate_none]
    rw [hs, Function.iterate_succ_apply, hm']; rfl

open Classical in

noncomputable def rRS (s : RS) : ℕ := Nat.find (reach_terminates s)

theorem rRS_isLeast (s : RS) : IsLeast {n | encRS (stepRS^[n + 1] s) = []} (rRS s) := by
  classical
  refine ⟨?_, fun n hn => ?_⟩
  · show encRS (stepRS^[rRS s + 1] s) = []
    rw [encRS_eq_nil, stepRS_iterate]
    exact Nat.find_spec (reach_terminates s)
  · have hn' : step^[n + 1] s.1 = none := by
      have := (encRS_eq_nil _).1 hn
      rwa [stepRS_iterate] at this
    exact Nat.find_min' (reach_terminates s) hn'

theorem rRS_initRS (I : GraphInstance) {r : ℕ} {b : Bool}
    (hne : ∀ m ≤ r, step^[m] (init I.enc) ≠ none)
    (hr : step^[r] (init I.enc) = some (I.enc, [], some b)) : rRS (initRS I) = r := by
  classical
  apply le_antisymm
  · apply Nat.find_min'
    show step^[r + 1] (init I.enc) = none
    rw [Function.iterate_succ_apply', hr]; rfl
  · by_contra hlt
    push Not at hlt
    have h1 := Nat.find_spec (reach_terminates (initRS I))
    exact hne _ (by unfold rRS at hlt; omega) h1

def answerRS (s : RS) : Bool := answer s.1

noncomputable def decideAK (I : GraphInstance) : Bool :=
  answerRS (stepRS^[rRS (initRS I)] (initRS I))

theorem decideAK_iff (I : GraphInstance) : decideAK I = true ↔ arcKayles I := by
  obtain ⟨r, b, hne, hr, hb⟩ := run_correct I
  unfold decideAK answerRS
  rw [rRS_initRS I hne hr, stepRS_iterate]
  change answer (step^[r] (init I.enc)) = true ↔ _
  rw [hr]
  exact hb

theorem run_space' : ∃ c d : ℕ, ∀ (I : GraphInstance) (m : ℕ),
    (encRS (stepRS^[m] (initRS I))).length ≤ c * ((encGI I).length + 1) ^ d := by
  obtain ⟨c, d, h⟩ := run_space
  refine ⟨c, d, fun I m => ?_⟩
  have := h I m
  change (encState (stepRS^[m] (initRS I)).1).length ≤ _
  rw [stepRS_iterate]
  exact this

theorem decideAK_tidy : ∃ t s : GraphInstance → ℕ,
    PolyBounded (fun I => (encGI I).length) s ∧
      ComputableTidilyInTimeAndSpace decideAK encGI encBool t s := by
  obtain ⟨c0, d0, hsp⟩ := run_space'

  obtain ⟨ts, ss, -, hss, hstep⟩ := step_polyTime
  have hstepRS : ComputableTidilyInTimeAndSpace stepRS encRS encRS
      (ts ∘ Subtype.val) (ss ∘ Subtype.val) :=
    (hstep.restrict Reach).of_enc_eq (fun _ => rfl)
  obtain ⟨ci, hiter⟩ := hstepRS.iterateWhile rRS_isLeast

  have hencI : ComputableTidilyInPolyTime (fun I : GraphInstance => I.enc) encGI encBits :=
    ComputableTidilyInPolyTime.of_eq (fun _ => rfl)
  obtain ⟨ti, si, -, hsi, hinit⟩ := ComputableTidilyInPolyTime.comp init_polyTime hencI
  have hinitRS : ComputableTidilyInTimeAndSpace initRS encGI encRS ti si :=
    hinit.of_enc_eq (fun _ => rfl)

  obtain ⟨ta, sa, -, hsa, hans⟩ := answer_polyTime
  have hansRS : ComputableTidilyInTimeAndSpace answerRS encRS encBool
      (ta ∘ Subtype.val) (sa ∘ Subtype.val) := hans.restrict Reach

  obtain ⟨c1, h1⟩ := hiter.comp hinitRS
  obtain ⟨c2, h2⟩ := hansRS.comp h1
  refine ⟨_, _, ?_, h2⟩

  obtain ⟨cs, ds, hss'⟩ := hss.exists_le
  obtain ⟨ca, da, hsa'⟩ := hsa.exists_le
  set L : GraphInstance → ℕ := fun I => (encGI I).length with hL
  set B : GraphInstance → ℕ := fun I => c0 * (L I + 1) ^ d0 with hB
  have hBp : PolyBounded L B := PolyBounded.of_forall_le c0 d0 (fun _ => le_rfl)
  have hsB : PolyBounded L (fun I => cs * (B I + 1) ^ ds) :=
    (PolyBounded.const cs).mul ((hBp.add (PolyBounded.const 1)).pow ds)
  have haB : PolyBounded L (fun I => ca * (B I + 1) ^ da) :=
    (PolyBounded.const ca).mul ((hBp.add (PolyBounded.const 1)).pow da)
  have hbound : ∀ I : GraphInstance, ∀ m, (ss ∘ Subtype.val) (stepRS^[m] (initRS I)) ≤
      cs * (B I + 1) ^ ds := fun I m =>
    (hss' _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
      have := hsp I m; change (encState (stepRS^[m] (initRS I)).1).length ≤ _ at this
      simp only [hB, hL]; omega) _))
  refine (((((hsi.add ((PolyBounded.const ci).mul ((hsB.add hBp).add (PolyBounded.const 1)))).add
    ((PolyBounded.const 5).mul hBp)).add (PolyBounded.const c1)).add haB).add
    ((PolyBounded.const 5).mul hBp)).add (PolyBounded.const c2) |>.mono (fun I => ?_)

  try simp only [Function.comp]
  have hsup1 : ((Finset.Iic (rRS (initRS I))).sup fun n =>
      ss (stepRS^[n] (initRS I)).1) ≤ cs * (B I + 1) ^ ds :=
    Finset.sup_le fun n _ => hbound I n
  have hsup2 : ((Finset.Iic (rRS (initRS I))).sup fun n =>
      (encRS (stepRS^[n] (initRS I))).length) ≤ B I :=
    Finset.sup_le fun n _ => hsp I n
  have hi0 : (encRS (initRS I)).length ≤ B I := by simpa using hsp I 0
  have hi1 : (encRS (stepRS^[rRS (initRS I)] (initRS I))).length ≤ B I := hsp I _
  have ha1 : sa (stepRS^[rRS (initRS I)] (initRS I)).1 ≤ ca * (B I + 1) ^ da :=
    (hsa' _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
      change (encRS _).length + 1 ≤ _; omega) _))
  have hmul : ci * ((Finset.Iic (rRS (initRS I))).sup (fun n => ss (stepRS^[n] (initRS I)).1) +
      (Finset.Iic (rRS (initRS I))).sup (fun n => (encRS (stepRS^[n] (initRS I))).length) + 1) ≤
      ci * (cs * (B I + 1) ^ ds + B I + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have h5a : 5 * (encRS (initRS I)).length ≤ 5 * B I := Nat.mul_le_mul_left _ hi0
  have h5b : 5 * (encRS (stepRS^[rRS (initRS I)] (initRS I))).length ≤ 5 * B I :=
    Nat.mul_le_mul_left _ hi1
  try simp only [Function.comp] at hmul ha1 ⊢
  omega

theorem theorem_1_membership' : InPSPACE GraphInstance.enc arcKayles := by
  obtain ⟨t, s, hs, h⟩ := decideAK_tidy
  exact inPSPACE_of_computableInTimeAndSpace h.computableInTimeAndSpace hs decideAK_iff

end ArcKayles192.PSPACE.MEM

open ArcKayles192.PSPACE OptimalQueuingComplexity.Restless in
theorem solution : InPSPACE GraphInstance.enc arcKayles := ArcKayles192.PSPACE.MEM.theorem_1_membership'
