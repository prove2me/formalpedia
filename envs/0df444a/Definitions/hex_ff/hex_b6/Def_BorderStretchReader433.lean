-- Prove2me | Definitions.hex_ff.hex_b6.Def_BorderStretchReader433
-- name    : BorderStretchReader433
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T15:40:18.437725+00:00
-- url     : https://prove2.me/theorems/ffb6bf3e-c75c-5771-8eae-ee84185871a5
-- title:
--   Schedules and native columns for the signed path-count polynomial
-- statement:
--   A stretch schedule fixes two positive exponents and polynomial bounds for the physical sizes of a distributed computation. NativeColumns requires the schedule to realize every admissible charged reader on the selected field chart. The realization must give the exact polynomial expansion and the signed column on the same wiring. This module supplies the reader, the finite circuit representations and the structural results needed to define that condition. Adapted from OpenAI's Lean development under Apache 2.0.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/DiagonalStretchAssembly.lean#L18-L66

import Mathlib

import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.VPVNP.MotifGrid
end OAI.Computability.VPVNP.MotifGrid
namespace OAI.Computability.BorderVNP.CellSparse
end OAI.Computability.BorderVNP.CellSparse
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
namespace OAI.Computability.BorderVNP.TeamTapeHandoff
end OAI.Computability.BorderVNP.TeamTapeHandoff
-- OAI.Computability.VPVNP.RAMSortRouting
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

/-- The comparator partner of an array index in a layer with stride `2^j`. -/
def partner (j x : ℕ) : ℕ := x ^^^ 2 ^ j

@[simp] theorem partner_partner (j x : ℕ) : partner j (partner j x) = x :=
  Nat.xor_xor_cancel_right x (2 ^ j)

/-- A comparator partner is a valid position in the same power-of-two array. -/
theorem partner_lt {b j x : ℕ} (hx : x < 2 ^ b) (hj : j < b) : partner j x < 2 ^ b :=
  Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide) hj)

/-- Stride exponents in phase `a` are `a-1, …, 0`. The ones requiring a whole-block
exchange are exactly those at least `h`. -/
def crossStrides (h a : ℕ) : Finset ℕ := (Finset.range a).filter (h ≤ ·)

@[simp] theorem mem_crossStrides {h a j : ℕ} : j ∈ crossStrides h a ↔ h ≤ j ∧ j < a := by
  simp [crossStrides, and_comm]

@[simp] theorem card_crossStrides (h a : ℕ) : (crossStrides h a).card = a - h := by
  have hIco : crossStrides h a = Finset.Ico h a := Finset.ext fun _ ↦ by simp
  rw [hIco, Nat.card_Ico]

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.OrderedParse
section

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

universe u v

/-- Ordered binary parse with terminal variables, child states and fixed leaf count. -/
inductive OrderedParse (V : Type u) (H : Type v) : ℕ → Type (max u v) where
  | leaf (v : V) : OrderedParse V H 0
  | node {d : ℕ} (b : Fin (d + 1)) (i j : H)
      (left : OrderedParse V H b.val) (right : OrderedParse V H (d - b.val)) :
      OrderedParse V H (d + 1)

namespace OrderedParse

variable {V : Type u} {H : Type v}

/-- A parse in degree one is determined by its sole terminal. -/
def leafEquiv : OrderedParse V H 0 ≃ V where
  toFun | leaf v => v
  invFun := leaf
  left_inv t := by cases t; rfl
  right_inv _ := rfl

/-- Decompose a binary parse into its split, child states and ordered subtrees. -/
def nodeEquiv (d : ℕ) : OrderedParse V H (d + 1) ≃
    Σ b : Fin (d + 1), H × H × OrderedParse V H b.val × OrderedParse V H (d - b.val) where
  toFun | node b i j left right => ⟨b, i, j, left, right⟩
  invFun | ⟨b, i, j, left, right⟩ => node b i j left right
  left_inv t := by cases t; rfl
  right_inv _ := rfl

instance instFintype [Fintype V] [Fintype H] : (d : ℕ) → Fintype (OrderedParse V H d)
  | 0 => Fintype.ofEquiv _ leafEquiv.symm
  | d + 1 => by
    letI (b : Fin (d + 1)) : Fintype (OrderedParse V H b.val) := instFintype b.val
    letI (b : Fin (d + 1)) : Fintype (OrderedParse V H (d - b.val)) := instFintype (d - b.val)
    exact Fintype.ofEquiv _ (nodeEquiv d).symm
termination_by d => d
decreasing_by
  · exact b.isLt
  · exact Nat.lt_succ_of_le (Nat.sub_le _ _)

/-- Terminal word, read from left to right with multiplicity. -/
def leaves {d : ℕ} : OrderedParse V H d → List V
  | leaf v => [v]
  | node _ _ _ left right => leaves left ++ leaves right

@[simp] theorem length_leaves {d : ℕ} (t : OrderedParse V H d) :
    t.leaves.length = d + 1 := by
  induction t with
  | leaf => rfl
  | node b _ _ _ _ ih₁ ih₂ =>
    rw [leaves, List.length_append, ih₁, ih₂]
    have := b.isLt
    omega

end OrderedParse
end ParseGrammar

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSortNetwork
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

/-- A contiguous block of records in the network. -/
abbrev Wires (b : ℕ) (α : Type*) := Fin (2 ^ b) → α

theorem double_width (b : ℕ) : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by
  rw [Nat.pow_succ, Nat.mul_two]

/-- Read the first half of a block. -/
def lo {b : ℕ} {α : Type*} (x : Wires (b + 1) α) (i : Fin (2 ^ b)) : α :=
  x ⟨i, by rw [double_width]; omega⟩

/-- Read the second half of a block. -/
def hi {b : ℕ} {α : Type*} (x : Wires (b + 1) α) (i : Fin (2 ^ b)) : α :=
  x ⟨i + 2 ^ b, by rw [double_width]; omega⟩

/-- Write the two halves of a block. -/
def join {b : ℕ} {α : Type*} (x y : Wires b α) (i : Fin (2 ^ (b + 1))) : α :=
  if h : (i : ℕ) < 2 ^ b then x ⟨i, h⟩
  else y ⟨i - 2 ^ b, by have := double_width b; have := i.isLt; omega⟩

@[simp] theorem lo_join {b : ℕ} {α : Type*} (x y : Wires b α) :
    lo (join x y) = x := by funext i; simp [lo, join, i.isLt]

@[simp] theorem hi_join {b : ℕ} {α : Type*} (x y : Wires b α) :
    hi (join x y) = y := by funext i; simp [hi, join]

@[simp] theorem join_lo_hi {b : ℕ} {α : Type*} (x : Wires (b + 1) α) :
    join (lo x) (hi x) = x := by
  funext i
  simp only [join, lo, hi]
  split <;> congr 1
  apply Fin.ext
  change i.val - 2 ^ b + 2 ^ b = i.val
  omega

variable {α : Type*} [LinearOrder α]

section Map

variable {β : Type*} [LinearOrder β]

end Map

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BinPacking.Model
section

namespace OAI

noncomputable section

namespace BinPackingGames.Foundations.Complexity

def encodeWord (n : Nat) : List Bool := List.replicate n true ++ [false]

end BinPackingGames.Foundations.Complexity

namespace BinPackingGames.Foundations.Complexity.MachineFiniteAlphabet

open Turing

end BinPackingGames.Foundations.Complexity.MachineFiniteAlphabet

namespace BinPackingGames.Foundations.Complexity.CookLevin

end BinPackingGames.Foundations.Complexity.CookLevin

namespace BinPackingCompleteness.BinaryEncoding

end BinPackingCompleteness.BinaryEncoding

namespace BinPackingGap

open scoped BigOperators

structure Instance where
  n : ℕ
  size : Fin n → ℚ
  size_pos : ∀ i, 0 < size i
  size_le_one : ∀ i, size i ≤ 1

namespace Instance

abbrev Item (I : Instance) := Fin I.n

end Instance

def IndividualConfiguration (I : Instance) :=
  {H : Finset I.Item // ∑ i ∈ H, I.size i ≤ 1}

noncomputable instance (I : Instance) : Fintype (IndividualConfiguration I) :=
  inferInstanceAs (Fintype {H : Finset I.Item // ∑ i ∈ H, I.size i ≤ 1})

def NumericalSize (I : Instance) := ↥(Finset.univ.image I.size)

instance (I : Instance) : Fintype (NumericalSize I) :=
  inferInstanceAs (Fintype ↥(Finset.univ.image I.size))

namespace NumericalSize

variable {I : Instance}

theorem positive (s : NumericalSize I) : 0 < s.val := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp s.property
  rw [← hi]
  exact I.size_pos i

def capacityBound (s : NumericalSize I) : ℕ :=
  Classical.choose (exists_nat_gt (1 / s.val))

theorem capacityBound_spec (s : NumericalSize I) : 1 / s.val < (s.capacityBound : ℚ) :=
  Classical.choose_spec (exists_nat_gt (1 / s.val))

end NumericalSize

def TypeConfiguration (I : Instance) :=
  {c : NumericalSize I → ℕ // ∑ s, s.val * (c s : ℚ) ≤ 1}

namespace TypeConfiguration

variable {I : Instance}

theorem count_lt_bound (c : TypeConfiguration I) (s : NumericalSize I) :
    c.val s < s.capacityBound := by
  have hterm : s.val * (c.val s : ℚ) ≤ ∑ t, t.val * (c.val t : ℚ) := by
    exact Finset.single_le_sum (fun t _ => mul_nonneg (le_of_lt t.positive) (Nat.cast_nonneg _))
      (Finset.mem_univ s)
  have hquot : (c.val s : ℚ) ≤ 1 / s.val := by
    apply (le_div_iff₀ s.positive).mpr
    simpa [mul_comm] using hterm.trans c.property
  have hlt := hquot.trans_lt s.capacityBound_spec
  exact_mod_cast hlt

def boundedCounts (c : TypeConfiguration I) : ∀ s : NumericalSize I, Fin s.capacityBound :=
  fun s => ⟨c.val s, c.count_lt_bound s⟩

theorem boundedCounts_injective :
    Function.Injective
      (boundedCounts : TypeConfiguration I → ∀ s : NumericalSize I, Fin s.capacityBound) := by
  intro c d h
  apply Subtype.ext
  funext s
  exact congrArg Fin.val (congrFun h s)

instance : Finite (TypeConfiguration I) := by
  classical
  exact Finite.of_injective boundedCounts boundedCounts_injective

instance : Fintype (TypeConfiguration I) := Fintype.ofFinite _

end TypeConfiguration

namespace FractionalCover

open Set
variable {I C : Type*} [Fintype I] [Fintype C]

end FractionalCover

namespace RawInstance

end RawInstance

namespace RawPacking

end RawPacking

namespace BinaryEncoding

def optionBits {α : Type} (encode : α → List Bool) : Option α → List Bool
  | none => [false]
  | some a => true :: encode a

end BinaryEncoding

open Turing BinPackingGames.Foundations.Complexity

end BinPackingGap

end

end OAI

end

-- OAI.Computability.BinPacking.Reductions.MachineTransfer
section

namespace OAI

namespace BinPackingGames.Reduction.MachineTransfer

open Turing

abbrev alphabet (α β : Type) : Bool → Type
  | false => α
  | true => β

variable {α β : Type} [Fintype α] [Fintype β]

def loop (f : α → β) (fallback : β) :
    TM2.Stmt (alphabet α β) Unit (Option β) :=
  .pop false (fun _ head => head.map f)
    (.branch Option.isSome
      (.push true (fun state => state.getD fallback) (.goto fun _ => ()))
      .halt)

def machine (f : α → β) (fallback : β) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := alphabet α β
  Λ := Unit
  main := ()
  σ := Option β
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype α)
  m _ := loop f fallback

def tapeStacks (input : List α) (output : List β) :
    (side : Bool) → List (alphabet α β side)
  | false => input
  | true => output

def running (f : α → β) (fallback : β) (input : List α) (output : List β)
    (state : Option β) : (machine f fallback).Cfg :=
  ⟨some (), state, tapeStacks input output⟩

def halted (f : α → β) (fallback : β) (output : List β) : (machine f fallback).Cfg :=
  ⟨none, none, tapeStacks (α := α) [] output⟩

omit [Fintype α] [Fintype β] in
theorem update_input (input replacement : List α) (output : List β) :
    Function.update (tapeStacks input output) false replacement = tapeStacks replacement output := by
  funext side
  cases side <;> rfl

omit [Fintype α] [Fintype β] in
theorem update_output (input : List α) (output replacement : List β) :
    Function.update (tapeStacks input output) true replacement = tapeStacks input replacement := by
  funext side
  cases side <;> rfl

theorem step_empty (f : α → β) (fallback : β) (output : List β) (state : Option β) :
    (machine f fallback).step (running f fallback [] output state) =
      some (halted f fallback output) := by
  change some (TM2.stepAux (loop f fallback) state (tapeStacks (α := α) [] output)) = _
  simp [loop, TM2.stepAux, tapeStacks, halted, Function.update]
  rw [update_input]
  rfl

theorem step_cons (f : α → β) (fallback : β) (head : α) (input : List α)
    (output : List β) (state : Option β) :
    (machine f fallback).step (running f fallback (head :: input) output state) =
      some (running f fallback input (f head :: output) (some (f head))) := by
  change some (TM2.stepAux (loop f fallback) state (tapeStacks (head :: input) output)) = _
  simp [loop, TM2.stepAux, tapeStacks, running, Function.update]
  rw [update_input, update_output]
  rfl

def next (f : α → β) (fallback : β) (configuration : Option (machine f fallback).Cfg) :
    Option (machine f fallback).Cfg := configuration.bind (machine f fallback).step

theorem transfer_steps (f : α → β) (fallback : β) (input : List α) (output : List β)
    (state : Option β) :
    (next f fallback)^[input.length + 1] (some (running f fallback input output state)) =
      some (halted f fallback (input.reverse.map f ++ output)) := by
  induction input generalizing output state with
  | nil =>
    simpa only [List.length_nil, Nat.zero_add, Function.iterate_one, next,
      Option.bind_some, List.reverse_nil, List.map_nil, List.nil_append]
      using step_empty f fallback output state
  | cons head input ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    change (next f fallback)^[input.length + 1]
      ((machine f fallback).step (running f fallback (head :: input) output state)) = _
    rw [step_cons, ih]
    simp only [List.reverse_cons, List.map_append, List.map_singleton,
      List.append_assoc, List.singleton_append]

theorem initList_eq (f : α → β) (fallback : β) (input : List α) :
    initList (machine f fallback) input = running f fallback input [] none := by
  unfold initList running
  congr 1
  funext side
  cases side <;> rfl

theorem haltList_eq (f : α → β) (fallback : β) (output : List β) :
    haltList (machine f fallback) output = halted f fallback output := by
  unfold haltList halted
  congr 1
  funext side
  cases side <;> rfl

theorem transfer_init_steps (f : α → β) (fallback : β) (input : List α) :
    (next f fallback)^[input.length + 1] (some (initList (machine f fallback) input)) =
      some (haltList (machine f fallback) (input.reverse.map f)) := by
  erw [initList_eq (α := α) (β := β) f fallback input,
    haltList_eq (α := α) (β := β) f fallback (input.reverse.map f)]
  simpa only [List.append_nil] using transfer_steps f fallback input [] none

def outputsInTime (f : α → β) (fallback : β) (input : List α) :
    TM2OutputsInTime (machine f fallback) input (some (input.reverse.map f))
      (input.length + 1) where
  steps := input.length + 1
  evals_in_steps := transfer_init_steps f fallback input
  steps_le_m := Nat.le_refl _

@[simp] theorem outputsInTime_steps (f : α → β) (fallback : β) (input : List α) :
    (outputsInTime f fallback input).steps = input.length + 1 := rfl

variable {K Λ σ : Type} {Γ : K → Type} [DecidableEq K]

def exitAt (dst : K) (exit : Option Λ) : TM2.Stmt Γ Λ (σ × Option (Γ dst)) :=
  match exit with
  | none => .halt
  | some label => .goto fun _ => label

def loopAt (src dst : K) (f : Γ src → Γ dst) (fallback : Γ dst)
    (loopLabel : Λ) (exit : Option Λ) : TM2.Stmt Γ Λ (σ × Option (Γ dst)) :=
  .pop src (fun state head => (state.1, head.map f))
    (.branch (fun state => state.2.isSome)
      (.push dst (fun state => state.2.getD fallback) (.goto fun _ => loopLabel))
      (exitAt dst exit))

def tapesAt (src dst : K) (base : (k : K) → List (Γ k))
    (input : List (Γ src)) (output : List (Γ dst)) : (k : K) → List (Γ k) :=
  Function.update (Function.update base src input) dst output

@[simp] theorem tapesAt_src (src dst : K) (distinct : src ≠ dst)
    (base : (k : K) → List (Γ k)) (input : List (Γ src)) (output : List (Γ dst)) :
    tapesAt src dst base input output src = input := by
  simp [tapesAt, distinct]

@[simp] theorem tapesAt_dst (src dst : K)
    (base : (k : K) → List (Γ k)) (input : List (Γ src)) (output : List (Γ dst)) :
    tapesAt src dst base input output dst = output := by
  simp [tapesAt]

@[simp] theorem tapesAt_self (src dst : K) (base : (k : K) → List (Γ k)) :
    tapesAt src dst base (base src) (base dst) = base := by
  simp [tapesAt]

end BinPackingGames.Reduction.MachineTransfer

end OAI

end

-- OAI.Computability.VPVNP.RAMExecution
section

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

/-- A width-`w` RAM word, represented by a natural number strictly below `2^w`. -/
abbrev Word (w : ℕ) := Fin (2 ^ w)
/-- External RAM storing a width-`w` word at each natural-number address. -/
abbrev Memory (w : ℕ) := ℕ → Word w

/-- A small step in a call. `finish none` accepts and `finish (some s)`
returns the persistent state for the next call. -/
inductive CallAction (w : ℕ) (C : Type*)
  | localStep (next : C)
  | branch (next : Bool → C)
  | read (address : Word w) (next : Word w → C)
  | write (address value : Word w) (next : C)
  | finish (result : Option (Word w))
  | reject

/-- A burst-RAM call program with a private configuration type, an initializer from the
persistent word and a one-step instruction function. -/
structure Program (w : ℕ) (C : Type*) where
  /-- Private state is recreated from the persistent word on every call. -/
  start : Word w → C
  /-- Select the next call action from the current private configuration. -/
  step : C → CallAction w C

/-- A recorded private tick, binary branch choice, external read or external write. Both kinds
of probe carry the address and word value. -/
inductive Event (w : ℕ)
  | tick
  | choice (bit : Bool)
  | read (address value : Word w)
  | write (address value : Word w)
  deriving DecidableEq

/-- A single call's ordered event trace and its optional persistent word for the next call. -/
structure Report (w : ℕ) where
  /-- Chronological sequence of private ticks, branch choices and external probes during the
  call. -/
  events : List (Event w)
  /-- Persistent word returned to start another call, or `none` when the machine accepts and
  stops. -/
  result : Option (Word w)
  deriving DecidableEq

variable {w : ℕ} {C : Type*}

/-- Add an earlier event to the front of a call report. -/
def Report.prepend (e : Event w) (r : Report w) : Report w := ⟨e :: r.events, r.result⟩

/-- Set the addressed external word to the supplied value and preserve all other addresses. -/
def writeMemory (m : Memory w) (a v : Word w) : Memory w :=
  fun i => if i = a.val then v else m i

/-- Native execution. Unused choice bits, a rejecting halt, and exhausted
instruction fuel all reject. The exact-use convention gives a unique encoding
of each branch path. -/
def execute (P : Program w C) : ℕ → C → Memory w → List Bool → Option (Report w)
  | 0, _, _, _ => none
  | f + 1, c, m, bits =>
    match P.step c with
    | .localStep c' => (execute P f c' m bits).map (Report.prepend .tick)
    | .branch next =>
      match bits with
      | [] => none
      | b :: bs => (execute P f (next b) m bs).map (Report.prepend (.choice b))
    | .read a next =>
      (execute P f (next (m a.val)) m bits).map (Report.prepend (.read a (m a.val)))
    | .write a v c' =>
      (execute P f c' (writeMemory m a v) bits).map (Report.prepend (.write a v))
    | .finish r => if bits = [] then some ⟨[], r⟩ else none
    | .reject => none

end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMProgram
section

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM.PrivateRAM

open VPVNP.BurstRAM

/-- Arithmetic uses reduction modulo the word modulus. Division and remainder
use Lean's natural-number conventions on a zero divisor. Shifts by at least
the word width have value zero. -/
inductive BinaryOp where
  | add | sub | mul | div | mod | bitAnd | bitOr | bitXor | shiftLeft | shiftRight
  deriving DecidableEq

variable {w p r k : ℕ}

/-- Evaluate a binary arithmetic or bitwise opcode on width-w words. Arithmetic results are
word-sized, and a shift by at least the word width yields zero. -/
def BinaryOp.eval : BinaryOp → Word w → Word w → Word w
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .div, x, y => Fin.ofNat _ (x.val / y.val)
  | .mod, x, y => Fin.ofNat _ (x.val % y.val)
  | .bitAnd, x, y => Fin.ofNat _ (x.val &&& y.val)
  | .bitOr, x, y => Fin.ofNat _ (x.val ||| y.val)
  | .bitXor, x, y => Fin.ofNat _ (x.val ^^^ y.val)
  | .shiftLeft, x, y => if y.val < w then Fin.ofNat _ (x.val <<< y.val) else 0
  | .shiftRight, x, y => if y.val < w then Fin.ofNat _ (x.val >>> y.val) else 0

/-- Each instruction has constant arity. The conditional tests and branch
choices designate two program counters; every other continuing instruction
designates one. -/
inductive Instr (w p r k : ℕ) where
  | constant (dst : Fin r) (value : Word w) (next : Fin p)
  | publicWord (dst : Fin r) (index : Fin k) (next : Fin p)
  | stateWord (dst : Fin r) (next : Fin p)
  | copy (dst src : Fin r) (next : Fin p)
  | binary (op : BinaryOp) (dst lhs rhs : Fin r) (next : Fin p)
  | loadPrivate (dst addr : Fin r) (next : Fin p)
  | storePrivate (addr src : Fin r) (next : Fin p)
  | jumpEq (lhs rhs : Fin r) (yes no : Fin p)
  | jumpLt (lhs rhs : Fin r) (yes no : Fin p)
  | choose (yes no : Fin p)
  | readExternal (dst addr : Fin r) (next : Fin p)
  | writeExternal (addr src : Fin r) (next : Fin p)
  | returnState (src : Fin r)
  | accept
  | reject
  deriving DecidableEq

/-- Private RAM state within one call, consisting of its program counter, persistent input
word, registers, and addressable private memory. -/
structure Config (w p r : ℕ) where
  /-- Program counter used to fetch the next instruction. -/
  pc : Fin p
  /-- Incoming persistent state word available to state-word loads during the call. -/
  persistent : Word w
  /-- Private word stored in each of the call’s registers. -/
  reg : Fin r → Word w
  /-- Private word memory indexed by a word address and initialized to zero at call entry. -/
  privateMem : Word w → Word w

/-- Write a value to the destination register and advance to the given program counter. -/
def Config.put (c : Config w p r) (next : Fin p) (dst : Fin r) (v : Word w) : Config w p r :=
  { c with pc := next, reg := Function.update c.reg dst v }

/-- Write a word at a private-memory address and advance to the given program counter. -/
def Config.store (c : Config w p r) (next : Fin p) (addr v : Word w) : Config w p r :=
  { c with pc := next, privateMem := Function.update c.privateMem addr v }

/-- Interpret one instruction as a local step, binary choice, external memory probe, return of
a persistent word, accepting halt, or rejection. -/
def Instr.run (i : Instr w p r k) (pub : Fin k → Word w) (c : Config w p r) :
    CallAction w (Config w p r) :=
  match i with
  | .constant dst v next => .localStep (c.put next dst v)
  | .publicWord dst j next => .localStep (c.put next dst (pub j))
  | .stateWord dst next => .localStep (c.put next dst c.persistent)
  | .copy dst src next => .localStep (c.put next dst (c.reg src))
  | .binary op dst x y next => .localStep (c.put next dst (op.eval (c.reg x) (c.reg y)))
  | .loadPrivate dst addr next => .localStep (c.put next dst (c.privateMem (c.reg addr)))
  | .storePrivate addr src next => .localStep (c.store next (c.reg addr) (c.reg src))
  | .jumpEq x y yes no => .localStep {c with pc := if c.reg x = c.reg y then yes else no}
  | .jumpLt x y yes no => .localStep {c with pc := if c.reg x < c.reg y then yes else no}
  | .choose yes no => .branch fun b => {c with pc := if b then yes else no}
  | .readExternal dst addr next => .read (c.reg addr) fun v => c.put next dst v
  | .writeExternal addr src next => .write (c.reg addr) (c.reg src) {c with pc := next}
  | .returnState src => .finish (some (c.reg src))
  | .accept => .finish none
  | .reject => .reject

@[simp] theorem Config.put_same (c : Config w p r) (next : Fin p) (dst : Fin r) (v : Word w) :
    (c.put next dst v).reg dst = v := by simp [Config.put]

@[simp] theorem Config.store_same (c : Config w p r) (next : Fin p) (a v : Word w) :
    (c.store next a v).privateMem a = v := by simp [Config.store]

end BurstRAM.PrivateRAM

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMPrivateLog
section

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

variable {w : ℕ} {C D : Type*}

/-- Change only the private continuations of an instruction, including both
binary continuations and every possible read answer. -/
def CallAction.mapState (f : C → D) : CallAction w C → CallAction w D
  | .localStep c => .localStep (f c)
  | .branch g => .branch (fun b => f (g b))
  | .read a g => .read a (fun v => f (g v))
  | .write a v c => .write a v (f c)
  | .finish r => .finish r
  | .reject => .reject

namespace PrivateRAM

variable {p r k : ℕ}

/-- A newest-first list of private address-value writes. Looking up the first matching address
recovers its latest word. -/
abbrev WriteLog (w : ℕ) := List (Word w × Word w)

/-- A scan returns the newest value and a charge for testing the list, reading
the address, comparing it, and either advancing or copying the value. -/
def WriteLog.scan : WriteLog w → Word w → Word w × ℕ
  | [], _ => (0, 1)
  | (key, v) :: rest, a =>
    if a = key then (v, 4)
    else let t := scan rest a; (t.1, 4 + t.2)

/-- The total memory function represented by the log. -/
def WriteLog.memory (log : WriteLog w) (a : Word w) : Word w := (WriteLog.scan log a).1

@[simp] theorem WriteLog.memory_nil : WriteLog.memory ([] : WriteLog w) = fun _ => 0 := rfl

/-- Private RAM configuration with its program counter, persistent word, registers and a
newest-first log of writes. -/
structure LogConfig (w p r : ℕ) where
  /-- Instruction address currently selected in the private machine's finite program table. -/
  pc : Fin p
  /-- Persistent word carried in the current private call configuration. -/
  persistent : Word w
  /-- Current contents of the private word registers. -/
  reg : Fin r → Word w
  /-- Newest-first list of private stores since the beginning of the call. -/
  writes : WriteLog w

/-- Interpret a logged configuration as an ordinary RAM configuration by evaluating its write
log as a private memory. -/
def LogConfig.denote (l : LogConfig w p r) : Config w p r :=
  ⟨l.pc, l.persistent, l.reg, WriteLog.memory l.writes⟩

/-- A store extends the log once. Every other opcode retains the current log. -/
def Instr.nextLog (i : Instr w p r k) (l : LogConfig w p r) : WriteLog w :=
  match i with
  | .storePrivate addr src _ => (l.reg addr, l.reg src) :: l.writes
  | _ => l.writes

/-- Use the instruction's register and control updates unchanged. In the
input configuration the private read operation is the linear scan, and in
every continuing output the writes are kept as a list. -/
def Instr.runLogged (i : Instr w p r k) (pub : Fin k → Word w) (l : LogConfig w p r) :
    CallAction w (LogConfig w p r) :=
  (i.run pub l.denote).mapState fun c => ⟨c.pc, c.persistent, c.reg, i.nextLog l⟩

end PrivateRAM
end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMUniform
section

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM.PrivateRAM

variable {p r k v w : ℕ}

/-- Resize just the immediate constants of an instruction. No opcode, register,
public-data location, jump target, or branch order is changed. -/
def Instr.resize (w : ℕ) : Instr v p r k → Instr w p r k
  | .constant dst value next => .constant dst (Fin.ofNat _ value.val) next
  | .publicWord dst i next => .publicWord dst i next
  | .stateWord dst next => .stateWord dst next
  | .copy dst src next => .copy dst src next
  | .binary op dst x y next => .binary op dst x y next
  | .loadPrivate dst a next => .loadPrivate dst a next
  | .storePrivate a src next => .storePrivate a src next
  | .jumpEq x y yes no => .jumpEq x y yes no
  | .jumpLt x y yes no => .jumpLt x y yes no
  | .choose yes no => .choose yes no
  | .readExternal dst a next => .readExternal dst a next
  | .writeExternal a src next => .writeExternal a src next
  | .returnState src => .returnState src
  | .accept => .accept
  | .reject => .reject

/-- The finite, length-independent part of a call program. -/
structure Template (p r k : ℕ) where
  /-- Bit width in which the fixed instruction table stores its literal constants. -/
  literalWidth : ℕ
  /-- First instruction address of this table, shared by all word-width instantiations. -/
  entry : Fin p
  /-- Instruction stored at each bounded program counter, with constants encoded at the
  template's literal width. -/
  code : Fin p → Instr literalWidth p r k

end BurstRAM.PrivateRAM

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMMemory
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMMemory

/-- Memory transcript operation, distinguished as a header initialization, an external read or
an external write. -/
inductive Kind where
  | init | read | write
  deriving DecidableEq

/-- Nonempty five-word records. Padding is represented by `none`. -/
structure Record (Word : Type*) where
  /-- Operation that produced this record, used to give header initialization priority over
  later probes. -/
  kind : Kind
  /-- External address to which this initialization or probe refers. -/
  address : ℕ
  /-- Word installed by an initialization or write, or the value claimed by a read. -/
  value : Word
  /-- Cumulative cost at the start of the issuing call. Initialization records use their own
  address in this timestamp field. -/
  startCost : ℕ
  /-- Probe index within its issuing call, used with the start cost to order probes
  chronologically. -/
  ordinal : ℕ
  deriving DecidableEq

variable {Word : Type*}

variable [Zero Word]

end RAMMemory

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMWordBounds
section

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMMemory

variable {w : ℕ}

/-- All three natural-valued fields of an occupied record fit in words. -/
def RecordFitsWord (r : Record (Word w)) : Prop :=
  r.address < 2 ^ w ∧ r.startCost < 2 ^ w ∧ r.ordinal < 2 ^ w

end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSerialization
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSerialization

open BurstRAM RAMMemory

/-- Least significant bit first. -/
def wordBits (w : ℕ) : Word w ≃ (Fin w → Bool) :=
  finFunctionFinEquiv.symm.trans ((Equiv.refl _).arrowCongr finTwoEquiv)

/-- Concatenate `k` fixed-width words in their given order. -/
def arrayBits (k w : ℕ) : (Fin k → Word w) ≃ (Fin (k * w) → Bool) :=
  (((Equiv.refl _).arrowCongr (wordBits w)).trans (Equiv.curry _ _ _).symm).trans
    (finProdFinEquiv.arrowCongr (Equiv.refl _))

variable {w k : ℕ}

/-- Natural-valued records from the trace, with their word range enforced
for all three counter/address fields. -/
structure WordRecord (w : ℕ) where
  /-- Whether this serialized record describes initialization, an external read, or an external
  write. -/
  kind : Kind
  /-- External word address of the recorded initialization or probe. -/
  address : Word w
  /-- Word initialized, returned by a read, or supplied to a write. -/
  value : Word w
  /-- Word-sized start-cost field used with the ordinal to order probes from the same address. -/
  startCost : Word w
  /-- Word-sized ordinal giving a probe’s position among the external accesses in its call. -/
  ordinal : Word w
  deriving DecidableEq

/-- Widen the address, start cost, and ordinal to natural numbers to obtain the memory record
used by the ordering and read checks. -/
def WordRecord.record (r : WordRecord w) : Record (Word w) :=
  ⟨r.kind, r.address.val, r.value, r.startCost.val, r.ordinal.val⟩

/-- Convert a memory record to word fields using bounds on its address, start cost, and
ordinal. -/
def WordRecord.ofRecord (r : Record (Word w))
    (h : RecordFitsWord r) : WordRecord w :=
  ⟨r.kind, ⟨r.address, h.1⟩, r.value, ⟨r.startCost, h.2.1⟩, ⟨r.ordinal, h.2.2⟩⟩

@[simp] theorem WordRecord.ofRecord_record (r : Record (Word w)) (h) :
    (WordRecord.ofRecord r h).record = r := rfl

variable {α : Type*}

/-- Narrow a padded slot once its three natural-valued fields have been
checked against the word width. -/
def narrowSlot (r : Option (Record (Word w))) (h : ∀ t ∈ r, RecordFitsWord t) :
    Option (WordRecord w) :=
  match r with
  | none => none
  | some t => some (WordRecord.ofRecord t (h t rfl))

@[simp] theorem widen_narrowSlot (r : Option (Record (Word w))) (h) :
    (narrowSlot r h).map WordRecord.record = r := by cases r <;> rfl

variable {cap : ℕ}

end RAMSerialization

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMWordBits
section

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

variable {w : ℕ}

/-- The `w` consecutive bits of a word, in increasing order of significance. -/
def wordBits (a : Word w) : List Bool := List.ofFn (RAMSerialization.wordBits w a)

@[simp] theorem length_wordBits (a : Word w) : (wordBits a).length = w :=
  List.length_ofFn

end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeWord
section

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord

/-- Unsigned value of a little-endian list of bits, with the empty list representing zero. -/
def value : List Bool → ℕ
  | [] => 0
  | b :: xs => b.toNat + 2 * value xs

theorem value_lt (xs : List Bool) : value xs < 2 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    cases b <;> simp only [value, Bool.toNat_true, Bool.toNat_false, List.length_cons, pow_succ] <;> omega

end TapeWord

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSortLayers
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

variable {α : Type*}

/-- Read an aligned block of `2^k` records from the global array. -/
def block (k site : ℕ) (x : ℕ → α) : Wires k α := fun i ↦ x (site * 2 ^ k + i)

theorem leftBase (k site : ℕ) : (2 * site) * 2 ^ k = site * 2 ^ (k + 1) := by
  rw [Nat.pow_succ]
  ac_rfl

theorem rightBase (k site : ℕ) :
    (2 * site + 1) * 2 ^ k = site * 2 ^ (k + 1) + 2 ^ k := by
  rw [Nat.add_mul, Nat.one_mul, leftBase]

@[simp] theorem lo_block (k site : ℕ) (x : ℕ → α) :
    lo (block (k + 1) site x) = block k (2 * site) x := by
  funext i
  simp [lo, block, leftBase]

@[simp] theorem hi_block (k site : ℕ) (x : ℕ → α) :
    hi (block (k + 1) site x) = block k (2 * site + 1) x := by
  funext i
  simp only [hi, block, rightBase]
  congr 1
  omega

variable [LinearOrder α]

/-- Even-numbered blocks in phase `a` are ascending. -/
def phaseDirection (a i : ℕ) : Bool := decide ((i / 2 ^ a) % 2 = 0)

@[simp] theorem phaseDirection_block (a site : ℕ) {i : ℕ} (hi : i < 2 ^ a) :
    phaseDirection a (site * 2 ^ a + i) = decide (site % 2 = 0) := by
  simp [phaseDirection, Nat.mul_comm site, Nat.mul_add_div (Nat.two_pow_pos a), Nat.div_eq_of_lt hi]

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.MacaulayRows
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

open MvPolynomial

variable {K : Type*} {t : ℕ} {ι : Type*}

/-- Multi-indices of total degree at most `D` in the original `t` variables. -/
def BoundedMonomial (t D : ℕ) := {a : Fin t →₀ ℕ // a.sum (fun _ e ↦ e) ≤ D}

/-- The exponent of each variable is at most the total degree bound. -/
def BoundedMonomial.encode {t D : ℕ} (a : BoundedMonomial t D) (i : Fin t) : Fin (D + 1) :=
  ⟨a.val i, Nat.lt_succ_of_le (le_trans (by
    by_cases hi : a.val i = 0
    · exact hi ▸ Nat.zero_le _
    · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)) a.prop)⟩

theorem BoundedMonomial.encode_injective {t D : ℕ} :
    Function.Injective (BoundedMonomial.encode (t := t) (D := D)) := by
  intro a b hab
  exact Subtype.ext <| Finsupp.ext fun i ↦ congrArg Fin.val (congrFun hab i)

instance (t D : ℕ) : Finite (BoundedMonomial t D) :=
  Finite.of_injective _ BoundedMonomial.encode_injective

noncomputable instance (t D : ℕ) : Fintype (BoundedMonomial t D) := Fintype.ofFinite _

section

variable [CommSemiring K]

/-- Coefficient row in the ordered matrix columns through degree `D`. -/
noncomputable def coefficientRow (D : ℕ) :
    MvPolynomial (Fin t) K →ₗ[K] (BoundedMonomial t D → K) :=
  LinearMap.pi fun a ↦ lcoeff K a.val

/-- The row indexed by `(i, a)` is the coefficient vector of `X^a Fᵢ`. -/
noncomputable def macaulayMatrix (F : ι → MvPolynomial (Fin t) K) (L D : ℕ) :
    Matrix (ι × BoundedMonomial t L) (BoundedMonomial t D) K :=
  fun (i, a) ↦ coefficientRow D (monomial a.val 1 * F i)

noncomputable def polynomialRows (F : ι → MvPolynomial (Fin t) K) (L : ℕ) :
    Submodule K (MvPolynomial (Fin t) K) :=
  Submodule.span K (Set.range (fun p : ι × BoundedMonomial t L ↦ monomial p.2.val 1 * F p.1))

end

variable [Field K]

end RadicalCertificate

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.MacaulayRelations
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

open MvPolynomial

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

variable {t : ℕ} {ι : Type*} [Fintype ι]

/-- A uniform weak Nullstellensatz certificate bound for systems of degree at most
`D` in `n` variables. The extra equation in the Rabinowitsch system has index `none`. -/
def WeakCertificateBound (E I : Type*) [Field E] [Fintype I] (n D H : ℕ) : Prop :=
  ∀ G : I → MvPolynomial (Fin n) E, (∀ i, (G i).totalDegree ≤ D) →
    (¬∃ x : Fin n → E, ∀ i, eval x (G i) = 0) →
    ∃ A : I → MvPolynomial (Fin n) E, (∀ i, (A i).totalDegree ≤ H) ∧ ∑ i, A i * G i = 1

end RadicalCertificate

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ParseGrammar
section

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

/-- Scalar labels on all terminals and ordered binary productions through degree `n`. -/
structure ParseGrammar (R V H : Type*) (n : ℕ) where
  /-- The scalar weight for emitting terminal variable `v` from state `h` in degree one. -/
  terminal : H → V → R
  /-- The scalar weight for a binary production at layer `d`, given its parent state, split and
  ordered child states. -/
  binary : (d : Fin n) → H → Fin d.val → H → H → R

namespace ParseGrammar

variable {R V H : Type*} {n : ℕ}

/-- Layer of the left child at split `b`. Its degree is `b.val + 1`. -/
def leftDegree (d : Fin n) (b : Fin d.val) : Fin n :=
  ⟨b.val, b.isLt.trans d.isLt⟩

/-- Layer of the right child. Its degree is the remaining `d.val - b.val`. -/
def rightDegree (d : Fin n) (b : Fin d.val) : Fin n :=
  ⟨d.val - 1 - b.val, by have := b.isLt; have := d.isLt; omega⟩

theorem leftDegree_lt (d : Fin n) (b : Fin d.val) : (leftDegree d b).val < d.val :=
  b.isLt

theorem rightDegree_lt (d : Fin n) (b : Fin d.val) : (rightDegree d b).val < d.val := by
  change d.val - 1 - b.val < d.val
  have := b.isLt
  omega

variable [Fintype V] [Fintype H] [CommSemiring R]

/-- Evaluate a grammar state as a formal polynomial by multiplying the two ordered
children of each binary production and summing over all productions. -/
noncomputable def eval (G : ParseGrammar R V H n) (d : Fin n) (h : H) : MvPolynomial V R :=
  if d.val = 0 then ∑ v, C (G.terminal h v) * X v
  else ∑ b, ∑ i, ∑ j,
    C (G.binary d h b i j) * G.eval (leftDegree d b) i * G.eval (rightDegree d b) j
termination_by d.val
decreasing_by
  all_goals first | exact leftDegree_lt _ _ | exact rightDegree_lt _ _

variable (G : ParseGrammar R V H n)

/-- Multiply the terminal and internal scalar labels occurring in this ordered parse. -/
def weight (G : ParseGrammar R V H n) (d : Fin n) (h : H) (p : OrderedParse V H d.val) : R :=
  match d, p with
  | ⟨0, _⟩, .leaf v => G.terminal h v
  | ⟨k + 1, hk⟩, .node b i j l r =>
    G.binary ⟨k + 1, hk⟩ h b i j *
      G.weight (leftDegree ⟨k + 1, hk⟩ b) i l *
      G.weight (rightDegree ⟨k + 1, hk⟩ b) j r
termination_by d.val
decreasing_by
  all_goals first | exact leftDegree_lt _ _ | exact rightDegree_lt _ _

omit [Fintype V] [Fintype H] in
@[simp] theorem weight_leaf (hn : 0 < n) (h : H) (v : V) :
    G.weight ⟨0, hn⟩ h (.leaf v) = G.terminal h v := by
  rw [weight]

omit [Fintype V] [Fintype H] in
@[simp] theorem weight_node {k : ℕ} (hk : k + 1 < n) (h : H) (b : Fin (k + 1))
    (i j : H) (l : OrderedParse V H b.val) (r : OrderedParse V H (k - b.val)) :
    G.weight ⟨k + 1, hk⟩ h (.node b i j l r) =
      G.binary ⟨k + 1, hk⟩ h b i j *
      G.weight (leftDegree ⟨k + 1, hk⟩ b) i l *
      G.weight (rightDegree ⟨k + 1, hk⟩ b) j r := by
  rw [weight]

end ParseGrammar

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamScales
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamScales

open Filter

/-- Logical tick limit in Lemma 7.1, rounded after multiplying by the team size. -/
noncomputable def ticks (ξ : ℝ) (r n : ℕ) : ℕ := ⌊(r : ℝ) * (n : ℝ) ^ (1 - ξ / 2)⌋₊

end TeamScales

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalAdvice
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter

/-- Stretched-exponential integer bound used for both the candidate size
and the much larger number of processors. -/
noncomputable def stretch (a : ℝ) (n : ℕ) : ℕ := ⌊(2 : ℝ) ^ ((n : ℝ) ^ a)⌋₊

/-- Size parameter for the chart, finite field and residue algorithm. -/
noncomputable def adviceScale (σ ρ : ℝ) (n : ℕ) : ℕ :=
  stretch σ n + n + Nat.clog 2 (stretch ρ n + 1)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTranscript
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTranscript

open Filter VPVNP

/-- Memory action specified by a path at one instruction. Ordinary instructions can
omit the probe, read its address, or write a new value. A subroutine reads a burst. -/
inductive Action (Word : Type*) where
  | ordinary (probe : Option (ℕ × Option Word))
  | burst (start length : ℕ)

variable {Word A : Type*}

end TeamTranscript

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamRAM
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamRAM

open VPVNP
open VPVNP.BurstRAM (Word Memory)

variable {w : ℕ} {S : Type*}

/-- The integer contribution returned by a subroutine or ordinary sign instruction. -/
inductive Sign where
  | plus | minus | zero
  deriving DecidableEq

/-- A decoded instruction at the current register state. Arithmetic, comparisons and
shifts give a local transition or rejection. An out-of-range burst rejects. Only the
sign is returned from its private run, indexed by the exact binary choices it consumes. -/
inductive Instr (w : ℕ) (S : Type*) where
  | accept | reject
  | localStep (next : S) (sign : Sign)
  | choose (next : Bool → S)
  | load (address : Word w) (next : Word w → S)
  | store (address value : Word w) (next : S)
  | call (address : Word w) (length : ℕ) (run : List (Word w) → List Bool → Option Sign) (next : S)

/-- Persistent external memory operations visible to the distributed validators. -/
def Instr.action : Instr w S → Option (TeamTranscript.Action (Word w))
  | .accept | .reject => none
  | .localStep .. | .choose .. => some (.ordinary none)
  | .load a _ => some (.ordinary (some (a.val, none)))
  | .store a v _ => some (.ordinary (some (a.val, some v)))
  | .call a q _ _ => if a.val + q ≤ 2 ^ w then some (.burst a.val q) else none

/-- Local state and path weight after the claimed probe values and private choices.
Unused choices at deterministic instructions are rejected. A store's previous
word contributes only to its memory record. -/
def Instr.advance : Instr w S → List Bool → List (Word w) → Option (S × Sign)
  | .localStep next sign, [], [] => some (next, sign)
  | .choose next, [b], [] => some (next b, .plus)
  | .load _ next, [], [v] => some (next v, .plus)
  | .store _ _ next, [], [_] => some (next, .plus)
  | .call _ q run next, bits, vs => if vs.length = q then (run vs bits).map (next, ·) else none
  | _, _, _ => none

/-- Old words at the accessed addresses, before executing the instruction. -/
def previous (m : Memory w) : TeamTranscript.Action (Word w) → List (Word w)
  | .ordinary none => []
  | .ordinary (some (a, _)) => [m a]
  | .burst a q => List.ofFn (fun i : Fin q => m (a + i.val))

/-- Only a store changes persistent memory. Consecutive subroutine reads are private input. -/
def afterAction (m : Memory w) : TeamTranscript.Action (Word w) → Memory w
  | .ordinary (some (a, some v)) => Function.update m a v
  | _ => m

/-- A path step retains its branch identity even if another choice yields the same state. -/
structure Event (w : ℕ) where
  /-- External action fetched before the read. -/
  action : TeamTranscript.Action (Word w)
  /-- Claimed previous words, in address order for a burst. -/
  old : List (Word w)
  /-- Exact binary choices consumed by this instruction or its private routine. -/
  choices : List Bool
  /-- Local signed contribution. -/
  sign : Sign

/-- Native execution on the true external memory. The choice tape has one block per
executed instruction, including empty blocks for deterministic transitions. -/
def execute (P : S → Instr w S) : S → Memory w → List (List Bool) → Option (List (Event w))
  | s, _, [] => match P s with | .accept => some [] | _ => none
  | s, m, bits :: rest =>
    match (P s).action with
    | none => none
    | some act =>
      match (P s).advance bits (previous m act) with
      | none => none
      | some (next, sign) => (execute P next (afterAction m act) rest).map fun tail =>
        ⟨act, previous m act, bits, sign⟩ :: tail

/-- Local instruction execution can use guessed words. The fetched action still depends
on the state reached by every preceding branch, read and register update. -/
def Local (P : S → Instr w S) : S → List (Event w) → Prop
  | s, [] => P s = .accept
  | s, e :: es => (P s).action = some e.action ∧
    ∃ next, (P s).advance e.choices e.old = some (next, e.sign) ∧ Local P next es

/-- The previous-word claims agree with chronological shared-memory execution. -/
def Correct (m : Memory w) : List (Event w) → Prop
  | [] => True
  | e :: es => e.old = previous m e.action ∧ Correct (afterAction m e.action) es

/-- Native accepting paths give locally valid transitions, true old words, and exactly
the original choice tape (including the private choices at each call). -/
theorem execute_spec {P : S → Instr w S} {s : S} {m : Memory w} {bits : List (List Bool)}
    {es : List (Event w)} (h : execute P s m bits = some es) :
    Local P s es ∧ Correct m es ∧ es.map Event.choices = bits := by
  induction bits generalizing s m es with
  | nil =>
    cases hp : P s <;> simp [execute, hp] at h
    subst es
    exact ⟨hp, trivial, rfl⟩
  | cons b bs ih =>
    cases ha : (P s).action with
    | none => simp [execute, ha] at h
    | some act =>
      cases hn : (P s).advance b (previous m act) with
      | none => simp [execute, ha, hn] at h
      | some step =>
        obtain ⟨next, sign⟩ := step
        cases ht : execute P next (afterAction m act) bs with
        | none => simp [execute, ha, hn, ht] at h
        | some tail =>
          simp [execute, ha, hn, ht] at h
          subst es
          obtain ⟨hl, hc, hb⟩ := ih ht
          exact ⟨⟨ha, next, hn, hl⟩, ⟨rfl, hc⟩, congrArg (b :: ·) hb⟩

end TeamRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.LinearNormalizationLine
section

namespace OAI
namespace Computability
namespace VPVNP

namespace LinearNormalization

variable {I E A : Type*} [CommSemiring E] [CommSemiring A] [Algebra E A]

/-- Restriction to the affine line through `h` with direction `v`. -/
noncomputable def line (p : MvPolynomial I E) (h : I → A) (v : I → E) : Polynomial A :=
  MvPolynomial.aeval (fun i => Polynomial.C (h i) + Polynomial.C (algebraMap E A (v i)) * Polynomial.X) p

end LinearNormalization

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.QuantumFactoring.Basic
section

namespace OAI

namespace ExactQuantumFactoring

open scoped BigOperators

abbrev Basis (q : ℕ) := Fin q → Bool

end ExactQuantumFactoring

end OAI

end

-- OAI.Computability.QuantumFactoring.BooleanProgram
section

namespace OAI

section

namespace ExactQuantumFactoring
open scoped BigOperators

/-- A Boolean node is implemented by at most two of the named fixed gates.
The target is excluded from the sources, but repeated sources are permitted.
Its action toggles the target, so the semantics are reversible on all states. -/
inductive BooleanOp (q : ℕ) (t : Fin q) where
  | constant (b : Bool)
  | copy (a : Fin q) (ha : a ≠ t)
  | neg (a : Fin q) (ha : a ≠ t)
  | conj (a b : Fin q) (ha : a ≠ t) (hb : b ≠ t)

namespace BooleanOp

end BooleanOp

/-- The classical network explicitly retains all values already computed.
In a fresh-output DAG each node's target is a previously zero ancilla. -/
abbrev BooleanProgram (q : ℕ) := List ((t : Fin q) × BooleanOp q t)

end ExactQuantumFactoring

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BooleanNetwork
section

namespace OAI

section

namespace ExactQuantumFactoring

/-- A bounded-fan-in Boolean node, with no hidden arithmetic operation. -/
inductive BoolNode (n : ℕ) where
  | constant (b : Bool)
  | copy (i : Fin n)
  | neg (i : Fin n)
  | conj (i j : Fin n)

namespace BoolNode

def eval {n : ℕ} : BoolNode n → (Fin n → Bool) → Bool
  | .constant b, _ => b
  | .copy i, x => x i
  | .neg i, x => !x i
  | .conj i j, x => x i && x j

def map {n m : ℕ} (f : Fin n → Fin m) : BoolNode n → BoolNode m
  | .constant b => .constant b
  | .copy i => .copy (f i)
  | .neg i => .neg (f i)
  | .conj i j => .conj (f i) (f j)

lemma eval_map {n m : ℕ} (f : Fin n → Fin m) (o : BoolNode n) (x : Fin m → Bool) :
    (o.map f).eval x = o.eval (x ∘ f) := by cases o <;> rfl

/-- The new wire is distinct from every preexisting wire. -/
def compileOp {n q : ℕ} (h : n + 1 ≤ q) (o : BoolNode n) :
    BooleanOp q ⟨n, by omega⟩ :=
  match o with
  | .constant b => .constant b
  | .copy i => .copy (i.castLE (by omega)) (by intro he; have hh := congrArg Fin.val he; simp only [Fin.val_castLE] at hh; omega)
  | .neg i => .neg (i.castLE (by omega)) (by intro he; have hh := congrArg Fin.val he; simp only [Fin.val_castLE] at hh; omega)
  | .conj i j => .conj (i.castLE (by omega)) (j.castLE (by omega))
      (by intro he; have hh := congrArg Fin.val he; simp only [Fin.val_castLE] at hh; omega)
      (by intro he; have hh := congrArg Fin.val he; simp only [Fin.val_castLE] at hh; omega)

end BoolNode

/-- Straight-line Boolean computation retaining its whole trace. Width increases
by exactly one per node, so there is no truth-table synthesis overhead. -/
inductive BoolNet (n : ℕ) : ℕ → Type
  | input : BoolNet n n
  | add {k : ℕ} (p : BoolNet n k) (o : BoolNode k) : BoolNet n (k+1)

namespace BoolNet

def count {n k : ℕ} : BoolNet n k → ℕ
  | .input => 0
  | .add p _ => p.count + 1

lemma width_eq {n k : ℕ} (p : BoolNet n k) : k = n + p.count := by
  induction p with
  | input => simp [count]
  | add p o ih => simp only [count]; omega

lemma input_le {n k : ℕ} (p : BoolNet n k) : n ≤ k := by rw [p.width_eq]; omega

def eval {n k : ℕ} : BoolNet n k → (Fin n → Bool) → (Fin k → Bool)
  | .input, x => x
  | .add p o, x => Fin.snoc (p.eval x) (o.eval (p.eval x))

@[simp] lemma eval_add_castSucc {n k : ℕ} (p : BoolNet n k) (o : BoolNode k)
    (x : Fin n → Bool) (i : Fin k) : (p.add o).eval x i.castSucc = p.eval x i := by
  simp [eval]

@[simp] lemma eval_add_last {n k : ℕ} (p : BoolNet n k) (o : BoolNode k)
    (x : Fin n → Bool) : (p.add o).eval x (Fin.last k) = o.eval (p.eval x) := by
  simp [eval]

lemma eval_input {n k : ℕ} (p : BoolNet n k) (x : Fin n → Bool) (i : Fin n) :
    p.eval x (i.castLE p.input_le) = x i := by
  induction p with
  | input => rfl
  | add p o ih =>
    have he : i.castLE (p.add o).input_le = (i.castLE p.input_le).castSucc := rfl
    rw [he, eval_add_castSucc, ih]

def program {n k : ℕ} (p : BoolNet n k) {q : ℕ} (h : k ≤ q) : BooleanProgram q :=
  match p with
  | .input => []
  | .add p o => p.program (by omega) ++ [⟨⟨_, by omega⟩, o.compileOp h⟩]

/-- Append a network whose inputs are arbitrary already-computed wires.
Repeated input sources are permitted and do not cause duplicated computation. -/
def attach {n k m l : ℕ} (a : BoolNet n k) (ρ : Fin m → Fin k) (b : BoolNet m l) :
    (j : ℕ) × BoolNet n j × (Fin l → Fin j) :=
  match b with
  | .input => ⟨k, a, ρ⟩
  | .add b o =>
    let c := a.attach ρ b
    ⟨c.1 + 1, c.2.1.add (o.map c.2.2), Fin.snoc (fun i => (c.2.2 i).castSucc) (Fin.last c.1)⟩

lemma attach_count {n k m l : ℕ} (a : BoolNet n k) (ρ : Fin m → Fin k) (b : BoolNet m l) :
    (a.attach ρ b).2.1.count = a.count + b.count := by
  induction b with
  | input => simp [attach, count]
  | add b o ih => simp only [attach, count, ih, Nat.add_assoc]

lemma attach_eval {n k m l : ℕ} (a : BoolNet n k) (ρ : Fin m → Fin k) (b : BoolNet m l)
    (x : Fin n → Bool) :
    (a.attach ρ b).2.1.eval x ∘ (a.attach ρ b).2.2 = b.eval (a.eval x ∘ ρ) := by
  induction b with
  | input => rfl
  | @add l b o ih =>
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [attach, Function.comp_apply, Fin.snoc_last, eval_add_last, BoolNode.eval_map]
      rw [ih]
    · simp only [attach, Function.comp_apply, Fin.snoc_castSucc, eval_add_castSucc]
      exact congrFun ih j

lemma attach_width {n k m l : ℕ} (a : BoolNet n k) (ρ : Fin m → Fin k) (b : BoolNet m l) :
    (a.attach ρ b).1 = k + b.count := by
  have hw := (a.attach ρ b).2.1.width_eq
  rw [attach_count, ← Nat.add_assoc, ← a.width_eq] at hw
  exact hw

lemma attach_le {n k m l : ℕ} (a : BoolNet n k) (ρ : Fin m → Fin k) (b : BoolNet m l) :
    k ≤ (a.attach ρ b).1 := by rw [attach_width]; omega

lemma attach_preserve {n k m l : ℕ} (a : BoolNet n k) (ρ : Fin m → Fin k) (b : BoolNet m l)
    (x : Fin n → Bool) (i : Fin k) :
    (a.attach ρ b).2.1.eval x (i.castLE (a.attach_le ρ b)) = a.eval x i := by
  induction b with
  | input => rfl
  | add b o ih =>
    change ((a.attach ρ b).2.1.add (o.map (a.attach ρ b).2.2)).eval x
      (i.castLE (a.attach_le ρ b)).castSucc = _
    rw [eval_add_castSucc, ih]

end BoolNet

/-- Typed interfaces for network composition, with explicitly retained workspace. -/
structure BooleanNetwork (n m : ℕ) where
  width : ℕ
  net : BoolNet n width
  output : Fin m → Fin width

end ExactQuantumFactoring
end

end OAI

end

-- OAI.Computability.QuantumFactoring.BooleanNetworkFurther
section

namespace OAI

section
namespace ExactQuantumFactoring

namespace BooleanNetwork

def eval {n m : ℕ} (c : BooleanNetwork n m) (x : Fin n → Bool) : Fin m → Bool :=
  c.net.eval x ∘ c.output

def select {n m : ℕ} (f : Fin m → Fin n) : BooleanNetwork n m := ⟨n, .input, f⟩

def node {n : ℕ} (o : BoolNode n) : BooleanNetwork n 1 :=
  ⟨n+1, .add .input o, fun _ => Fin.last n⟩

def comp {n m l : ℕ} (a : BooleanNetwork n m) (b : BooleanNetwork m l) : BooleanNetwork n l :=
  let c := a.net.attach a.output b.net
  ⟨c.1, c.2.1, c.2.2 ∘ b.output⟩

lemma eval_comp {n m l : ℕ} (a : BooleanNetwork n m) (b : BooleanNetwork m l)
    (x : Fin n → Bool) : (a.comp b).eval x = b.eval (a.eval x) := by
  change ((a.net.attach a.output b.net).2.1.eval x ∘ (a.net.attach a.output b.net).2.2) ∘
    b.output = _
  rw [BoolNet.attach_eval]
  rfl

lemma count_comp {n m l : ℕ} (a : BooleanNetwork n m) (b : BooleanNetwork m l) :
    (a.comp b).net.count = a.net.count + b.net.count := BoolNet.attach_count _ _ _

/-- Parallel computations share the input but retain disjoint new traces. -/
def pair {n m l : ℕ} (a : BooleanNetwork n m) (b : BooleanNetwork n l) : BooleanNetwork n (m+l) :=
  let ρ : Fin n → Fin a.width := fun i => i.castLE a.net.input_le
  let c := a.net.attach ρ b.net
  ⟨c.1, c.2.1, Fin.append (fun i => (a.output i).castLE (a.net.attach_le ρ b.net))
    (c.2.2 ∘ b.output)⟩

lemma eval_pair {n m l : ℕ} (a : BooleanNetwork n m) (b : BooleanNetwork n l)
    (x : Fin n → Bool) : (a.pair b).eval x = Fin.append (a.eval x) (b.eval x) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [pair, eval, Function.comp_apply, Fin.append_left]
    exact BoolNet.attach_preserve _ _ _ _ _
  · simp only [pair, eval, Function.comp_apply, Fin.append_right]
    have he := congrFun (BoolNet.attach_eval a.net (fun i => i.castLE a.net.input_le) b.net x) (b.output j)
    have hi : a.net.eval x ∘ (fun i : Fin n => i.castLE a.net.input_le) = x := by
      funext j
      exact BoolNet.eval_input _ _ _
    rw [hi] at he
    exact he

lemma count_pair {n m l : ℕ} (a : BooleanNetwork n m) (b : BooleanNetwork n l) :
    (a.pair b).net.count = a.net.count + b.net.count := BoolNet.attach_count _ _ _

@[simp] lemma eval_select {n m : ℕ} (f : Fin m → Fin n) (x : Fin n → Bool) :
    (select f).eval x = x ∘ f := rfl

@[simp] lemma count_select {n m : ℕ} (f : Fin m → Fin n) :
    (select f).net.count = 0 := rfl

@[simp] lemma eval_node {n : ℕ} (o : BoolNode n) (x : Fin n → Bool) (i : Fin 1) :
    (node o).eval x i = o.eval x := by
  exact BoolNet.eval_add_last _ _ _

@[simp] lemma count_node {n : ℕ} (o : BoolNode n) : (node o).net.count = 1 := rfl

end BooleanNetwork
end ExactQuantumFactoring

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BooleanAlgebra
section

namespace OAI

section

namespace ExactQuantumFactoring.BooleanNetwork

/-- Wire routing is free: it refers to values already physically present. -/
def rewire {n m l : ℕ} (c : BooleanNetwork n m) (f : Fin l → Fin m) : BooleanNetwork n l :=
  ⟨c.width, c.net, c.output ∘ f⟩

@[simp] lemma eval_rewire {n m l : ℕ} (c : BooleanNetwork n m) (f : Fin l → Fin m)
    (x : Fin n → Bool) : (c.rewire f).eval x = c.eval x ∘ f := rfl

@[simp] lemma count_rewire {n m l : ℕ} (c : BooleanNetwork n m) (f : Fin l → Fin m) :
    (c.rewire f).net.count = c.net.count := rfl

def bit {n : ℕ} (i : Fin n) : BooleanNetwork n 1 := select (fun _ => i)
def constant {n : ℕ} (b : Bool) : BooleanNetwork n 1 := node (.constant b)
def bnot {n : ℕ} (a : BooleanNetwork n 1) : BooleanNetwork n 1 := a.comp (node (.neg 0))
def band {n : ℕ} (a b : BooleanNetwork n 1) : BooleanNetwork n 1 :=
  (a.pair b).comp (node (.conj 0 1))
def bor {n : ℕ} (a b : BooleanNetwork n 1) : BooleanNetwork n 1 := (a.bnot.band b.bnot).bnot
def bxor {n : ℕ} (a b : BooleanNetwork n 1) : BooleanNetwork n 1 :=
  (a.band b.bnot).bor (a.bnot.band b)
def mux {n : ℕ} (c a b : BooleanNetwork n 1) : BooleanNetwork n 1 :=
  (c.band a).bor (c.bnot.band b)
def majority {n : ℕ} (a b c : BooleanNetwork n 1) : BooleanNetwork n 1 :=
  (a.band b).bor (c.band (a.bor b))

@[simp] lemma eval_bit {n : ℕ} (i : Fin n) (x : Fin n → Bool) (j : Fin 1) :
    (bit i).eval x j = x i := rfl

@[simp] lemma eval_constant {n : ℕ} (b : Bool) (x : Fin n → Bool) (j : Fin 1) :
    (constant b).eval x j = b := eval_node _ _ _

@[simp] lemma eval_bnot {n : ℕ} (a : BooleanNetwork n 1) (x : Fin n → Bool) (j : Fin 1) :
    a.bnot.eval x j = !(a.eval x 0) := by simp [bnot, eval_comp, BoolNode.eval]

@[simp] lemma eval_band {n : ℕ} (a b : BooleanNetwork n 1) (x : Fin n → Bool) (j : Fin 1) :
    (a.band b).eval x j = (a.eval x 0 && b.eval x 0) := by
  simp only [band, eval_comp, eval_node, BoolNode.eval, eval_pair]
  rfl

@[simp] lemma eval_bor {n : ℕ} (a b : BooleanNetwork n 1) (x : Fin n → Bool) (j : Fin 1) :
    (a.bor b).eval x j = (a.eval x 0 || b.eval x 0) := by
  simp [bor]

@[simp] lemma eval_bxor {n : ℕ} (a b : BooleanNetwork n 1) (x : Fin n → Bool) (j : Fin 1) :
    (a.bxor b).eval x j = Bool.xor (a.eval x 0) (b.eval x 0) := by
  simp only [bxor, eval_bor, eval_band, eval_bnot]
  cases a.eval x 0 <;> cases b.eval x 0 <;> rfl

@[simp] lemma eval_mux {n : ℕ} (c a b : BooleanNetwork n 1) (x : Fin n → Bool) (j : Fin 1) :
    (mux c a b).eval x j = if c.eval x 0 then a.eval x 0 else b.eval x 0 := by
  simp only [mux, eval_bor, eval_band, eval_bnot]
  cases c.eval x 0 <;> simp

@[simp] lemma eval_majority {n : ℕ} (a b c : BooleanNetwork n 1) (x : Fin n → Bool) (j : Fin 1) :
    (majority a b c).eval x j = Bool.atLeastTwo (a.eval x 0) (b.eval x 0) (c.eval x 0) := by
  simp only [majority, eval_bor, eval_band]
  cases a.eval x 0 <;> cases b.eval x 0 <;> cases c.eval x 0 <;> rfl

@[simp] lemma count_bit {n : ℕ} (i : Fin n) : (bit i).net.count = 0 := rfl
@[simp] lemma count_constant {n : ℕ} (b : Bool) : (constant (n := n) b).net.count = 1 := rfl
@[simp] lemma count_bnot {n : ℕ} (a : BooleanNetwork n 1) : a.bnot.net.count = a.net.count + 1 := by
  simp [bnot, count_comp]
@[simp] lemma count_band {n : ℕ} (a b : BooleanNetwork n 1) :
    (a.band b).net.count = a.net.count + b.net.count + 1 := by simp [band, count_comp, count_pair]
@[simp] lemma count_bor {n : ℕ} (a b : BooleanNetwork n 1) :
    (a.bor b).net.count = a.net.count + b.net.count + 4 := by simp [bor]; omega
@[simp] lemma count_bxor {n : ℕ} (a b : BooleanNetwork n 1) :
    (a.bxor b).net.count = 2 * a.net.count + 2 * b.net.count + 8 := by simp [bxor]; omega
@[simp] lemma count_mux {n : ℕ} (c a b : BooleanNetwork n 1) :
    (mux c a b).net.count = 2 * c.net.count + a.net.count + b.net.count + 7 := by simp [mux]; omega
@[simp] lemma count_majority {n : ℕ} (a b c : BooleanNetwork n 1) :
    (majority a b c).net.count = 2 * a.net.count + 2 * b.net.count + c.net.count + 10 := by
  simp [majority]; omega

/-- Logical assignment preserves the input values in the physical trace, but
provides the standard overwritten-state interface to the next computation. -/
def assign {n : ℕ} (i : Fin n) (v : BooleanNetwork n 1) : BooleanNetwork n n :=
  ((select id).pair v).rewire (fun j => if j = i then Fin.natAdd n 0 else j.castAdd 1)

lemma eval_assign {n : ℕ} (i : Fin n) (v : BooleanNetwork n 1) (x : Fin n → Bool) :
    (assign i v).eval x = Function.update x i (v.eval x 0) := by
  funext j
  simp only [assign, eval_rewire, Function.comp_apply, eval_pair, eval_select]
  by_cases hj : j = i
  · subst j
    simp
  · simp [hj]

@[simp] lemma count_assign {n : ℕ} (i : Fin n) (v : BooleanNetwork n 1) :
    (assign i v).net.count = v.net.count := by simp [assign, count_pair]

end ExactQuantumFactoring.BooleanNetwork

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BooleanVector
section

namespace OAI

section

open scoped BigOperators
namespace ExactQuantumFactoring.BooleanNetwork

/-- Assemble an arbitrary vector of single-bit combinational outputs, retaining
separate traces. This is a finite circuit construction, not a truth table. -/
def vector {n : ℕ} : {m : ℕ} → (Fin m → BooleanNetwork n 1) → BooleanNetwork n m
  | 0, _ => select Fin.elim0
  | m+1, f => (vector (fun i => f i.castSucc)).pair (f (Fin.last m))

@[simp] lemma eval_vector {n m : ℕ} (f : Fin m → BooleanNetwork n 1)
    (x : Fin n → Bool) (i : Fin m) : (vector f).eval x i = (f i).eval x 0 := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [vector, eval_pair, Fin.append_right_eq_snoc]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]
    · rw [Fin.snoc_castSucc]
      exact ih _ j

@[simp] lemma count_vector {n m : ℕ} (f : Fin m → BooleanNetwork n 1) :
    (vector f).net.count = ∑ i, (f i).net.count := by
  induction m with
  | zero => simp [vector]
  | succ m ih => simp [vector, count_pair, ih, Fin.sum_univ_castSucc]

lemma count_vector_le {n m c : ℕ} (f : Fin m → BooleanNetwork n 1)
    (h : ∀ i, (f i).net.count ≤ c) : (vector f).net.count ≤ m*c := by
  rw [count_vector]
  calc
    _ ≤ ∑ _ : Fin m, c := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp

/-- Add explicit zero slots, with <=m nodes. Duplicate outputs may share zero,
but the simple linear upper bound is sufficient for the compiler. -/
def padRight (n m : ℕ) : BooleanNetwork n (n+m) :=
  vector (fun i => if h : i.val < n then bit ⟨i.val,h⟩ else constant false)

lemma eval_padRight (n m : ℕ) (x : Fin n → Bool) :
    (padRight n m).eval x = Fin.append x (fun _ => false) := by
  funext i
  rw [padRight, eval_vector]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [j.isLt]
  · simp

lemma count_padRight (n m : ℕ) : (padRight n m).net.count = m := by
  rw [padRight, count_vector, Fin.sum_univ_add]
  have h₁ : (∑ x : Fin n, (if h : x.val < n then bit (n := n) ⟨x.val,h⟩
      else constant false).net.count) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [dite_eq_left x.isLt]
    rfl
  have h₂ : (∑ x : Fin m, (if h : n+x.val < n then bit (n := n) ⟨n+x.val,h⟩
      else constant false).net.count) = m := by
    trans ∑ _ : Fin m, 1
    · apply Finset.sum_congr rfl
      intro x _
      rw [dite_eq_right (by omega : ¬ n+x.val < n)]
      rfl
    · simp
  exact (congrArg₂ (· + ·) h₁ h₂).trans (Nat.zero_add _)

end ExactQuantumFactoring.BooleanNetwork

end

end OAI

end

-- OAI.Computability.QuantumFactoring.AIGCompiler
section

namespace OAI

section
open scoped BigOperators

namespace ExactQuantumFactoring

open BooleanNetwork Std.Sat

namespace AIGCompiler

variable {n : ℕ} (g : AIG (Fin n))

def graphWire (i : Fin g.decls.size) : Fin (n + g.decls.size) := Fin.natAdd n i

def faninNet (f : AIG.Fanin) : BooleanNetwork (n + g.decls.size) 1 :=
  let v := if h : f.gate < g.decls.size then bit (graphWire g ⟨f.gate,h⟩) else constant false
  if f.invert then v.bnot else v

lemma fanin_count (f : AIG.Fanin) : (faninNet g f).net.count ≤ 2 := by
  have hv : (if h : f.gate < g.decls.size then bit (graphWire g ⟨f.gate,h⟩)
      else constant false : BooleanNetwork (n+g.decls.size) 1).net.count ≤ 1 := by
    by_cases h : f.gate < g.decls.size
    · rw [dite_eq_left h]; simp
    · rw [dite_eq_right h]; simp
  unfold faninNet
  generalize (if h : f.gate < g.decls.size then bit (graphWire g ⟨f.gate,h⟩)
      else constant false : BooleanNetwork (n+g.decls.size) 1) = v at *
  cases hf : f.invert
  · change v.net.count ≤ 2
    omega
  · change v.bnot.net.count ≤ 2
    rw [count_bnot]
    omega

lemma fanin_eval (f : AIG.Fanin) (h : f.gate < g.decls.size) (x : Fin (n+g.decls.size) → Bool) :
    (faninNet g f).eval x 0 = Bool.xor (x (graphWire g ⟨f.gate,h⟩)) f.invert := by
  simp only [faninNet, dite_eq_left h]
  cases f.invert <;> simp

def nodeNet (i : Fin g.decls.size) : BooleanNetwork (n+g.decls.size) 1 :=
  match g.decls[i.val] with
  | .false => constant false
  | .atom v => bit (Fin.castAdd g.decls.size v)
  | .gate a b => (faninNet g a).band (faninNet g b)

lemma node_count (i : Fin g.decls.size) : (nodeNet g i).net.count ≤ 5 := by
  unfold nodeNet
  cases g.decls[i.val] with
  | false => simp
  | atom v => simp
  | gate a b =>
    rw [count_band]
    have := fanin_count g a
    have := fanin_count g b
    omega

def nodeDenote (x : Fin n → Bool) (i : Fin g.decls.size) : Bool :=
  AIG.denote x ⟨g, ⟨i.val, false, i.isLt⟩⟩

lemma node_eval (i : Fin g.decls.size) (x : Fin n → Bool)
    (y : Fin (n+g.decls.size) → Bool)
    (hi : ∀ j, y (j.castAdd g.decls.size) = x j)
    (hg : ∀ j : Fin g.decls.size, j.val < i.val → y (graphWire g j) = nodeDenote g x j) :
    (nodeNet g i).eval y 0 = nodeDenote g x i := by
  unfold nodeNet nodeDenote
  cases h : g.decls[i.val] with
  | false => simpa only [eval_constant] using (AIG.denote_idx_false (assign := x) (invert := false) h).symm
  | atom v => simpa only [eval_bit, hi, Bool.xor_false] using (AIG.denote_idx_atom (assign := x) (invert := false) h).symm
  | gate a b =>
    have hab := g.hdag i.isLt h
    dsimp only
    rw [eval_band, fanin_eval g a (by omega), fanin_eval g b (by omega),
      hg ⟨a.gate, by omega⟩ hab.1, hg ⟨b.gate, by omega⟩ hab.2]
    have he := (AIG.denote_idx_gate (assign := x) (invert := false) h).symm
    simpa only [AIG.denote, nodeDenote, Bool.xor_false] using he

def nodeStep (i : Fin g.decls.size) : BooleanNetwork (n+g.decls.size) (n+g.decls.size) :=
  assign (graphWire g i) (nodeNet g i)

def partialGraph (g : AIG (Fin n)) : (k : ℕ) → k ≤ g.decls.size →
    BooleanNetwork (n+g.decls.size) (n+g.decls.size)
  | 0, _ => select id
  | k+1, h => (partialGraph g k (by omega)).comp (nodeStep g ⟨k, by omega⟩)

lemma graph_count (k : ℕ) (h : k ≤ g.decls.size) : (partialGraph g k h).net.count ≤ 5*k := by
  induction k with
  | zero => simp [partialGraph]
  | succ k ih =>
    rw [partialGraph, count_comp, nodeStep, count_assign]
    have := node_count g ⟨k, by omega⟩
    have := ih (by omega)
    omega

lemma graph_input (k : ℕ) (h : k ≤ g.decls.size) (x : Fin (n+g.decls.size) → Bool) (j : Fin n) :
    (partialGraph g k h).eval x (j.castAdd g.decls.size) = x (j.castAdd g.decls.size) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [partialGraph, eval_comp, nodeStep, eval_assign, Function.update_of_ne, ih]
    intro he
    have := congrArg Fin.val he
    simp [graphWire] at this
    omega

lemma graph_value (k : ℕ) (h : k ≤ g.decls.size) (x : Fin (n+g.decls.size) → Bool)
    (j : Fin g.decls.size) (hj : j.val < k) :
    (partialGraph g k h).eval x (graphWire g j) =
      nodeDenote g (fun i => x (i.castAdd g.decls.size)) j := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rw [partialGraph, eval_comp, nodeStep, eval_assign]
    by_cases hjk : j.val = k
    · have hj' : j = ⟨k, by omega⟩ := Fin.ext hjk
      rw [hj', Function.update_self]
      apply node_eval g
      · exact fun i => graph_input g k (by omega) x i
      · exact fun i hi => ih (by omega) i (by simpa using hi)
    · rw [Function.update_of_ne]
      · exact ih (by omega) j (by omega)
      · intro he
        have := congrArg Fin.val he
        simp [graphWire] at this
        omega

/-- The circuit interpreter's own, already verified, AIG semantics is preserved
by a retained-trace network of at most five nodes per AIG declaration. -/
theorem graph_correct (x : Fin (n+g.decls.size) → Bool) (j : Fin g.decls.size) :
    (partialGraph g g.decls.size le_rfl).eval x (graphWire g j) =
      nodeDenote g (fun i => x (i.castAdd g.decls.size)) j :=
  graph_value g _ le_rfl x j j.isLt

/-- Compile designated references of an AIG, starting only with its input bits.
All graph slots and their retained evaluation traces are genuine ancillas. -/
def compile {m : ℕ} (refs : Fin m → AIG.Ref g) : BooleanNetwork n m :=
  ((padRight n g.decls.size).comp (partialGraph g g.decls.size le_rfl)).comp
    (vector (fun i => faninNet g (AIG.Fanin.mk (refs i).gate (refs i).invert)))

lemma compile_count {m : ℕ} (refs : Fin m → AIG.Ref g) :
    (compile g refs).net.count ≤ 6*g.decls.size + 2*m := by
  rw [compile, count_comp, count_comp, count_padRight]
  have hg := graph_count g g.decls.size le_rfl
  have hv := count_vector_le (fun i => faninNet g (AIG.Fanin.mk (refs i).gate (refs i).invert))
    (fun i => fanin_count g (AIG.Fanin.mk (refs i).gate (refs i).invert))
  omega

lemma compile_correct {m : ℕ} (refs : Fin m → AIG.Ref g) (x : Fin n → Bool) (i : Fin m) :
    (compile g refs).eval x i = AIG.denote x ⟨g, refs i⟩ := by
  rw [compile, eval_comp, eval_comp, eval_vector, fanin_eval g _ (by simpa using (refs i).hgate),
    graph_correct, eval_padRight]
  have he : (fun j : Fin n => Fin.append x (fun _ : Fin g.decls.size => false)
      (j.castAdd g.decls.size)) = x := by funext j; exact Fin.append_left ..
  rw [he]
  simp only [nodeDenote, AIG.denote, Bool.xor_false, AIG.Fanin.gate_mk, AIG.Fanin.invert_mk]

/-- The whole output BitVec of a native, already verified, arithmetic bitblaster
is now a Boolean network with a linear overhead in its AIG graph size. -/
def compileVec {w : ℕ} (refs : AIG.RefVec g w) : BooleanNetwork n w :=
  compile g (fun i => refs.get i.val i.isLt)

lemma compileVec_correct {w : ℕ} (refs : AIG.RefVec g w) (x : Fin n → Bool) (i : Fin w) :
    (compileVec g refs).eval x i = AIG.denote x ⟨g, refs.get i.val i.isLt⟩ :=
  compile_correct ..

lemma compileVec_count {w : ℕ} (refs : AIG.RefVec g w) :
    (compileVec g refs).net.count ≤ 6*g.decls.size + 2*w := compile_count ..

end AIGCompiler
end ExactQuantumFactoring

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BooleanFold
section

namespace OAI

section
open scoped BigOperators

namespace ExactQuantumFactoring.BooleanNetwork
open scoped BigOperators

def any {n : ℕ} : List (BooleanNetwork n 1) → BooleanNetwork n 1
  | [] => constant false
  | c::cs => c.bor (any cs)

def all {n : ℕ} : List (BooleanNetwork n 1) → BooleanNetwork n 1
  | [] => constant true
  | c::cs => c.band (all cs)

end ExactQuantumFactoring.BooleanNetwork

end

end OAI

end

-- OAI.Computability.QuantumFactoring.AIGBounds
section

namespace OAI

section
open scoped BigOperators

namespace ExactQuantumFactoring.AIGBounds
open Std.Sat
open Std.Tactic.BVDecide.BVExpr.bitblast

variable {α : Type} [Hashable α] [DecidableEq α]

lemma cached_go_size (aig : AIG α) (input : AIG.BinaryInput aig) :
    (AIG.mkGateCached.go aig input).aig.decls.size ≤ aig.decls.size + 1 := by
  dsimp only [AIG.mkGateCached.go]
  split
  · simp
  · split <;> try simp
    split
    · split <;> simp
    · simp

lemma cached_size (aig : AIG α) (input : AIG.BinaryInput aig) :
    (aig.mkGateCached input).aig.decls.size ≤ aig.decls.size + 1 := by
  dsimp only [AIG.mkGateCached]
  split <;> apply cached_go_size

lemma and_size (aig : AIG α) (input : AIG.BinaryInput aig) :
    (aig.mkAndCached input).aig.decls.size ≤ aig.decls.size + 1 := cached_size _ _

lemma or_size (aig : AIG α) (input : AIG.BinaryInput aig) :
    (aig.mkOrCached input).aig.decls.size ≤ aig.decls.size + 1 := cached_size _ _

lemma xor_size (aig : AIG α) (input : AIG.BinaryInput aig) :
    (aig.mkXorCached input).aig.decls.size ≤ aig.decls.size + 3 := by
  unfold AIG.mkXorCached
  dsimp only
  exact (cached_size _ _).trans (by
    have := cached_size aig input
    have := cached_size (aig.mkGateCached input).aig
      ((input.cast (AIG.LawfulOperator.le_size ..)).invert true true)
    omega)

lemma fullAdderOut_size (aig : AIG α) (input : FullAdderInput aig) :
    (mkFullAdderOut aig input).aig.decls.size ≤ aig.decls.size + 6 := by
  unfold mkFullAdderOut
  dsimp only
  exact (xor_size _ _).trans (by
    have := xor_size aig ⟨input.lhs,input.rhs⟩
    omega)

lemma fullAdderCarry_size (aig : AIG α) (input : FullAdderInput aig) :
    (mkFullAdderCarry aig input).aig.decls.size ≤ aig.decls.size + 6 := by
  unfold mkFullAdderCarry
  dsimp only
  apply (or_size _ _).trans
  apply Nat.add_le_add_right ?_ 1
  apply (and_size _ _).trans
  apply Nat.add_le_add_right ?_ 1
  apply (and_size _ _).trans
  apply Nat.add_le_add_right ?_ 1
  exact xor_size _ _

lemma fullAdder_size (aig : AIG α) (input : FullAdderInput aig) :
    (mkFullAdder aig input).aig.decls.size ≤ aig.decls.size + 12 := by
  unfold mkFullAdder
  dsimp only
  apply (fullAdderCarry_size _ _).trans
  have := fullAdderOut_size aig input
  omega

lemma add_go_size {w : ℕ} (aig : AIG α) (lhs rhs : AIG.RefVec aig w)
    (curr : ℕ) (hcurr : curr ≤ w) (cin : AIG.Ref aig) (s : AIG.RefVec aig curr) :
    (blastAdd.go aig lhs rhs curr hcurr cin s).aig.decls.size ≤
      aig.decls.size + 12*(w-curr) := by
  rw [blastAdd.go]
  split
  next h =>
    dsimp only
    apply (add_go_size _ _ _ _ _ _ _).trans
    have hh := fullAdder_size aig ⟨lhs.get curr h, rhs.get curr h, cin⟩
    omega
  next h => simp
termination_by w-curr

/-- A verified native ripple circuit has linear declaration count. The cache
can only decrease this upper bound. -/
theorem add_size {w : ℕ} (aig : AIG α) (input : AIG.BinaryRefVec aig w) :
    (blastAdd aig input).aig.decls.size ≤ aig.decls.size + 12*w := by
  unfold blastAdd
  split <;> unfold blastAdd.blast <;> apply add_go_size

lemma if_size (aig : AIG α) (input : AIG.TernaryInput aig) :
    (aig.mkIfCached input).aig.decls.size ≤ aig.decls.size + 3 := by
  unfold AIG.mkIfCached
  dsimp only
  apply (or_size _ _).trans
  apply Nat.add_le_add_right ?_ 1
  apply (and_size _ _).trans
  apply Nat.add_le_add_right ?_ 1
  exact and_size _ _

lemma ite_go_size {w : ℕ} (aig : AIG α) (curr : ℕ) (hcurr : curr ≤ w)
    (discr : AIG.Ref aig) (lhs rhs : AIG.RefVec aig w) (s : AIG.RefVec aig curr) :
    (AIG.RefVec.ite.go aig curr hcurr discr lhs rhs s).aig.decls.size ≤
      aig.decls.size + 3*(w-curr) := by
  rw [AIG.RefVec.ite.go]
  split
  next h =>
    dsimp only
    apply (ite_go_size _ _ _ _ _ _ _).trans
    have hh := if_size aig ⟨discr, lhs.get curr h, rhs.get curr h⟩
    omega
  next h => simp
termination_by w-curr

lemma ite_size {w : ℕ} (aig : AIG α) (input : AIG.RefVec.IfInput aig w) :
    (AIG.RefVec.ite aig input).aig.decls.size ≤ aig.decls.size + 3*w :=
  ite_go_size _ 0 _ _ _ _ _

lemma shift_go_size {w : ℕ} (aig : AIG α) (input : AIG.RefVec aig w)
    (distance curr : ℕ) (hcurr : curr ≤ w) (s : AIG.RefVec aig curr) :
    (blastShiftLeftConst.go aig input distance curr hcurr s).aig.decls.size = aig.decls.size := by
  rw [blastShiftLeftConst.go]
  split
  · split <;> apply shift_go_size
  · simp
termination_by w-curr

lemma shift_size {w : ℕ} (aig : AIG α) (input : AIG.ShiftTarget aig w) :
    (blastShiftLeftConst aig input).aig.decls.size = aig.decls.size := shift_go_size ..

lemma mul_go_size {w : ℕ} (aig : AIG α) (lhs rhs : AIG.RefVec aig w)
    (curr : ℕ) (acc : AIG.RefVec aig w) :
    (blastMul.go aig lhs rhs curr acc).aig.decls.size ≤ aig.decls.size + 15*w*(w-curr) := by
  rw [blastMul.go]
  split
  next h =>
    split
    · apply (mul_go_size _ _ _ _ _).trans
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
    · dsimp only
      apply (mul_go_size _ _ _ _ _).trans
      have hshift := shift_size aig ⟨lhs,curr⟩
      refine (Nat.add_le_add_right (ite_size _ _) _).trans ?_
      have hadd : (blastAdd (blastShiftLeftConst aig ⟨lhs,curr⟩).aig
            ⟨acc.cast (AIG.LawfulVecOperator.le_size ..),
              (blastShiftLeftConst aig ⟨lhs,curr⟩).vec⟩).aig.decls.size ≤ aig.decls.size + 12*w := by
          rw [← hshift]
          apply add_size
      have he : w-curr = (w-(curr+1))+1 := by omega
      rw [he, Nat.mul_add, Nat.mul_one]
      omega
  next h => simp
termination_by w-curr

lemma mul_blast_size {w : ℕ} (aig : AIG α) (input : AIG.BinaryRefVec aig w) :
    (blastMul.blast aig input).aig.decls.size ≤ aig.decls.size + 15*w*w := by
  unfold blastMul.blast
  split
  · simp_all
  next h =>
    dsimp only
    apply (mul_go_size _ _ _ _ _).trans
    have hh := ite_size aig ⟨input.rhs.get 0 (by omega), input.lhs, blastConst aig 0⟩
    have he : w-1+1=w := by omega
    nlinarith

/-- The native shift-and-add multiplier has quadratic declaration count. -/
theorem mul_size {w : ℕ} (aig : AIG α) (input : AIG.BinaryRefVec aig w) :
    (blastMul aig input).aig.decls.size ≤ aig.decls.size + 15*w*w := by
  unfold blastMul
  split <;> apply mul_blast_size

end ExactQuantumFactoring.AIGBounds

end

end OAI

end

-- OAI.Computability.QuantumFactoring.AIGDivisionBounds
section

namespace OAI

section
open scoped BigOperators

namespace ExactQuantumFactoring.AIGBounds
open Std.Sat Std.Tactic.BVDecide
open BVExpr.bitblast
variable {α : Type} [Hashable α] [DecidableEq α]

lemma not_go_size {w : ℕ} (aig : AIG α) (i : ℕ) (hi : i ≤ w)
    (s : AIG.RefVec aig i) (input : AIG.RefVec aig w) :
    (AIG.RefVec.map.go aig i hi s input AIG.mkNotCached).aig.decls.size = aig.decls.size := by
  rw [AIG.RefVec.map.go]
  split
  · dsimp only
    rw [not_go_size]
    rfl
  · rfl
termination_by w-i

lemma not_size {w : ℕ} (aig : AIG α) (input : AIG.RefVec aig w) :
    (blastNot aig input).aig.decls.size = aig.decls.size :=
  not_go_size ..

lemma neg_size {w : ℕ} (aig : AIG α) (input : AIG.RefVec aig w) :
    (blastNeg aig input).aig.decls.size ≤ aig.decls.size+12*w := by
  unfold blastNeg
  have h := add_size (blastNot aig input).aig
    ⟨(blastNot aig input).vec, blastConst (blastNot aig input).aig (1#w)⟩
  simpa only [not_size] using h

lemma sub_size {w : ℕ} (aig : AIG α) (input : AIG.BinaryRefVec aig w) :
    (blastSub aig input).aig.decls.size ≤ aig.decls.size+24*w := by
  unfold blastSub
  dsimp only
  apply (add_size _ _).trans
  have h := neg_size aig input.rhs
  omega

lemma overflow_go_size {w : ℕ} (aig : AIG α) (lhs rhs : AIG.RefVec aig w)
    (curr : ℕ) (cin : AIG.Ref aig) :
    (mkOverflowBit.go aig lhs rhs curr cin).aig.decls.size ≤
      aig.decls.size+6*(w-curr) := by
  rw [mkOverflowBit.go]
  split
  next h =>
    dsimp only
    apply (overflow_go_size _ _ _ _ _).trans
    have hh := fullAdderCarry_size aig ⟨lhs.get curr h, rhs.get curr h, cin⟩
    omega
  · simp
termination_by w-curr

lemma overflow_size (aig : AIG α) (input : OverflowInput aig) :
    (mkOverflowBit aig input).aig.decls.size ≤ aig.decls.size+6*input.w :=
  overflow_go_size ..

lemma ult_size {w : ℕ} (aig : AIG α) (input : AIG.BinaryRefVec aig w) :
    (BVPred.mkUlt aig input).aig.decls.size ≤ aig.decls.size+6*w := by
  unfold BVPred.mkUlt
  dsimp only
  change (mkOverflowBit _ _).aig.decls.size ≤ _
  apply (overflow_size _ _).trans
  simp only [not_size, le_refl]

lemma extend_go_size (aig : AIG α) (w : ℕ) (input : AIG.RefVec aig w)
    (newWidth curr : ℕ) (hcurr : curr ≤ newWidth) (s : AIG.RefVec aig curr) :
    (blastZeroExtend.go aig w input newWidth curr hcurr s).aig.decls.size = aig.decls.size := by
  rw [blastZeroExtend.go]
  split
  · dsimp only
    split <;> apply extend_go_size
  · rfl
termination_by newWidth-curr

lemma extend_size {w : ℕ} (aig : AIG α) (input : AIG.ExtendTarget aig w) :
    (blastZeroExtend aig input).aig.decls.size = aig.decls.size := extend_go_size ..

lemma shiftConcat_size {w : ℕ} (aig : AIG α) (input : blastUdiv.ShiftConcatInput aig w) :
    (blastUdiv.blastShiftConcat aig input).aig.decls.size = aig.decls.size := extend_size ..

lemma div_step_size {w : ℕ} (aig : AIG α) (n d : AIG.RefVec aig w)
    (wn wr : ℕ) (q r : AIG.RefVec aig w) :
    (blastUdiv.blastDivSubtractShift aig n d wn wr q r).aig.decls.size ≤
      aig.decls.size+36*w := by
  unfold blastUdiv.blastDivSubtractShift
  dsimp only
  apply (ite_size _ _).trans
  apply (Nat.add_le_add_right (ite_size _ _) (3*w)).trans
  apply (Nat.add_le_add_right (Nat.add_le_add_right (ult_size _ _) (3*w)) (3*w)).trans
  apply (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (sub_size _ _) (6*w)) (3*w)) (3*w)).trans
  simp only [shiftConcat_size]
  omega

lemma div_go_size {w : ℕ} (aig : AIG α) (curr : ℕ) (n d : AIG.RefVec aig w)
    (wn wr : ℕ) (q r : AIG.RefVec aig w) :
    (blastUdiv.go aig curr n d wn wr q r).aig.decls.size ≤ aig.decls.size+36*w*curr := by
  induction curr generalizing aig wn wr with
  | zero => simp [blastUdiv.go]
  | succ curr ih =>
    rw [blastUdiv.go]
    dsimp only
    apply (ih _ _ _ _ _ _ _).trans
    have h := div_step_size aig n d wn wr q r
    nlinarith

lemma beq_size (aig : AIG α) (input : AIG.BinaryInput aig) :
    (aig.mkBEqCached input).aig.decls.size ≤ aig.decls.size+3 := by
  unfold AIG.mkBEqCached
  dsimp only
  apply (cached_size _ _).trans
  apply (Nat.add_le_add_right (cached_size _ _) 1).trans
  apply (Nat.add_le_add_right (Nat.add_le_add_right (cached_size _ _) 1) 1).trans
  omega

lemma zip_go_size (f : (aig : AIG α) → AIG.BinaryInput aig → AIG.Entrypoint α)
    [AIG.LawfulOperator α AIG.BinaryInput f] [AIG.RefVec.LawfulZipOperator α f]
    (c : ℕ) (hf : ∀ aig input, (f aig input).aig.decls.size ≤ aig.decls.size+c)
    {w : ℕ} (aig : AIG α) (idx : ℕ) (s : AIG.RefVec aig idx) (hi : idx ≤ w)
    (lhs rhs : AIG.RefVec aig w) :
    (AIG.RefVec.zip.go aig idx s hi lhs rhs f).aig.decls.size ≤ aig.decls.size+c*(w-idx) := by
  rw [AIG.RefVec.zip.go]
  split
  next h =>
    dsimp only
    apply (zip_go_size f c hf _ _ _ _ _ _).trans
    have hh := hf aig ⟨lhs.get idx h, rhs.get idx h⟩
    have he : w-idx = w-(idx+1)+1 := by omega
    rw [he]
    nlinarith
  · simp
termination_by w-idx

lemma zip_size (f : (aig : AIG α) → AIG.BinaryInput aig → AIG.Entrypoint α)
    [AIG.LawfulOperator α AIG.BinaryInput f] [AIG.RefVec.LawfulZipOperator α f]
    (c : ℕ) (hf : ∀ aig input, (f aig input).aig.decls.size ≤ aig.decls.size+c)
    {w : ℕ} (aig : AIG α) (input : AIG.BinaryRefVec aig w) :
    (AIG.RefVec.zip aig input f).aig.decls.size ≤ aig.decls.size+c*w := zip_go_size f c hf aig 0 _ (by omega) input.lhs input.rhs

lemma fold_go_size (f : (aig : AIG α) → AIG.BinaryInput aig → AIG.Entrypoint α)
    [AIG.LawfulOperator α AIG.BinaryInput f]
    (c : ℕ) (hf : ∀ aig input, (f aig input).aig.decls.size ≤ aig.decls.size+c)
    {w : ℕ} (aig : AIG α) (acc : AIG.Ref aig) (idx : ℕ) (input : AIG.RefVec aig w) :
    (AIG.RefVec.fold.go aig acc idx w input f).aig.decls.size ≤ aig.decls.size+c*(w-idx) := by
  rw [AIG.RefVec.fold.go]
  split
  next h =>
    dsimp only
    apply (fold_go_size f c hf _ _ _ _).trans
    have hh := hf aig ⟨acc, input.get idx h⟩
    have he : w-idx = w-(idx+1)+1 := by omega
    rw [he]
    nlinarith
  · simp
termination_by w-idx

lemma fold_size (f : (aig : AIG α) → AIG.BinaryInput aig → AIG.Entrypoint α)
    [AIG.LawfulOperator α AIG.BinaryInput f]
    (c : ℕ) (hf : ∀ aig input, (f aig input).aig.decls.size ≤ aig.decls.size+c)
    {w : ℕ} (aig : AIG α) (input : AIG.RefVec aig w) :
    (AIG.RefVec.fold aig input f).aig.decls.size ≤ aig.decls.size+c*w := fold_go_size f c hf aig (aig.mkConstCached true) 0 input

lemma eq_size {w : ℕ} (aig : AIG α) (input : AIG.BinaryRefVec aig w) :
    (BVPred.mkEq aig input).aig.decls.size ≤ aig.decls.size+4*w := by
  unfold BVPred.mkEq
  dsimp only
  apply (fold_size _ 1 and_size _ _).trans
  have hh := zip_size _ 3 beq_size aig input
  omega

lemma mod_size {w : ℕ} (aig : AIG α) (input : AIG.BinaryRefVec aig w) :
    (blastUmod aig input).aig.decls.size ≤ aig.decls.size+36*w*w+7*w := by
  unfold blastUmod
  dsimp only
  apply (ite_size _ _).trans
  apply (Nat.add_le_add_right (div_go_size _ _ _ _ _ _ _ _) (3*w)).trans
  have hh := eq_size aig ⟨input.rhs, blastConst aig 0#w⟩
  omega

end ExactQuantumFactoring.AIGBounds

end

end OAI

end

-- OAI.Computability.QuantumFactoring.AIGInputs
section

namespace OAI

section
open scoped BigOperators

namespace ExactQuantumFactoring.AIGCompiler
open Std.Sat

/-- One real AIG atom per input bit. The initial graph has one false node. -/
def inputsPrefix (n : ℕ) : (k : ℕ) → k ≤ n →
    (g : AIG (Fin n)) × (Fin k → AIG.Ref g)
  | 0, _ => ⟨AIG.empty, Fin.elim0⟩
  | k+1, h =>
    let old := inputsPrefix n k (by omega)
    let res := old.1.mkAtom ⟨k, by omega⟩
    ⟨res.aig, Fin.snoc (fun i => (old.2 i).cast (AIG.LawfulOperator.le_size (f := AIG.mkAtom) old.1 (⟨k, by omega⟩ : Fin n))) res.ref⟩

lemma inputsPrefix_size (n k : ℕ) (h : k ≤ n) : (inputsPrefix n k h).1.decls.size = k+1 := by
  induction k with
  | zero => simp [inputsPrefix, AIG.empty]
  | succ k ih => simp [inputsPrefix, AIG.mkAtom, ih]

lemma inputsPrefix_correct (n k : ℕ) (h : k ≤ n) (x : Fin n → Bool) (i : Fin k) :
    AIG.denote x ⟨(inputsPrefix n k h).1, (inputsPrefix n k h).2 i⟩ = x (i.castLE h) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [inputsPrefix, Fin.snoc_last]
      change AIG.denote x ((inputsPrefix n k (by omega)).1.mkAtom ⟨k, by omega⟩) = _
      rw [AIG.denote_mkAtom]
      rfl
    · simp only [inputsPrefix, Fin.snoc_castSucc]
      rw [AIG.LawfulOperator.denote_cast_entry (f := @AIG.mkAtom (Fin n) _ _)
        (entry := ⟨(inputsPrefix n k (by omega)).1, (inputsPrefix n k (by omega)).2 j⟩)]
      exact ih (by omega) j

def inputs (n : ℕ) := inputsPrefix n n le_rfl

lemma inputs_size (n : ℕ) : (inputs n).1.decls.size = n+1 := inputsPrefix_size ..

lemma inputs_correct (n : ℕ) (x : Fin n → Bool) (i : Fin n) :
    AIG.denote x ⟨(inputs n).1, (inputs n).2 i⟩ = x i := inputsPrefix_correct ..

/-- A vector of ordinary references; this constructor emits no graph nodes. -/
def refVector {α : Type} [Hashable α] [DecidableEq α] {g : AIG α} {w : ℕ}
    (f : Fin w → AIG.Ref g) : AIG.RefVec g w where
  refs := Vector.ofFn (fun i => AIG.Fanin.mk (f i).gate (f i).invert)
  hrefs := by intro i hi; simpa using (f ⟨i,hi⟩).hgate

lemma refVector_get {α : Type} [Hashable α] [DecidableEq α] {g : AIG α} {w : ℕ}
    (f : Fin w → AIG.Ref g) (i : ℕ) (hi : i < w) :
    (refVector f).get i hi = f ⟨i,hi⟩ := by
  simp [refVector, AIG.RefVec.get, AIG.Fanin.gate_mk, AIG.Fanin.invert_mk]

end ExactQuantumFactoring.AIGCompiler

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BitEncoding
section

namespace OAI

section
open scoped BigOperators

namespace ExactQuantumFactoring

/-- Little-endian computational wires, with the same bit ordering as the
manuscript and input/output interface. -/
def bitsValue : {b : ℕ} → (Fin b → Bool) → BitVec b
  | 0, _ => 0
  | b+1, x => BitVec.cons (x (Fin.last b)) (bitsValue (fun i => x i.castSucc))

lemma bitsValue_bit {b : ℕ} (x : Fin b → Bool) (i : Fin b) :
    (bitsValue x).getLsbD i.val = x i := by
  induction b with
  | zero => exact Fin.elim0 i
  | succ b ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [bitsValue, Fin.val_last, BitVec.getLsbD_cons, ite_true]
    · simp only [bitsValue, BitVec.getLsbD_cons, Fin.val_castSucc,
        ite_eq_right (Nat.ne_of_lt j.isLt)]
      exact ih _ j

lemma bitsValue_bits {b : ℕ} (x : BitVec b) :
    bitsValue (fun i : Fin b => x.getLsbD i.val) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact bitsValue_bit _ ⟨i,hi⟩

def bitsEquiv (b : ℕ) : (Fin b → Bool) ≃ BitVec b where
  toFun := bitsValue
  invFun := fun x i => x.getLsbD i.val
  left_inv := by intro x; funext i; exact bitsValue_bit x i
  right_inv := bitsValue_bits

end ExactQuantumFactoring

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BitArithmetic
section

namespace OAI

section
open scoped BigOperators

namespace ExactQuantumFactoring
namespace BitArithmetic
open Std.Sat Std.Tactic.BVDecide.BVExpr.bitblast
open AIGCompiler BooleanNetwork

/-- The two actual little-endian input words of the bitblaster. -/
def binaryInputs (w : ℕ) : AIG.BinaryRefVec (inputs (w+w)).1 w :=
  ⟨refVector (fun i => (inputs (w+w)).2 (i.castAdd w)),
   refVector (fun i => (inputs (w+w)).2 (Fin.natAdd w i))⟩

def leftWord {w : ℕ} (x : Fin (w+w) → Bool) : BitVec w :=
  bitsValue (fun i => x (i.castAdd w))
def rightWord {w : ℕ} (x : Fin (w+w) → Bool) : BitVec w :=
  bitsValue (fun i => x (Fin.natAdd w i))

lemma binaryInputs_left (w : ℕ) (x : Fin (w+w) → Bool) (i : ℕ) (hi : i < w) :
    AIG.denote x ⟨(inputs (w+w)).1, (binaryInputs w).lhs.get i hi⟩ =
      (leftWord x).getLsbD i := by
  rw [binaryInputs, refVector_get, inputs_correct]
  exact (bitsValue_bit (fun j => x (j.castAdd w)) ⟨i,hi⟩).symm

lemma binaryInputs_right (w : ℕ) (x : Fin (w+w) → Bool) (i : ℕ) (hi : i < w) :
    AIG.denote x ⟨(inputs (w+w)).1, (binaryInputs w).rhs.get i hi⟩ =
      (rightWord x).getLsbD i := by
  rw [binaryInputs, refVector_get, inputs_correct]
  exact (bitsValue_bit (fun j => x (Fin.natAdd w j)) ⟨i,hi⟩).symm

def add (w : ℕ) : BooleanNetwork (w+w) w :=
  let res := blastAdd (inputs (w+w)).1 (binaryInputs w)
  compileVec res.aig res.vec

lemma add_correct (w : ℕ) (x : Fin (w+w) → Bool) (i : Fin w) :
    (add w).eval x i = (leftWord x + rightWord x).getLsbD i.val := by
  rw [add, compileVec_correct]
  exact denote_blastAdd _ _ _ _ _ (binaryInputs_left w x) (binaryInputs_right w x) _ _

def mul (w : ℕ) : BooleanNetwork (w+w) w :=
  let res := blastMul (inputs (w+w)).1 (binaryInputs w)
  compileVec res.aig res.vec

lemma mul_correct (w : ℕ) (x : Fin (w+w) → Bool) (i : Fin w) :
    (mul w).eval x i = (leftWord x * rightWord x).getLsbD i.val := by
  rw [mul, compileVec_correct]
  exact denote_blastMul _ _ _ _ _ (binaryInputs_left w x) (binaryInputs_right w x) _ _

lemma add_count (w : ℕ) : (add w).net.count ≤ 86*w+6 := by
  have h := compileVec_count (blastAdd (inputs (w+w)).1 (binaryInputs w)).aig
    (blastAdd (inputs (w+w)).1 (binaryInputs w)).vec
  have hs := AIGBounds.add_size (inputs (w+w)).1 (binaryInputs w)
  rw [inputs_size] at hs
  dsimp only [add]
  omega

lemma mul_count (w : ℕ) : (mul w).net.count ≤ 90*w*w+14*w+6 := by
  have h := compileVec_count (blastMul (inputs (w+w)).1 (binaryInputs w)).aig
    (blastMul (inputs (w+w)).1 (binaryInputs w)).vec
  have hs := AIGBounds.mul_size (inputs (w+w)).1 (binaryInputs w)
  rw [inputs_size] at hs
  dsimp only [mul]
  nlinarith

end BitArithmetic
end ExactQuantumFactoring

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BitArithmeticDivision
section

namespace OAI

section
open scoped BigOperators

namespace ExactQuantumFactoring.BitArithmetic
open Std.Sat Std.Tactic.BVDecide.BVExpr.bitblast
open AIGCompiler BooleanNetwork

def mod (w : ℕ) : BooleanNetwork (w+w) w :=
  let res := blastUmod (inputs (w+w)).1 (binaryInputs w)
  compileVec res.aig res.vec

lemma mod_correct (w : ℕ) (x : Fin (w+w) → Bool) (i : Fin w) :
    (mod w).eval x i = (leftWord x % rightWord x).getLsbD i.val := by
  rw [mod, compileVec_correct]
  exact denote_blastUmod _ _ _ _ _ (binaryInputs_left w x) (binaryInputs_right w x) _ _

lemma mod_count (w : ℕ) : (mod w).net.count ≤ 216*w*w+56*w+6 := by
  have h := compileVec_count (blastUmod (inputs (w+w)).1 (binaryInputs w)).aig
    (blastUmod (inputs (w+w)).1 (binaryInputs w)).vec
  have hs := AIGBounds.mod_size (inputs (w+w)).1 (binaryInputs w)
  rw [inputs_size] at hs
  dsimp only [mod]
  nlinarith

end ExactQuantumFactoring.BitArithmetic

end

end OAI

end

-- OAI.Computability.QuantumFactoring.WordNetworks
section

namespace OAI

section
open scoped BigOperators

namespace ExactQuantumFactoring
open scoped BigOperators
namespace BitArithmetic
open BooleanNetwork

lemma leftWord_append {w : ℕ} (a b : Basis w) : leftWord (Fin.append a b) = bitsValue a := by
  simp [leftWord]
lemma rightWord_append {w : ℕ} (a b : Basis w) : rightWord (Fin.append a b) = bitsValue b := by
  simp only [rightWord, Fin.append_right]

lemma mul_word (w : ℕ) (a b : Basis w) :
    bitsValue ((mul w).eval (Fin.append a b)) = bitsValue a * bitsValue b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [show (bitsValue ((mul w).eval (Fin.append a b))).getLsbD i =
    (mul w).eval (Fin.append a b) ⟨i,hi⟩ from bitsValue_bit _ ⟨i,hi⟩,
    mul_correct, leftWord_append, rightWord_append]

lemma mod_word (w : ℕ) (a b : Basis w) :
    bitsValue ((mod w).eval (Fin.append a b)) = bitsValue a % bitsValue b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [show (bitsValue ((mod w).eval (Fin.append a b))).getLsbD i =
    (mod w).eval (Fin.append a b) ⟨i,hi⟩ from bitsValue_bit _ ⟨i,hi⟩,
    mod_correct, leftWord_append, rightWord_append]

lemma add_word (w : ℕ) (a b : Basis w) :
    bitsValue ((add w).eval (Fin.append a b)) = bitsValue a + bitsValue b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [show (bitsValue ((add w).eval (Fin.append a b))).getLsbD i =
    (add w).eval (Fin.append a b) ⟨i,hi⟩ from bitsValue_bit _ ⟨i,hi⟩,
    add_correct, leftWord_append, rightWord_append]

lemma bitsValue_append_zero {w t : ℕ} (x : Basis w) :
    bitsValue (Fin.append x (fun _ : Fin t => false)) = (bitsValue x).setWidth (w+t) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [show (bitsValue (Fin.append x (fun _ : Fin t => false))).getLsbD i =
    Fin.append x (fun _ => false) ⟨i,hi⟩ from bitsValue_bit _ ⟨i,hi⟩,
    BitVec.getLsbD_setWidth]
  simp only [hi, decide_true, Bool.true_and]
  by_cases hw : i < w
  · have he : (⟨i,hi⟩ : Fin (w+t)) = (⟨i,hw⟩ : Fin w).castAdd t := Fin.ext rfl
    rw [he, Fin.append_left]
    exact (bitsValue_bit x ⟨i,hw⟩).symm
  · have he : (⟨i,hi⟩ : Fin (w+t)) = Fin.natAdd w (⟨i-w,by omega⟩ : Fin t) := by
      apply Fin.ext
      simp only [Fin.val_natAdd]
      omega
    rw [he, Fin.append_right, BitVec.getLsbD_of_ge _ _ (by omega)]

lemma padRight_word (w t : ℕ) (x : Basis w) :
    bitsValue ((padRight w t).eval x) = (bitsValue x).setWidth (w+t) := by
  rw [eval_padRight, bitsValue_append_zero]

lemma bitsValue_take {w t : ℕ} (x : Basis (w+t)) :
    bitsValue (x ∘ (Fin.castAdd t)) = (bitsValue x).setWidth w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [show (bitsValue (x ∘ Fin.castAdd t)).getLsbD i = x ((⟨i,hi⟩ : Fin w).castAdd t) from
    bitsValue_bit _ ⟨i,hi⟩, BitVec.getLsbD_setWidth]
  simp only [hi, decide_true, Bool.true_and]
  exact (bitsValue_bit x ((⟨i,hi⟩ : Fin w).castAdd t)).symm

lemma setWidth_toNat_of_le {w t : ℕ} (h : w ≤ t) (x : BitVec w) :
    (x.setWidth t).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
  exact lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) h)

/-- A word of constants uses at most one Boolean node per output bit. -/
def wordConstant {n : ℕ} {w : ℕ} (v : BitVec w) : BooleanNetwork n w :=
  vector (fun i => constant (v.getLsbD i.val))

lemma wordConstant_eval {n w : ℕ} (v : BitVec w) (x : Basis n) :
    bitsValue ((wordConstant v).eval x) = v := by
  have he : (wordConstant (n := n) v).eval x = fun i => v.getLsbD i.val := by
    funext i
    simp [wordConstant]
  rw [he, bitsValue_bits]

lemma wordConstant_count {n w : ℕ} (v : BitVec w) :
    (wordConstant (n := n) v).net.count = w := by
  simp [wordConstant]

end BitArithmetic
end ExactQuantumFactoring

end

end OAI

end

-- OAI.Computability.QuantumFactoring.ModularMultiply
section

namespace OAI

section
open scoped BigOperators

namespace ExactQuantumFactoring.BitArithmetic
open BooleanNetwork

/-- Full double-width product followed by full double-width remainder, with no
word overflow. The narrow remainder is valid because the modulus is a word. -/
def mulMod {n w : ℕ} (a b m : BooleanNetwork n w) : BooleanNetwork n w :=
  let p := ((a.comp (padRight w w)).pair (b.comp (padRight w w))).comp (mul (w+w))
  ((p.pair (m.comp (padRight w w))).comp (mod (w+w))).rewire (Fin.castAdd w)

lemma mulMod_count {n w : ℕ} (a b m : BooleanNetwork n w) :
    (mulMod a b m).net.count ≤
      a.net.count + b.net.count + m.net.count + (1224*w*w+143*w+12) := by
  have h₁ := mul_count (w+w)
  have h₂ := mod_count (w+w)
  simp only [mulMod, count_rewire, count_comp, count_pair, count_padRight]
  nlinarith

lemma mulMod_word {n w : ℕ} (a b m : BooleanNetwork n w) (x : Basis n)
    (hm : 0 < (bitsValue (m.eval x)).toNat) :
    (bitsValue ((mulMod a b m).eval x)).toNat =
      (bitsValue (a.eval x)).toNat * (bitsValue (b.eval x)).toNat %
        (bitsValue (m.eval x)).toNat := by
  simp only [mulMod, eval_rewire, eval_comp, eval_pair]
  rw [bitsValue_take, mod_word, BitVec.toNat_setWidth, BitVec.toNat_umod,
    mul_word, BitVec.toNat_mul]
  simp only [padRight_word, setWidth_toNat_of_le (by omega : w ≤ w+w)]
  have hp : (bitsValue (a.eval x)).toNat * (bitsValue (b.eval x)).toNat < 2^(w+w) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (bitsValue (a.eval x)).isLt
      (bitsValue (b.eval x)).isLt
  rw [Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt]
  exact (Nat.mod_lt _ hm).trans (bitsValue (m.eval x)).isLt

/-- A word mux shares previously computed word outputs via fanout; it does not
recompute the operand circuit separately at every bit. -/
def wordMux {n w : ℕ} (c : BooleanNetwork n 1) (a b : BooleanNetwork n w) :
    BooleanNetwork n w :=
  ((c.pair a).pair b).comp (vector (fun i =>
    mux (bit ⟨0,by omega⟩) (bit ⟨1+i.val,by omega⟩)
      (bit ⟨1+w+i.val,by omega⟩)))

end ExactQuantumFactoring.BitArithmetic

end

end OAI

end

-- OAI.Computability.QuantumFactoring.WordBlocks
section

namespace OAI

section
open scoped BigOperators

namespace ExactQuantumFactoring.BitArithmetic
open BooleanNetwork
open scoped BigOperators

/-- Consecutive fixed-width words; construction duplicates a word network at
most w times and so has a direct polynomial-size bound. -/
def wordBlocks {n s w : ℕ} (f : Fin s → BooleanNetwork n w) : BooleanNetwork n (s*w) :=
  vector (fun k => (f (finProdFinEquiv.symm k).1).rewire
    (fun _ => (finProdFinEquiv.symm k).2))

def block {s w : ℕ} (x : Basis (s*w)) (i : Fin s) : Basis w :=
  fun j => x (finProdFinEquiv (i,j))

def blockNet (s w : ℕ) (i : Fin s) : BooleanNetwork (s*w) w :=
  select (fun j => finProdFinEquiv (i,j))

@[simp] lemma blockNet_eval {s w : ℕ} (i : Fin s) (x : Basis (s*w)) :
    (blockNet s w i).eval x = block x i := rfl
@[simp] lemma blockNet_count {s w : ℕ} (i : Fin s) : (blockNet s w i).net.count=0 := rfl

lemma wordBlocks_eval {n s w : ℕ} (f : Fin s → BooleanNetwork n w) (x : Basis n) (i : Fin s) :
    block ((wordBlocks f).eval x) i=(f i).eval x := by
  funext j
  simp only [block,wordBlocks,eval_vector,eval_rewire,Function.comp_apply,Equiv.symm_apply_apply]

lemma wordBlocks_count {n s w c : ℕ} (f : Fin s → BooleanNetwork n w)
    (h : ∀ i, (f i).net.count ≤ c) : (wordBlocks f).net.count ≤ s*w*c := by
  apply count_vector_le
  intro i
  simpa only [count_rewire] using h (finProdFinEquiv.symm i).1

/-- One extra carry bit before reduction avoids overflow even on noncanonical
coefficient representatives; all arrays use exactly as many bits as specified. -/
def addMod {n w : ℕ} (a b m : BooleanNetwork n w) : BooleanNetwork n w :=
  let p := ((a.comp (padRight w 1)).pair (b.comp (padRight w 1))).comp (add (w+1))
  ((p.pair (m.comp (padRight w 1))).comp (mod (w+1))).rewire (Fin.castAdd 1)

lemma addMod_count {n w : ℕ} (a b m : BooleanNetwork n w) :
    (addMod a b m).net.count ≤ a.net.count+b.net.count+m.net.count+
      216*(w+1)^2+142*(w+1)+15 := by
  have h₁ := add_count (w+1)
  have h₂ := mod_count (w+1)
  simp only [addMod,count_rewire,count_comp,count_pair,count_padRight]
  nlinarith

lemma addMod_value {n w : ℕ} (a b m : BooleanNetwork n w) (x : Basis n)
    (hm : 0 < (bitsValue (m.eval x)).toNat) :
    (bitsValue ((addMod a b m).eval x)).toNat =
      ((bitsValue (a.eval x)).toNat+(bitsValue (b.eval x)).toNat)%
        (bitsValue (m.eval x)).toNat := by
  simp only [addMod,eval_rewire,eval_comp,eval_pair]
  rw [bitsValue_take,mod_word,BitVec.toNat_setWidth,BitVec.toNat_umod,add_word,BitVec.toNat_add]
  simp only [padRight_word,setWidth_toNat_of_le (by omega : w ≤ w+1)]
  have hp : (bitsValue (a.eval x)).toNat+(bitsValue (b.eval x)).toNat < 2^(w+1) := by
    rw [pow_succ]
    have ha := (bitsValue (a.eval x)).isLt
    have hb := (bitsValue (b.eval x)).isLt
    omega
  rw [Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt]
  exact (Nat.mod_lt _ hm).trans (bitsValue (m.eval x)).isLt

/-- Linear-length modular accumulation, not a repeated expanded expression. -/
def sumMod {n w : ℕ} (m : BooleanNetwork n w) : List (BooleanNetwork n w) → BooleanNetwork n w
  | [] => wordConstant 0
  | a::as => addMod a (sumMod m as) m

lemma sumMod_value {n w : ℕ} (m : BooleanNetwork n w) (as : List (BooleanNetwork n w))
    (x : Basis n) (hm : 0 < (bitsValue (m.eval x)).toNat) :
    (bitsValue ((sumMod m as).eval x)).toNat =
      (as.map (fun a => (bitsValue (a.eval x)).toNat)).sum%(bitsValue (m.eval x)).toNat := by
  induction as with
  | nil => simp [sumMod,wordConstant_eval]
  | cons a as ih =>
    rw [sumMod,addMod_value _ _ _ _ hm,ih]
    simp only [List.map_cons,List.sum_cons,Nat.add_mod_mod]

lemma sumMod_count {n w c : ℕ} (m : BooleanNetwork n w) (as : List (BooleanNetwork n w))
    (h : ∀ a ∈ as, a.net.count ≤ c) :
    (sumMod m as).net.count ≤ w+as.length*(c+m.net.count+216*(w+1)^2+142*(w+1)+15) := by
  induction as with
  | nil => simp [sumMod,wordConstant_count]
  | cons a as ih =>
    have ha := h a (by simp)
    have hi := ih (fun b hb => h b (by simp [hb]))
    have hh := addMod_count a (sumMod m as) m
    simp only [sumMod,List.length_cons]
    nlinarith

end ExactQuantumFactoring.BitArithmetic

end

end OAI

end

-- OAI.Computability.QuantumFactoring.ArithmeticPredicates
section

namespace OAI

section
open scoped BigOperators

namespace ExactQuantumFactoring.BitArithmetic
open Std.Sat Std.Tactic.BVDecide
open AIGCompiler BooleanNetwork

def ult (w : ℕ) : BooleanNetwork (w+w) 1 :=
  let r := BVPred.mkUlt (inputs (w+w)).1 (binaryInputs w)
  compile r.aig (fun _ => r.ref)

def wordLt {n w : ℕ} (a b : BooleanNetwork n w) : BooleanNetwork n 1 :=
  (a.pair b).comp (ult w)

def wordLe {n w : ℕ} (a b : BooleanNetwork n w) : BooleanNetwork n 1 :=
  (wordLt b a).bnot

def wordEq (w : ℕ) : BooleanNetwork (w+w) 1 :=
  ((ult w).bor (((select (Fin.addCases (Fin.natAdd w) (Fin.castAdd w))).comp (ult w)))).bnot

end ExactQuantumFactoring.BitArithmetic

end

end OAI

end

-- OAI.Computability.QuantumFactoring.WordResize
section

namespace OAI

section
open scoped BigOperators

namespace ExactQuantumFactoring.BitArithmetic
open BooleanNetwork

/-- Ordinary zero extension/truncation, without copying a word circuit once per bit. -/
def resizeWord (u w : ℕ) : BooleanNetwork u w :=
  vector (fun i => if h : i.val<u then bit ⟨i.val,h⟩ else constant false)

end ExactQuantumFactoring.BitArithmetic

end

end OAI

end

-- OAI.Computability.VPVNP.PerronSimplex
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

/-- Exponents of the monomials of total degree at most `d` in `m` variables. -/
abbrev Simplex (m d : ℕ) := {e : Fin m → Fin (d + 1) // ∑ i, (e i).val ≤ d}

/-- Degree bound on each of the two input blocks. -/
def perronRadius (m D : ℕ) : ℕ := (2 * (D + 1)) ^ m

/-- Total degree bound on the resulting polynomial relation. -/
def perronSimplexBound (m D : ℕ) : ℕ := 2 * perronRadius m D

/-- Divide each exponent by `q`, keeping both quotient and remainder. -/
def divideSimplex {m d B q : ℕ} (hq : 0 < q) (hd : d ≤ B * q) :
    Simplex m d ↪ Simplex m B × (Fin m → Fin q) where
  toFun e := by
    have hsum : (∑ i, (e.val i).val / q) ≤ B := by
      apply Nat.le_of_mul_le_mul_right _ hq
      rw [Finset.sum_mul]
      exact (Finset.sum_le_sum fun i _ ↦ Nat.div_mul_le_self (e.val i).val q).trans
        (e.prop.trans hd)
    let quotient (i : Fin m) : Fin (B + 1) := ⟨(e.val i).val / q, Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun j _ ↦ Nat.zero_le ((e.val j).val / q))
        (Finset.mem_univ i)).trans hsum)⟩
    exact (⟨quotient, hsum⟩, fun i ↦ ⟨(e.val i).val % q, Nat.mod_lt _ hq⟩)
  inj' := by
    intro e f h
    apply Subtype.ext
    funext i
    apply Fin.ext
    have hdiv : (e.val i).val / q = (f.val i).val / q :=
      congrArg (fun x : Simplex m B × (Fin m → Fin q) ↦ (x.1.val i).val) h
    have hmod : (e.val i).val % q = (f.val i).val % q :=
      congrArg (fun x : Simplex m B × (Fin m → Fin q) ↦ (x.2 i).val) h
    calc
      _ = (e.val i).val % q + q * ((e.val i).val / q) := (Nat.mod_add_div _ _).symm
      _ = _ := by rw [hmod, hdiv, Nat.mod_add_div]

end RadicalCertificate

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.PerronRelation
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

open MvPolynomial

variable {E : Type*} [Field E]

noncomputable def sourceDegree {m b : ℕ} (u : Fin (b + 1) × Simplex m b) :
    Fin (m + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons u.1.val fun i => (u.2.val i).val)

noncomputable def targetDegree {m T : ℕ} (v : Simplex m T) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (v.val i).val

end RadicalCertificate

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ShiftedPairing
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

section

open Set

variable {R I J K : Type*} [CommRing R] [LinearOrder I] [LinearOrder J] [LinearOrder K]

/-- Matrix of the size-`m` minors, with each index set in increasing order. -/
noncomputable def compound (m : ℕ) (A : Matrix I J R) :
    Matrix (powersetCard I m) (powersetCard J m) R :=
  fun s t ↦ (A.submatrix (powersetCard.ofFinEmbEquiv.symm s)
    (powersetCard.ofFinEmbEquiv.symm t)).det

variable [Fintype I] [Fintype J] [Fintype K]

end

open scoped BigOperators Matrix
open Set.powersetCard

/-- A sector of Fock states with fixed occupation number and bounded doubled energy. -/
def doubledSectorEnergy {n m : ℕ} (I : Set.powersetCard (Fin n) m) : ℕ :=
  ∑ k : Fin m, (2 * (ofFinEmbEquiv.symm I k).val + 1)

/-- The states with exactly `m` occupied modes among the first `n` and doubled energy at most
`bound`. -/
abbrev EnergySector (n m bound : ℕ) :=
  {I : Set.powersetCard (Fin n) m // doubledSectorEnergy I ≤ bound}

/-- Enumerating the modes in increasing order preserves the total doubled energy. -/
theorem doubledSectorEnergy_eq_sum {n m : ℕ} (I : Set.powersetCard (Fin n) m) :
    doubledSectorEnergy I = ∑ i ∈ I.val, (2 * i.val + 1) := by
  have hc : I.val.card = m := I.prop
  calc
    doubledSectorEnergy I =
        ∑ i ∈ Finset.univ.map (I.val.orderEmbOfFin hc).toEmbedding, (2 * i.val + 1) := by
      rw [Finset.sum_map]
      rfl
    _ = _ := by rw [Finset.map_orderEmbOfFin_univ I.val hc]

/-- A nonvacuum fermionic state in the energy ball of doubled radius `B`. -/
abbrev BoundedState (B : ℕ) :=
  {S : Finset ℕ // S.Nonempty ∧ ∑ i ∈ S, (2 * i + 1) ≤ B}

def sectorState {B : ℕ} (s : Σ m : Fin B, EnergySector B (m.val + 1) B) :
    BoundedState B := by
  rcases s with ⟨m, I, hI⟩
  refine ⟨I.val.map Fin.valEmbedding, Finset.card_pos.mp ?_, ?_⟩
  · rw [Finset.card_map, I.prop]
    omega
  · rw [Finset.sum_map]
    exact (doubledSectorEnergy_eq_sum I ▸ hI)

theorem sectorState_injective (B : ℕ) : Function.Injective (@sectorState B) := by
  rintro ⟨m, I, hI⟩ ⟨k, J, hJ⟩ h
  have hval : I.val = J.val := Finset.map_injective Fin.valEmbedding (congrArg Subtype.val h)
  have hmk : m = k := Fin.ext (by simpa [I.prop, J.prop] using congrArg Finset.card hval)
  subst k
  have hIJ : I = J := Subtype.ext hval
  subst J
  rfl

theorem sectorState_surjective (B : ℕ) : Function.Surjective (@sectorState B) := by
  rintro ⟨S, hS, hEnergy⟩
  have hmode (i : ℕ) (hi : i ∈ S) : i < B := by
    have hle := Finset.single_le_sum (f := fun j => 2 * j + 1) (fun _ _ => Nat.zero_le _) hi
    omega
  have hpos : 0 < S.card := Finset.card_pos.mpr hS
  have hcard : S.card ≤ B := by
    simpa using (Finset.card_le_univ (S.attachFin hmode))
  let m : Fin B := ⟨S.card - 1, by omega⟩
  let I : Set.powersetCard (Fin B) (m.val + 1) := ⟨S.attachFin hmode, by
    change (S.attachFin hmode).card = S.card - 1 + 1
    rw [Finset.card_attachFin]
    omega⟩
  have hI : doubledSectorEnergy I ≤ B := by
    rw [doubledSectorEnergy_eq_sum]
    change ∑ i ∈ S.attachFin hmode, (2 * i.val + 1) ≤ B
    have h := Finset.sum_map (S.attachFin hmode) Fin.valEmbedding (fun i : ℕ => 2 * i + 1)
    rw [Finset.map_valEmbedding_attachFin] at h
    exact h ▸ hEnergy
  exact ⟨⟨m, I, hI⟩, Subtype.ext (Finset.map_valEmbedding_attachFin hmode)⟩

/-- Decompose the energy-bounded nonvacuum states into blocks by occupation number. -/
noncomputable def boundedStateEquivSectors (B : ℕ) :
    BoundedState B ≃ (Σ m : Fin B, EnergySector B (m.val + 1) B) :=
  (Equiv.ofBijective sectorState ⟨sectorState_injective B, sectorState_surjective B⟩).symm

@[simp]
theorem boundedStateEquivSectors_symm_val {B : ℕ}
    (s : Σ m : Fin B, EnergySector B (m.val + 1) B) :
    ((boundedStateEquivSectors B).symm s).val = s.2.val.val.map Fin.valEmbedding := by
  cases s with | mk m I => cases I; rfl

noncomputable instance (B : ℕ) : Fintype (BoundedState B) :=
  Fintype.ofEquiv _ (boundedStateEquivSectors B).symm

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueBox
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueBox

open scoped BigOperators Pointwise

variable {σ ι E : Type*} [CommSemiring E]

/-- Laurent exponent vectors, with `none` denoting the coordinate of `t`. -/
abbrev Exponent (σ : Type*) := Option σ → ℤ

/-- Finite Laurent polynomials in the coordinates of the curve chart. -/
abbrev Laurent (σ E : Type*) [CommSemiring E] := AddMonoidAlgebra E (Exponent σ)

/-- The support box of §10.2, with signed exponents allowed only in the last variable. -/
def InBox (H : ℕ) (e : Exponent σ) : Prop :=
  (- (H : ℤ) ≤ e none ∧ e none ≤ H) ∧ ∀ i, 0 ≤ e (some i) ∧ e (some i) ≤ H

/-- The radius of the box of tests, for degree bound `L` and sum of equation degrees `S`. -/
def radius (L S : ℕ) : ℕ := 4 * (L + S + 2)

/-- Including the exponent vectors of ordinary polynomials among signed vectors. -/
def polynomialExponents (ι : Type*) : (ι →₀ ℕ) →+ (ι → ℤ) where
  toFun e i := e i
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

/-- The polynomial chart equations embedded in the Laurent algebra. -/
noncomputable def toLaurent : MvPolynomial (Option σ) E →+* Laurent σ E :=
  AddMonoidAlgebra.mapDomainRingHom E (polynomialExponents _)

/-- The polynomial factor multiplying each test before Cartier extraction. -/
noncomputable def equationProduct [Fintype ι] (q : ℕ)
    (g : ι → MvPolynomial (Option σ) E) : Laurent σ E :=
  toLaurent (∏ i, g i ^ (q - 1))

/-- The exponent inspected to compute the coefficient at `d` in the Cartier extraction. -/
def sourceIndex (q : ℕ) (d : Exponent σ) : Exponent σ :=
  fun i => q * d i + (q : ℤ) - 1

theorem sourceIndex_injective {q : ℕ} (hq : 0 < q) :
    Function.Injective (sourceIndex (σ := σ) q) := by
  intro x y h
  funext i
  have hi := congrFun h i
  have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  apply mul_left_cancel₀ hq'
  change (q : ℤ) * x i + q - 1 = (q : ℤ) * y i + q - 1 at hi
  omega

/-- The coefficient operator of (10.2). The coefficient map is inverse Frobenius,
or the identity when `q` is a power of the coefficient field's cardinality. -/
noncomputable def extract (q : ℕ) (hq : 0 < q) (root : E →+* E) (f : Laurent σ E) :
    Laurent σ E := .ofCoeff
  ((f.coeff.comapDomain (sourceIndex q) (sourceIndex_injective hq).injOn).mapRange root root.map_zero)

/-- Coefficient rule for the Laurent-polynomial extraction. -/
theorem extract_coeff (q : ℕ) (hq : 0 < q) (root : E →+* E) (f : Laurent σ E)
    (d : Exponent σ) : (extract q hq root f).coeff d = root (f.coeff (sourceIndex q d)) := rfl

/-- The Laurent polynomial in a row of a residue pin matrix, as written in (10.3). -/
noncomputable def rowPolynomial [Fintype ι] (q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E) (a b : E)
    (e μ : Exponent σ) : Laurent σ E :=
  AddMonoidAlgebra.single μ a *
    extract q hq root (AddMonoidAlgebra.single e b * equationProduct q g)

/-- The coefficient of (10.3) before expressing it in the prime-field basis. -/
theorem rowPolynomial_coeff [Fintype ι] (q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E) (a b : E)
    (e μ k : Exponent σ) : (rowPolynomial q hq g root a b e μ).coeff k =
      a * root ((AddMonoidAlgebra.single e b * equationProduct q g).coeff
        (sourceIndex q (k - μ))) := by
  rw [rowPolynomial, AddMonoidAlgebra.coeff_single_mul_apply, extract_coeff]
  simp only [sub_eq_add_neg, add_comm k]

end ResidueBox

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueBoxIndex
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueBox

variable {σ : Type*}

/-- Index the signed parameter exponent by shifting it up by `H`, and retain the
nonnegative polynomial exponents as bounded natural numbers. -/
def boxEquiv (H : ℕ) :
    {e : Exponent σ // InBox H e} ≃ Fin (2 * H + 1) × (σ → Fin (H + 1)) where
  toFun x :=
    (⟨(x.1 none + H).toNat, by have := x.2.1.2; omega⟩,
     fun i => ⟨(x.1 (some i)).toNat, by have := (x.2.2 i).2; omega⟩)
  invFun y := ⟨fun i => match i with
    | none => (y.1.val : ℤ) - H
    | some k => (y.2 k).val, by
      constructor
      · have := y.1.isLt
        change - (H : ℤ) ≤ (y.1.val : ℤ) - H ∧ (y.1.val : ℤ) - H ≤ H
        omega
      · intro i
        have := (y.2 i).isLt
        change 0 ≤ ((y.2 i).val : ℤ) ∧ ((y.2 i).val : ℤ) ≤ H
        omega⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    cases i with
    | none =>
      change ((x.1 none + H).toNat : ℤ) - H = x.1 none
      have := x.2.1.1
      omega
    | some k =>
      change ((x.1 (some k)).toNat : ℤ) = x.1 (some k)
      exact Int.toNat_of_nonneg (x.2.2 k).1
  right_inv y := by
    apply Prod.ext
    · apply Fin.ext
      change (((y.1.val : ℤ) - H + H).toNat) = y.1.val
      simp
    · funext i
      apply Fin.ext
      exact Int.toNat_natCast _

/-- Finiteness of the actual subtype of box monomials used as row and column indices. -/
noncomputable instance boxFintype [Fintype σ] (H : ℕ) :
    Fintype {e : Exponent σ // InBox H e} := by
  classical
  exact Fintype.ofEquiv _ (boxEquiv H).symm

end ResidueBox

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueFourier
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open scoped BigOperators Classical

variable {ι E K : Type*} [Fintype ι] [Field E] [Field K]

/-- Evaluation of one Laurent monomial on a tuple of nonzero field elements. -/
def monomialValue (x : ι → Kˣ) (a : ι → ℤ) : K := ∏ i, (x i : K) ^ (a i)

/-- Evaluation after extending the field of coefficients. Exponents are signed in every
coordinate, so the last coordinate can represent the Laurent parameter. -/
noncomputable def gridValue (φ : E →+* K) (v : (ι → ℤ) →₀ E) (x : ι → Kˣ) : K :=
  ∑ a ∈ v.support, φ (v a) * monomialValue x a

variable [Fintype K]

end ResidueFourier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResiduePinsBasis
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResiduePins

open ResidueBox Module Matrix
open scoped Matrix BigOperators Classical

variable {σ ι β E k : Type*} [Field E] [Field k] [Algebra k E] [Fintype σ] [Fintype ι] [Fintype β]

/-- The basis labels in (10.1), consisting of a constant basis label and a box exponent. -/
abbrev Index (β σ : Type*) (H : ℕ) := β × {e : Exponent σ // InBox H e}

/-- The test with a given basis scalar and monomial exponent. -/
noncomputable def test (B : Basis β k E) {H : ℕ} (i : Index β σ H) : Laurent σ E :=
  AddMonoidAlgebra.single i.2.val (B i.1)

/-- The box-indexed pin vector of a linear functional. -/
noncomputable def pin (B : Basis β k E) (H : ℕ) (ℓ : Laurent σ E →ₗ[k] k) : Index β σ H → k :=
  fun i => ℓ (test B i)

/-- Prime-field-linear dependence of the entire matrix on the monomial scalar.
Each row is the coefficient vector of (10.3). -/
noncomputable def weights (B : Basis β k E) (H q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E) (μ : Exponent σ) :
    E →ₗ[k] Matrix (Index β σ H) (Index β σ H) k where
  toFun a i j := B.repr ((rowPolynomial q hq g root a (B i.1) i.2.val μ).coeff j.2.val) j.1
  map_add' a b := by
    ext i j
    simp only [rowPolynomial_coeff, add_mul, map_add, Finsupp.add_apply]
    rfl
  map_smul' r a := by
    ext i j
    simp only [rowPolynomial_coeff, smul_mul_assoc, map_smul, Finsupp.smul_apply]
    rfl

end ResiduePins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueAmbientCartier
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open ResidueBox
open scoped Classical

variable {K σ : Type*} [Field K] (p u : ℕ) [ExpChar K p] [PerfectRing K p]

/-- The ambient `Λ_q` of (10.2) for `q = p^u`. -/
noncomputable def ambientCartier (f : Laurent σ K) : Laurent σ K :=
  extract (p ^ u) (expChar_pow_pos K p u) (iterateFrobeniusEquiv K p u).symm.toRingHom f

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueAmbientJet
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open scoped BigOperators
open ResidueBox

variable {ι σ K B A : Type*}

/-- The chart algebra polynomial in the parameter variables and Laurent in the base parameter. -/
abbrev Mixed (σ K : Type*) [CommSemiring K] := AddMonoidAlgebra K ((σ → ℕ) × ℤ)

/-- The exponent embedding distinguishes the invertible parameter from the polynomial variables. -/
def mixedIndex : ((σ → ℕ) × ℤ) →+ Exponent σ where
  toFun e := fun i => i.elim e.2 (fun k => (e.1 k : ℤ))
  map_zero' := by funext i; cases i <;> simp
  map_add' x y := by funext i; cases i <;> simp

/-- Embedding of the mixed chart algebra in the full algebra of signed exponent vectors. -/
noncomputable def mixedToLaurent [CommSemiring K] : Mixed σ K →+* Laurent σ K :=
  AddMonoidAlgebra.mapDomainRingHom K mixedIndex

/-- The value of a monomial, with integer powers at the unit parameter. -/
def mixedMonomial [Fintype σ] [CommRing B] (v : σ → B) (t : Bˣ) :
    Multiplicative ((σ → ℕ) × ℤ) →* B where
  toFun e := (↑(t ^ e.toAdd.2) : B) * ∏ i, v i ^ e.toAdd.1 i
  map_one' := by simp
  map_mul' e d := by
    change (↑(t ^ (e.toAdd.2 + d.toAdd.2)) : B) * ∏ i, v i ^ (e.toAdd.1 i + d.toAdd.1 i) = _
    simp only [zpow_add, Units.val_mul, pow_add, Finset.prod_mul_distrib]
    ring

/-- Evaluation on the affine chart, permitting the polynomial variables to vanish. -/
noncomputable def mixedEval [Fintype σ] [CommRing K] [CommRing B]
    (φ : K →+* B) (v : σ → B) (t : Bˣ) : Mixed σ K →+* B :=
  AddMonoidAlgebra.liftNCRingHom φ (mixedMonomial v t) (fun _ _ => Commute.all _ _)

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResiduePinsEval
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResiduePins

open Residue ResidueBox
open scoped BigOperators Classical

variable {σ E A : Type*} [CommSemiring E]

/-- The Laurent coefficient array is polynomial in all the non-parameter coordinates. -/
def chartSupported (f : Laurent σ E) : Prop := ∀ d ∈ f.coeff.support, ∀ i, 0 ≤ d (some i)

theorem mixedIndex_injective : Function.Injective (mixedIndex (σ := σ)) := by
  intro e d h
  apply Prod.ext
  · funext i
    exact Int.ofNat_inj.mp (congrFun h (some i))
  · exact congrFun h none

/-- Retain exactly the coefficients indexed by the mixed chart monomials. -/
noncomputable def restrictChart : Laurent σ E →+ Mixed σ E :=
  AddMonoidAlgebra.comapDomainAddMonoidHom mixedIndex mixedIndex_injective

variable [Fintype σ]

/-- The additive extension of mixed-chart evaluation to signed exponent arrays. -/
noncomputable def evaluate {F : Type*} [CommRing F] [CommRing A]
    (φ : F →+* A) (x : σ → A) (t : Aˣ) : Laurent σ F →+ A :=
  (mixedEval φ x t).toAddMonoidHom.comp restrictChart

end ResiduePins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueLaurent
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open HahnSeries
open scoped LaurentSeries PowerSeries

variable {K : Type*} [Field K]

theorem frobenius_shift (p u : ℕ) [ExpChar K p] (D : LaurentSeries K) :
    D ^ p ^ u =
      single ((p ^ u : ℕ) * D.order : ℤ) 1 *
      ofPowerSeries ℤ K (PowerSeries.map (iterateFrobenius K p u)
        (PowerSeries.expand (p ^ u) (expChar_pow_pos K p u).ne' D.powerSeriesPart)) := by
  have hmap : PowerSeries.map (iterateFrobenius K p u)
      (PowerSeries.expand (p ^ u) (expChar_pow_pos K p u).ne' D.powerSeriesPart) =
      D.powerSeriesPart ^ p ^ u :=
    MvPowerSeries.map_iterateFrobenius_expand p (expChar_pos K p).ne' D.powerSeriesPart u
  rw [hmap, map_pow,
    ← one_pow (p ^ u) (M := K), ← nsmul_eq_mul, ← single_pow, ← mul_pow]
  congr 1
  exact D.single_order_mul_powerSeriesPart.symm

/-- Frobenius raises the coefficient to the same power and multiplies its index by that power. -/
theorem coeff_pow_frobenius_mul (p u : ℕ) [ExpChar K p] (D : LaurentSeries K) (i : ℤ) :
    (D ^ p ^ u).coeff ((p ^ u : ℕ) * i) = D.coeff i ^ p ^ u := by
  let q := p ^ u
  have hq := expChar_pow_pos K p u
  have hq' : 0 < (q : ℤ) := by exact_mod_cast hq
  by_cases h : i < D.order
  · rw [coeff_eq_zero_of_lt_order h, zero_pow hq.ne', coeff_eq_zero_of_lt_order]
    rw [order_pow, nsmul_eq_mul]
    exact mul_lt_mul_of_pos_left h hq'
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, i = D.order + k := ⟨(i - D.order).toNat, by omega⟩
    rw [hk, frobenius_shift p u D, coeff_single_mul, one_mul,
      show ((p ^ u : ℕ) : ℤ) * (D.order + k) - (p ^ u : ℕ) * D.order =
        (↑((p ^ u) * k) : ℤ) by push_cast; ring, ofPowerSeries_apply_coeff,
      PowerSeries.coeff_map, PowerSeries.coeff_expand_mul, LaurentSeries.powerSeriesPart_coeff]
    rfl

/-- All other Laurent coefficients of a Frobenius power vanish. -/
theorem coeff_pow_frobenius_of_not_dvd (p u : ℕ) [ExpChar K p] (D : LaurentSeries K) (i : ℤ)
    (hi : ¬ ((p ^ u : ℕ) : ℤ) ∣ i) : (D ^ p ^ u).coeff i = 0 := by
  by_cases h : i < ((p ^ u : ℕ) : ℤ) * D.order
  · apply coeff_eq_zero_of_lt_order
    simpa [order_pow, nsmul_eq_mul] using h
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, i - ((p ^ u : ℕ) : ℤ) * D.order = k :=
      ⟨(i - ((p ^ u : ℕ) : ℤ) * D.order).toNat, by omega⟩
    have hd : ¬ p ^ u ∣ k := by
      intro hd
      apply hi
      rw [← sub_add_cancel i (((p ^ u : ℕ) : ℤ) * D.order), hk]
      exact dvd_add (Int.natCast_dvd_natCast.mpr hd) (dvd_mul_right _ _)
    rw [frobenius_shift p u D, coeff_single_mul, one_mul, hk, ofPowerSeries_apply_coeff,
      PowerSeries.coeff_map, PowerSeries.coeff_expand_of_not_dvd _ _ _ hd, map_zero]

variable (p u : ℕ) [ExpChar K p] [PerfectRing K p]

/-- The Cartier operator on the coefficients of differentials in κ((s)) ds, for q = pᵘ. -/
noncomputable def cartier (η : LaurentSeries K) : LaurentSeries K :=
  ofSuppBddBelow (fun i : ℤ => (iterateFrobeniusEquiv K p u).symm
    (η.coeff ((p ^ u : ℕ) * i + (p ^ u : ℕ) - 1))) <| by
    refine ⟨min 0 η.order - 1, fun i hi => ?_⟩
    contrapose! hi
    rw [Function.notMem_support, coeff_eq_zero_of_lt_order, map_zero]
    have hq : (1 : ℤ) ≤ ((p ^ u : ℕ) : ℤ) := by exact_mod_cast expChar_pow_pos K p u
    have hi' : i + 1 ≤ 0 := by omega
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq) hi', min_le_right 0 η.order]

/-- The coefficient of sⁱ in the extracted differential. -/
theorem cartier_coeff (η : LaurentSeries K) (i : ℤ) :
    (cartier p u η).coeff i = (iterateFrobeniusEquiv K p u).symm
      (η.coeff ((p ^ u : ℕ) * i + (p ^ u : ℕ) - 1)) := rfl

/-- Residue of the differential η(s) ds at the chosen uniformizer. -/
def res (η : LaurentSeries K) : K := η.coeff (-1)

/-- Absolute trace of the Laurent residue, the functional used for the pins. -/
noncomputable def tracedRes [Algebra (ZMod p) K] (η : LaurentSeries K) : ZMod p :=
  Algebra.trace (ZMod p) K (res η)

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueLaurentJet
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open HahnSeries
open scoped LaurentSeries

variable {K : Type*} [Field K] (p u : ℕ) [ExpChar K p] [PerfectRing K p]

/-- The Laurent uniformizer s. -/
noncomputable def parameter (K : Type*) [Field K] : LaurentSeries K := single 1 1

theorem parameter_pow (r : ℕ) : parameter K ^ r = single (r : ℤ) 1 := by
  simp [parameter, single_pow]

/-- The q-th roots of the coefficients in a fixed exponent class r modulo q. -/
noncomputable def sectionSeries (r : ℕ) (D : LaurentSeries K) : LaurentSeries K :=
  cartier p u (single (((p ^ u : ℕ) : ℤ) - 1 - r) 1 * D)

/-- Laurent coefficient formula for a Frobenius coordinate. -/
theorem sectionSeries_coeff (r : ℕ) (D : LaurentSeries K) (k : ℤ) :
    (sectionSeries p u r D).coeff k =
      (iterateFrobeniusEquiv K p u).symm (D.coeff ((p ^ u : ℕ) * k + r)) := by
  rw [sectionSeries, cartier_coeff, coeff_single_mul, one_mul]
  congr 2
  ring

theorem sectionSeries_add (r : ℕ) (D E : LaurentSeries K) :
    sectionSeries p u r (D + E) = sectionSeries p u r D + sectionSeries p u r E := by
  ext k
  simp only [sectionSeries_coeff, coeff_add, map_add]

theorem sectionSeries_zero (r : ℕ) : sectionSeries p u r (0 : LaurentSeries K) = 0 := by
  ext k
  simp only [sectionSeries_coeff, coeff_zero, map_zero]

omit [ExpChar K p] [PerfectRing K p] in
theorem section_term_coeff (r : ℕ) (U : LaurentSeries K) (k : ℤ) :
    (parameter K ^ r * U ^ p ^ u).coeff k = (U ^ p ^ u).coeff (k - r) := by
  rw [parameter_pow, coeff_single_mul, one_mul]

omit [PerfectRing K p] in
theorem section_term_other (r : ℕ) (U : LaurentSeries K) (k : ℤ)
    (hr : r < p ^ u) (hk : k % (p ^ u : ℕ) ≠ r) :
    (parameter K ^ r * U ^ p ^ u).coeff k = 0 := by
  rw [section_term_coeff]
  apply coeff_pow_frobenius_of_not_dvd
  rintro ⟨a, ha⟩
  apply hk
  rw [show k = r + (p ^ u : ℕ) * a by omega, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hr)]

/-- Unique reconstruction of a Laurent series from all its q Frobenius coordinates. -/
theorem sum_sections (D : LaurentSeries K) :
    ∑ r ∈ Finset.range (p ^ u), parameter K ^ r * sectionSeries p u r D ^ p ^ u = D := by
  ext k
  let q : ℤ := (p ^ u : ℕ)
  have hq : 0 < q := by dsimp [q]; exact_mod_cast expChar_pow_pos K p u
  let r := (k % q).toNat
  have hr : (r : ℤ) = k % q := Int.toNat_of_nonneg (Int.emod_nonneg _ hq.ne')
  have hr' : r < p ^ u := by
    exact_mod_cast (show (r : ℤ) < ((p ^ u : ℕ) : ℤ) from hr.trans_lt (Int.emod_lt_of_pos _ hq))
  rw [coeff_sum, Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr hr')]
  · rw [section_term_coeff, hr]
    have hkr : q * (k / q) + k % q = k := Int.mul_ediv_add_emod k q
    rw [show k - k % q = q * (k / q) by omega, coeff_pow_frobenius_mul, sectionSeries_coeff,
      hr, hkr]
    exact (iterateFrobeniusEquiv K p u).apply_symm_apply _
  · intro b hb hbr
    apply section_term_other p u b _ k (Finset.mem_range.mp hb)
    rw [← hr]
    exact_mod_cast hbr.symm

theorem section_coordinate (r i : ℕ) (hr : r < p ^ u) (hi : i < p ^ u)
    (U : LaurentSeries K) :
    sectionSeries p u i (parameter K ^ r * U ^ p ^ u) = if i = r then U else 0 := by
  ext k
  rw [sectionSeries_coeff]
  by_cases h : i = r
  · subst i
    rw [ite_eq_left rfl, section_term_coeff, add_sub_cancel_right, coeff_pow_frobenius_mul]
    exact (iterateFrobeniusEquiv K p u).symm_apply_apply _
  · rw [ite_eq_right h, section_term_other p u r U _ hr, map_zero, coeff_zero]
    rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _)
      (by exact_mod_cast hi)]
    exact_mod_cast h

variable {R : Type*} [CommRing R]

/-- Evaluation of the Frobenius expansion at v in a coefficient algebra. -/
noncomputable def jetAdd (f : LaurentSeries K →+* R) (v : R) : LaurentSeries K →+ R where
  toFun D := ∑ r ∈ Finset.range (p ^ u), v ^ r * f (sectionSeries p u r D ^ p ^ u)
  map_zero' := by simp [sectionSeries_zero, zero_pow (expChar_pow_pos K p u).ne']
  map_add' D E := by
    have : ExpChar (LaurentSeries K) p :=
      expChar_of_injective_ringHom (f := HahnSeries.C) HahnSeries.C_injective p
    simp only [sectionSeries_add, add_pow_expChar_pow, map_add, mul_add, Finset.sum_add_distrib]

theorem jetAdd_term (f : LaurentSeries K →+* R) (v : R)
    (r : ℕ) (hr : r < p ^ u) (U : LaurentSeries K) :
    jetAdd p u f v (parameter K ^ r * U ^ p ^ u) = v ^ r * f (U ^ p ^ u) := by
  change ∑ i ∈ Finset.range _, _ = _
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr hr)]
  · rw [section_coordinate p u r r hr hr, ite_eq_left rfl]
  · intro i hi hir
    rw [section_coordinate p u r i hr (Finset.mem_range.mp hi), ite_eq_right hir,
      zero_pow (expChar_pow_pos K p u).ne', map_zero, mul_zero]

theorem jetAdd_term_any (f : LaurentSeries K →+* R) (v : R)
    (hv : v ^ p ^ u = f (parameter K ^ p ^ u)) (r : ℕ) (U : LaurentSeries K) :
    jetAdd p u f v (parameter K ^ r * U ^ p ^ u) = v ^ r * f (U ^ p ^ u) := by
  let q := p ^ u
  let a := r / q
  let b := r % q
  have hr : b + q * a = r := Nat.mod_add_div _ _
  have hrem : b < q := Nat.mod_lt _ (expChar_pow_pos K p u)
  have rewriteTerm : parameter K ^ r * U ^ q =
      parameter K ^ b * (parameter K ^ a * U) ^ q := by
    rw [mul_pow, ← pow_mul, ← mul_assoc, ← _root_.pow_add, Nat.mul_comm a q, hr]
  rw [rewriteTerm, jetAdd_term p u f v b hrem, mul_pow, map_mul, ← mul_assoc, ← pow_mul,
    Nat.mul_comm a q, pow_mul, map_pow, ← hv, ← pow_mul, ← _root_.pow_add, hr]

/-- Frobenius coordinates define a ring homomorphism whenever the new parameter has
the same q-th power as the original one. -/
noncomputable def jetHom (f : LaurentSeries K →+* R) (v : R)
    (hv : v ^ p ^ u = f (parameter K ^ p ^ u)) : LaurentSeries K →+* R where
  __ := jetAdd p u f v
  map_one' := by
    change jetAdd p u f v 1 = 1
    simpa only [pow_zero, one_mul, one_pow, map_one] using
      jetAdd_term p u f v 0 (expChar_pow_pos K p u) 1
  map_mul' D E := by
    change jetAdd p u f v (D * E) = jetAdd p u f v D * jetAdd p u f v E
    let q := p ^ u
    let term (i : ℕ) (U : LaurentSeries K) := parameter K ^ i * U ^ q
    have hterm (i j : ℕ) (U V : LaurentSeries K) :
        jetAdd p u f v (term i U * term j V) =
          jetAdd p u f v (term i U) * jetAdd p u f v (term j V) := by
      change jetAdd p u f v (parameter K ^ i * U ^ q * (parameter K ^ j * V ^ q)) = _
      rw [mul_mul_mul_comm, ← _root_.pow_add, ← mul_pow, jetAdd_term_any p u f v hv]
      change v ^ (i + j) * f ((U * V) ^ q) =
        jetAdd p u f v (parameter K ^ i * U ^ q) * jetAdd p u f v (parameter K ^ j * V ^ q)
      rw [jetAdd_term_any p u f v hv, jetAdd_term_any p u f v hv, _root_.pow_add, mul_pow,
        map_mul, mul_mul_mul_comm]
    conv => lhs; rw [← sum_sections p u D, ← sum_sections p u E]
    conv => rhs; rw [← sum_sections p u D, ← sum_sections p u E]
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm j i _ _

/-- Evaluating s + δ for a nilpotent infinitesimal δ of order at most q. -/
noncomputable def taylorJet [ExpChar R p] (f : LaurentSeries K →+* R) (δ : R)
    (hδ : δ ^ p ^ u = 0) : LaurentSeries K →+* R :=
  jetHom p u f (f (parameter K) + δ) <| by rw [add_pow_expChar_pow, hδ, add_zero, map_pow]

/-- Polynomial of degree less than q representing the truncated Taylor expansion. -/
noncomputable def jetPolynomial (D : LaurentSeries K) : Polynomial (LaurentSeries K) :=
  ∑ r ∈ Finset.range (p ^ u),
    Polynomial.C (sectionSeries p u r D ^ p ^ u) * (Polynomial.X + Polynomial.C (parameter K)) ^ r

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResiduePins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResiduePins

open Residue ResidueBox Module Matrix
open scoped Matrix BigOperators Classical

variable {σ ι β E κ : Type*} [Field E] [Field κ] [Fintype σ] [Fintype ι] [Fintype β]
variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) κ]
variable (φ : E →+* LaurentSeries κ) (x : σ → LaurentSeries κ) (t : (LaurentSeries κ)ˣ)
variable (η₀ : LaurentSeries κ)

/-- Absolute trace of residue as an additive map on the branch. -/
noncomputable def traceResidueHom : LaurentSeries κ →+ ZMod p :=
  (Algebra.trace (ZMod p) κ).toAddMonoidHom.comp (HahnSeries.coeff.addMonoidHom (-1))

/-- The prime-field functional on the Laurent arrays used as finite tests. -/
noncomputable def testFunctional : Laurent σ E →ₗ[ZMod p] ZMod p :=
  ((traceResidueHom p).comp ((AddMonoidHom.mulRight η₀).comp (evaluate φ x t))).toZModLinearMap p

variable [CharP κ p] [PerfectRing κ p]

/-- Compatibility (10.2) at one Frobenius power for the actual mixed coordinate algebra. -/
def CartierCompatibility (u : ℕ) (g : ι → MvPolynomial (Option σ) E) (root : E →+* E) : Prop :=
  ∀ f : Mixed σ E,
    evaluate φ x t (extract (p ^ u) (pow_pos (Fact.out : p.Prime).pos u) root
      (mixedToLaurent f * equationProduct (p ^ u) g)) * η₀ =
      cartier p u (mixedEval φ x t f * η₀)

end ResiduePins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResiduePinsPolynomial
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResiduePins

open Residue ResidueBox Module Matrix
open scoped Matrix BigOperators Classical

variable {σ ι β E κ : Type*} [Field E] [Field κ] [Fintype σ] [Fintype ι] [Fintype β]

/-- The exponents of an ordinary polynomial in the mixed chart. -/
def polynomialIndex : (σ →₀ ℕ) →+ ((σ → ℕ) × ℤ) where
  toFun d := (d, 0)
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

/-- Embed a polynomial in the chart with no dependence on the invertible parameter. -/
noncomputable def polynomialChart : MvPolynomial σ E →+* Mixed σ E :=
  AddMonoidAlgebra.mapDomainRingHom E polynomialIndex

end ResiduePins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueApproximation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open HahnSeries

variable {κ : Type*} [Field κ]

/-- Evaluation of the two named Laurent variables, `t` and `t⁻¹`, alongside the
coordinate functions of the chosen branch. -/
noncomputable def branchCoordinates {ι : Type*} (x : ι → LaurentSeries κ) (t : LaurentSeries κ) :
    ι ⊕ Bool → LaurentSeries κ := Sum.elim x (fun b => if b then t else t⁻¹)

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueCoefficientField
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

variable {R : Type*} [CommRing R] (I : Ideal R) (p : ℕ) [Fact p.Prime]
  [CharP R p] [CharP (R ⧸ I) p] [IsAdicComplete I R]

noncomputable def perfectionReduction : Perfection R p ≃+* Perfection (R ⧸ I) p :=
  RingEquiv.ofBijective (Perfection.map p (Ideal.Quotient.mk I))
    (Perfection.quotientMulEquiv p I).bijective

/-- Coherent Frobenius lifts in the complete ring give the coefficient-field section. -/
noncomputable def coefficientSection [PerfectRing (R ⧸ I) p] : (R ⧸ I) →+* R :=
  (Perfection.coeff R p 0).comp <| (perfectionReduction I p).symm.toRingHom.comp
    (Perfection.lift p _ _ (RingHom.id (R ⧸ I)))

/-- Reduction of a coefficient representative returns the prescribed residue. -/
theorem reduction_coefficientSection [PerfectRing (R ⧸ I) p] (a : R ⧸ I) :
    Ideal.Quotient.mk I (coefficientSection I p a) = a := by
  let x := Perfection.lift p (R ⧸ I) (R ⧸ I) (RingHom.id _) a
  exact congrArg (Perfection.coeff (R ⧸ I) p 0) ((perfectionReduction I p).apply_symm_apply x)

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueUniformizer
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open scoped PowerSeries

variable {R k : Type*} [CommRing R] [CommRing k]
  (I : Ideal R) (σ : k →+* R) (s : R)

theorem eval_congr (hs : s ∈ I) {n : ℕ} {a b : Polynomial k}
    (h : ∀ i < n, a.coeff i = b.coeff i) :
    Ideal.Quotient.mk (I ^ n) (a.eval₂ σ s) = Ideal.Quotient.mk (I ^ n) (b.eval₂ σ s) := by
  obtain ⟨c, hc⟩ : (Polynomial.X : Polynomial k) ^ n ∣ a - b :=
    Polynomial.X_pow_dvd_iff.mpr fun i hi => by rw [Polynomial.coeff_sub, h i hi, sub_self]
  apply Ideal.Quotient.eq.mpr
  rw [← Polynomial.eval₂_sub, hc, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  exact (I ^ n).mul_mem_right _ (Ideal.pow_mem_pow hs n)

noncomputable def residueTrunc (hs : s ∈ I) (n : ℕ) : k⟦X⟧ →+* R ⧸ I ^ n where
  toFun f := Ideal.Quotient.mk (I ^ n) ((PowerSeries.trunc n f).eval₂ σ s)
  map_zero' := by simp
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk _), ← Polynomial.eval₂_one σ s]
    apply eval_congr I σ s hs
    intro i hi
    simp [PowerSeries.coeff_trunc, hi, PowerSeries.coeff_one, Polynomial.coeff_one]
  map_add' f g := by simp
  map_mul' f g := by
    rw [← map_mul, ← Polynomial.eval₂_mul]
    apply eval_congr I σ s hs
    intro i hi
    rw [PowerSeries.coeff_trunc, ite_eq_left hi]
    simpa only [← Polynomial.coe_mul, Polynomial.coeff_coe] using
      PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc f g hi

theorem compatibleTrunc (hs : s ∈ I) {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow I hmn).comp (residueTrunc I σ s hs n) =
      residueTrunc I σ s hs m := by
  ext f
  change Ideal.Quotient.mk (I ^ m) ((PowerSeries.trunc n f).eval₂ σ s) = _
  apply eval_congr I σ s hs
  intro i hi
  simp [PowerSeries.coeff_trunc, hi, hi.trans_le hmn]

/-- Evaluate a series by evaluating its compatible truncations in the adically complete ring. -/
noncomputable def uniformizerEval [IsAdicComplete I R] (hs : s ∈ I) : k⟦X⟧ →+* R :=
  IsAdicComplete.liftRingHom I (residueTrunc I σ s hs) (compatibleTrunc I σ s hs)

/-- Reduction modulo a power of the uniformizer reads the corresponding finite polynomial. -/
theorem uniformizerEval_mod [IsAdicComplete I R] (hs : s ∈ I) (n : ℕ) (f : k⟦X⟧) :
    Ideal.Quotient.mk (I ^ n) (uniformizerEval I σ s hs f) =
      Ideal.Quotient.mk (I ^ n) ((f.trunc n).eval₂ σ s) :=
  IsAdicComplete.mk_liftRingHom I _ _ n f

/-- Uniformizer evaluation extends ordinary evaluation of polynomials. -/
theorem uniformizerEval_polynomial [IsAdicComplete I R] (hs : s ∈ I) (f : Polynomial k) :
    uniformizerEval I σ s hs (f : k⟦X⟧) = f.eval₂ σ s := by
  apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
  intro n
  have h : Ideal.Quotient.mk (I ^ n) (uniformizerEval I σ s hs (f : k⟦X⟧)) =
      Ideal.Quotient.mk (I ^ n) (f.eval₂ σ s) := by
    rw [uniformizerEval_mod]
    apply eval_congr I σ s hs
    intro i hi
    simp [PowerSeries.coeff_trunc, hi]
  simpa using! h

/-- The series variable evaluates to the prescribed uniformizer. -/
theorem uniformizerEval_X [IsAdicComplete I R] (hs : s ∈ I) :
    uniformizerEval I σ s hs PowerSeries.X = s := by
  simpa using uniformizerEval_polynomial I σ s hs (Polynomial.X : Polynomial k)

section CoefficientField

variable (rep : (R ⧸ I) →+* R) (hrep : ∀ a, Ideal.Quotient.mk I (rep a) = a)

include hrep

theorem existsTail (hsI : I = Ideal.span {s}) (x : R) :
    ∃ y, x = rep (Ideal.Quotient.mk I x) + s * y := by
  have hx : x - rep (Ideal.Quotient.mk I x) ∈ I := Ideal.Quotient.eq.mp (hrep _).symm
  have hd : s ∣ x - rep (Ideal.Quotient.mk I x) :=
    Ideal.mem_span_singleton.mp (Eq.mp (congrArg (fun J : Ideal R => _ ∈ J) hsI) hx)
  obtain ⟨y, hy⟩ := hd
  exact ⟨y, by rw [← hy]; abel⟩

noncomputable def tail (hsI : I = Ideal.span {s}) (x : R) : R :=
  (existsTail I s rep hrep hsI x).choose

theorem tail_step (hsI : I = Ideal.span {s}) (x : R) :
    x = rep (Ideal.Quotient.mk I x) + s * tail I s rep hrep hsI x :=
  (existsTail I s rep hrep hsI x).choose_spec

/-- Reading a residue and dividing the remainder by the uniformizer yields every coefficient. -/
theorem uniformizerEval_surjective [IsAdicComplete I R] (hs : s ∈ I)
    (hsI : I = Ideal.span {s}) : Function.Surjective (uniformizerEval I rep s hs) := by
  intro x
  let peel := tail I s rep hrep hsI
  let f : (R ⧸ I)⟦X⟧ := PowerSeries.mk fun i => Ideal.Quotient.mk I (peel^[i] x)
  have expand (n : ℕ) : x = (f.trunc n).eval₂ rep s + s ^ n * peel^[n] x := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        x = (f.trunc n).eval₂ rep s + s ^ n * peel^[n] x := ih
        _ = (f.trunc n).eval₂ rep s + s ^ n *
              (rep (Ideal.Quotient.mk I (peel^[n] x)) + s * peel (peel^[n] x)) :=
          congrArg (fun z => (f.trunc n).eval₂ rep s + s ^ n * z) (tail_step I s rep hrep hsI _)
        _ = _ := by simp [PowerSeries.trunc_succ, f, Function.iterate_succ_apply', pow_succ]; ring
  refine ⟨f, (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n => ?_⟩
  have h : Ideal.Quotient.mk (I ^ n) (uniformizerEval I rep s hs f) = Ideal.Quotient.mk (I ^ n) x := by
    rw [uniformizerEval_mod]
    apply Ideal.Quotient.eq.mpr
    have hx : (f.trunc n).eval₂ rep s - x = -(s ^ n * peel^[n] x) := by
      linear_combination -(expand n)
    rw [hx]
    exact (I ^ n).neg_mem ((I ^ n).mul_mem_right _ (Ideal.pow_mem_pow hs n))
  simpa using! h

end CoefficientField

section Branch

open IsLocalRing

variable [IsDomain R] [IsDiscreteValuationRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
  [CharP (ResidueField R) p] [Fintype (ResidueField R)] [IsAdicComplete (maximalIdeal R) R]

end Branch

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueJetRing
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue.JetRing

open MvPolynomial
open scoped Classical

variable (ι B : Type*) [CommRing B] (d : ℕ)

/-- The ideal truncating every individual coordinate after degree d. -/
noncomputable def truncIdeal : Ideal (MvPolynomial ι B) :=
  Ideal.span (Set.range fun i : ι => (X i : MvPolynomial ι B) ^ (d + 1))

/-- The ring of multivariate jets of degree at most d in each coordinate. -/
abbrev Carrier := MvPolynomial ι B ⧸ truncIdeal ι B d

variable {ι B}

/-- The class of a polynomial in the jet ring. -/
noncomputable abbrev mk := Ideal.Quotient.mk (truncIdeal ι B d)

/-- A nilpotent coordinate of the jet ring. -/
noncomputable def coord (i : ι) : Carrier ι B d := mk d (X i)

/-- A polynomial represents zero exactly when every monomial has an exponent
strictly greater than d. -/
theorem mem_truncIdeal (f : MvPolynomial ι B) :
    f ∈ truncIdeal ι B d ↔ ∀ m ∈ f.support, ∃ i, d < m i := by
  have h := @mem_ideal_span_monomial_image ι B _ f (Set.range fun i : ι => Finsupp.single i (d+1))
  have hs : ((fun m : ι →₀ ℕ => monomial m (1 : B)) ''
      Set.range (fun i : ι => Finsupp.single i (d+1))) =
      Set.range (fun i : ι => (X i : MvPolynomial ι B) ^ (d+1)) := by
    ext a
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, X_pow_eq_monomial⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, X_pow_eq_monomial.symm⟩
  rw [hs] at h
  rw [truncIdeal, h]
  simp only [Set.mem_range, exists_exists_eq_and, Finsupp.single_le_iff, Nat.succ_le_iff]

variable [Fintype ι]

/-- Coefficient of the top box monomial, descending from the polynomial ring. -/
noncomputable def top : Carrier ι B d →ₗ[B] B :=
  ((truncIdeal ι B d).restrictScalars B).liftQ
    (lcoeff B (Finsupp.equivFunOnFinite.symm fun _ : ι => d)) fun f hf => by
      change f.coeff _ = 0
      by_contra hn
      obtain ⟨i, hi⟩ := (mem_truncIdeal d f).mp hf _ (mem_support_iff.mpr hn)
      exact lt_irrefl d hi

/-- The top monomial in the jet ring. -/
noncomputable def socle : Carrier ι B d := ∏ i, coord d i ^ d

end Residue.JetRing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingMessages
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

variable {R : ℕ}

/-- A physical block joins two distinct teams. -/
abbrev Block (R : ℕ) := {p : Fin R × Fin R // p.1 < p.2}

variable {Header Pad : Type*}

end Routing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueBranchJet
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue.BranchJet

open Polynomial
open scoped LaurentSeries

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

/-- The univariate truncated jet algebra at the branch. -/
abbrev Ring (K : Type*) [Field K] (p : ℕ) := AdjoinRoot ((X : (LaurentSeries K)[X]) ^ p)

noncomputable abbrev modulus := (X : (LaurentSeries K)[X]) ^ p

/-- The nilpotent increment of the branch uniformizer. -/
noncomputable def increment : Ring K p := AdjoinRoot.root (modulus p)

omit [Fact p.Prime] [CharP K p] [PerfectRing K p] in
/-- The defining power of the increment vanishes. -/
theorem increment_pow : (increment (K := K) p) ^ p = 0 := by
  rw [increment, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_eq_zero]

omit [CharP K p] [PerfectRing K p] in
theorem of_injective : Function.Injective (AdjoinRoot.of (modulus (K := K) p)) :=
  AdjoinRoot.of.injective_of_degree_ne_zero (by
    unfold modulus; rw [degree_X_pow]; exact_mod_cast (Fact.out : p.Prime).ne_zero)

/-- The Laurent completion has the characteristic of its coefficient field. -/
scoped instance laurentChar : CharP (LaurentSeries K) p :=
  charP_of_injective_ringHom HahnSeries.C_injective p

/-- Truncation of the positive-order jet preserves the characteristic. -/
scoped instance jetChar : CharP (Ring K p) p :=
  charP_of_injective_ringHom (of_injective p) p

/-- Taylor substitution at the nilpotent increment of the uniformizer. -/
noncomputable def jet : LaurentSeries K →+* Ring K p :=
  taylorJet p 1 (AdjoinRoot.of (modulus p)) (increment p) (by simpa using increment_pow (K := K) p)

omit [Fact p.Prime] [CharP K p] [PerfectRing K p] in
/-- Coefficient of degree `p−1` on the quotient. -/
noncomputable def top : Ring K p →ₗ[LaurentSeries K] LaurentSeries K :=
  (Polynomial.lcoeff _ (p-1)).comp (AdjoinRoot.modByMonicHom (monic_X_pow _))

end Residue.BranchJet

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueCoordinateJets
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue.CoordinateJets

open BranchJet JetRing
open scoped BigOperators

noncomputable section

variable {κ σ : Type*} [Field κ] [Fintype σ] (p : ℕ) [Fact p.Prime]
  [CharP κ p] [PerfectRing κ p]

/-- The parameter jet algebra over the jet in the branch uniformizer. -/
abbrev Combined (σ κ : Type*) [Field κ] (p : ℕ) :=
  JetRing.Carrier σ (BranchJet.Ring κ p) (p-1)

/-- The parameter and time increments under the Taylor substitution. -/
def delta (x : σ → LaurentSeries κ) (t : LaurentSeries κ) : Option σ → Combined σ κ p
  | none => algebraMap (BranchJet.Ring κ p) _ (jet p t - algebraMap _ _ t)
  | some i => algebraMap (BranchJet.Ring κ p) _ (jet p (x i) - algebraMap _ _ (x i)) +
      coord (p-1) i

/-- The normalized top coefficient in the two successive jet rings. -/
def chartTop (t : LaurentSeries κ) : Combined σ κ p →ₗ[LaurentSeries κ] LaurentSeries κ :=
  ((LaurentSeries.derivative κ t)^p)⁻¹ •
    ((BranchJet.top p).comp <| (LinearMap.mulRight _ (jet p (LaurentSeries.derivative κ t))).comp <|
      (JetRing.top (ι := σ) (B := BranchJet.Ring κ p) (p-1)).restrictScalars (LaurentSeries κ))

end
end Residue.CoordinateJets

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueJetRingLinear
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue.JetRing

open MvPolynomial
open scoped Classical

variable {ι B : Type*} [CommRing B] [Fintype ι]

/-- The degree-one part of an equation in the jet coordinates. -/
noncomputable def linearPart (f : MvPolynomial ι B) : MvPolynomial ι B :=
  ∑ i : ι, C (f.coeff (Finsupp.single i 1)) * X i

end Residue.JetRing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueSocle
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open Matrix
open scoped Matrix

variable {F R ι : Type*} [Field F] [CommRing R] [Algebra F R]
  [Fintype ι] [DecidableEq ι]

def linearRows (A : Matrix ι ι F) (x : ι → R) (i : ι) : R :=
  ∑ j, algebraMap F R (A i j) * x j

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueJetJacobian
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue.JetRing

open MvPolynomial Matrix
open scoped Classical

variable {ι E B F : Type*} [CommRing E] [CommRing B]

noncomputable def shiftedValue (a : Option ι → B) : Option ι → MvPolynomial ι B
  | none => C (a none)
  | some i => C (a (some i)) + X i

/-- Evaluate the time variable and translate all parameter variables by their branch values. -/
noncomputable def shiftChart (φ : E →+* B) (a : Option ι → B) :
    MvPolynomial (Option ι) E →+* MvPolynomial ι B :=
  eval₂Hom (C.comp φ) (shiftedValue a)

variable [Fintype ι] [DecidableEq ι] [Field F]

/-- The matrix of the parameter derivatives, evaluated at a branch point. -/
noncomputable def chartJacobian (φ : E →+* F) (a : Option ι → F)
    (g : ι → MvPolynomial (Option ι) E) : Matrix ι ι F :=
  fun i j => eval₂Hom φ a (pderiv (some j) (g i))

end Residue.JetRing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueChartMap
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open ResidueBox MvPolynomial
open scoped Classical

variable {σ E B : Type*} [CommRing E] [CommRing B]

def polynomialMixedIndex : ((Option σ) →₀ ℕ) →+ ((σ → ℕ) × ℤ) where
  toFun m := (fun i => m (some i), m none)
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

/-- Embed chart polynomials in the algebra with signed exponents at time. -/
noncomputable def polynomialMixed : MvPolynomial (Option σ) E →+* Mixed σ E :=
  AddMonoidAlgebra.mapDomainRingHom E polynomialMixedIndex

variable [Fintype σ]

/-- Shift ordinary chart coordinates by nilpotent variables while keeping signed time powers
in the coefficient ring, via the unit C(t). -/
noncomputable def shiftMixed (φ : E →+* B) (x : σ → B) (t : Bˣ) :
    Mixed σ E →+* MvPolynomial σ B :=
  mixedEval (C.comp φ) (fun i => C (x i) + X i) (Units.map C.toMonoidHom t)

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueCompletion
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open scoped PowerSeries
open IsLocalRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- Completion in powers of the maximal ideal of the branch. -/
abbrev BranchCompletion (O : Type*) [CommRing O] [IsLocalRing O] :=
  AdicCompletion (maximalIdeal O) O

/-- Embedding the branch valuation ring in its completion is injective. -/
theorem toBranchCompletion_injective : Function.Injective (algebraMap O (BranchCompletion O)) := by
  have := IsHausdorff.of_isDomain (maximalIdeal O) (maximalIdeal.isMaximal O).ne_top
  exact AdicCompletion.of_injective _ _

theorem trunc_residue {R k : Type*} [CommRing R] [CommRing k] (I : Ideal R)
    [IsAdicComplete I R] (rep : k →+* R) (s : R) (hs : s ∈ I) (f : k⟦X⟧) :
    Ideal.Quotient.mk I (uniformizerEval I rep s hs f) =
      Ideal.Quotient.mk I (rep (PowerSeries.coeff 0 f)) := by
  have h := uniformizerEval_mod I rep s hs 1 f
  simp only [PowerSeries.trunc_one_left, Polynomial.eval₂_C] at h
  have hm := Ideal.Quotient.eq.mp h
  rw [pow_one] at hm
  exact Ideal.Quotient.eq.mpr hm

variable (p : ℕ) [Fact p.Prime] [CharP O p] [CharP (ResidueField O) p]
  [Finite (ResidueField O)] (π : O) (hπ : Irreducible π)

include p hπ

/-- Completion preserves the residue field and sends the series variable to the uniformizer. -/
theorem exists_completionSeries :
    ∃ e : (ResidueField O)⟦X⟧ ≃+* BranchCompletion O,
      e PowerSeries.X = algebraMap O _ π ∧
      ∀ f, residue (BranchCompletion O) (e f) =
        ResidueField.map (algebraMap O _) (PowerSeries.coeff 0 f) := by
  let A := BranchCompletion O
  let I := maximalIdeal A
  let emb := algebraMap O A
  let r : ResidueField O ≃+* ResidueField A :=
    RingEquiv.ofBijective (ResidueField.map emb) (AdicCompletion.residueField_map_bijective O)
  let : CharP A p := charP_of_injective_ringHom (f := emb) toBranchCompletion_injective p
  let : CharP (ResidueField A) p := charP_of_injective_ringHom r.injective p
  let : Finite (ResidueField A) := Finite.of_surjective r r.surjective
  let : CharP (A ⧸ I) p := inferInstanceAs (CharP (ResidueField A) p)
  let : PerfectRing (A ⧸ I) p := inferInstanceAs (PerfectRing (ResidueField A) p)
  let rep := coefficientSection I p
  have hr := reduction_coefficientSection I p
  have gen : I = Ideal.span {emb π} := by
    calc
      I = (maximalIdeal O).map emb := AdicCompletion.maximalIdeal_eq_map
      _ = (Ideal.span {π}).map emb := congrArg (Ideal.map emb) hπ.maximalIdeal_eq
      _ = _ := by rw [Ideal.map_span, Set.image_singleton]
  have hs : emb π ∈ I := gen ▸ Ideal.mem_span_singleton_self _
  let F := uniformizerEval I rep (emb π) hs
  have inj : Function.Injective F := by
    let := Ideal.Quotient.field I
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    by_contra h
    have he := congrArg F (PowerSeries.X_pow_order_mul_divXPowOrder (f := f))
    have hX : F PowerSeries.X = emb π := uniformizerEval_X _ _ _ _
    rw [map_mul, map_pow, hX, hf] at he
    have hzero := ((PowerSeries.isUnit_divided_by_X_pow_order h).map F).mul_left_eq_zero.mp he
    rw [← map_pow, ← map_zero emb] at hzero
    exact pow_ne_zero _ hπ.ne_zero (toBranchCompletion_injective hzero)
  let e := RingEquiv.ofBijective F ⟨inj, uniformizerEval_surjective I _ rep hr hs gen⟩
  let ρ := RingEquiv.ofBijective (PowerSeries.map r.toRingHom)
    ⟨PowerSeries.map_injective _ r.injective, PowerSeries.map_surjective _ r.surjective⟩
  refine ⟨ρ.trans e, ?_, ?_⟩
  · change F (PowerSeries.map r.toRingHom PowerSeries.X) = emb π
    rw [PowerSeries.map_X]
    exact uniformizerEval_X _ _ _ _
  · intro f
    change Ideal.Quotient.mk I (F (PowerSeries.map r.toRingHom f)) = r (PowerSeries.coeff 0 f)
    exact (trunc_residue I rep _ hs _).trans (hr _)

/-- Power-series presentation of the actual completion of the valuation ring. -/
noncomputable def completionSeries : (ResidueField O)⟦X⟧ ≃+* BranchCompletion O :=
  (exists_completionSeries p π hπ).choose

/-- Taylor expansion of a regular element, obtained from its image in the completion. -/
noncomputable def branchExpansion : O →+* (ResidueField O)⟦X⟧ :=
  (completionSeries p π hπ).symm.toRingHom.comp (algebraMap O _)

/-- No regular function disappears in its expansion. -/
theorem branchExpansion_injective : Function.Injective (branchExpansion p π hπ) :=
  (completionSeries p π hπ).symm.injective.comp toBranchCompletion_injective

/-- Laurent expansion of an arbitrary rational function on the branch. -/
noncomputable def branchLaurentExpansion (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K] :
    K →+* LaurentSeries (ResidueField O) := IsFractionRing.map (branchExpansion_injective p π hπ)

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueApproximationPlace
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open HahnSeries IsLocalRing
open scoped PowerSeries

variable {O K E ι : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (p : ℕ) [Fact p.Prime] [CharP O p] [CharP (ResidueField O) p] [Finite (ResidueField O)]
  (π : O) (hπ : Irreducible π) [Field K] [Algebra O K] [IsFractionRing O K]
  [Field E] [Algebra E K]

/-- Canonical prime-field structure on the residue field of the branch. -/
@[instance_reducible] noncomputable def branchPrimeAlgebra : Algebra (ZMod p) (ResidueField O) := ZMod.algebra _ _

attribute [local instance] branchPrimeAlgebra

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueApproximationMixed
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open MvPolynomial HahnSeries IsLocalRing

variable {ι E B : Type*} [Field E] [Field B]

/-- The two time-variable exponents enter the actual Laurent exponent with opposite signs. -/
def signedTimeExponent : ((ι ⊕ Bool) →₀ ℕ) →+ ((ι → ℕ) × ℤ) where
  toFun m := (fun i => m (.inl i), (m (.inr true) : ℤ) - m (.inr false))
  map_zero' := by simp; rfl
  map_add' m n := by ext i <;> simp; ring

/-- Send the two time indeterminates to the same parameter and its inverse. -/
noncomputable def toMixedTest : MvPolynomial (ι ⊕ Bool) E →+* Mixed ι E :=
  AddMonoidAlgebra.mapDomainRingHom E signedTimeExponent

variable {O K : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (p : ℕ) [Fact p.Prime] [CharP O p] [CharP (ResidueField O) p] [Finite (ResidueField O)]
  (π : O) (hπ : Irreducible π) [Field K] [Algebra O K] [IsFractionRing O K] [Algebra E K]

attribute [local instance] branchPrimeAlgebra

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResiduePinsBranch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResiduePins

open Residue ResidueBox Residue.JetRing Module Matrix IsLocalRing
open scoped Matrix BigOperators Classical

variable {σ β O E K : Type*} [Fintype σ] [DecidableEq σ] [Fintype β]
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field E] [Fintype E] [Field K] [Algebra O K] [IsFractionRing O K] [Algebra E K]
  (p : ℕ) [Fact p.Prime] [CharP O p] [CharP (ResidueField O) p] [Finite (ResidueField O)]
  [CharP E p] [Algebra (ZMod p) E]

/-- The residue field of the completed branch carries the prime-field scalar action. -/
noncomputable local instance branchPrimeAlgebra : Algebra (ZMod p) (ResidueField O) :=
  ZMod.algebra _ _

end ResiduePins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchGridExtension
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

variable (E₀ K : Type*) [Field E₀] [Fintype E₀] [Field K] [Algebra E₀ K]

/-- The field of constants in the algebraic closure fixed by the indicated Frobenius power. -/
noncomputable def gridExtension (m : ℕ) : IntermediateField E₀ K where
  __ := ((FiniteField.frobeniusAlgHom E₀ K ^ m).toRingHom).eqLocusField (RingHom.id K)
  algebraMap_mem' x := (FiniteField.frobeniusAlgHom E₀ K ^ m).commutes x

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueFourierEntry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open ResidueBox
open scoped BigOperators Classical

variable {σ ι E K : Type*} [Fintype σ] [Fintype ι] [Field E] [Field K]

def gridCharacter (x : Option σ → Kˣ) : Multiplicative (Exponent σ) →* K where
  toFun a := monomialValue x a.toAdd
  map_one' := by simp [monomialValue]
  map_mul' a b := by
    change (∏ i, (x i : K) ^ (a.toAdd i + b.toAdd i)) = _
    simp only [zpow_add₀ (Units.ne_zero _), Finset.prod_mul_distrib]
    rfl

noncomputable def gridHom (φ : E →+* K) (x : Option σ → Kˣ) : Laurent σ E →+* K :=
  AddMonoidAlgebra.liftNCRingHom φ (gridCharacter x) fun _ _ => Commute.all _ _

/-- Membership in the exact interval where the unextracted coefficient may be nonzero. -/
def inShiftedBox (e j : Exponent σ) (width : ℕ) : Prop :=
  ∀ i, e i ≤ j i ∧ j i ≤ e i + width

variable [Fintype K]

end ResidueFourier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueFourierCount
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open ResidueBox
open scoped BigOperators Classical

variable {ι σ E K : Type*} [Fintype ι] [Fintype σ] [Field E] [Field K] [Fintype K]

/-- The local field expression contributed by a valid tuple to the coefficient reader. -/
noncomputable def pathSummand (φ : E →+* K) (q : ℕ) (g : ι → MvPolynomial (Option σ) E)
    (a b : E) (e μ k : Exponent σ) (x : Option σ → Kˣ) : K :=
  let j := sourceIndex q (k - μ)
  if inShiftedBox e j ((q - 1) * ∑ t, (g t).totalDegree) then
    (φ a * ((Fintype.card Kˣ : K) ^ Fintype.card (Option σ))⁻¹) *
      ((φ b * monomialValue x e * ∏ t, MvPolynomial.eval₂ φ (fun i => (x i : K)) (g t) ^
        (q - 1)) * monomialValue x (-j))
  else 0

end ResidueFourier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResiduePackedGuess
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open Module ResidueBox
open scoped BigOperators Classical

variable {p d w : ℕ} [Fact p.Prime] {K E ι σ : Type*} [Field K] [Algebra (ZMod p) K]

/-- A fixed-width word per basis coordinate of a grid field element. -/
abbrev LimbWords (d w : ℕ) := Fin d → Fin (2 ^ w)

/-- Decode the prime-field coordinates of a guessed element in the supplied basis. -/
noncomputable def unpackScalar (B : Basis (Fin d) (ZMod p) K) (a : LimbWords d w) : K :=
  B.equivFun.symm fun j => ((a j).val : ZMod p)

/-- A valid nonzero field word has all limbs in range and at least one nonzero limb. -/
def validLimbs (p : ℕ) (a : LimbWords d w) : Prop :=
  (∀ j, (a j).val < p) ∧ ∃ j, (a j).val ≠ 0

noncomputable def packScalar (B : Basis (Fin d) (ZMod p) K) (hw : p ≤ 2 ^ w)
    (a : K) : LimbWords d w :=
  fun j => ⟨(B.equivFun a j).val, (ZMod.val_lt _).trans_le hw⟩

theorem unpack_ne_zero (B : Basis (Fin d) (ZMod p) K) (a : LimbWords d w)
    (h : validLimbs p a) : unpackScalar B a ≠ 0 := by
  obtain ⟨j, hj⟩ := h.2
  intro hzero
  apply hj
  have e := congrFun (congrArg B.equivFun hzero) j
  simp only [unpackScalar, LinearEquiv.apply_symm_apply, map_zero, Pi.zero_apply] at e
  simpa [ZMod.val_natCast_of_lt (h.1 j)] using congrArg ZMod.val e

/-- Evaluate a grid-tuple function on packed words, returning zero on rejected encodings. -/
noncomputable def packedValue [Fintype ι] {R : Type*} [Zero R] (B : Basis (Fin d) (ZMod p) K)
    (f : (ι → Kˣ) → R) (a : ι → LimbWords d w) : R :=
  if h : ∀ i, validLimbs p (a i) then f (fun i => Units.mk0 _ (unpack_ne_zero B _ (h i))) else 0

end ResidueFourier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.GreedyBasis
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RankQuery

open scoped BigOperators

variable (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable {n : ℕ} (v : Fin n → V)

/-- Retain a row exactly when it increases the span of its predecessors. -/
noncomputable def greedyIndices : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => v i ∉ Submodule.span K (v '' Set.Iio i))

@[simp] theorem mem_greedyIndices (i : Fin n) :
    i ∈ greedyIndices K v ↔ v i ∉ Submodule.span K (v '' Set.Iio i) := by
  classical
  simp [greedyIndices]

end RankQuery

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseFanout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch

open scoped BigOperators Classical
open Crossing

/-- Incidence list of local factors on visible and private variables.
The slots of the factors are listed exactly once among the uses of their variables. -/
structure Layout (X W T : Type) where
  /-- Number of bit arguments to each local factor. -/
  arity : T → ℕ
  /-- Number of occurrences of each variable, possibly zero. -/
  fanout : X ⊕ W → ℕ
  /-- Assignment of variable occurrences to the slots of factors. -/
  slots : (Σ u, Fin (fanout u)) ≃ (Σ t, Fin (arity t))

namespace Layout

variable {X W T : Type} [Fintype X] [Fintype W] [Fintype T]
variable (L : Layout X W T)

/-- A junction that distributes a variable to one occurrence in a local factor. -/
abbrev Use := Σ u, Fin (L.fanout u)

/-- Successive wires that carry a variable past its junctions. -/
abbrev Spine := Σ u, Fin (L.fanout u + 1)

/-- The factor vertices, initial endpoints, junctions and final endpoints. -/
abbrev Site := T ⊕ ((X ⊕ W) ⊕ (L.Use ⊕ (X ⊕ W)))

/-- The chain wires and the separate wires from junctions to factor occurrences. -/
abbrev Edge := L.Spine ⊕ L.Use

abbrev start (u : X ⊕ W) : L.Site := .inr (.inl u)
abbrev junction (j : L.Use) : L.Site := .inr (.inr (.inl j))
abbrev finish (u : X ⊕ W) : L.Site := .inr (.inr (.inr u))

/-- The graph with one bit per internal wire and per external port. -/
noncomputable abbrev network : Crossing.Network 0 X (fun _ => 1) where
  Site := L.Site
  Edge := L.Edge
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := Sum.elim (fun j => Fin.cases (L.start j.1) (fun i => L.junction ⟨j.1, i⟩) j.2) L.junction
  dst := Sum.elim (fun j => Fin.lastCases (L.finish j.1) (fun i => L.junction ⟨j.1, i⟩) j.2)
    (fun j => .inl (L.slots j).1)
  width _ := 1
  attach x := L.start (.inl x)
  position _ := 0
  in_ball _ := by simp

variable {R : Type*} [CommSemiring R]

/-- Original factor values before splitting variables into wire occurrences. -/
abbrev Factors (R : Type*) := (t : T) → (Fin (L.arity t) → Bool) → R

theorem wire_dst_factor (t : T) (i : Fin (L.arity t)) :
    L.network.dst (.inr (L.slots.symm ⟨t,i⟩)) = .inl t := by simp [network]

/-- Tables for the original factors and the new unary, binary and ternary copy sites. -/
noncomputable def tables (f : L.Factors R) : L.network.Tables R
  | .inl t => fun a _ => f t fun i =>
    a ⟨.inr (L.slots.symm ⟨t,i⟩), Or.inr (L.wire_dst_factor t i)⟩ 0
  | .inr (.inl (.inl x)) => fun a ports =>
    if a ⟨.inl ⟨.inl x,0⟩, Or.inl (by simp [network])⟩ 0 = ports ⟨x,rfl⟩ 0 then 1 else 0
  | .inr (.inl (.inr _)) => fun _ _ => 1
  | .inr (.inr (.inl ⟨u,i⟩)) => fun a _ =>
    let prev := a ⟨.inl ⟨u,i.castSucc⟩, Or.inr (by simp [network])⟩ 0
    let next := a ⟨.inl ⟨u,i.succ⟩, Or.inl (by simp [network])⟩ 0
    let leaf := a ⟨.inr ⟨u,i⟩, Or.inl rfl⟩ 0
    if prev = next ∧ prev = leaf then 1 else 0
  | .inr (.inr (.inr _)) => fun _ _ => 1

end Layout
end ParseBatch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseFanoutBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.Layout

open scoped Classical

variable {X W T : Type} [Fintype X] [Fintype W] [Fintype T]

/-- Enumerate occurrences of each variable from a factor's explicit argument list. -/
noncomputable def ofArguments (arity : T → ℕ) (arg : (t : T) → Fin (arity t) → X ⊕ W) :
    Layout X W T where
  arity := arity
  fanout u := Fintype.card {j : Σ t, Fin (arity t) // arg j.1 j.2 = u}
  slots := (Equiv.sigmaCongrRight (fun u => (Fintype.equivFin
    {j : Σ t, Fin (arity t) // arg j.1 j.2 = u}).symm)).trans
      (Equiv.sigmaFiberEquiv (fun j : Σ t, Fin (arity t) => arg j.1 j.2))

variable (L : Layout X W T)

end ParseBatch.Layout

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.UniversalMachine
section

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

/-- Accepting leaves within `fuel` transitions of the encoded machine, including time zero. -/
def paths (p : Program) : ℕ → Config p.extra → ℕ
  | 0, c => if c.state.val = 1 then 1 else 0
  | fuel + 1, c =>
    if c.state.val = 1 then 1 else if c.state.val = 0 then 0 else
      match branches p c with
      | .stop => 0
      | .one a => paths p fuel (advance c a)
      | .two a b => paths p fuel (advance c a) + paths p fuel (advance c b)

end UniversalMachine

section

open UniversalMachine

/-- The exponent `K_*` from §1.1. -/
def clockExponent : ℕ := 10 ^ 9

/-- The integer coefficient `U_n(x)` of equation (1.1), prior to casting to a field. -/
def acceptingCount {n : ℕ} (x : Fin n → Bool) : ℕ :=
  let input := List.ofFn x
  match decode input with
  | none => 0
  | some p => paths p (n ^ clockExponent) (initial p input)

end

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.PairedFamily
section

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

variable {n : ℕ} {R : Type*} [CommSemiring R]

/-- The exponent vector for the word `x` in the paired variables. -/
noncomputable def pairedExponent (x : Fin n → Bool) : (Fin n × Bool) →₀ ℕ :=
  ∑ j, Finsupp.single (j, x j) 1

@[simp] theorem pairedExponent_apply (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    pairedExponent x (i, b) = if x i = b then 1 else 0 := by
  classical
  rw [pairedExponent, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · simp [Finsupp.single_apply]
  · intro j _ hji
    simp [hji]
  · simp

theorem pairedExponent_injective : Function.Injective (@pairedExponent n) := by
  intro x y h
  funext i
  have e := DFunLike.congr_fun h (i, y i)
  simpa [pairedExponent_apply] using e

theorem pairedPolynomial_eq_sum_monomial (u : (Fin n → Bool) → R) :
    pairedPolynomial u = ∑ x, monomial (pairedExponent x) (u x) := by
  simp only [pairedPolynomial, pairedExponent, monomial_sum_index, X]

/-- The coefficient of the monomial indexed by `x` recovers the value at `x`. -/
@[simp] theorem coeff_pairedPolynomial (u : (Fin n → Bool) → R) (x : Fin n → Bool) :
    (pairedPolynomial u).coeff (pairedExponent x) = u x := by
  classical
  simp [pairedPolynomial_eq_sum_monomial, MvPolynomial.coeff_sum, coeff_monomial,
    pairedExponent_injective.eq_iff]

/-- Equation (1.1) over the integers, using the clocked table encoding from §1.1. -/
noncomputable def P (n : ℕ) : MvPolynomial (Fin n × Bool) ℤ :=
  pairedPolynomial (fun x ↦ (acceptingCount x : ℤ))

@[simp] theorem coeff_P (x : Fin n → Bool) :
    (P n).coeff (pairedExponent x) = (acceptingCount x : ℤ) :=
  coeff_pairedPolynomial _ _

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeStacks
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

/-- One finite-control instruction acting on a named stack bank. -/
inductive StackOp (K Q : Type*) where
  | push (k : K) (b : Bool) (next : Q)
  | pop (k : K) (next : Option Bool → Q)
  | goto (next : Q)
  | choose (low high : Q)
  | halt (accept : Bool)

/-- Instruction table for the bit-stack machine. -/
abbrev StackCode (K Q : Type*) := Q → StackOp K Q

variable {K Q : Type*} [DecidableEq K]

end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BinPacking.Reductions.Target
section

namespace OAI

namespace BinPackingGames.Foundations.Target

def Literal.eval {n : Nat} (literal : Literal n) (assignment : Fin n → Bool) : Bool :=
  if literal.positive then assignment literal.variableIndex else !(assignment literal.variableIndex)

def Clause.eval {n : Nat} (clause : Clause n) (assignment : Fin n → Bool) : Bool :=
  (clause[0].eval assignment || clause[1].eval assignment) || clause[2].eval assignment

structure PermutationTable (alphabet : Nat) where
  images : Vector (Fin alphabet) alphabet
  inverseImages : Vector (Fin alphabet) alphabet
  leftInverse : ∀ label : Fin alphabet, inverseImages[images[label]] = label
  rightInverse : ∀ label : Fin alphabet, images[inverseImages[label]] = label

theorem PermutationTable.images_injective {q : Nat} (table : PermutationTable q)
    {x y : Fin q} (h : table.images[x] = table.images[y]) : x = y := by
  have inverseEquality := congrArg (fun label : Fin q => table.inverseImages[label]) h
  simpa only [table.leftInverse] using inverseEquality

structure Constraint (vertices alphabet : Nat) where
  source : Fin vertices
  target : Fin vertices
  permutation : PermutationTable alphabet

structure Instance (alphabet : Nat) where
  vertices : Nat
  constraints : List (Constraint vertices alphabet)
  nonempty : constraints ≠ []

end BinPackingGames.Foundations.Target

end OAI

end

-- OAI.Computability.BinPacking.Computation.Machine
section

namespace OAI

namespace BinPackingGames.Foundations.Complexity

section

def encodeWords : List Nat → List Bool
  | [] => []
  | n :: ns => encodeWord n ++ encodeWords ns

def decodeWordsAux : List Bool → Nat → Option (List Nat)
  | [], 0 => some []
  | [], _ + 1 => none
  | true :: bs, n => decodeWordsAux bs (n + 1)
  | false :: bs, n => (decodeWordsAux bs 0).map (n :: ·)

def decodeWords (bs : List Bool) : Option (List Nat) := decodeWordsAux bs 0

theorem decodeWordsAux_word (n k : Nat) (bs : List Bool) :
    decodeWordsAux (encodeWord n ++ bs) k =
      (decodeWordsAux bs 0).map ((k + n) :: ·) := by
  induction n generalizing k with
  | zero => simp [encodeWord, decodeWordsAux]
  | succ n ih =>
      simp only [encodeWord, List.replicate_succ, List.cons_append, List.append_assoc,
        decodeWordsAux]
      simpa [encodeWord, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (k + 1)

@[simp] theorem decodeWords_encodeWords (ns : List Nat) :
    decodeWords (encodeWords ns) = some ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
      simp only [decodeWords, encodeWords, decodeWordsAux_word, Nat.zero_add]
      simpa [decodeWords] using congrArg (Option.map (n :: ·)) ih

@[simp] theorem encodeWord_length (n : Nat) : (encodeWord n).length = n + 1 := by
  simp [encodeWord]

@[simp] theorem encodeWords_append (xs ys : List Nat) :
    encodeWords (xs ++ ys) = encodeWords xs ++ encodeWords ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [encodeWords, ih, List.append_assoc]

@[simp] theorem encodeWords_length (ns : List Nat) :
    (encodeWords ns).length = ns.sum + ns.length := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [encodeWords, ih]; omega

theorem encodeWords_length_le (ns : List Nat) (bound : Nat)
    (bounded : ∀ n ∈ ns, n ≤ bound) :
    (encodeWords ns).length ≤ ns.length * (bound + 1) := by
  induction ns with
  | nil => simp [encodeWords]
  | cons n ns ih =>
      have hn := bounded n (by simp)
      have hns := ih (fun x hx => bounded x (by simp [hx]))
      simp only [encodeWords, List.length_append, encodeWord_length, List.length_cons,
        Nat.add_mul, Nat.one_mul]
      omega

open Target

def literalWords {n : Nat} (literal : Literal n) : List Nat :=
  [literal.variableIndex.val, if literal.positive then 1 else 0]

def clauseWords {n : Nat} (clause : Clause n) : List Nat :=
  literalWords clause[0] ++ literalWords clause[1] ++ literalWords clause[2]

def formulaWords (formula : Formula) : List Nat :=
  [formula.variables, formula.clauses.length] ++ formula.clauses.flatMap clauseWords

def formulaBits (formula : Formula) : List Bool := encodeWords (formulaWords formula)

@[simp] theorem literalWords_length {n : Nat} (literal : Literal n) :
    (literalWords literal).length = 2 := by simp [literalWords]

@[simp] theorem clauseWords_length {n : Nat} (clause : Clause n) :
    (clauseWords clause).length = 6 := by simp [clauseWords]

theorem clausesWords_length {n : Nat} (clauses : List (Clause n)) :
    (clauses.flatMap clauseWords).length = 6 * clauses.length := by
  induction clauses with
  | nil => rfl
  | cons clause clauses ih =>
      simp only [List.flatMap_cons, List.length_append, clauseWords_length,
        List.length_cons, ih, Nat.mul_add, Nat.mul_one]
      omega

@[simp] theorem formulaWords_length (formula : Formula) :
    (formulaWords formula).length = 2 + 6 * formula.clauses.length := by
  simp only [formulaWords, List.length_append, List.length_cons, List.length_nil,
    clausesWords_length]

end

open Target

def parseLiteral («variables» : Nat) : List Nat → Option (Literal «variables» × List Nat)
  | index :: sign :: rest =>
      if bounded : index < «variables» then
        if sign = 0 then some (⟨⟨index, bounded⟩, false⟩, rest)
        else if sign = 1 then some (⟨⟨index, bounded⟩, true⟩, rest)
        else none
      else none
  | _ => none

@[simp] theorem parseLiteral_encoded {n : Nat} (literal : Literal n) (rest : List Nat) :
    parseLiteral n (literalWords literal ++ rest) = some (literal, rest) := by
  cases literal with
  | mk index positive =>
      cases positive <;> simp [literalWords, parseLiteral, index.isLt]

def parseClause («variables» : Nat) (words : List Nat) : Option (Clause «variables» × List Nat) := do
  let (a, words) ← parseLiteral «variables» words
  let (b, words) ← parseLiteral «variables» words
  let (c, words) ← parseLiteral «variables» words
  return (⟨#[a, b, c], rfl⟩, words)

theorem clause_three_entries {n : Nat} (clause : Clause n) :
    (⟨#[clause[0], clause[1], clause[2]], rfl⟩ : Clause n) = clause := by
  apply Vector.ext
  intro i hi
  have cases_i : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases_i with rfl | rfl | rfl <;> rfl

@[simp] theorem parseClause_encoded {n : Nat} (clause : Clause n) (rest : List Nat) :
    parseClause n (clauseWords clause ++ rest) = some (clause, rest) := by
  simp [clauseWords, List.append_assoc, parseClause, parseLiteral_encoded,
    clause_three_entries]

def parseClauses («variables» : Nat) : Nat → List Nat → Option (List (Clause «variables») × List Nat)
  | 0, words => some ([], words)
  | count + 1, words => do
      let (clause, words) ← parseClause «variables» words
      let (clauses, words) ← parseClauses «variables» count words
      return (clause :: clauses, words)

@[simp] theorem parseClauses_encoded {n : Nat} (clauses : List (Clause n)) (rest : List Nat) :
    parseClauses n clauses.length (clauses.flatMap clauseWords ++ rest) = some (clauses, rest) := by
  induction clauses with
  | nil => rfl
  | cons clause clauses ih =>
      simp [List.append_assoc, parseClauses, parseClause_encoded, ih]

def decodeFormulaWords : List Nat → Option Formula
  | «variables» :: count :: words => do
      let (clauses, trailing) ← parseClauses «variables» count words
      if trailing = [] then some ⟨«variables», clauses⟩ else none
  | _ => none

@[simp] theorem decodeFormulaWords_encoded (formula : Formula) :
    decodeFormulaWords (formulaWords formula) = some formula := by
  cases formula with
  | mk «variables» clauses =>
      have parsed := parseClauses_encoded clauses []
      simp only [List.append_nil] at parsed
      simp [decodeFormulaWords, formulaWords, parsed]

def decodeFormulaBits (bits : List Bool) : Option Formula :=
  decodeWords bits >>= decodeFormulaWords

@[simp] theorem decodeFormulaBits_encoded (formula : Formula) :
    decodeFormulaBits (formulaBits formula) = some formula := by
  simp [decodeFormulaBits, formulaBits]

def parseLabel (alphabet value : Nat) : Option (Fin alphabet) :=
  if bounded : value < alphabet then some ⟨value, bounded⟩ else none

@[simp] theorem parseLabel_value {q : Nat} (label : Fin q) :
    parseLabel q label.val = some label := by simp [parseLabel, label.isLt]

@[simp] theorem parseLabels_values {q : Nat} (labels : List (Fin q)) :
    (labels.map Fin.val).mapM (parseLabel q) = some labels := by
  induction labels with
  | nil => rfl
  | cons label labels ih => simp [ih]

def parseImages (alphabet : Nat) (words : List Nat) : Option (Vector (Fin alphabet) alphabet) := do
  let labels ← words.mapM (parseLabel alphabet)
  if length_ok : labels.length = alphabet then
    some ⟨labels.toArray, by simpa using length_ok⟩
  else none

@[simp] theorem parseImages_values {q : Nat} (images : Vector (Fin q) q) :
    parseImages q (images.toList.map Fin.val) = some images := by
  unfold parseImages
  rw [parseLabels_values]
  simp
  exact Vector.toArray_toList

def findPreimage {q : Nat} (images : Vector (Fin q) q) (label : Fin q) : Fin q :=
  ((List.finRange q).find? (fun x => decide (images[x] = label))).getD label

theorem findPreimage_permutation {q : Nat} (table : PermutationTable q) (label : Fin q) :
    findPreimage table.images label = table.inverseImages[label] := by
  have exists_preimage :
      ((List.finRange q).find? (fun x => decide (table.images[x] = label))).isSome := by
    apply List.find?_isSome.mpr
    exact ⟨table.inverseImages[label], List.mem_finRange _, by
      simpa only [decide_eq_true_eq] using table.rightInverse label⟩
  cases found : (List.finRange q).find? (fun x => decide (table.images[x] = label)) with
  | none =>
      rw [found] at exists_preimage
      contradiction
  | some x =>
      have image_eq : table.images[x] = label := by
        simpa using List.find?_some found
      have x_eq := table.images_injective (image_eq.trans (table.rightInverse label).symm)
      unfold findPreimage
      rw [found]
      exact x_eq

def searchedInverse {q : Nat} (images : Vector (Fin q) q) : Vector (Fin q) q :=
  Vector.ofFn (findPreimage images)

theorem searchedInverse_permutation {q : Nat} (table : PermutationTable q) :
    searchedInverse table.images = table.inverseImages := by
  apply Vector.ext
  intro i hi
  simpa [searchedInverse] using findPreimage_permutation table ⟨i, hi⟩

def tableWords {q : Nat} (table : PermutationTable q) : List Nat :=
  table.images.toList.map Fin.val

def parsePermutation (alphabet : Nat) (words : List Nat) : Option (PermutationTable alphabet) := do
  let images ← parseImages alphabet words
  let inverseImages := searchedInverse images
  if left : ∀ label : Fin alphabet, inverseImages[images[label]] = label then
    if right : ∀ label : Fin alphabet, images[inverseImages[label]] = label then
      some ⟨images, inverseImages, left, right⟩
    else none
  else none

@[simp] theorem parsePermutation_encoded {q : Nat} (table : PermutationTable q) :
    parsePermutation q (tableWords table) = some table := by
  simp only [parsePermutation, tableWords, parseImages_values]
  dsimp only [Bind.bind, Option.bind]
  simp only [searchedInverse_permutation]
  simp only [table.leftInverse, table.rightInverse, implies_true, dite_true]

@[simp] theorem tableWords_length {q : Nat} (table : PermutationTable q) :
    (tableWords table).length = q := by simp [tableWords]

def constraintWords {n q : Nat} (constraint : Constraint n q) : List Nat :=
  [constraint.source.val, constraint.target.val] ++ tableWords constraint.permutation

def parseConstraint (vertices alphabet : Nat) :
    List Nat → Option (Constraint vertices alphabet × List Nat)
  | source :: target :: words => do
      let source ← parseLabel vertices source
      let target ← parseLabel vertices target
      let permutation ← parsePermutation alphabet (words.take alphabet)
      return (⟨source, target, permutation⟩, words.drop alphabet)
  | _ => none

@[simp] theorem parseConstraint_encoded {n q : Nat}
    (constraint : Constraint n q) (rest : List Nat) :
    parseConstraint n q (constraintWords constraint ++ rest) = some (constraint, rest) := by
  cases constraint with
  | mk source target permutation =>
      have taken := List.take_left' (l₂ := rest) (tableWords_length permutation)
      have dropped := List.drop_left' (l₂ := rest) (tableWords_length permutation)
      simp [constraintWords, parseConstraint, taken, dropped]

def parseConstraints (vertices alphabet : Nat) :
    Nat → List Nat → Option (List (Constraint vertices alphabet) × List Nat)
  | 0, words => some ([], words)
  | count + 1, words => do
      let (constraint, words) ← parseConstraint vertices alphabet words
      let (constraints, words) ← parseConstraints vertices alphabet count words
      return (constraint :: constraints, words)

@[simp] theorem parseConstraints_encoded {n q : Nat}
    (constraints : List (Constraint n q)) (rest : List Nat) :
    parseConstraints n q constraints.length (constraints.flatMap constraintWords ++ rest) =
      some (constraints, rest) := by
  induction constraints with
  | nil => rfl
  | cons constraint constraints ih =>
      simp [parseConstraints, List.append_assoc, ih]

def gameWords {q : Nat} (game : Instance q) : List Nat :=
  [game.vertices, q, game.constraints.length] ++ game.constraints.flatMap constraintWords

def gameBits {q : Nat} (game : Instance q) : List Bool := encodeWords (gameWords game)

def decodeGameWords (alphabet : Nat) : List Nat → Option (Instance alphabet)
  | vertices :: encodedAlphabet :: count :: words => do
      if encodedAlphabet = alphabet then
        let (constraints, trailing) ← parseConstraints vertices alphabet count words
        if trailing = [] then
          if nonempty : constraints ≠ [] then some ⟨vertices, constraints, nonempty⟩ else none
        else none
      else none
  | _ => none

@[simp] theorem decodeGameWords_encoded {q : Nat} (game : Instance q) :
    decodeGameWords q (gameWords game) = some game := by
  cases game with
  | mk vertices constraints nonempty =>
      have parsed := parseConstraints_encoded constraints []
      simp only [List.append_nil] at parsed
      simp [decodeGameWords, gameWords, parsed, nonempty]

def decodeGameBits (alphabet : Nat) (bits : List Bool) : Option (Instance alphabet) :=
  decodeWords bits >>= decodeGameWords alphabet

@[simp] theorem decodeGameBits_encoded {q : Nat} (game : Instance q) :
    decodeGameBits q (gameBits game) = some game := by
  simp [decodeGameBits, gameBits]

@[simp] theorem constraintWords_length {n q : Nat} (constraint : Constraint n q) :
    (constraintWords constraint).length = q + 2 := by simp [constraintWords]

theorem constraintsWords_length {n q : Nat} (constraints : List (Constraint n q)) :
    (constraints.flatMap constraintWords).length = constraints.length * (q + 2) := by
  induction constraints with
  | nil => simp
  | cons constraint constraints ih =>
      simp only [List.flatMap_cons, List.length_append, constraintWords_length,
        List.length_cons, Nat.add_mul, Nat.one_mul, ih]
      omega

@[simp] theorem gameWords_length {q : Nat} (game : Instance q) :
    (gameWords game).length = 3 + game.constraints.length * (q + 2) := by
  simp only [gameWords, List.length_append, List.length_cons, List.length_nil,
    constraintsWords_length]

end BinPackingGames.Foundations.Complexity

namespace BinPackingGames.Foundations.Complexity.MachineLookupSpec

def skipWord : List Bool → List Bool
  | [] => []
  | true :: bs => skipWord bs
  | false :: bs => bs

@[simp] theorem skipWord_encodeWord (n : Nat) (bs : List Bool) :
    skipWord (encodeWord n ++ bs) = bs := by
  induction n with
  | zero => simp [encodeWord, skipWord]
  | succ n ih =>
    simpa [encodeWord, List.replicate_succ, skipWord] using ih

theorem skipWord_iterate_encodeWords (i : Nat) (values : List Nat) :
    (skipWord^[i]) (encodeWords values) = encodeWords (values.drop i) := by
  induction i generalizing values with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    cases values with
    | nil => simpa [encodeWords, skipWord] using ih []
    | cons n ns =>
      simpa only [encodeWords, skipWord_encodeWord, List.drop_succ_cons] using ih ns

def headWord : List Bool → Option (List Bool)
  | [] => none
  | false :: _ => some [false]
  | true :: bs => (headWord bs).map (true :: ·)

@[simp] theorem headWord_encodeWord (n : Nat) (bs : List Bool) :
    headWord (encodeWord n ++ bs) = some (encodeWord n) := by
  induction n with
  | zero => simp [encodeWord, headWord]
  | succ n ih =>
    simpa [encodeWord, List.replicate_succ, headWord] using
      congrArg (Option.map (true :: ·)) ih

@[simp] theorem headWord_encodeWords (values : List Nat) :
    headWord (encodeWords values) = values.head?.map encodeWord := by
  cases values with
  | nil => rfl
  | cons n ns => exact headWord_encodeWord n (encodeWords ns)

def lookupBits (i : Nat) (table : List Bool) : Option (List Bool) :=
  headWord ((skipWord^[i]) table)

@[simp] theorem lookupBits_encodeWords (i : Nat) (values : List Nat) :
    lookupBits i (encodeWords values) = values[i]?.map encodeWord := by
  rw [lookupBits, skipWord_iterate_encodeWords, headWord_encodeWords,
    List.head?_drop]

def lookupEncoded (index table : List Bool) : Option (List Bool) :=
  match decodeWords index with
  | some [i] => lookupBits i table
  | _ => none

@[simp] theorem decodeWords_encodeWord (i : Nat) :
    decodeWords (encodeWord i) = some [i] := by
  simpa [encodeWords] using decodeWords_encodeWords [i]

@[simp] theorem lookupEncoded_encode (i : Nat) (values : List Nat) :
    lookupEncoded (encodeWord i) (encodeWords values) =
      values[i]?.map encodeWord := by
  simp [lookupEncoded]

end BinPackingGames.Foundations.Complexity.MachineLookupSpec

namespace BinPackingGames.Foundations.Complexity

open Target

end BinPackingGames.Foundations.Complexity

end OAI

end

-- OAI.Computability.BinPacking.PCP.CloudRounding
section

namespace OAI

namespace BinPackingGames.Foundations.PCP.PoweringWalks

abbrev Edge (V D : Type*) := V × D
variable {V D : Type*}

@[simp] theorem rot_rot (G : PortGraph V D) (e : Edge V D) :
    G.rot (G.rot e) = e := G.rot_involutive e

def wordEnd (G : PortGraph V D) : (n : Nat) → V → (Fin n → D) → V
  | 0, v, _ => v
  | n + 1, v, p => wordEnd G n (next G v (p 0)) (fun j => p j.succ)

end BinPackingGames.Foundations.PCP.PoweringWalks

namespace BinPackingGames.Foundations.PCP

namespace ConstraintGraph

variable {V E A : Type*}

def rejectedDarts [Fintype E] (G : ConstraintGraph V E A) (labeling : V → A) :
    Finset E := Finset.univ.filter (fun e => G.edgeSatisfied labeling e = false)

def rejectionCount [Fintype E] (G : ConstraintGraph V E A) (labeling : V → A) : Nat :=
  (G.rejectedDarts labeling).card

end ConstraintGraph

end BinPackingGames.Foundations.PCP

namespace BinPackingGames.Foundations.PCP.PoweringLabels

open PoweringWalks
open scoped BigOperators

variable {V D A : Type*}

abbrev PortWords (D : Type*) (t : Nat) := (n : Fin (t + 1)) × (Fin n.val → D)

instance finitePortWords [Finite D] (t : Nat) : Finite (PortWords D t) := by
  let := Fintype.ofFinite D
  exact Finite.of_fintype _

def Ball (G : PortGraph V D) (t : Nat) (v : V) :=
  {u : V // ∃ n, n ≤ t ∧ ∃ p : Fin n → D, wordEnd G n v p = u}

def wordToBall (G : PortGraph V D) (t : Nat) (v : V) (w : PortWords D t) : Ball G t v :=
  ⟨wordEnd G w.1.val v w.2, w.1.val, Nat.le_of_lt_succ w.1.isLt, w.2, rfl⟩

theorem wordToBall_surjective (G : PortGraph V D) (t : Nat) (v : V) :
    Function.Surjective (wordToBall G t v) := by
  intro u
  obtain ⟨n, hn, p, hp⟩ := u.property
  refine ⟨⟨⟨n, Nat.lt_succ_of_le hn⟩, p⟩, ?_⟩
  exact Subtype.ext hp

instance finiteBall [Finite D] (G : PortGraph V D) (t : Nat) (v : V) :
    Finite (Ball G t v) :=
  Finite.of_surjective (wordToBall G t v) (wordToBall_surjective G t v)

end BinPackingGames.Foundations.PCP.PoweringLabels

section

open scoped BigOperators

namespace BinPackingGames.Foundations.PCP.DegreeReplacement

open PoweringWalks

variable {V E A D : Type*}

theorem innerRotation_tail (G : ConstraintGraph V E A)
    (H : ∀ v, PortGraph (Cloud G v) D) (e : E) (d : D) :
    G.tail (innerRotation G H (e, d)).1 = G.tail e := by
  change G.tail (((H (G.tail e)).rot (⟨e, rfl⟩, d)).1.val) = G.tail e
  exact ((H (G.tail e)).rot (⟨e, rfl⟩, d)).1.property

@[simp] theorem replacement_satisfied_inl [DecidableEq A]
    (G : ConstraintGraph V E A) (H : ∀ v, PortGraph (Cloud G v) D)
    (labeling : V → A) (e : E) (d : D) :
    (replacementGraph G H).edgeSatisfied (liftLabel G labeling) (e, Sum.inl d) =
      true := by
  change decide (labeling (G.tail e) =
    labeling (G.tail (innerRotation G H (e, d)).1)) = true
  rw [innerRotation_tail G H e d]
  simp

end BinPackingGames.Foundations.PCP.DegreeReplacement

end

namespace BinPackingGames.Foundations.PCP.PoweringAddresses

open PoweringWalks PoweringLabels
open scoped BigOperators

variable {V : Type*}

end BinPackingGames.Foundations.PCP.PoweringAddresses

namespace BinPackingGames.Foundations.PCP.PoweringDecoding

open scoped BigOperators

variable {Ω A : Type*} [Fintype Ω] [Nonempty Ω] [Fintype A] [Nonempty A]

end BinPackingGames.Foundations.PCP.PoweringDecoding

namespace BinPackingGames.Foundations.PCP.CloudRounding

open scoped BigOperators

section CloudCounts

variable {X A D : Type*} [Fintype X] [Fintype A] [Fintype D]
variable [DecidableEq X] [DecidableEq A]

end CloudCounts

section GraphRounding

open DegreeReplacement PoweringWalks

variable {V E A D : Type*} [Fintype V] [Fintype E] [Fintype A] [Fintype D]
variable [DecidableEq V] [DecidableEq E] [DecidableEq A]

end GraphRounding

end BinPackingGames.Foundations.PCP.CloudRounding

end OAI

end

-- OAI.Computability.VPVNP.CircuitGrammarSpan
section

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

variable {R V H : Type*} [CommRing R] {n : ℕ}

/-- The start state, all variable inputs and one state per binary gate. -/
abbrev Circuit.GrammarSlots (V : Type*) (n : ℕ) := Option (V ⊕ Fin n)

/-- Read the polynomial at a grammar slot, returning the circuit output at the start slot, `X
v` at a variable slot, or the computed gate polynomial at a gate slot. -/
noncomputable def Circuit.slotPolynomial (c : Circuit R V n) :
    Circuit.GrammarSlots V n → MvPolynomial V R
  | none => c.polynomial
  | some (.inl v) => X v
  | some (.inr j) => c.program.run C X j

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBooleanRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.BooleanRows

open VPVNP.BooleanTranscript

variable {σ : Type*}

/-- The instruction at position `i` can reference exactly the preceding positions. -/
def row : {n : ℕ} → Program σ n → (i : Fin n) → Gate σ i.val
  | _, .nil => fun i => i.elim0
  | _, .snoc p g => Fin.lastCases g (fun i => row p i)

end ParseBatch.BooleanRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.CertificateReduction
section

namespace OAI
namespace Computability
namespace VPVNP

namespace CertificateReduction

open Set VPVNP.Crossing VPVNP.RankQuery

variable {n m q : ℕ}

/-- An integer coefficient matrix over a specified ring. -/
abbrev castMatrix (R : Type*) [CommRing R] (M : Matrix (Fin n) (Fin m) ℤ) :=
  M.map (Int.castRingHom R)

/-- Add the target coefficient row to the matrix of candidate certificates. -/
def augment {R : Type*} (M : Matrix (Fin n) (Fin m) R) (v : Fin m → R) :
    Matrix (Fin (n + 1)) (Fin m) R := Fin.cons v M

end CertificateReduction

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchSlice
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Finset

/-- Exponent of the output coordinate with multiindex `ν` in base `b`. -/
def digitExponent {k : ℕ} (b : ℕ) (ν : Fin k → ℕ) : ℕ := Nat.ofDigits b (List.ofFn ν)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchDegreeGraph
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial Algebra

variable {I K : Type*} [Field K] {h : ℕ}

/-- Coordinates on the formal graph in one extra scalar parameter. -/
noncomputable def differenceCoordinates (c : I → K) : I ⊕ I → MvPolynomial (Option I) K :=
  Sum.elim (fun i => X (some i)) (fun i => X none * (X (some i) - C (c i)))

/-- Evaluate the formal output variables at the parametrization, preserving the extra
variable as coordinate zero. -/
noncomputable def liftParametrization (Y : I → MvPolynomial (Fin h) K) :
    MvPolynomial (Option I) K →ₐ[K] MvPolynomial (Fin (h+1)) K :=
  aeval (fun o => o.elim (X 0) (fun i => rename Fin.succ (Y i)))

/-- Realized graph coordinates in the `h + 1` parameters. -/
noncomputable def realizedDifferences (Y : I → MvPolynomial (Fin h) K) (c : I → K) :
    I ⊕ I → MvPolynomial (Fin (h+1)) K := liftParametrization Y ∘ differenceCoordinates c

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchDegreeExtraction
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {I K : Type*} [Field K] [Fintype I] {h m : ℕ}

noncomputable def targetMap (c : I → K) : MvPolynomial (Option I) K →+* Polynomial K :=
  (Polynomial.mapRingHom (eval c)).comp (optionEquivLeft K I).toRingHom

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.Diagonal
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial
open scoped BigOperators Classical

section Substitution

variable {Query Wire Proc : Type*} [Fintype Wire] [Fintype Proc]

/-- The polynomial `F_I` of (11.1). A shared physical wire has one Boolean
assignment in the outer sum, regardless of its number of processor uses. -/
noncomputable def queryPolynomial (k : Type*) [CommSemiring k]
    (query : (Wire → Bool) → Proc → Query) : MvPolynomial Query k := by
  classical
  exact ∑ links, ∏ proc, X (query links proc)

end Substitution

section Rows

variable {Param I k E : Type*} [CommRing k] [CommSemiring E]

/-- Apply the residue matrix for each monomial and add the entries at a
fixed pair of pins. Only additivity in the gadget coefficient is required. -/
noncomputable def pinEntry (W : (Param →₀ ℕ) → I → I → E →+ k) (i h : I) :
    MvPolynomial Param E →+ k :=
  (Finsupp.liftAddHom fun μ => W μ i h).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

/-- One assigned term contributes its own residue-matrix entry. -/
@[simp] theorem pinEntry_monomial (W : (Param →₀ ℕ) → I → I → E →+ k)
    (i h : I) (μ : Param →₀ ℕ) (a : E) :
    pinEntry W i h (monomial μ a) = W μ i h a :=
  Finsupp.liftAddHom_apply_single _ _ _

variable [Fintype I]

end Rows

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallies
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial
open scoped BigOperators Classical

variable {Param Team : Type*} [Fintype Team] [Fintype Param] {b : ℕ}

/-- Exponent contributed by the binary power slots of a single substituted
batch. A power slot with its input set to zero contributes zero. -/
noncomputable def batchExponent (bits : Param → Fin b → Bool) : Param →₀ ℕ :=
  ∑ p, Finsupp.single p (∑ j : Fin b, if bits p j then 2 ^ j.val else 0)

variable {Gadget E : Type*} [Fintype Gadget] [CommSemiring E]

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchJacobianDegree
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial
open scoped Matrix

variable {K L ι σ : Type*} [Field K] [Field L] [Algebra K L]

variable [Fintype ι] [DecidableEq ι]

/-- Polynomial numerator of the deformed derivative matrix before taking its determinant. -/
noncomputable def jacobianNumerator (t : K) (den : MvPolynomial ι K)
    (num : ι → MvPolynomial ι K) : Matrix ι ι (MvPolynomial ι K) :=
  Matrix.scalar ι (C t * den^2) + Matrix.of fun i j => den * pderiv j (num i) - num i * pderiv j den

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.NullstellensatzGraph
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

open MvPolynomial

variable {E I : Type*} [Field E] {n : ℕ}

/-- The original coordinates and the equation values multiplied by an extra variable. -/
noncomputable def graphGenerator (F : I → MvPolynomial (Fin n) E) :
    Fin n ⊕ I → MvPolynomial (Fin (n+1)) E
  | .inl j => X j.succ
  | .inr i => X 0 * rename Fin.succ (F i)

end RadicalCertificate

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SliceGeometryPinning
section

namespace OAI
namespace Computability
namespace VPVNP

namespace SliceGeometry

open Set

variable {K E : Type*} [Field K] [Field E] [Algebra K E] {t : ℕ}

/-- Geometric points satisfying the original equations and a set of base-field
coordinate pins. -/
def pinnedPoints (V : Set (Fin t → E)) (s : Finset (Fin t)) (a : Fin t → K) : Set (Fin t → E) :=
  {x | x ∈ V ∧ ∀ i ∈ s, x i = algebraMap K E (a i)}

/-- The possible values of coordinate `i` on a geometric set. -/
def coordinateImage (V : Set (Fin t → E)) (i : Fin t) : Set E := (fun x => x i) '' V

/-- A coordinate image has at most `B` points, or its complement has at most
`B` points. The finite-set hypotheses distinguish these alternatives even when
`Set.ncard` would vanish on an infinite set. -/
def boundedOrCobounded (S : Set E) (B : ℕ) : Prop :=
  (S.Finite ∧ S.ncard ≤ B) ∨ (Sᶜ.Finite ∧ Sᶜ.ncard ≤ B)

end SliceGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierCountRanks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchCounts

variable {U P : Type*} [Fintype U] [Fintype P] {k L : ℕ}

/-- Original unsorted rows consist of uses, one end marker per key, and padding. -/
abbrev Rows (U : Type*) (k : ℕ) (P : Type*) := U ⊕ (Fin k ⊕ P)

end ParseBatchCounts

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchPoleRatio
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {K E I : Type*} [Field K] [Field E] {h : ℕ}

/-- Insert the inverse coordinate at position zero and view coefficients as constant in W. -/
noncomputable def ratioLift (p : MvPolynomial (Fin h) (Polynomial K)) :
    MvPolynomial (Fin (h+1)) (Polynomial (Polynomial K)) :=
  map Polynomial.C (rename Fin.succ p)

/-- Equations for the graph of `A/B` on the part of the fiber where `B` is nonzero. -/
noncomputable def ratioSystem (g : I → MvPolynomial (Fin h) (Polynomial K))
    (A B : MvPolynomial (Fin h) (Polynomial K)) :
    I ⊕ Bool → MvPolynomial (Fin (h+1)) (Polynomial (Polynomial K))
  | .inl i => ratioLift (g i)
  | .inr false => X 0 * ratioLift B - 1
  | .inr true => C Polynomial.X * ratioLift B - ratioLift A

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchIncidencePowers
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch.Incidence

open MvPolynomial

variable {r : ℕ} {A : Type*} [CommRing A]

/-- Coefficient vector of the scaled remainder of the `j`th power of a root. -/
noncomputable def rootPowerRow (f : Fin (r+1) → A) (G : A) : ℕ → Fin (r+1) → A
  | 0 => Fin.cons 1 (fun _ => 0)
  | j+1 => fun i =>
    Fin.cons (α := fun _ => A) 0 (fun k => G * rootPowerRow f G j k.castSucc) i -
      rootPowerRow f G j (Fin.last r) * f i

end Branch.Incidence

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchIncidenceProducts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch.Incidence

open MvPolynomial

variable {h r k : ℕ} {A : Type*} [CommRing A]

/-- A slot of the power reduction of a monomial on `h` roots and one
additional coordinate `w`. Coordinate zero is the exponent of `w`. -/
noncomputable def monomialSlot (w G : A) (f : Fin (r+1) → A) (u : Fin (h+1) → Fin (k+1))
    (l : Fin h → Fin (r+1)) : A :=
  w^(u 0).val * ∏ i, G^(k-(u i.succ).val) * rootPowerRow f G (u i.succ).val (l i)

end Branch.Incidence

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BinPacking.PCP.RawInitialMachineBudget
section

namespace OAI

namespace BinPackingGames.Foundations.PCP.GenericGraphTables

open BinPackingGames.Foundations.Complexity

abbrev Label (q : Nat) := Fin q
abbrev RelationTable (q : Nat) := Vector Bool (q * q)

variable {q : Nat}

def relationIndex (q : Nat) : (Label q) × (Label q) ≃ Fin (q * q) := finProdFinEquiv

theorem relationIndex_val (a b : (Label q)) :
    ((relationIndex q) (a, b)).val = b.val + q * a.val := rfl

def relationAt (table : (RelationTable q)) (a b : (Label q)) : Bool :=
  table[(relationIndex q) (a, b)]

def relationOf (predicate : (Label q) → (Label q) → Bool) : (RelationTable q) :=
  Vector.ofFn (fun i => predicate ((relationIndex q).symm i).1 ((relationIndex q).symm i).2)

@[simp] theorem relationAt_relationOf (predicate : (Label q) → (Label q) → Bool) (a b : (Label q)) :
    relationAt (relationOf predicate) a b = predicate a b := by
  simp [relationAt, relationOf]

structure DartRow (q vertices darts : Nat) where
  tail : Fin vertices
  reverseIndex : Fin darts
  relation : (RelationTable q)

abbrev Rows (q vertices darts : Nat) := Vector (DartRow q vertices darts) darts

def reverseAt {n m : Nat} (rows : Rows q n m) (e : Fin m) : Fin m :=
  rows[e].reverseIndex

def acceptsAt {n m : Nat} (rows : Rows q n m) (e : Fin m) (a b : (Label q)) : Bool :=
  relationAt rows[e].relation a b

def Valid {n m : Nat} (rows : Rows q n m) : Prop :=
  (∀ e, reverseAt rows (reverseAt rows e) = e) ∧
  (∀ e a b, acceptsAt rows (reverseAt rows e) b a = acceptsAt rows e a b)

instance {n m : Nat} (rows : Rows q n m) : Decidable (Valid rows) := by
  unfold Valid
  infer_instance

structure Table (q : Nat) where
  vertices : Nat
  darts : Nat
  rows : Rows q vertices darts
  valid : Valid rows

def rowList (table : (Table q)) : List (DartRow q table.vertices table.darts) := table.rows.toList

@[simp] theorem rowList_length (table : (Table q)) : (rowList table).length = table.darts := by
  simp [rowList]

def semantics (table : (Table q)) : ConstraintGraph (Fin table.vertices) (Fin table.darts) (Label q) where
  reverse :=
    { toFun := reverseAt table.rows
      invFun := reverseAt table.rows
      left_inv := table.valid.1
      right_inv := table.valid.1 }
  reverse_involutive := table.valid.1
  tail e := table.rows[e].tail
  accepts := acceptsAt table.rows
  reverse_accepts := table.valid.2

@[simp] theorem semantics_reverse (table : (Table q)) (e : Fin table.darts) :
    (semantics table).reverse e = table.rows[e].reverseIndex := rfl

@[simp] theorem semantics_tail (table : (Table q)) (e : Fin table.darts) :
    (semantics table).tail e = table.rows[e].tail := rfl

@[simp] theorem semantics_accepts (table : (Table q)) (e : Fin table.darts) (a b : (Label q)) :
    (semantics table).accepts e a b = relationAt table.rows[e].relation a b := rfl

def graphRows {n m : Nat} (G : ConstraintGraph (Fin n) (Fin m) (Label q)) : Rows q n m :=
  Vector.ofFn (fun e => ⟨G.tail e, G.reverse e, relationOf (G.accepts e)⟩)

@[simp] theorem reverseAt_graphRows {n m : Nat}
    (G : ConstraintGraph (Fin n) (Fin m) (Label q)) (e : Fin m) :
    reverseAt (graphRows G) e = G.reverse e := by
  simp [reverseAt, graphRows]

@[simp] theorem acceptsAt_graphRows {n m : Nat}
    (G : ConstraintGraph (Fin n) (Fin m) (Label q)) (e : Fin m) (a b : (Label q)) :
    acceptsAt (graphRows G) e a b = G.accepts e a b := by
  simp [acceptsAt, graphRows]

theorem graphRows_valid {n m : Nat} (G : ConstraintGraph (Fin n) (Fin m) (Label q)) :
    Valid (graphRows G) := by
  constructor
  · intro e
    simpa using G.reverse_involutive e
  · intro e a b
    simpa using G.reverse_accepts e a b

def ofGraph {n m : Nat} (G : ConstraintGraph (Fin n) (Fin m) (Label q)) : (Table q) :=
  ⟨n, m, graphRows G, graphRows_valid G⟩

@[simp] theorem semantics_ofGraph_reverse {n m : Nat}
    (G : ConstraintGraph (Fin n) (Fin m) (Label q)) (e : Fin m) :
    (semantics (ofGraph G)).reverse e = G.reverse e := by
  exact reverseAt_graphRows G e

@[simp] theorem semantics_ofGraph_tail {n m : Nat}
    (G : ConstraintGraph (Fin n) (Fin m) (Label q)) (e : Fin m) :
    (semantics (ofGraph G)).tail e = G.tail e := by
  change (graphRows G)[e.val].tail = G.tail e
  simp only [graphRows, Vector.getElem_ofFn]

@[simp] theorem semantics_ofGraph_accepts {n m : Nat}
    (G : ConstraintGraph (Fin n) (Fin m) (Label q)) (e : Fin m) (a b : (Label q)) :
    (semantics (ofGraph G)).accepts e a b = G.accepts e a b := by
  exact acceptsAt_graphRows G e a b

@[simp] theorem semantics_ofGraph_edgeSatisfied {n m : Nat}
    (G : ConstraintGraph (Fin n) (Fin m) (Label q)) (labeling : Fin n → (Label q)) (e : Fin m) :
    (semantics (ofGraph G)).edgeSatisfied labeling e = G.edgeSatisfied labeling e := by
  simp [ConstraintGraph.edgeSatisfied, ConstraintGraph.head]

theorem constraintGraph_ext {V E A : Type*} {G H : ConstraintGraph V E A}
    (hr : ∀ e, G.reverse e = H.reverse e) (ht : G.tail = H.tail)
    (hp : G.accepts = H.accepts) : G = H := by
  cases G with
  | mk reverse hinv tail accepts htranspose =>
    cases H with
    | mk reverse' hinv' tail' accepts' htranspose' =>
      dsimp only at hr ht hp
      have he : reverse = reverse' := Equiv.ext hr
      cases he
      cases ht
      cases hp
      rfl

@[simp] theorem semantics_ofGraph {n m : Nat}
    (G : ConstraintGraph (Fin n) (Fin m) (Label q)) : semantics (ofGraph G) = G := by
  apply constraintGraph_ext
  · exact semantics_ofGraph_reverse G
  · funext e
    exact semantics_ofGraph_tail G e
  · funext e a b
    exact semantics_ofGraph_accepts G e a b

@[simp] theorem semantics_ofGraph_rejectionCount {n m : Nat}
    (G : ConstraintGraph (Fin n) (Fin m) (Label q)) (labeling : Fin n → (Label q)) :
    (semantics (ofGraph G)).rejectionCount labeling = G.rejectionCount labeling := by
  rw [semantics_ofGraph]
  rfl

def enumeratedGraph {V E A : Type*} {n m : Nat} (G : ConstraintGraph V E A)
    (vertexOrder : V ≃ Fin n) (dartOrder : E ≃ Fin m) (labelOrder : A ≃ (Label q)) :
    ConstraintGraph (Fin n) (Fin m) (Label q) where
  reverse := (dartOrder.symm.trans G.reverse).trans dartOrder
  reverse_involutive e := by
    change dartOrder (G.reverse (dartOrder.symm
      (dartOrder (G.reverse (dartOrder.symm e))))) = e
    rw [dartOrder.symm_apply_apply, G.reverse_involutive, dartOrder.apply_symm_apply]
  tail e := vertexOrder (G.tail (dartOrder.symm e))
  accepts e a b := G.accepts (dartOrder.symm e) (labelOrder.symm a) (labelOrder.symm b)
  reverse_accepts e a b := by
    change G.accepts (dartOrder.symm (dartOrder (G.reverse (dartOrder.symm e))))
      (labelOrder.symm b) (labelOrder.symm a) = _
    rw [dartOrder.symm_apply_apply]
    exact G.reverse_accepts _ _ _

def ofEnumeratedGraph {V E A : Type*} {n m : Nat} (G : ConstraintGraph V E A)
    (vertexOrder : V ≃ Fin n) (dartOrder : E ≃ Fin m) (labelOrder : A ≃ (Label q)) : (Table q) :=
  ofGraph (enumeratedGraph G vertexOrder dartOrder labelOrder)

def bitWord (b : Bool) : Nat := if b then 1 else 0

def parseBit : Nat → Option Bool
  | 0 => some false
  | 1 => some true
  | _ => none

@[simp] theorem parseBit_bitWord (b : Bool) : parseBit (bitWord b) = some b := by
  cases b <;> rfl

@[simp] theorem parseBits_bitWords (bits : List Bool) :
    (bits.map bitWord).mapM parseBit = some bits := by
  induction bits with
  | nil => rfl
  | cons bit bits ih => simp [ih]

def relationWords (relation : (RelationTable q)) : List Nat := relation.toList.map bitWord

@[simp] theorem relationWords_length (relation : (RelationTable q)) :
    (relationWords relation).length = (q * q) := by simp [relationWords]

def parseRelation (q : Nat) (words : List Nat) : Option (RelationTable q) := do
  let bits ← words.mapM parseBit
  if length_ok : bits.length = (q * q) then
    some ⟨bits.toArray, by simpa using length_ok⟩
  else none

@[simp] theorem parseRelation_encoded (relation : (RelationTable q)) :
    (parseRelation q) (relationWords relation) = some relation := by
  unfold parseRelation relationWords
  rw [parseBits_bitWords]
  simp
  exact Vector.toArray_toList

def rowWords {n m : Nat} (row : DartRow q n m) : List Nat :=
  [row.tail.val, row.reverseIndex.val] ++ relationWords row.relation

def parseRow (q : Nat) (vertices darts : Nat) : List Nat → Option (DartRow q vertices darts × List Nat)
  | tail :: reverseIndex :: words => do
      let tail ← parseLabel vertices tail
      let reverseIndex ← parseLabel darts reverseIndex
      let relation ← (parseRelation q) (words.take (q * q))
      return (⟨tail, reverseIndex, relation⟩, words.drop (q * q))
  | _ => none

@[simp] theorem parseRow_encoded {n m : Nat} (row : DartRow q n m) (rest : List Nat) :
    (parseRow q) n m (rowWords row ++ rest) = some (row, rest) := by
  cases row with
  | mk tail reverseIndex relation =>
      have taken := List.take_left' (l₂ := rest) (relationWords_length relation)
      have dropped := List.drop_left' (l₂ := rest) (relationWords_length relation)
      simp [rowWords, parseRow, taken, dropped]

def parseRows (q : Nat) (vertices darts : Nat) :
    Nat → List Nat → Option (List (DartRow q vertices darts) × List Nat)
  | 0, words => some ([], words)
  | count + 1, words => do
      let (row, words) ← (parseRow q) vertices darts words
      let (rows, words) ← (parseRows q) vertices darts count words
      return (row :: rows, words)

@[simp] theorem parseRows_encoded {n m : Nat} (rows : List (DartRow q n m)) (rest : List Nat) :
    (parseRows q) n m rows.length (rows.flatMap rowWords ++ rest) = some (rows, rest) := by
  induction rows with
  | nil => rfl
  | cons row rows ih => simp [parseRows, List.append_assoc, ih]

def tableWords (table : (Table q)) : List Nat :=
  [table.vertices, table.darts] ++ (rowList table).flatMap rowWords

def tableBits (table : (Table q)) : List Bool := encodeWords (tableWords table)

def decodeTableWords (q : Nat) : List Nat → Option (Table q)
  | vertices :: darts :: words => do
      let (parsed, trailing) ← (parseRows q) vertices darts darts words
      if trailing = [] then
        if length_ok : parsed.length = darts then
          let rows : Rows q vertices darts := ⟨parsed.toArray, by simpa using length_ok⟩
          if valid : Valid rows then some ⟨vertices, darts, rows, valid⟩ else none
        else none
      else none
  | _ => none

@[simp] theorem decodeTableWords_encoded (table : (Table q)) :
    (decodeTableWords q) (tableWords table) = some table := by
  cases table with
  | mk vertices darts rows valid =>
      have parsed := parseRows_encoded rows.toList []
      simp only [Vector.length_toList, List.append_nil] at parsed
      simp [tableWords, rowList, decodeTableWords, parsed, valid, Vector.toArray_toList]

def decodeTableBits (q : Nat) (bits : List Bool) : Option (Table q) :=
  decodeWords bits >>= (decodeTableWords q)

@[simp] theorem decodeTableBits_encoded (table : (Table q)) :
    (decodeTableBits q) (tableBits table) = some table := by
  simp [decodeTableBits, tableBits]

def encoding (q : Nat) : Computability.Encoding (Table q) Bool where
  encode := tableBits
  decode := (decodeTableBits q)
  decode_encode := decodeTableBits_encoded

theorem tableBits_injective : Function.Injective (tableBits (q := q)) := (encoding q).encode_injective

@[simp] theorem rowWords_length {n m : Nat} (row : DartRow q n m) :
    (rowWords row).length = (q * q + 2) := by
  simp only [rowWords, List.length_append, List.length_cons, List.length_nil,
    relationWords_length]
  omega

theorem rowsWords_length {n m : Nat} (rows : List (DartRow q n m)) :
    (rows.flatMap rowWords).length = (q * q + 2) * rows.length := by
  induction rows with
  | nil => rfl
  | cons row rows ih => simp [ih, Nat.mul_add, Nat.add_comm]

@[simp] theorem tableWords_length (table : (Table q)) :
    (tableWords table).length = 2 + (q * q + 2) * table.darts := by
  simp only [tableWords, List.length_append, List.length_cons, List.length_nil,
    rowsWords_length, rowList_length]

theorem tableWords_length_le_bits (table : (Table q)) :
    2 + (q * q + 2) * table.darts ≤ (tableBits table).length := by
  rw [tableBits, encodeWords_length, ← tableWords_length]
  omega

theorem relationBits_length_le (relation : (RelationTable q)) :
    (encodeWords (relationWords relation)).length ≤ (2 * (q * q)) := by
  have h := encodeWords_length_le (relationWords relation) 1 (by
    intro word hword
    obtain ⟨bit, _, rfl⟩ := List.mem_map.mp hword
    cases bit <;> decide)
  simpa only [relationWords_length, Nat.mul_comm] using h

theorem rowBits_length_le {n m : Nat} (row : DartRow q n m) :
    (encodeWords (rowWords row)).length ≤ n + m + (2 * (q * q)) := by
  have ht := row.tail.isLt
  have hr := row.reverseIndex.isLt
  have hp := relationBits_length_le row.relation
  simp only [rowWords, encodeWords_append, List.length_append, encodeWords,
    encodeWord_length, List.length_nil] at ⊢
  omega

theorem rowsBits_length_le {n m : Nat} (rows : List (DartRow q n m)) :
    (encodeWords (rows.flatMap rowWords)).length ≤ rows.length * (n + m + (2 * (q * q))) := by
  induction rows with
  | nil => simp [encodeWords]
  | cons row rows ih =>
      have hrow := rowBits_length_le row
      simp only [List.flatMap_cons, encodeWords_append, List.length_append,
        List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

theorem tableBits_length_le (table : (Table q)) :
    (tableBits table).length ≤ table.vertices + table.darts + 2 +
      table.darts * (table.vertices + table.darts + (2 * (q * q))) := by
  have hrows := rowsBits_length_le (rowList table)
  rw [rowList_length] at hrows
  simp only [tableBits, tableWords, encodeWords_append, List.length_append,
    encodeWords, encodeWord_length, List.length_nil]
  omega

theorem vertices_le_tableBits_length (table : (Table q)) :
    table.vertices ≤ (tableBits table).length := by
  simp only [tableBits, tableWords, encodeWords_append, List.length_append,
    encodeWords, encodeWord_length, List.length_nil]
  omega

theorem darts_le_tableBits_length (table : (Table q)) :
    table.darts ≤ (tableBits table).length := by
  simp only [tableBits, tableWords, encodeWords_append, List.length_append,
    encodeWords, encodeWord_length, List.length_nil]
  omega

end BinPackingGames.Foundations.PCP.GenericGraphTables

namespace BinPackingGames.Foundations.PCP.GraphTableComplexity

open BinPackingGames.Foundations.Complexity
open Polynomial

end BinPackingGames.Foundations.PCP.GraphTableComplexity

namespace BinPackingGames.Foundations.PCP.AlphabetTable.Input

open BinPackingGames.Foundations.Complexity

export GenericGraphTables (Label RelationTable DartRow Rows Valid Table
  relationIndex relationIndex_val relationAt relationOf relationAt_relationOf
  reverseAt acceptsAt rowList rowList_length semantics semantics_reverse
  semantics_tail semantics_accepts ofGraph semantics_ofGraph ofEnumeratedGraph
  bitWord relationWords relationWords_length rowWords rowWords_length
  rowsWords_length tableWords tableWords_length tableBits encoding
  parseRelation parseRow parseRows decodeTableWords decodeTableBits
  parseRelation_encoded parseRow_encoded parseRows_encoded
  decodeTableWords_encoded decodeTableBits_encoded tableBits_injective
  relationBits_length_le rowBits_length_le rowsBits_length_le tableWords_length_le_bits
  tableBits_length_le vertices_le_tableBits_length darts_le_tableBits_length)

variable {q n m : Nat}

end BinPackingGames.Foundations.PCP.AlphabetTable.Input

namespace BinPackingGames.Foundations.PCP.RawInitialMachineBudget

open Target Complexity

end BinPackingGames.Foundations.PCP.RawInitialMachineBudget

end OAI

end

-- OAI.Computability.VPVNP.GrammarLabels
section

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial ParseGrammar

/-- A terminal production is indexed by its state and variable. A binary production
records the parent layer and state, the split, and the two ordered child states. -/
abbrev GrammarLabel (V H : Type*) (n : ℕ) := (H × V) ⊕ (Σ d : Fin n, H × Fin d.val × H × H)

/-- The state table over the integer polynomial ring with distinct indeterminate labels. -/
noncomputable def universalGrammar (V H : Type*) (n : ℕ) :
    ParseGrammar (MvPolynomial (GrammarLabel V H n) ℤ) V H n where
  terminal h v := X (.inl (h, v))
  binary d h b i j := X (.inr ⟨d, h, b, i, j⟩)

variable {V H R : Type*} {n m : ℕ}

/-- The scalar assigned to each production label by a given grammar. -/
def ParseGrammar.labelValue (G : ParseGrammar R V H n) : GrammarLabel V H n → R
  | .inl (h, v) => G.terminal h v
  | .inr ⟨d, h, b, i, j⟩ => G.binary d h b i j

/-- Specialize the universal integer labels to the entries of `G`. -/
noncomputable def ParseGrammar.specializeLabels [CommRing R] (G : ParseGrammar R V H n) :
    MvPolynomial (GrammarLabel V H n) ℤ →+* R := eval₂Hom (Int.castRingHom R) G.labelValue

variable [Fintype V] [Fintype H]

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ParseHistogram
section

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

open MvPolynomial

variable {V H : Type*} {n m : ℕ}

/-- The exponent of each terminal or binary production label in a given ordered parse. -/
noncomputable def histogram (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    GrammarLabel V H n →₀ ℕ :=
  match d, p with
  | ⟨0, _⟩, .leaf v => Finsupp.single (.inl (h, v)) 1
  | ⟨k + 1, hk⟩, .node b i j left right =>
    Finsupp.single (.inr ⟨⟨k + 1, hk⟩, h, b, i, j⟩) 1 +
      histogram (leftDegree ⟨k + 1, hk⟩ b) i left +
      histogram (rightDegree ⟨k + 1, hk⟩ b) j right
termination_by d.val
decreasing_by
  all_goals first | exact leftDegree_lt _ _ | exact rightDegree_lt _ _

end ParseGrammar

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseTable
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseTable

open MvPolynomial VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {V H : Type*} [Fintype V] [Fintype H]

/-- A full output coordinate of a universal integral grammar. -/
noncomputable def coordinate {n : ℕ} (d : Fin n) (h : H) (e : V →₀ ℕ) :
    MvPolynomial (GrammarLabel V H n) ℤ :=
  ((universalGrammar V H n).eval d h).coeff e

/-- Number of states for a table accepting circuits with at most `s` gates. -/
abbrev State (V : Type*) [Fintype V] (s : ℕ) := Fin (Fintype.card V + s + 1)

/-- The simultaneous polynomial map to all degree-`k + 1` coefficients. -/
noncomputable def table (V : Type*) [Fintype V] (k s : ℕ) (e : DegreeMonomial V (k + 1)) :
    MvPolynomial (GrammarLabel V (State V s) (k + 1)) ℤ :=
  coordinate (Fin.last k) (0 : State V s) e.val

end ParseTable

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryCircuitPower
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open VPVNP Homogenize MvPolynomial

/-- Binary powering on little-endian ring-valued bit inputs. -/
def binaryPower {R : Type*} [Ring R] (x : R) : (w : ℕ) → (Fin w → R) → R
  | 0, _ => 1
  | w+1, b => (binaryPower x w (b ∘ Fin.succ)) ^ 2 * (1 + b 0 * (x - 1))

variable {R σ : Type*} [CommRing R]

end ResidueFourier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryCircuit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open VPVNP Homogenize ResidueBox MvPolynomial
open scoped BigOperators Classical

/-- The three scalar inputs at the end are the validity bit, the monomial
coefficient, and the row basis element, respectively. -/
abbrev EntryInput (σ : Type*) (w : ℕ) := Option σ ⊕ (Option σ × Fin w) ⊕ Fin 3

/-- Field assignment to the variable entry circuit, with zero/one encoding of bits. -/
def entryAssignment {σ K : Type*} [Field K] {w : ℕ} (x : Option σ → Kˣ)
    (bits : Option σ → Fin w → Bool) (valid : Bool) (a b : K) : EntryInput σ w → K :=
  Sum.elim (fun i => (x i : K)) (Sum.elim (fun z => if bits z.1 z.2 then 1 else 0)
    ![if valid then 1 else 0, a, b])

variable {σ ι E K : Type*} [Field E] [Field K] [Fintype K] [Fintype ι] [Fintype σ]

/-- The ordinary polynomial evaluated on guessed field tuples and binary query data.
Inverse powers on the grid use the Fermat exponent `card Kˣ - 1`. -/
noncomputable def entryPolynomial (φ : E →+* K) (q w : ℕ)
    (g : ι → MvPolynomial (Option σ) E) : MvPolynomial (EntryInput σ w) K :=
  C (((Fintype.card Kˣ : K)^Fintype.card (Option σ))⁻¹) *
    X (.inr (.inr 0)) * X (.inr (.inr 1)) * X (.inr (.inr 2)) *
    (∏ t, (rename Sum.inl (map φ (g t))) ^ (q-1)) *
    ∏ i, binaryPower (X (.inl i) ^ (Fintype.card Kˣ-1)) w (fun j => X (.inr (.inl (i,j))))

/-- Gate budget of the joint evaluator. It is polynomial in the chart gate
bound, the two coordinate counts and the bit widths of the field and the powers. -/
def entryGateBudget (charts coords chartSize qBits fieldBits w : ℕ) : ℕ :=
  5 + charts*(chartSize+5*qBits+1) + coords*(5*fieldBits+5*w+1)

end ResidueFourier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchSpecializationRelations
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace BranchSpecialization

open MvPolynomial
open scoped Matrix

/-- Exponent vectors of monomials of total degree at most `D`. -/
def BoundedMonomial (σ : Type*) (D : ℕ) := {m : σ →₀ ℕ // m.degree ≤ D}

noncomputable instance {σ : Type*} [Finite σ] (D : ℕ) : Fintype (BoundedMonomial σ D) :=
  (Finsupp.finite_of_degree_le (σ := σ) D).fintype

/-- The substitution matrix of Lemma 9.1 with every monomial of degree at most `D`
as a column and every parameter monomial of degree at most `d * D` as a row. -/
noncomputable def relationMatrix {ι σ R : Type*} [CommSemiring R]
    (Y : ι → MvPolynomial σ R) (d D : ℕ) :
    Matrix (BoundedMonomial σ (d * D)) (BoundedMonomial ι D) R :=
  fun a b => (b.val.prod fun i e => Y i ^ e).coeff a.val

/-- Monomial evaluations at the proposed point of the image closure. -/
noncomputable def pointRow {ι R : Type*} [CommSemiring R] (c : ι → R) (D : ℕ) :
    BoundedMonomial ι D → R := fun b => b.val.prod fun i e => c i ^ e

/-- The polynomial image as a set of points in affine space. -/
def polynomialImage {ι σ K : Type*} [CommSemiring K] (Y : ι → MvPolynomial σ K) :
    Set (ι → K) := Set.range fun x : σ → K => fun i => eval x (Y i)

noncomputable def equation {ι K : Type*} [Finite ι] [CommSemiring K] {D : ℕ}
    (v : BoundedMonomial ι D → K) : MvPolynomial ι K :=
  ∑ b, monomial b.val (v b)

end BranchSpecialization

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchSpecializationHeight
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace BranchSpecialization

open MvPolynomial

variable {σ ι : Type*}

/-- Sum of the absolute values of all integer coefficients. -/
noncomputable def coefficientNorm (p : MvPolynomial σ ℤ) : ℕ :=
  ∑ a ∈ p.support, (p.coeff a).natAbs

end BranchSpecialization

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchCurvePlace
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- Generic parameters in their rational function field. -/
abbrev ParameterField (σ K : Type*) [Field K] := FractionRing (MvPolynomial σ K)

/-- Inclusion of the polynomial table entries into the parameter field. -/
noncomputable def genericTable {σ ι K : Type*} [Field K] (Y : ι → MvPolynomial σ K) :
    MvPolynomial ι K →+* ParameterField σ K :=
  (algebraMap _ _).comp (eval₂Hom C Y)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchGraph
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- Homogeneous coordinates of the generic point of parameter space. -/
noncomputable def homogeneousParameters (σ K : Type*) [Field K] :
    Option σ → ParameterField σ K :=
  fun j => j.elim 1 (fun i => algebraMap _ _ (X i : MvPolynomial σ K))

/-- The chart of the graph is defined by all relations on the ratios of homogeneous
parameters and the generic coefficient outputs. One chart coordinate is identically one. -/
noncomputable def graphChartMap {σ ι K : Type*} [Field K] (Y : ι → MvPolynomial σ K)
    (k : Option σ) : MvPolynomial (Option σ ⊕ ι) K →+* ParameterField σ K :=
  eval₂Hom ((genericTable Y).comp C)
    (Sum.elim (fun j => homogeneousParameters σ K j / homogeneousParameters σ K k)
      (fun i => genericTable Y (X i)))

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchCurveDVR
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

/-- The normalization of the parameter line in the curve function field,
as an actual subring of that field. -/
noncomputable abbrev lineNormalization (K L : Type*) [Field K] [Field L] [Algebra (Polynomial K) L] :
    Subring L := (integralClosure (Polynomial K) L).toSubring

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchSliceTable
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R : Type*} [CommRing R] {k h n : ℕ}

/-- Evaluate one degree layer from the previously stored layers. -/
noncomputable def tableRow (G : ParseGrammar R (Fin k) (Fin h) n) (z : Fin k → R)
    (d : Fin n) (previous : Vector (Vector R h) d.val) : Vector R h :=
  Vector.ofFn fun state =>
    if d.val = 0 then ∑ i, G.terminal state i * z i
    else ∑ idx : Fin d.val × Fin h × Fin h,
      G.binary d state idx.1 idx.2.1 idx.2.2 *
        previous[idx.1.val][idx.2.1.val] *
        (previous[d.val - 1 - idx.1.val]'(rightDegree_lt d idx.1))[idx.2.2.val]

/-- Materialize the first `m` degree layers in increasing order. -/
noncomputable def tableRows (G : ParseGrammar R (Fin k) (Fin h) n) (z : Fin k → R) :
    (m : ℕ) → m ≤ n → Vector (Vector R h) m
  | 0, _ => #v[]
  | m + 1, hm =>
    let previous := tableRows G z m (by omega)
    previous.push (tableRow G z ⟨m, hm⟩ previous)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryCircuitTable
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open VPVNP Homogenize MvPolynomial
open scoped Classical

variable {K τ : Type*} [CommRing K] {k h n : ℕ}

/-- Scalar cost of building the shared table, uniformly in the grammar weights and
in the field elements substituted for the original polynomial's variables. -/
def tableGateBudget (k h n : ℕ) := n*h*(2*k+3*(n*h*h))

/-- Weighted output of the universal grammar in the ring of the chart's parameter
polynomials. `label` permits any numbering of the terminal and binary parameters. -/
noncomputable def weightedTable {K τ : Type*} [CommRing K] (k h n : ℕ)
    (label : GrammarLabel (Fin k) (Fin h) n → τ) (z : Fin k → K) (d : Fin n) (s : Fin h) :
    MvPolynomial τ K :=
  let G : ParseGrammar (MvPolynomial τ K) (Fin k) (Fin h) n :=
    ⟨fun a i => X (label (.inl (a,i))), fun j a b u v => X (label (.inr ⟨j,a,b,u,v⟩))⟩
  eval (C ∘ z) (G.eval d s)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeneratorGeneric
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Generator

open MvPolynomial Set

/-- Zariski topology on the actual affine points, induced from the prime spectrum. -/
noncomputable abbrev affineTopology (ι K : Type*) [Field K] : TopologicalSpace (ι → K) :=
  TopologicalSpace.induced (pointToPoint (k := K) (K := K)) inferInstance

variable {ι κ K : Type*} [Field K]

/-- Use the affine Zariski topology for the point-set statements in this module. -/
noncomputable local instance pointTopologyGeneric : TopologicalSpace (ι → K) := affineTopology ι K

end Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.MacaulayReduction
section

namespace OAI
namespace Computability
namespace VPVNP

namespace CertificateReduction

open MvPolynomial RadicalCertificate

variable {t : ℕ} {ι : Type*} [Fintype ι]

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.prop⟩

end CertificateReduction

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SliceGeometryProjection
section

namespace OAI
namespace Computability
namespace VPVNP

namespace SliceGeometry

open MvPolynomial RadicalCertificate
open scoped Polynomial

variable {ι : Type*} {t : ℕ}

/-- Adjoin the equation fixing the selected coordinate to the parameter. -/
noncomputable def coordinateEquations {R : Type*} [CommRing R]
    (F : ι → MvPolynomial (Fin t) R) (i : Fin t) (c : R) :
    Option ι → MvPolynomial (Fin t) R :=
  Option.elim' (X i - C c) F

variable {E : Type*} [Field E]

/-- The Macaulay matrix over the univariate parameter ring. -/
noncomputable def coordinatePencil (F : ι → MvPolynomial (Fin t) E) (i : Fin t) (H D : ℕ) :
    Matrix (Option ι × BoundedMonomial t H) (BoundedMonomial t D) E[X] :=
  macaulayMatrix (coordinateEquations (fun j => map Polynomial.C (F j)) i Polynomial.X) H D

/-- Augment the matrix pencil by the constant coefficient row of one. -/
noncomputable def augmentedCoordinatePencil (F : ι → MvPolynomial (Fin t) E) (i : Fin t)
    (H D : ℕ) :
    Matrix (Option (Option ι × BoundedMonomial t H)) (BoundedMonomial t D) E[X] :=
  Option.elim' (fun j => Polynomial.C (coefficientRow D (1 : MvPolynomial (Fin t) E) j))
    (coordinatePencil F i H D)

variable {K : Type*} [Field K] [Algebra K E]

/-- Present the partially pinned set using the original equations and one
potential linear equation per variable. An unused pin contributes zero. -/
noncomputable def pinnedEquations (F : ι → MvPolynomial (Fin t) K) (s : Finset (Fin t))
    (a : Fin t → K) : ι ⊕ Fin t → MvPolynomial (Fin t) K :=
  Sum.elim F fun j => if j ∈ s then X j - C (a j) else 0

/-- Extend the system of partial pins to the geometric field. -/
noncomputable def geometricPinnedEquations (F : ι → MvPolynomial (Fin t) K)
    (s : Finset (Fin t)) (a : Fin t → K) : ι ⊕ Fin t → MvPolynomial (Fin t) E :=
  fun j => map (algebraMap K E) (pinnedEquations F s a j)

end SliceGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SliceGeometry
section

namespace OAI
namespace Computability
namespace VPVNP

namespace SliceGeometry

open MvPolynomial RadicalCertificate

variable {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E]
variable {ι : Type*} [Fintype ι] {t : ℕ}

/-- A monotone upper bound on the exceptional scalar count, independent of
the pins already chosen. -/
def projectionBound (t H d : ℕ) := 2 * (H + d + 1) ^ t

end SliceGeometry

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalCellLeaves
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing

/-- The three events recorded by the bit checker after it reads the private
assignment and routes any selector subsequence. -/
inductive Leaf (Param Gadget : Type*)
  | check (accepted : Bool)
  | scalar (position : Gadget)
  | power (parameter : Param) (place : ℕ) (selected : Bool)
  deriving DecidableEq

variable {Param Gadget E : Type*}

variable {A D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} [CommSemiring E]

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeStackControl
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.StackCompiler

open UniversalMachine

/-- Encode a Boolean by one of the two nonblank tape symbols. -/
def bit (b : Bool) : Symbol := if b then 2 else 1

variable {k : ℕ} {Q : Type*}

variable (code : StackCode (Fin k) Q)

/-- The byte stream of a block of consecutive stacks. -/
def fields (ss : List (List Bool)) : List Symbol :=
  ss.flatMap fun s => s.map bit ++ [0]

@[simp] theorem fields_cons (s : List Bool) (ss : List (List Bool)) :
    fields (s :: ss) = s.map bit ++ 0 :: fields ss := by simp [fields, List.append_assoc]

end RAMTape.StackCompiler

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBooleanLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.BooleanLayout

open VPVNP (Ref)
open VPVNP.BooleanTranscript
open scoped Classical

variable {X W J : Type} {s : ℕ}

/-- Private guesses, intermediate Boolean gate values and two fixed Boolean constants. -/
abbrev Hidden (W : Type) (s : ℕ) := W ⊕ (Fin s ⊕ Bool)

/-- The gate constraints, constant checks, output acceptance and unary weight factors. -/
abbrev Tests (J : Type) (s : ℕ) := Fin s ⊕ (Bool ⊕ (Unit ⊕ J))

/-- Every Boolean gate test takes two operands and its output. All other tests are unary. -/
abbrev arity : Tests J s → ℕ := Sum.elim (fun _ => 3) (fun _ => 1)

def wire {k : ℕ} (emb : Fin k → Fin s) : Ref Bool (X ⊕ W) k → X ⊕ Hidden W s
  | .var (.inl x) => .inl x
  | .var (.inr w) => .inr (.inl w)
  | .gate i => .inr (.inr (.inl (emb i)))
  | .const b => .inr (.inr (.inr b))

def earlier (i : Fin s) (j : Fin i.val) : Fin s := ⟨j.val,j.isLt.trans i.isLt⟩

def gateArgs (i : Fin s) (g : Gate (X ⊕ W) i.val) : Fin 3 → X ⊕ Hidden W s :=
  match g with
  | .and a b => ![wire (earlier i) a, wire (earlier i) b, .inr (.inr (.inl i))]
  | .not a => ![wire (earlier i) a, .inr (.inr (.inr false)), .inr (.inr (.inl i))]

/-- Assignment of each local argument to its original variable. -/
def args (c : Circuit (X ⊕ W) s) (weighted : J → W) :
    (t : Tests J s) → Fin (arity t) → X ⊕ Hidden W s
  | .inl i => gateArgs i (BooleanRows.row c.program i)
  | .inr (.inl b) => fun _ => .inr (.inr (.inr b))
  | .inr (.inr (.inl _)) => fun _ => wire id c.output
  | .inr (.inr (.inr j)) => fun _ => .inr (.inl (weighted j))

variable {R : Type*} [CommSemiring R]

def gateOk {σ : Type} {k : ℕ} (g : Gate σ k) (z : Fin 3 → Bool) : Bool :=
  match g with
  | .and _ _ => (z 0 && z 1) == z 2
  | .not _ => (!z 0) == z 2

/-- The local tensor tables of the Boolean computation. -/
def factor (c : Circuit (X ⊕ W) s) (weight : J → Bool → R) :
    (t : Tests J s) → (Fin (arity t) → Bool) → R
  | .inl i => fun z => if gateOk (BooleanRows.row c.program i) z then 1 else 0
  | .inr (.inl b) => fun z => if z (0 : Fin 1) = b then 1 else 0
  | .inr (.inr (.inl _)) => fun z => if z (0 : Fin 1) then 1 else 0
  | .inr (.inr (.inr j)) => fun z => weight j (z (0 : Fin 1))

end ParseBatch.BooleanLayout

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBooleanNetwork
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.BooleanLayout

open VPVNP.BooleanTranscript
open scoped Classical

variable {X W J : Type} {s : ℕ} [Fintype X] [Fintype W] [Fintype J]

/-- The physical layout of the verifier and its unary weights. -/
noncomputable def layout (c : Circuit (X ⊕ W) s) (weighted : J → W) :
    Layout X (Hidden W s) (Tests J s) := Layout.ofArguments arity (args c weighted)

variable (c : Circuit (X ⊕ W) s) (weighted : J → W)

end ParseBatch.BooleanLayout

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBooleanPhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.BooleanLayout

open VPVNP.BooleanTranscript
open scoped Classical

variable {X W J : Type} {s : ℕ} [Fintype X] [Fintype W] [Fintype J]
variable (c : Circuit (X ⊕ W) s) (weighted : J → W)

/-- There is one distinct physical site per designated weight. -/
def weightSite : J ↪ (layout c weighted).Site where
  toFun j := .inl (.inr (.inr (.inr j)))
  inj' := by intro i j h; simpa using h

/-- The unique occurrence wire at a unary weight site. -/
noncomputable def weightEdge (j : J) : (layout c weighted).Edge :=
  .inr ((layout c weighted).slots.symm ⟨.inr (.inr (.inr j)), (0 : Fin 1)⟩)

/-- The occurrence wire enters the weight site. -/
theorem weightEdge_dst (j : J) :
    (layout c weighted).network.dst (weightEdge c weighted j) = weightSite c weighted j := by
  simp [weightEdge, weightSite, Layout.network]
  rfl

variable {R : Type*} [CommSemiring R] (weight : J → Bool → R)

end ParseBatch.BooleanLayout

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchRationalSubstitution
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate

variable {I σ K : Type*} [Field K]

/-- The numerator after substituting chart coordinates with one common denominator
and clearing to a prescribed total degree. -/
noncomputable def clearedSubstitution (den : MvPolynomial σ K) (num : I → MvPolynomial σ K)
    (e : ℕ) (p : MvPolynomial I K) : MvPolynomial σ K :=
  ∑ a ∈ p.support, C (p.coeff a) * (a.prod fun i j => num i ^ j) * den ^ (e-a.degree)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open ResiduePins ResidueBox VPVNP.RAMSerialization VPVNP.BurstRAM
open scoped Classical

/-- One binary field encoding each allowed index exactly once. -/
structure PinCodec (I : Type*) (d : ℕ) where
  /-- Canonical pin bits for the index. -/
  encode : I → Fin d → Bool
  /-- Range-check all fields and recover the index, or reject the word. -/
  decode : (Fin d → Bool) → Option I
  /-- Successful words have exactly one canonical representation. -/
  decode_eq_some : ∀ b i, decode b = some i ↔ b = encode i

variable {h β H w : ℕ}

/-- The basis address, shifted time exponent and shifted parameter exponents, in field order. -/
def pinWords (hβ : β ≤ 2^w) (hH : 2*H < 2^w) (i : Index (Fin β) (Fin h) H) :
    Fin (h+2) → Word w :=
  let x (k : Option (Fin h)) : Word w :=
    ⟨(i.2.val k + H).toNat, by
      have bound : i.2.val k ≤ H := by cases k with
        | none => exact i.2.property.1.2
        | some j => exact (i.2.property.2 j).2
      omega⟩
  Fin.cons (i.1.castLE hβ) (Fin.cons (x none) fun j => x (some j))

/-- Admissible binary fields for a pin, with nonnegative parameter exponents. -/
def within (β H : ℕ) (a : Fin (h+2) → Word w) : Prop :=
  (a 0).val < β ∧ (a 1).val ≤ 2*H ∧
    ∀ j : Fin h, H ≤ (a j.succ.succ).val ∧ (a j.succ.succ).val ≤ 2*H

def wordsIndex (a : Fin (h+2) → Word w) (ha : within β H a) : Index (Fin β) (Fin h) H :=
  (⟨(a 0).val, ha.1⟩, ⟨fun k => match k with
    | none => ((a 1).val : ℤ) - H
    | some j => ((a j.succ.succ).val : ℤ) - H, by
      refine ⟨⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩⟩
      · change - (H : ℤ) ≤ ((a 1).val : ℤ) - H
        omega
      · change ((a 1).val : ℤ) - H ≤ H
        have := ha.2.1; omega
      · change 0 ≤ ((a j.succ.succ).val : ℤ) - H
        have := (ha.2.2 j).1; omega
      · change ((a j.succ.succ).val : ℤ) - H ≤ H
        have := (ha.2.2 j).2; omega⟩)

theorem pinWords_valid (hβ : β ≤ 2^w) (hH : 2*H < 2^w) (i : Index (Fin β) (Fin h) H) :
    within β H (pinWords hβ hH i) := by
  refine ⟨by simp [pinWords], ?_, fun j => ?_⟩
  · change (i.2.val none + H).toNat ≤ 2*H
    have := i.2.property.1.2; omega
  · change H ≤ (i.2.val (some j) + H).toNat ∧ (i.2.val (some j) + H).toNat ≤ 2*H
    have := i.2.property.2 j; omega

theorem wordsIndex_pinWords (hβ : β ≤ 2^w) (hH : 2*H < 2^w)
    (i : Index (Fin β) (Fin h) H) : wordsIndex (pinWords hβ hH i) (pinWords_valid ..) = i := by
  apply Prod.ext
  · apply Fin.ext; rfl
  · apply Subtype.ext; funext k
    cases k with
    | none =>
      change (((i.2.val none + H).toNat : ℕ) : ℤ) - H = i.2.val none
      have := i.2.property.1.1; omega
    | some j =>
      change (((i.2.val (some j) + H).toNat : ℕ) : ℤ) - H = i.2.val (some j)
      have := (i.2.property.2 j).1; omega

theorem pinWords_wordsIndex (hβ : β ≤ 2^w) (hH : 2*H < 2^w)
    (a : Fin (h+2) → Word w) (ha : within β H a) : pinWords hβ hH (wordsIndex a ha) = a := by
  funext j
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun i => ?_) j) j
  · apply Fin.ext; rfl
  · apply Fin.ext; change (((a 1).val : ℤ) - H + H).toNat = (a 1).val; simp
  · apply Fin.ext
    change (((a i.succ.succ).val : ℤ) - H + H).toNat = (a i.succ.succ).val
    simp

/-- Explicit coding used by the live and substituted pins of a numbered
residue chart. Only individual `w`-bit words are decoded. -/
noncomputable def boxPinCodec (h : ℕ) (hβ : β ≤ 2^w) (hH : 2*H < 2^w) :
    PinCodec (Index (Fin β) (Fin h) H) ((h+2)*w) where
  encode i := arrayBits _ _ (pinWords hβ hH i)
  decode b :=
    let a := (arrayBits _ _).symm b
    if ha : within β H a then some (wordsIndex a ha) else none
  decode_eq_some b i := by
    let a := (arrayBits _ _).symm b
    change (if ha : within β H a then some (wordsIndex a ha) else none) = some i ↔ _
    constructor
    · split_ifs with ha
      · intro he
        obtain rfl := Option.some.inj he
        rw [pinWords_wordsIndex]
        exact ((arrayBits _ _).apply_symm_apply _).symm
      · simp
    · rintro rfl
      have he : a = pinWords hβ hH i := (arrayBits _ _).symm_apply_apply _
      have ha : within β H a := he ▸ pinWords_valid hβ hH i
      rw [dite_eq_left ha]
      congr 1
      simpa only [he] using wordsIndex_pinWords hβ hH i

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchCurveBoxRatio
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial ResidueBox Residue.JetRing

variable {E σ : Type*} [Field E] [Fintype σ] [DecidableEq σ]

/-- The polynomial Jacobian in all the coordinates, with partial derivatives
only in the `some` coordinates. -/
noncomputable def boxJacobian (g : σ → MvPolynomial (Option σ) E) : MvPolynomial (Option σ) E :=
  (Matrix.of fun i j => pderiv (some j) (g i)).det

/-- Numerator obtained by clearing the negative time exponent. -/
noncomputable def boxNumerator (e : Exponent σ) : MvPolynomial (Option σ) E :=
  X none ^ (e none).toNat * ∏ i, X (some i) ^ (e (some i)).toNat

/-- Denominator obtained by clearing the negative time exponent. -/
noncomputable def boxDenominator (g : σ → MvPolynomial (Option σ) E) (e : Exponent σ) :
    MvPolynomial (Option σ) E := X none ^ (-e none).toNat * boxJacobian g

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalEntry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open ResidueBox ResidueFourier ResiduePins Module
open scoped BigOperators Classical

variable {σ β ι E K : Type*} [Fintype σ] [Fintype β] [Fintype ι]
    [Field E] [Field K] [Fintype K] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) E] [Algebra (ZMod p) K]

/-- A parameter monomial carries no power of the distinguished curve coordinate `t`. -/
def parameterShift (μ : σ →₀ ℕ) : Exponent σ := Option.elim' 0 (fun i => (μ i : ℤ))

/-- Additive entry of the actual residue matrix at a chosen substituted row
and live column. Its parameter argument is the formal polynomial exponent. -/
noncomputable def entryWeight (B : Basis β (ZMod p) E) (H q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (μ : σ →₀ ℕ) (i j : Index β σ H) : E →+ ZMod p where
  toFun a := weights B H q hq g (.id E) (parameterShift μ) a i j
  map_zero' := by simp
  map_add' a b := by simp

variable {p}

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BinPacking.Computation.PoweringMachineRow
section

namespace OAI

namespace BinPackingGames.Foundations.Complexity.Runtime

def statementPushBound {K : Type} {Γ : K → Type} {Λ σ : Type} :
    Turing.TM2.Stmt Γ Λ σ → Nat
  | .push _ _ next => statementPushBound next + 1
  | .peek _ _ next => statementPushBound next
  | .pop _ _ next => statementPushBound next
  | .load _ next => statementPushBound next
  | .branch _ yes no => max (statementPushBound yes) (statementPushBound no)
  | .goto _ => 0
  | .halt => 0

end BinPackingGames.Foundations.Complexity.Runtime

namespace BinPackingGames.Foundations.Complexity.MachineFixedBlockMap

open Turing

abbrev Buffer (N : Nat) := Fin N → Bool

def emptyBuffer (N : Nat) : Buffer N := fun _ => false

section Chains

variable {K Λ σ : Type} {N : Nat}

def fill (slots : List (Fin N)) (bits buffer : Buffer N) : Buffer N :=
  slots.foldl (fun buffer i => Function.update buffer i (bits i)) buffer

theorem fill_apply (slots : List (Fin N)) (bits buffer : Buffer N) (i : Fin N) :
    fill slots bits buffer i = if i ∈ slots then bits i else buffer i := by
  induction slots generalizing buffer with
  | nil => simp [fill]
  | cons j slots ih =>
      change fill slots bits (Function.update buffer j (bits j)) i = _
      rw [ih]
      by_cases hm : i ∈ slots
      · simp [hm]
      · by_cases he : i = j <;> simp [hm, he]

@[simp] theorem fill_all (bits buffer : Buffer N) :
    fill (List.ofFn id) bits buffer = bits := by
  funext i
  simp [fill_apply, List.mem_ofFn]

variable [DecidableEq K]

end Chains

section Block

variable {K Λ σ : Type} {N M : Nat}

variable [DecidableEq K]

end Block

end BinPackingGames.Foundations.Complexity.MachineFixedBlockMap

namespace BinPackingGames.Foundations.Complexity.PoweringMachineRow

open Turing
open MachineFixedBlockMap
open BinPackingGames.Foundations.PCP

abbrev Field (S : Nat) := (GraphTables.Label × GraphTables.Label) ⊕ (Fin S ⊕ Fin S)

def inputSize (t S : Nat) : Nat := t * (4096 + (S + S))

def fieldEquiv (S : Nat) : Field S ≃ Fin (4096 + (S + S)) :=
  (Equiv.sumCongr GraphTables.relationIndex
    (finSumFinEquiv : (Fin S ⊕ Fin S) ≃ Fin (S + S))).trans finSumFinEquiv

def inputEquiv (t S : Nat) : (Fin t × Field S) ≃ Fin (inputSize t S) :=
  (Equiv.prodCongr (Equiv.refl (Fin t)) (fieldEquiv S)).trans finProdFinEquiv

def packData {t S : Nat} (data : Fin t → Field S → Bool) : Buffer (inputSize t S) :=
  fun i => data ((inputEquiv t S).symm i).1 ((inputEquiv t S).symm i).2

@[simp] theorem packData_inputEquiv {t S : Nat}
    (data : Fin t → Field S → Bool) (k : Fin t) (f : Field S) :
    packData data (inputEquiv t S (k, f)) = data k f := by
  simp [packData]

def basePredicate {t S : Nat} (bits : Buffer (inputSize t S))
    (k : Fin t) (a b : GraphTables.Label) : Bool :=
  bits (inputEquiv t S (k, .inl (a, b)))

def leftMatches {t S : Nat} (bits : Buffer (inputSize t S))
    (k : Fin t) (i : Fin S) : Bool :=
  bits (inputEquiv t S (k, .inr (.inl i)))

def rightMatches {t S : Nat} (bits : Buffer (inputSize t S))
    (k : Fin t) (i : Fin S) : Bool :=
  bits (inputEquiv t S (k, .inr (.inr i)))

def firstMatch {S : Nat} (mask : Fin S → Bool) : Option (Fin S) :=
  (List.ofFn id).find? mask

def edgeAccept {t S q : Nat} (labelAt : Fin q → Fin S → GraphTables.Label)
    (bits : Buffer (inputSize t S)) (k : Fin t) (a b : Fin q) : Bool :=
  match firstMatch (leftMatches bits k), firstMatch (rightMatches bits k) with
  | some i, some j => basePredicate bits k (labelAt a i) (labelAt b j)
  | _, _ => false

def rowAccept {t S q : Nat} (labelAt : Fin q → Fin S → GraphTables.Label)
    (bits : Buffer (inputSize t S)) (a b : Fin q) : Bool :=
  (List.ofFn id).all (fun k : Fin t => edgeAccept labelAt bits k a b)

def rowBlock {t S q : Nat} (labelAt : Fin q → Fin S → GraphTables.Label)
    (bits : Buffer (inputSize t S)) : Buffer (q * q) :=
  fun i => rowAccept labelAt bits
    ((GenericGraphTables.relationIndex q).symm i).1
    ((GenericGraphTables.relationIndex q).symm i).2

@[simp] theorem rowBlock_at {t S q : Nat}
    (labelAt : Fin q → Fin S → GraphTables.Label)
    (bits : Buffer (inputSize t S)) (a b : Fin q) :
    rowBlock labelAt bits (GenericGraphTables.relationIndex q (a, b)) =
      rowAccept labelAt bits a b := by
  simp [rowBlock]

def encodeBit (b : Bool) : List Bool := if b then [true, false] else [false]

def encodeBits : List Bool → List Bool
  | [] => []
  | b :: bits => encodeBit b ++ encodeBits bits

@[simp] theorem encodeBits_append (xs ys : List Bool) :
    encodeBits (xs ++ ys) = encodeBits xs ++ encodeBits ys := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [encodeBits, ih, List.append_assoc]

section Chains

variable {K Λ σ : Type} {N : Nat}

variable [DecidableEq K]

end Chains

section Block

variable {K Λ σ : Type} {N M : Nat}

variable [DecidableEq K]

end Block

end BinPackingGames.Foundations.Complexity.PoweringMachineRow

end OAI

end

-- OAI.Computability.BinPacking.Reductions.MachineSubstitution
section

namespace OAI

namespace BinPackingGames.Reduction.MachineSubstitution

open Turing

open BinPackingGames.Foundations.Complexity

section PushWord

variable {K Λ σ : Type} {Γ : K → Type} [DecidableEq K]

def pushWord (dst : K) : List (Γ dst) → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], continuation => continuation
  | symbol :: word, continuation =>
      .push dst (fun _ => symbol) (pushWord dst word continuation)

theorem stepAux_pushWord (dst : K) (word : List (Γ dst))
    (continuation : TM2.Stmt Γ Λ σ) (state : σ) (tapes : ∀ k, List (Γ k)) :
    TM2.stepAux (pushWord dst word continuation) state tapes =
      TM2.stepAux continuation state
        (Function.update tapes dst (word.reverse ++ tapes dst)) := by
  induction word generalizing tapes with
  | nil => simp [pushWord]
  | cons symbol word ih =>
    simp only [pushWord, TM2.stepAux]
    rw [ih]
    simp only [Function.update_self, Function.update_idem, List.reverse_cons,
      List.append_assoc, List.singleton_append]

omit [DecidableEq K] in
theorem statementPushBound_pushWord (dst : K) (word : List (Γ dst))
    (continuation : TM2.Stmt Γ Λ σ) :
    Runtime.statementPushBound (pushWord dst word continuation) =
      word.length + Runtime.statementPushBound continuation := by
  induction word with
  | nil => simp [pushWord]
  | cons symbol word ih =>
    simp only [pushWord, Runtime.statementPushBound, ih, List.length_cons]
    omega

end PushWord

def loop : TM2.Stmt (fun _ : Bool => Bool) (Option Bool) (Option Bool) :=
  .pop false (fun _ head => head)
    (.branch Option.isSome
      (.goto fun state => some (state.getD false))
      .halt)

def program (emit : Bool → List Bool) :
    Option Bool → TM2.Stmt (fun _ : Bool => Bool) (Option Bool) (Option Bool)
  | none => loop
  | some symbol => pushWord true (emit symbol) (.goto fun _ => none)

def machine (emit : Bool → List Bool) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := Option Bool
  main := none
  σ := Option Bool
  initialState := none
  m := program emit

def tapeStacks (input output : List Bool) : Bool → List Bool :=
  fun side => if side then output else input

def running (emit : Bool → List Bool) (input output : List Bool) (state : Option Bool) :
    (machine emit).Cfg :=
  ⟨some none, state, tapeStacks input output⟩

def emitting (emit : Bool → List Bool) (symbol : Bool)
    (input output : List Bool) (state : Option Bool) : (machine emit).Cfg :=
  ⟨some (some symbol), state, tapeStacks input output⟩

def halted (emit : Bool → List Bool) (output : List Bool) : (machine emit).Cfg :=
  ⟨none, none, tapeStacks [] output⟩

theorem update_input (input output replacement : List Bool) :
    Function.update (tapeStacks input output) false replacement = tapeStacks replacement output := by
  funext side
  cases side <;> simp [tapeStacks]

theorem update_output (input output replacement : List Bool) :
    Function.update (tapeStacks input output) true replacement = tapeStacks input replacement := by
  funext side
  cases side <;> simp [tapeStacks]

theorem step_empty (emit : Bool → List Bool) (output : List Bool) (state : Option Bool) :
    (machine emit).step (running emit [] output state) = some (halted emit output) := by
  change some (TM2.stepAux loop state (tapeStacks [] output)) = some (halted emit output)
  simp [loop, TM2.stepAux, tapeStacks, halted]
  rw [update_input]
  rfl

theorem step_cons (emit : Bool → List Bool) (symbol : Bool)
    (input output : List Bool) (state : Option Bool) :
    (machine emit).step (running emit (symbol :: input) output state) =
      some (emitting emit symbol input output (some symbol)) := by
  change some (TM2.stepAux loop state (tapeStacks (symbol :: input) output)) = _
  simp [loop, TM2.stepAux, tapeStacks, emitting]
  rw [update_input]
  rfl

theorem step_emit (emit : Bool → List Bool) (symbol : Bool)
    (input output : List Bool) (state : Option Bool) :
    (machine emit).step (emitting emit symbol input output state) =
      some (running emit input ((emit symbol).reverse ++ output) state) := by
  change some (TM2.stepAux (pushWord true (emit symbol) (.goto fun _ => none))
    state (tapeStacks input output)) = _
  rw [stepAux_pushWord]
  simp only [TM2.stepAux]
  change some (⟨some none, state,
    Function.update (tapeStacks input output) true ((emit symbol).reverse ++ output)⟩ :
    (machine emit).Cfg) = _
  exact congrArg (fun tapes => some (⟨some none, state, tapes⟩ : (machine emit).Cfg))
    (update_output input output ((emit symbol).reverse ++ output))

def next (emit : Bool → List Bool) (configuration : Option (machine emit).Cfg) :
    Option (machine emit).Cfg :=
  configuration.bind (machine emit).step

theorem two_steps_cons (emit : Bool → List Bool) (symbol : Bool)
    (input output : List Bool) (state : Option Bool) :
    (next emit)^[2] (some (running emit (symbol :: input) output state)) =
      some (running emit input ((emit symbol).reverse ++ output) (some symbol)) := by
  change (machine emit).step (running emit (symbol :: input) output state) >>=
    (machine emit).step = _
  rw [step_cons]
  exact step_emit emit symbol input output (some symbol)

theorem substitution_steps (emit : Bool → List Bool)
    (input output : List Bool) (state : Option Bool) :
    (next emit)^[2 * input.length + 1] (some (running emit input output state)) =
      some (halted emit ((input.flatMap emit).reverse ++ output)) := by
  induction input generalizing output state with
  | nil =>
    simpa only [List.length_nil, Nat.mul_zero, Nat.zero_add, Function.iterate_one, next,
      Option.bind_some, List.flatMap_nil, List.reverse_nil, List.nil_append]
      using step_empty emit output state
  | cons symbol input ih =>
    rw [List.length_cons]
    rw [show 2 * (input.length + 1) + 1 = (2 * input.length + 1) + 2 by omega]
    rw [Function.iterate_add_apply, two_steps_cons, ih]
    simp only [List.flatMap_cons, List.reverse_append, List.append_assoc]

theorem initList_eq (emit : Bool → List Bool) (input : List Bool) :
    initList (machine emit) input = running emit input [] none := by
  unfold initList running
  congr 1
  funext side
  cases side <;> rfl

theorem haltList_eq (emit : Bool → List Bool) (output : List Bool) :
    haltList (machine emit) output = halted emit output := by
  unfold haltList halted
  congr 1

theorem substitution_init_steps (emit : Bool → List Bool) (input : List Bool) :
    (next emit)^[2 * input.length + 1] (some (initList (machine emit) input)) =
      some (haltList (machine emit) (input.flatMap emit).reverse) := by
  rw [initList_eq, haltList_eq]
  simpa only [List.append_nil] using substitution_steps emit input [] none

def outputsInTime (emit : Bool → List Bool) (input : List Bool) :
    TM2OutputsInTime (machine emit) input (some (input.flatMap emit).reverse)
      (2 * input.length + 1) where
  steps := 2 * input.length + 1
  evals_in_steps := substitution_init_steps emit input
  steps_le_m := Nat.le_refl _

@[simp] theorem outputsInTime_steps (emit : Bool → List Bool) (input : List Bool) :
    (outputsInTime emit input).steps = 2 * input.length + 1 := rfl

end BinPackingGames.Reduction.MachineSubstitution

end OAI

end

-- OAI.Computability.BinPacking.Computation.MachineUnaryLessAt
section

namespace OAI

namespace BinPackingGames.Foundations.Complexity.MachineEmbedding

open Turing.TM2

variable {K E Λ Λextra σ τ : Type} {Γ : K → Type} {Δ : E → Type}

abbrev Alphabet (Γ : K → Type) (Δ : E → Type) : K ⊕ E → Type
  | .inl k => Γ k
  | .inr e => Δ e

def tapes (source : ∀ k, List (Γ k)) (extra : ∀ e, List (Δ e)) :
    ∀ j, List (Alphabet Γ Δ j)
  | .inl k => source k
  | .inr e => extra e

@[simp] theorem tapes_inl (source : ∀ k, List (Γ k)) (extra : ∀ e, List (Δ e))
    (k : K) : tapes source extra (.inl k) = source k := rfl

@[simp] theorem tapes_inr (source : ∀ k, List (Γ k)) (extra : ∀ e, List (Δ e))
    (e : E) : tapes source extra (.inr e) = extra e := rfl

variable [DecidableEq K] [DecidableEq E]

end BinPackingGames.Foundations.Complexity.MachineEmbedding

namespace BinPackingGames.Foundations.Complexity.MachineStackSwap

open Turing.TM2

variable {A B C Λ σ : Type}
  {ΓA : A → Type} {ΓB : B → Type} {ΓC : C → Type}

abbrev Alphabet (ΓA : A → Type) (ΓB : B → Type) (ΓC : C → Type) :=
  MachineEmbedding.Alphabet ΓA (MachineEmbedding.Alphabet ΓB ΓC)

def tapes (source : ∀ k, List (Alphabet ΓA ΓB ΓC k)) :
    ∀ j, List (Alphabet ΓB ΓA ΓC j)
  | .inl b => source (.inr (.inl b))
  | .inr (.inl a) => source (.inl a)
  | .inr (.inr c) => source (.inr (.inr c))

@[simp] theorem tapes_first (source : ∀ k, List (Alphabet ΓA ΓB ΓC k)) (a : A) :
    tapes source (.inr (.inl a)) = source (.inl a) := rfl
@[simp] theorem tapes_second (source : ∀ k, List (Alphabet ΓA ΓB ΓC k)) (b : B) :
    tapes source (.inl b) = source (.inr (.inl b)) := rfl
@[simp] theorem tapes_third (source : ∀ k, List (Alphabet ΓA ΓB ΓC k)) (c : C) :
    tapes source (.inr (.inr c)) = source (.inr (.inr c)) := rfl

variable [DecidableEq A] [DecidableEq B] [DecidableEq C]

end BinPackingGames.Foundations.Complexity.MachineStackSwap

namespace BinPackingGames.Foundations.Complexity.MachineComposition

def advance {σ : Type} (step : σ → Option σ) (state : Option σ) : Option σ :=
  state.bind step

@[simp] theorem advance_none {σ : Type} (step : σ → Option σ) :
    advance step none = none := rfl

@[simp] theorem advance_some {σ : Type} (step : σ → Option σ) (state : σ) :
    advance step (some state) = step state := rfl

@[simp] theorem advance_iterate_none {σ : Type} (step : σ → Option σ) (n : Nat) :
    (advance step)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, advance_none]

theorem liftSuccessfulTrace {σ τ : Type} (source : σ → Option σ)
    (target : τ → Option τ) (embed : σ → τ)
    (simulation : ∀ a b, source a = some b → target (embed a) = some (embed b))
    (n : Nat) (start finish : σ)
    (trace : (advance source)^[n] (some start) = some finish) :
    (advance target)^[n] (some (embed start)) = some (embed finish) := by
  induction n generalizing start with
  | zero =>
      have same := Option.some.inj trace
      cases same
      rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply] at trace ⊢
      change (advance source)^[n] (source start) = some finish at trace
      change (advance target)^[n] (target (embed start)) = some (embed finish)
      cases firstStep : source start with
      | none =>
          rw [firstStep, advance_iterate_none] at trace
          contradiction
      | some intermediate =>
          rw [firstStep] at trace
          rw [simulation start intermediate firstStep]
          exact ih intermediate trace

def liftExecutionInTime {σ τ : Type} (source : σ → Option σ)
    (target : τ → Option τ) (embed : σ → τ)
    (simulation : ∀ a b, source a = some b → target (embed a) = some (embed b))
    {start finish : σ} {budget : Nat}
    (execution : StateTransition.EvalsToInTime source start (some finish) budget) :
    StateTransition.EvalsToInTime target (embed start) (some (embed finish)) budget where
  steps := execution.steps
  evals_in_steps := by
    have sourceTrace := execution.evals_in_steps
    change (advance source)^[execution.steps] (some start) = some finish at sourceTrace
    change (advance target)^[execution.steps] (some (embed start)) = some (embed finish)
    exact liftSuccessfulTrace source target embed simulation execution.steps start finish sourceTrace
  steps_le_m := execution.steps_le_m

@[simp] theorem liftExecutionInTime_steps {σ τ : Type} (source : σ → Option σ)
    (target : τ → Option τ) (embed : σ → τ)
    (simulation : ∀ a b, source a = some b → target (embed a) = some (embed b))
    {start finish : σ} {budget : Nat}
    (execution : StateTransition.EvalsToInTime source start (some finish) budget) :
    (liftExecutionInTime source target embed simulation execution).steps = execution.steps := rfl

end BinPackingGames.Foundations.Complexity.MachineComposition

namespace BinPackingGames.Foundations.Complexity.MachineCopy

open Turing

variable {K Λ σ β : Type} [DecidableEq K]

abbrev Alphabet (β : Type) (_ : K) := β

def forkLoop (source left right : K) (fallback : β) (loopLabel : Λ) (exit : Option Λ) :
    TM2.Stmt (Alphabet (K := K) β) Λ (σ × Option β) :=
  .pop source (fun state head => (state.1, head))
    (.branch (fun state => state.2.isSome)
      (.push left (fun state => state.2.getD fallback)
        (.push right (fun state => state.2.getD fallback) (.goto fun _ => loopLabel)))
      (Reduction.MachineTransfer.exitAt right exit))

def forkTapes (source left right : K) (base : K → List β)
    (input leftOutput rightOutput : List β) : K → List β :=
  Function.update (Function.update (Function.update base source input) left leftOutput)
    right rightOutput

@[simp] theorem forkTapes_source (source left right : K)
    (sourceLeft : source ≠ left) (sourceRight : source ≠ right)
    (base : K → List β) (input leftOutput rightOutput : List β) :
    forkTapes source left right base input leftOutput rightOutput source = input := by
  simp [forkTapes, sourceLeft, sourceRight]

@[simp] theorem forkTapes_left (source left right : K) (leftRight : left ≠ right)
    (base : K → List β) (input leftOutput rightOutput : List β) :
    forkTapes source left right base input leftOutput rightOutput left = leftOutput := by
  simp [forkTapes, leftRight]

@[simp] theorem forkTapes_right (source left right : K)
    (base : K → List β) (input leftOutput rightOutput : List β) :
    forkTapes source left right base input leftOutput rightOutput right = rightOutput := by
  simp [forkTapes]

@[simp] theorem forkTapes_self (source left right : K) (base : K → List β) :
    forkTapes source left right base (base source) (base left) (base right) = base := by
  simp [forkTapes]

end BinPackingGames.Foundations.Complexity.MachineCopy

namespace BinPackingGames.Foundations.Complexity.MachineDrain

open Turing

variable {K Λ σ : Type} [DecidableEq K]

end BinPackingGames.Foundations.Complexity.MachineDrain

namespace BinPackingGames.Foundations.Complexity.MachineUnaryAffineAt

open Turing
open MachineComposition
open Reduction.MachineSubstitution

variable {K Λ σ : Type} [DecidableEq K]

def tapes (source scratch destination : K) (base : K → List Bool)
    (input saved output : List Bool) : K → List Bool :=
  MachineCopy.forkTapes source scratch destination base input saved output

@[simp] theorem tapes_source (source scratch destination : K)
    (hs : source ≠ scratch) (hd : source ≠ destination)
    (base : K → List Bool) (input saved output : List Bool) :
    tapes source scratch destination base input saved output source = input :=
  MachineCopy.forkTapes_source source scratch destination hs hd base input saved output

@[simp] theorem tapes_scratch (source scratch destination : K) (hsd : scratch ≠ destination)
    (base : K → List Bool) (input saved output : List Bool) :
    tapes source scratch destination base input saved output scratch = saved :=
  MachineCopy.forkTapes_left source scratch destination hsd base input saved output

@[simp] theorem tapes_destination (source scratch destination : K)
    (base : K → List Bool) (input saved output : List Bool) :
    tapes source scratch destination base input saved output destination = output :=
  MachineCopy.forkTapes_right source scratch destination base input saved output

inductive Label
  | seed | scan | restore
  deriving DecidableEq

protected abbrev Label.enumList : List Label := [.seed, .scan, .restore]

protected theorem Label.enumList_nodup : Label.enumList.Nodup := by decide

instance : Fintype Label where
  elems := ⟨Label.enumList, Label.enumList_nodup⟩
  complete x := by cases x <;> decide

end BinPackingGames.Foundations.Complexity.MachineUnaryAffineAt

namespace BinPackingGames.Foundations.Complexity.MachineUnaryLessAt

open Turing MachineComposition

variable {K Λ σ : Type} [DecidableEq K]

def tapes (slots : Fin 4 ↪ K) (base : K → List Bool)
    (left right savedLeft savedRight : List Bool) : K → List Bool :=
  Function.update (Function.update (Function.update (Function.update base
    (slots 0) left) (slots 1) right) (slots 2) savedLeft) (slots 3) savedRight

@[simp] theorem tapes_left (slots : Fin 4 ↪ K) (base : K → List Bool)
    (left right savedLeft savedRight : List Bool) :
    tapes slots base left right savedLeft savedRight (slots 0) = left := by
  simp [tapes, slots.injective.eq_iff]

@[simp] theorem tapes_right (slots : Fin 4 ↪ K) (base : K → List Bool)
    (left right savedLeft savedRight : List Bool) :
    tapes slots base left right savedLeft savedRight (slots 1) = right := by
  simp [tapes, slots.injective.eq_iff]

@[simp] theorem tapes_savedLeft (slots : Fin 4 ↪ K) (base : K → List Bool)
    (left right savedLeft savedRight : List Bool) :
    tapes slots base left right savedLeft savedRight (slots 2) = savedLeft := by
  simp [tapes, slots.injective.eq_iff]

@[simp] theorem tapes_savedRight (slots : Fin 4 ↪ K) (base : K → List Bool)
    (left right savedLeft savedRight : List Bool) :
    tapes slots base left right savedLeft savedRight (slots 3) = savedRight := by
  simp [tapes]

@[simp] theorem update_tapes (slots : Fin 4 ↪ K) (base : K → List Bool)
    (left right savedLeft savedRight replacement : List Bool) (i : Fin 4) :
    Function.update (tapes slots base left right savedLeft savedRight) (slots i) replacement =
      tapes slots base (if i = 0 then replacement else left)
        (if i = 1 then replacement else right) (if i = 2 then replacement else savedLeft)
        (if i = 3 then replacement else savedRight) := by
  fin_cases i <;> funext k
  all_goals
    by_cases h₀ : k = slots 0
    · subst k; simp [tapes, slots.injective.eq_iff]
    · by_cases h₁ : k = slots 1
      · subst k; simp [tapes, slots.injective.eq_iff]
      · by_cases h₂ : k = slots 2
        · subst k; simp [tapes, slots.injective.eq_iff]
        · by_cases h₃ : k = slots 3
          · subst k; simp [tapes, slots.injective.eq_iff]
          · simp [tapes, h₀, h₁, h₂, h₃]

@[simp] theorem tapes_self (slots : Fin 4 ↪ K) (base : K → List Bool) :
    tapes slots base (base (slots 0)) (base (slots 1)) (base (slots 2)) (base (slots 3)) = base := by
  simp [tapes]

@[simp] theorem transferLeft_tapes (slots : Fin 4 ↪ K) (base : K → List Bool)
    (left right savedLeft savedRight replacementSaved replacementLeft : List Bool) :
    Reduction.MachineTransfer.tapesAt (slots 2) (slots 0)
      (tapes slots base left right savedLeft savedRight) replacementSaved replacementLeft =
      tapes slots base replacementLeft right replacementSaved savedRight := by
  simp [Reduction.MachineTransfer.tapesAt]

@[simp] theorem transferRight_tapes (slots : Fin 4 ↪ K) (base : K → List Bool)
    (left right savedLeft savedRight replacementSaved replacementRight : List Bool) :
    Reduction.MachineTransfer.tapesAt (slots 3) (slots 1)
      (tapes slots base left right savedLeft savedRight) replacementSaved replacementRight =
      tapes slots base left replacementRight savedLeft replacementSaved := by
  simp [Reduction.MachineTransfer.tapesAt]

inductive Label where
  | scan
  | restoreLeft
  | restoreRight
  deriving DecidableEq

instance : Fintype Label where
  elems := { .scan, .restoreLeft, .restoreRight }
  complete l := by cases l <;> simp

end BinPackingGames.Foundations.Complexity.MachineUnaryLessAt

end OAI

end

-- OAI.Computability.BinPacking.CookLevin.ConfigIndex
section

namespace OAI

namespace BinPackingGames.Foundations.Complexity.CookLevin.StackEncoding

variable {Γ : Type*}

def read {S : Nat} (cells : Cells Γ S) (n : Nat) : Option Γ :=
  if h : n < S then cells ⟨n, h⟩ else none

@[simp] theorem read_at {S : Nat} (cells : Cells Γ S) (i : Fin S) :
    read cells i.val = cells i := by
  simp [read, i.isLt]

variable {K : Type} {Alphabet : K → Type} [DecidableEq K]

end BinPackingGames.Foundations.Complexity.CookLevin.StackEncoding

namespace BinPackingGames.Foundations.Complexity.CookLevin

open Target

end BinPackingGames.Foundations.Complexity.CookLevin

namespace BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

open Turing
open StackEncoding BoundedExecution

namespace Expr

variable {ι : Type*}

theorem size_disjoin_le (es : List (Expr ι)) (C : Nat)
    (h : ∀ e ∈ es, e.size ≤ C) : (disjoin es).size ≤ es.length * (C + 1) + 1 := by
  induction es generalizing C with
  | nil => simp [disjoin, size]
  | cons e es ih =>
    have he := h e (by simp)
    have ht := ih C (fun f hf => h f (by simp [hf]))
    simp only [disjoin, size, List.length_cons, Nat.succ_mul]
    omega

end Expr

noncomputable def table {ι A B : Type*} [Fintype A] [DecidableEq B]
    (f : A → B) (x : A → Expr ι) (b : B) : Expr ι :=
  Expr.disjoin (Finset.univ.toList.map (fun a => .and (x a) (.const (decide (f a = b)))))

noncomputable def table₂ {ι A B C : Type*} [Fintype A] [Fintype B] [DecidableEq C]
    (f : A → B → C) (x : A → Expr ι) (y : B → Expr ι) (c : C) : Expr ι :=
  table (fun p : A × B => f p.1 p.2) (fun p => .and (x p.1) (y p.2)) c

section Statements

variable {K : Type} {Γ : K → Type} {Λ σ ι : Type}
variable [DecidableEq K] [Fintype σ] [DecidableEq σ]
variable [∀ k, Fintype (Γ k)] [∀ k, DecidableEq (Γ k)] [DecidableEq Λ]

end Statements

section Encoding

variable {K : Type} {Γ : K → Type} {Λ σ : Type}
variable [DecidableEq K] [Fintype σ] [DecidableEq σ]
variable [∀ k, Fintype (Γ k)] [∀ k, DecidableEq (Γ k)] [DecidableEq Λ]

abbrev InputBit (Γ : K → Type) (σ : Type) (S : Nat) :=
  σ ⊕ (Σ k, Fin S × Option (Γ k))

abbrev ConfigBit (Γ : K → Type) (Λ σ : Type) (S : Nat) :=
  Option Λ ⊕ InputBit Γ σ S

end Encoding

variable {K : Type} {Γ : K → Type} {Λ σ ι : Type}
variable [DecidableEq K] [Fintype σ] [DecidableEq σ]
variable [∀ k, Fintype (Γ k)] [∀ k, DecidableEq (Γ k)] [DecidableEq Λ]

end BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

namespace BinPackingGames.Foundations.Complexity.CookLevin.ConfigIndex

open StatementCircuit

variable {K : Type} (Γ : K → Type) (Λ σ : Type)

abbrev SymbolBit := Σ k, Option (Γ k)

structure Indexing where
  labelCount : Nat
  stateCount : Nat
  symbolCount : Nat
  labels : Option Λ ≃ Fin labelCount
  states : σ ≃ Fin stateCount
  symbols : SymbolBit Γ ≃ Fin symbolCount

variable {Γ Λ σ}

def Indexing.width (indexing : Indexing Γ Λ σ) (S : Nat) : Nat :=
  indexing.labelCount + indexing.stateCount + S * indexing.symbolCount

def cellReorder (S : Nat) : (Σ k, Fin S × Option (Γ k)) ≃ (Fin S × SymbolBit Γ) where
  toFun cell := (cell.2.1, ⟨cell.1, cell.2.2⟩)
  invFun cell := ⟨cell.2.1, cell.1, cell.2.2⟩
  left_inv cell := by rcases cell with ⟨k, i, a⟩; rfl
  right_inv cell := by rcases cell with ⟨i, k, a⟩; rfl

def Indexing.configIndexEquiv (indexing : Indexing Γ Λ σ) (S : Nat) :
    ConfigBit Γ Λ σ S ≃ Fin (indexing.width S) :=
  (Equiv.sumCongr indexing.labels
    (Equiv.sumCongr indexing.states
      ((cellReorder S).trans
        ((Equiv.prodCongr (Equiv.refl (Fin S)) indexing.symbols).trans finProdFinEquiv)))).trans
    ((Equiv.sumAssoc (Fin indexing.labelCount) (Fin indexing.stateCount)
      (Fin (S * indexing.symbolCount))).symm.trans
      ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin (S * indexing.symbolCount)))).trans
        finSumFinEquiv))

@[simp] theorem Indexing.configIndex_label (indexing : Indexing Γ Λ σ)
    (S : Nat) (label : Option Λ) :
    (indexing.configIndexEquiv S (.inl label)).val = (indexing.labels label).val := by
  rfl

@[simp] theorem Indexing.configIndex_state (indexing : Indexing Γ Λ σ)
    (S : Nat) (state : σ) :
    (indexing.configIndexEquiv S (.inr (.inl state))).val =
      indexing.labelCount + (indexing.states state).val := by
  rfl

@[simp] theorem Indexing.configIndex_cell (indexing : Indexing Γ Λ σ)
    (S : Nat) (k : K) (i : Fin S) (symbol : Option (Γ k)) :
    (indexing.configIndexEquiv S (.inr (.inr ⟨k, i, symbol⟩))).val =
      indexing.labelCount + indexing.stateCount + i.val * indexing.symbolCount +
        (indexing.symbols ⟨k, symbol⟩).val := by
  change indexing.labelCount + indexing.stateCount +
    ((indexing.symbols ⟨k, symbol⟩).val + indexing.symbolCount * i.val) = _
  rw [Nat.mul_comm indexing.symbolCount i.val]
  omega

end BinPackingGames.Foundations.Complexity.CookLevin.ConfigIndex

end OAI

end

-- OAI.Computability.BorderVNP.CrossingDescent
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.PaidIdentity

open MvPolynomial
open scoped Classical BigOperators

variable {D m : ℕ} {K : Type*} [Field K]

/-- A local table address, comprising a term, a site, and the visible bit words. -/
abbrev Entry (e : PaidIdentity K D m) :=
  Σ a : Fin e.count, Σ v : (e.net a).Site,
    (∀ c : {c : (e.net a).Edge // (e.net a).src c = v ∨ (e.net a).dst c = v},
      Fin ((e.net a).width c.val) → Bool) ×
    (∀ _ : {p : Fin D × Bool // (e.net a).attach p = v}, Fin m → Bool)

/-- Look up the old field entry at a local address. -/
def entry (e : PaidIdentity K D m) (i : e.Entry) : K :=
  e.table i.1 i.2.1 i.2.2.1 i.2.2.2

/-- Substitute indeterminates for all local table entries. -/
noncomputable def symbols (e : PaidIdentity K D m) (a : Fin e.count) :
    (e.net a).Tables (MvPolynomial e.Entry ℤ) :=
  fun v y x => X ⟨a, v, y, x⟩

theorem eval_symbols (e : PaidIdentity K D m) {L : Type*} [Field L]
    (y : e.Entry → L) (a : Fin e.count) (x : Ports (fun _ : Fin D × Bool => m)) :
    eval₂Hom (Int.castRingHom L) y ((e.net a).value (e.symbols a) x) =
      (e.net a).value (fun v c p => y ⟨a, v, c, p⟩) x := by
  simp only [Network.value, Network.read, symbols, map_sum, map_prod, eval₂Hom_X']

/-- Any tuple preserving the integral relations of the table entries gives an
exact shortening with the same placements, widths and selector cost. -/
noncomputable def specialize {L : Type*} [Field L] (e : PaidIdentity K D m) (y : e.Entry → L)
    (h : ∀ q : MvPolynomial e.Entry ℤ,
      eval₂Hom (Int.castRingHom K) e.entry q = 0 → eval₂Hom (Int.castRingHom L) y q = 0) :
    PaidIdentity L D m where
  count := e.count
  net := e.net
  table a v c p := y ⟨a, v, c, p⟩
  placed := e.placed
  cap := e.cap
  cost_le := e.cost_le
  strict := e.strict
  identity x := by
    let b : ℤ := if ∀ i : Fin D, x (i, false) = x (i, true) then 1 else 0
    have hbK : (Int.castRingHom K) b = antipodalTensor K D m x := by
      simp [b, antipodalTensor, apply_ite]
    have hbL : (Int.castRingHom L) b = antipodalTensor L D m x := by
      simp [b, antipodalTensor, apply_ite]
    let q := C b - ∑ a, (e.net a).value (e.symbols a) x
    have hq : eval₂Hom (Int.castRingHom K) e.entry q = 0 := by
      rw [show q = _ from rfl, map_sub, eval₂Hom_C, map_sum, hbK]
      simp_rw [e.eval_symbols]
      exact sub_eq_zero.mpr (e.identity x)
    have hr := h q hq
    rw [show q = _ from rfl, map_sub, eval₂Hom_C, map_sum, hbL] at hr
    simp_rw [e.eval_symbols] at hr
    exact sub_eq_zero.mp hr

universe u

end Crossing.PaidIdentity

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CrossingGadgetReduction
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.PaidIdentity

open MvPolynomial
open scoped Classical
variable {D m : ℕ} {K : Type*} [Field K] {ι : Type} [Fintype ι]

/-- Transport the shortening when it occupies a block of a larger tuple whose
integral relations survive specialization. -/
noncomputable def specializeWith {L : Type*} [Field L] (e : PaidIdentity K D m)
    (aux : ι → K) (y : e.Entry ⊕ ι → L)
    (h : ∀ q : MvPolynomial (e.Entry ⊕ ι) ℤ,
      eval₂Hom (Int.castRingHom K) (Sum.elim e.entry aux) q = 0 →
      eval₂Hom (Int.castRingHom L) y q = 0) : PaidIdentity L D m := by
  apply e.specialize (y ∘ Sum.inl)
  intro q hq
  have haux := h (rename (Sum.inl : e.Entry → e.Entry ⊕ ι) q)
  simpa [eval₂Hom_rename, Function.comp_def, hq] using haux

end Crossing.PaidIdentity

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchRecordsPacked
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP

/-- Two tag bits and six unsigned words suffice for a parse record. The variable of a
terminal is a bit position paired with its selected Boolean value. -/
structure Fields where
  /-- True for a binary production, false for a terminal. -/
  binary : Bool
  /-- Grammar state of this node. -/
  parent : ℕ
  /-- Number of leaves in the subtree minus one. -/
  layer : ℕ
  /-- Number of leaves in the left subtree minus one, used only in a production. -/
  split : ℕ
  /-- State of the left child. -/
  left : ℕ
  /-- State of the right child. -/
  right : ℕ
  /-- Query position used only by a terminal. -/
  pos : ℕ
  /-- Requested bit at the query position. -/
  bit : Bool
  deriving DecidableEq

variable {m g n : ℕ}

/-- Canonical word fields for a table label, setting every unused field to zero. -/
def pack : GrammarLabel (Fin m × Bool) (Fin g) n → Fields
  | .inl (h, v, b) => ⟨false, h.val, 0, 0, 0, 0, v.val, b⟩
  | .inr ⟨d, h, k, i, j⟩ => ⟨true, h.val, d.val, k.val, i.val, j.val, 0, false⟩

/-- A common bit width for every numerical field of a preorder record. -/
def recordWidth (m g n : ℕ) : ℕ := Nat.clog 2 (max m (max g n) + 1)

/-- All six words of an accepted record fit in the advertised width. The two remaining
fields are single Boolean bits. -/
theorem fields_fit (t : GrammarLabel (Fin m × Bool) (Fin g) n) :
    let a := pack t
    let B := 2 ^ recordWidth m g n
    a.parent < B ∧ a.layer < B ∧ a.split < B ∧ a.left < B ∧ a.right < B ∧ a.pos < B := by
  have bound : max m (max g n) < 2 ^ recordWidth m g n :=
    Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _)
  rcases t with ⟨h, v, b⟩ | ⟨d, h, k, i, j⟩
  · simp only [pack]
    have := h.isLt; have := v.isLt; omega
  · simp only [pack]
    have := h.isLt; have := d.isLt; have := k.isLt; have := i.isLt; have := j.isLt
    omega

end ParseRecords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchRecordBits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP

/-- Two single-bit fields and the bit positions of the six word fields. -/
abbrev BitSlot (w : ℕ) := Bool ⊕ (Fin 6 × Fin w)

/-- The parse verifier guesses this many bits per node. -/
theorem card_bitSlot (w : ℕ) : Fintype.card (BitSlot w) = 2+6*w := by simp [BitSlot]

/-- Read the unsigned fields in their fixed physical order. -/
def Fields.word (a : Fields) : Fin 6 → ℕ := ![a.parent, a.layer, a.split, a.left, a.right, a.pos]

/-- All indexed numerical fields of a canonical record fit the common word. -/
theorem word_lt {m g n : ℕ} (t : GrammarLabel (Fin m × Bool) (Fin g) n) (i : Fin 6) :
    (pack t).word i < 2 ^ recordWidth m g n := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := fields_fit t
  fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd | exact he | exact hf

/-- All bits of the canonical representation, least significant word bit first. -/
def packBits {m g n : ℕ} (t : GrammarLabel (Fin m × Bool) (Fin g) n) :
    BitSlot (recordWidth m g n) → Bool
  | .inl false => (pack t).binary
  | .inl true => (pack t).bit
  | .inr (i,j) => RAMSerialization.wordBits _ ⟨(pack t).word i, word_lt t i⟩ j

end ParseRecords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchFiberPins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate VPVNP.SliceGeometry

/-- Number of exceptional constants to avoid when pinning a single coordinate in dimension
`t`. The degree cutoff `d ≥ 3` can be a singly exponential bound. -/
def fiberPinBound (t d : ℕ) : ℕ :=
  projectionBound t ((2 * d) ^ (4 * (t + 2))) d

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchSpecializationBoundedClosure
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace BranchSpecialization

open MvPolynomial
open scoped Matrix

/-- A bound on the binary exponent of the chosen prime. Here `h` is the number of
parameters, `d` bounds the coordinate degrees, `D` is the tested relation degree,
`b` bounds the binary logarithms of coefficient norms, and `e` bounds the
binary logarithm of the exclusion integer. -/
def primeExponent (h d D b e : ℕ) : ℕ :=
  let a := Nat.clog 2 (d * D + 1) * h
  2 * (a + Nat.clog 2 (a + b * D + e + 2)) + 1

end BranchSpecialization

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchSpecializationClosure
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace BranchSpecialization

open MvPolynomial VPVNP.RadicalCertificate

/-- Sufficient cutoff for testing the ideal of the polynomial image, obtained by
the quantitative monic relation and graph argument. -/
def separatingDegree (h d : ℕ) : ℕ := 2 * perronSimplexBound (h + 1) (d + 1)

end BranchSpecialization

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchSpecializationParse
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseTable

open MvPolynomial VPVNP BranchSpecialization

/-- Polynomial bound on the binary logarithm of the integral coordinate norm in
the table of degree `k + 1`, with `v` variables and gate budget `s`. -/
def tableHeightExponent (v k s : ℕ) : ℕ :=
  2 * k + (v + s + 1) * (2 * k) + v * (k + 1)

/-- Explicit binary exponent for a prime preserving the universal table closure,
including an exclusion integer with `e`-bit absolute value. -/
noncomputable def tablePrimeExponent (V : Type*) [Fintype V] (k s e : ℕ) : ℕ :=
  let h := Fintype.card (GrammarLabel V (State V s) (k + 1))
  let d := 2 * k + 1
  primeExponent h d (separatingDegree h d) (tableHeightExponent (Fintype.card V) k s) e

end ParseTable

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchPoleEliminant
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate VPVNP.CertificateReduction

/-- Upper bound for the number of Macaulay columns at the effective certificate cutoff. -/
def eliminantWidth (h d : ℕ) : ℕ := ((2 * d) ^ (4 * (h + 2)) + d + 1) ^ h

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchCurveGraphDimension
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- The graph chart parametrization over its scalar field. -/
noncomputable def graphChartAlgHom {σ ι K : Type*} [Field K] (Y : ι → MvPolynomial σ K)
    (k : Option σ) : MvPolynomial (Option σ ⊕ ι) K →ₐ[K] ParameterField σ K :=
  aeval (Sum.elim (fun j => homogeneousParameters σ K j / homogeneousParameters σ K k)
    (fun i => genericTable Y (X i)))

/-- Coordinate ring of a prime component of an affine scheme. -/
abbrev ComponentRing {A : Type*} [CommRing A] (P : Ideal A) := A ⧸ P

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchGraphBadLocus
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate

variable {I K : Type*} [Field K] {m d e : ℕ}

/-- Coordinate values in the generic field of a standard projective chart. -/
noncomputable def graphValues (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m)) :
    Option (Fin m) ⊕ I → ParameterField (Fin m) K :=
  Sum.elim (fun j => homogeneousParameters (Fin m) K j / homogeneousParameters (Fin m) K k)
    (fun i => genericTable Y (X i))

/-- Generic affine input coordinates of the polynomial table. -/
noncomputable def affineParameter (m : ℕ) (K : Type*) [Field K] (j : Fin m) :
    ParameterField (Fin m) K := algebraMap _ _ (X j : MvPolynomial (Fin m) K)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchChartIndependent
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {m : ℕ} {K I : Type*} [Field K]

/-- Order the nonconstant coordinates on the chart where homogeneous coordinate `k` is one. -/
def chartIndex (k : Option (Fin m)) (j : Fin m) : Option (Fin m) :=
  if k = some j then none else some j

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchCurveGraphCoordinates
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {σ ι K L : Type*} [Field K] [Field L] [Algebra K L]
variable (Y : ι → MvPolynomial σ K) (k : Option σ)

/-- The chart coordinate algebra inside the generic parameter field. -/
noncomputable abbrev ChartRing : Subalgebra K (ParameterField σ K) := (graphChartAlgHom Y k).range

/-- The `j`th homogeneous ratio viewed as an element of the coordinate algebra. -/
noncomputable def chartRatio (j : Option σ) : ChartRing Y k :=
  (graphChartAlgHom Y k).rangeRestrict (X (.inl j))

/-- One output coefficient viewed as an element of the coordinate algebra. -/
noncomputable def chartOutput (i : ι) : ChartRing Y k :=
  (graphChartAlgHom Y k).rangeRestrict (X (.inr i))

/-- The affine parameters on the chart overlap, with values in any extension field. -/
noncomputable def chartParameters (φ : ChartRing Y k →ₐ[K] L) (i : σ) : L :=
  φ (chartRatio Y k (some i)) / φ (chartRatio Y k none)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchIncidenceCount
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch.Incidence

open MvPolynomial BranchSpecialization

/-- Side radius of the box of source monomials in the dimension argument. -/
def radius (h r d : ℕ) := (max r 1 * ((h+1)*d+1))^h

end Branch.Incidence

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchIncidenceRelation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch.Incidence

open MvPolynomial

variable {I K L : Type*} [Field K] [Field L] [Algebra K L] {h r d : ℕ}

noncomputable def boxDegree {m k : ℕ} (u : Fin m → Fin (k+1)) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (u i).val

end Branch.Incidence

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DecisionDeformationFractionField
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Decision

open scoped nonZeroDivisors

variable (E : Type*) {A : Type*} [Field E] [CommRing A] [IsDomain A] [Algebra E A]

/-- Evaluate a parameter polynomial in the coordinate ring and include its value
in the curve's fraction field. -/
noncomputable def parameterPolynomialMap (t : A) : Polynomial E →+* FractionRing A :=
  (algebraMap A (FractionRing A)).comp (Polynomial.aeval (R := E) t).toRingHom

/-- The rational-function embedding induced by a dominant parameter. -/
noncomputable def parameterFractionMap (t : A) (ht : Function.Injective (Polynomial.aeval (R := E) t)) :
    FractionRing (Polynomial E) →+* FractionRing A :=
  IsFractionRing.lift (g := parameterPolynomialMap E t) ((IsFractionRing.injective A _).comp ht)

end Decision

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSubstitution
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial
open scoped BigOperators Classical

/-- A physical bit position holds a literal, a bit from the extra pin field,
or a link shared with another processor. -/
inductive InputSlot (Pin Wire : Type*) where
  | literal (bit : Bool)
  | pin (index : Pin)
  | link (index : Wire)

/-- Read one physical input position for a fixed pin and link assignment. -/
def InputSlot.read {Pin Wire : Type*} (pins : Pin → Bool) (links : Wire → Bool) :
    InputSlot Pin Wire → Bool
  | .literal bit => bit
  | .pin i => pins i
  | .link i => links i

variable {Pin Wire Proc : Type*} [Fintype Wire] [Fintype Proc] {n : ℕ}

/-- A link assignment and pin value address one coefficient of the full
degree-`n` table at each processor. -/
noncomputable def pairedQuery (layout : Proc → Fin n → InputSlot Pin Wire)
    (pins : Pin → Bool) (links : Wire → Bool) (proc : Proc) :
    DegreeMonomial (Fin n × Bool) n :=
  ⟨VPVNP.pairedExponent (fun j => (layout proc j).read pins links),
    by simp [VPVNP.pairedExponent, Finsupp.degree_single]⟩

/-- The integer live value `Z` includes the signs and the actual clock in
each processor's universal machine. -/
noncomputable def signedContraction (layout : Proc → Fin n → InputSlot Pin Wire)
    (pins : Pin → Bool) : ℤ :=
  ∑ links, ∏ proc, signedCount (fun j => (layout proc j).read pins links)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchCone
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- Homogenize an equation to its total degree in a new coordinate. -/
noncomputable def coneEquation {ι K : Type*} [Field K] (p : MvPolynomial ι K) :
    MvPolynomial (Option ι) K :=
  ∑ m ∈ p.support, X none ^ (p.totalDegree - m.sum (fun _ e => e)) *
    rename some (monomial m (p.coeff m))

/-- A polynomial map from the affine cone with parameters `(s,x)`, sending these
parameters to `(s b(x), s a₁(x), …)`. -/
noncomputable def coneTable {ι K : Type*} [Field K] {h : ℕ} (b : MvPolynomial (Fin h) K)
    (a : ι → MvPolynomial (Fin h) K) : Option ι → MvPolynomial (Fin (h+1)) K :=
  fun i => X 0 * rename Fin.succ (i.elim b a)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryFieldTranscript
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryField

open ExactQuantumFactoring VPVNP
namespace Transcript

def liftRef {n k : ℕ} : Ref Bool (Fin n) k → Ref Bool (Fin n) (k+1)
  | .const b => .const b
  | .var i => .var i
  | .gate i => .gate i.castSucc

theorem liftRef_read {n k : ℕ} (r : Ref Bool (Fin n) k) (x : Fin n → Bool)
    (v : Fin k → Bool) (b : Bool) : (liftRef r).read id x (Fin.snoc v b) = r.read id x v := by
  cases r <;> simp [liftRef, Ref.read]

def node {n k m : ℕ} (r : Fin m → Ref Bool (Fin n) k) :
    BoolNode m → BooleanTranscript.Gate (Fin n) k
  | .constant b => .and (.const b) (.const true)
  | .copy i => .and (r i) (.const true)
  | .neg i => .not (r i)
  | .conj i j => .and (r i) (r j)

theorem node_eval {n k m : ℕ} (r : Fin m → Ref Bool (Fin n) k)
    (x : Fin n → Bool) (v : Fin k → Bool) (o : BoolNode m) :
    (node r o).eval x v = o.eval (fun i => (r i).read id x v) := by
  cases o <;> simp [node, BoolNode.eval, BooleanTranscript.Gate.eval, Ref.read]

structure Translation {n m : ℕ} (net : BoolNet n m) where
  program : BooleanTranscript.Program (Fin n) net.count
  refs : Fin m → Ref Bool (Fin n) net.count
  correct (x : Fin n → Bool) (i : Fin m) : (refs i).read id x (program.run x) = net.eval x i

noncomputable def translate {n m : ℕ} (net : BoolNet n m) : Translation net := by
  induction net with
  | input => exact ⟨.nil, .var, fun _ _ => rfl⟩
  | @add k net o ih =>
    let refs : Fin (k+1) → Ref Bool (Fin n) (net.count+1) :=
      Fin.snoc (fun i => liftRef (ih.refs i)) (.gate (Fin.last net.count))
    refine ⟨ih.program.snoc (node ih.refs o), refs, ?_⟩
    intro x i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hr : refs (Fin.last k) = .gate (Fin.last net.count) := Fin.snoc_last ..
      rw [hr, BoolNet.eval_add_last]
      simp only [Ref.read, BooleanTranscript.Program.run]
      rw [Fin.snoc_last, node_eval]
      congr 1
      funext j
      exact ih.correct x j
    · have hr : refs j.castSucc = liftRef (ih.refs j) := Fin.snoc_castSucc ..
      rw [hr, BoolNet.eval_add_castSucc]
      exact (liftRef_read _ _ _ _).trans (ih.correct x j)

/-- Select any output of a shared word network in the AND/NOT circuit model of §11. -/
noncomputable def circuit {n m : ℕ} (N : BooleanNetwork n m) (i : Fin m) :
    BooleanTranscript.Circuit (Fin n) N.net.count :=
  ⟨(translate N.net).program, (translate N.net).refs (N.output i)⟩

end Transcript
end ResidueEntryField

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalEvaluator
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open ResiduePins ResidueFourier Module
open scoped BigOperators Classical

variable {σ β ι Team Gadget E K : Type*} [Fintype σ] [Fintype β] [Fintype ι]
    [Fintype Team] [Fintype Gadget] [Field E] [Field K] [Fintype K]
    {p H q b pinBits : ℕ} [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) K]

/-- A fully assigned term supplies each individual unary use bit and each
team's count of every fixed gadget position. -/
structure Tally (Team Param Gadget : Type*) (b : ℕ) where
  /-- Selected parameter powers, separated by substituted batch. -/
  powers : Team → Param → Fin b → Bool
  /-- Occurrence counts for gadget entries, including zero-valued entries. -/
  counts : Team → Gadget → ℕ

/-- Sum the parameter exponents across the teams exactly once. -/
noncomputable def Tally.exponents (t : Tally Team σ Gadget b) : σ →₀ ℕ :=
  ∑ team, batchExponent (t.powers team)

/-- Reconstruct the coefficient of a fully assigned term from the scalar subtotals. -/
noncomputable def Tally.coefficient (values : Gadget → E) (t : Tally Team σ Gadget b) : E :=
  ∏ g, values g ^ (∑ team, t.counts team g)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchCurveModel
section

namespace OAI
namespace Computability
namespace BorderVNP

universe u

namespace Branch

open MvPolynomial

variable {K : Type u} [Field K] {I : Type*} {h : ℕ}

/-- A finite separable branch with its generic parameters and its discrete
valuation above the prescribed special-fiber point. -/
structure GeometricBranch (Y : I → MvPolynomial (Fin h) K) (c : I → K)
    (g : Fin h → MvPolynomial (Fin h) (FractionRing (Polynomial K))) where
  /-- Function field of the component through the retained point. -/
  L : Type u
  [fieldL : Field L]
  [algebraK : Algebra K L]
  [algebraT : Algebra (FractionRing (Polynomial K)) L]
  [tower : IsScalarTower K (FractionRing (Polynomial K)) L]
  /-- Values of the affine parameters at the generic point. -/
  x : Fin h → L
  /-- The field is generated by these parameters and the base parameter. -/
  generates : IntermediateField.adjoin (FractionRing (Polynomial K)) (Set.range x) = ⊤
  /-- The component dominates the line with finite function field degree. -/
  finiteDegree : FiniteDimensional (FractionRing (Polynomial K)) L
  /-- Separability of this function field extension. -/
  separable : Algebra.IsSeparable (FractionRing (Polynomial K)) L
  /-- The deformed affine equations at the generic point. -/
  root : ∀ i, aeval x (g i) = 0
  /-- The Jacobian is invertible at that point. -/
  jacobian : (Matrix.of fun i j => aeval x (pderiv j (g i))).det ≠ 0
  /-- Place above the retained point of the special fiber. -/
  place : ValuationSubring L
  /-- The place is discrete. -/
  discrete : IsDiscreteValuationRing place
  /-- The parameter polynomials are regular at the place. -/
  regular : ∀ p : Polynomial K, algebraMap (FractionRing (Polynomial K)) L
    (algebraMap _ _ p) ∈ place
  /-- The distinguished parameter vanishes at the place. -/
  parameter_zero : algebraMap (FractionRing (Polynomial K)) L
    (algebraMap (Polynomial K) _ Polynomial.X) ∈ place.nonunits
  /-- Every prescribed output is regular and has the retained value. -/
  outputs : ∀ i, aeval x (Y i) ∈ place ∧ aeval x (Y i) - algebraMap K L (c i) ∈ place.nonunits

attribute [instance] GeometricBranch.fieldL GeometricBranch.algebraK GeometricBranch.algebraT
  GeometricBranch.tower

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BinPacking.Computation.MachineUnaryEqualityBit
section

namespace OAI

namespace BinPackingGames.Foundations.Complexity.MachineCompare

open Turing
open BinPackingGames.Reduction.MachineTransfer

variable {K Λ σ : Type} [DecidableEq K]

abbrev Alphabet (K : Type) : K → Type := fun _ => Bool
abbrev State (σ : Type) := σ × Bool × Option Bool × Option Bool

def exitAt (exit : Option Λ) : TM2.Stmt (Alphabet K) Λ (State σ) :=
  match exit with
  | none => .halt
  | some label => .goto fun _ => label

def finish (exit : Option Λ) : TM2.Stmt (Alphabet K) Λ (State σ) :=
  .load (fun state => (state.1, false, none, none)) (exitAt exit)

def loop (left right : K) (loopLabel : Λ) (equalExit differentExit : Option Λ) :
    TM2.Stmt (Alphabet K) Λ (State σ) :=
  .pop left (fun state head => (state.1, state.2.1, head, state.2.2.2))
    (.pop right (fun state head => (state.1, state.2.1, state.2.2.1, head))
      (.branch (fun state => state.2.2.1.isNone && state.2.2.2.isNone)
        (.branch (fun state => state.2.1) (finish differentExit) (finish equalExit))
        (.load (fun state =>
          (state.1, state.2.1 || decide (state.2.2.1 ≠ state.2.2.2), none, none))
          (.goto fun _ => loopLabel))))

def mismatch (flag : Bool) (leftWord rightWord : List Bool) : Bool :=
  flag || decide (leftWord ≠ rightWord)

@[simp] theorem mismatch_nil_nil (flag : Bool) : mismatch flag [] [] = flag := by
  simp [mismatch]

@[simp] theorem mismatch_nil_cons (flag head : Bool) (tail : List Bool) :
    mismatch flag [] (head :: tail) = true := by simp [mismatch]

@[simp] theorem mismatch_cons_nil (flag head : Bool) (tail : List Bool) :
    mismatch flag (head :: tail) [] = true := by simp [mismatch]

@[simp] theorem mismatch_true (leftWord rightWord : List Bool) :
    mismatch true leftWord rightWord = true := by simp [mismatch]

theorem mismatch_cons (flag leftHead rightHead : Bool) (leftTail rightTail : List Bool) :
    mismatch (flag || decide (leftHead ≠ rightHead)) leftTail rightTail =
      mismatch flag (leftHead :: leftTail) (rightHead :: rightTail) := by
  cases flag <;> cases leftHead <;> cases rightHead <;> simp [mismatch]

@[simp] theorem stepAux_exitAt (exit : Option Λ) (state : State σ)
    (tapes : K → List Bool) :
    TM2.stepAux (exitAt exit) state tapes = ⟨exit, state, tapes⟩ := by
  cases exit <;> rfl

@[simp] theorem stepAux_finish (exit : Option Λ) (state : State σ)
    (tapes : K → List Bool) :
    TM2.stepAux (finish exit) state tapes =
      ⟨exit, (state.1, false, none, none), tapes⟩ := by
  simp [finish, TM2.stepAux]

theorem update_left (left right : K) (distinct : left ≠ right)
    (base : K → List Bool) (leftWord rightWord replacement : List Bool) :
    Function.update (tapesAt left right base leftWord rightWord) left replacement =
      tapesAt left right base replacement rightWord := by
  funext k
  by_cases hl : k = left
  · subst k
    simp [tapesAt, distinct]
  · by_cases hr : k = right
    · subst k
      simp [tapesAt, Ne.symm distinct]
    · simp [tapesAt, hl, hr]

theorem update_right (left right : K) (base : K → List Bool)
    (leftWord rightWord replacement : List Bool) :
    Function.update (tapesAt left right base leftWord rightWord) right replacement =
      tapesAt left right base leftWord replacement := by
  simp [tapesAt]

theorem step_empty (left right : K) (distinct : left ≠ right)
    (loopLabel : Λ) (equalExit differentExit : Option Λ)
    (program : Λ → TM2.Stmt (Alphabet K) Λ (State σ))
    (atLoop : program loopLabel = loop left right loopLabel equalExit differentExit)
    (base : K → List Bool) (ambient : σ) (flag : Bool)
    (leftRegister rightRegister : Option Bool) :
    TM2.step program
      ⟨some loopLabel, (ambient, flag, leftRegister, rightRegister),
        tapesAt left right base [] []⟩ =
      some ⟨if flag then differentExit else equalExit, (ambient, false, none, none),
        tapesAt left right base [] []⟩ := by
  change some (TM2.stepAux (program loopLabel) (ambient, flag, leftRegister, rightRegister)
    (tapesAt left right base [] [])) = _
  rw [atLoop]
  cases flag <;>
    simp [loop, TM2.stepAux, distinct, update_left, update_right]

theorem step_nil_cons (left right : K) (distinct : left ≠ right)
    (loopLabel : Λ) (equalExit differentExit : Option Λ)
    (program : Λ → TM2.Stmt (Alphabet K) Λ (State σ))
    (atLoop : program loopLabel = loop left right loopLabel equalExit differentExit)
    (base : K → List Bool) (head : Bool) (tail : List Bool) (ambient : σ) (flag : Bool)
    (leftRegister rightRegister : Option Bool) :
    TM2.step program
      ⟨some loopLabel, (ambient, flag, leftRegister, rightRegister),
        tapesAt left right base [] (head :: tail)⟩ =
      some ⟨some loopLabel, (ambient, true, none, none), tapesAt left right base [] tail⟩ := by
  change some (TM2.stepAux (program loopLabel) (ambient, flag, leftRegister, rightRegister)
    (tapesAt left right base [] (head :: tail))) = _
  rw [atLoop]
  simp [loop, TM2.stepAux, distinct, update_left, update_right]

theorem step_cons_nil (left right : K) (distinct : left ≠ right)
    (loopLabel : Λ) (equalExit differentExit : Option Λ)
    (program : Λ → TM2.Stmt (Alphabet K) Λ (State σ))
    (atLoop : program loopLabel = loop left right loopLabel equalExit differentExit)
    (base : K → List Bool) (head : Bool) (tail : List Bool) (ambient : σ) (flag : Bool)
    (leftRegister rightRegister : Option Bool) :
    TM2.step program
      ⟨some loopLabel, (ambient, flag, leftRegister, rightRegister),
        tapesAt left right base (head :: tail) []⟩ =
      some ⟨some loopLabel, (ambient, true, none, none), tapesAt left right base tail []⟩ := by
  change some (TM2.stepAux (program loopLabel) (ambient, flag, leftRegister, rightRegister)
    (tapesAt left right base (head :: tail) [])) = _
  rw [atLoop]
  simp [loop, TM2.stepAux, distinct, update_left, update_right]

theorem step_cons_cons (left right : K) (distinct : left ≠ right)
    (loopLabel : Λ) (equalExit differentExit : Option Λ)
    (program : Λ → TM2.Stmt (Alphabet K) Λ (State σ))
    (atLoop : program loopLabel = loop left right loopLabel equalExit differentExit)
    (base : K → List Bool) (leftHead rightHead : Bool) (leftTail rightTail : List Bool)
    (ambient : σ) (flag : Bool) (leftRegister rightRegister : Option Bool) :
    TM2.step program
      ⟨some loopLabel, (ambient, flag, leftRegister, rightRegister),
        tapesAt left right base (leftHead :: leftTail) (rightHead :: rightTail)⟩ =
      some ⟨some loopLabel,
        (ambient, flag || decide (leftHead ≠ rightHead), none, none),
        tapesAt left right base leftTail rightTail⟩ := by
  change some (TM2.stepAux (program loopLabel) (ambient, flag, leftRegister, rightRegister)
    (tapesAt left right base (leftHead :: leftTail) (rightHead :: rightTail))) = _
  rw [atLoop]
  simp [loop, TM2.stepAux, distinct, update_left, update_right]

theorem trace_left_empty (left right : K) (distinct : left ≠ right)
    (loopLabel : Λ) (equalExit differentExit : Option Λ)
    (program : Λ → TM2.Stmt (Alphabet K) Λ (State σ))
    (atLoop : program loopLabel = loop left right loopLabel equalExit differentExit)
    (base : K → List Bool) (rightWord : List Bool) (ambient : σ) (flag : Bool)
    (leftRegister rightRegister : Option Bool) :
    (MachineComposition.advance (TM2.step program))^[rightWord.length + 1]
      (some ⟨some loopLabel, (ambient, flag, leftRegister, rightRegister),
        tapesAt left right base [] rightWord⟩) =
      some ⟨if mismatch flag [] rightWord then differentExit else equalExit,
        (ambient, false, none, none), tapesAt left right base [] []⟩ := by
  induction rightWord generalizing flag leftRegister rightRegister with
  | nil =>
    simpa only [List.length_nil, Nat.zero_add, Function.iterate_one,
      MachineComposition.advance_some, mismatch_nil_nil] using
      step_empty left right distinct loopLabel equalExit differentExit program atLoop base
        ambient flag leftRegister rightRegister
  | cons head tail ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    change (MachineComposition.advance (TM2.step program))^[tail.length + 1]
      (TM2.step program ⟨some loopLabel, (ambient, flag, leftRegister, rightRegister),
        tapesAt left right base [] (head :: tail)⟩) = _
    rw [step_nil_cons left right distinct loopLabel equalExit differentExit program atLoop]
    simpa only [mismatch_true, mismatch_nil_cons] using ih true none none

theorem compareTrace_flag (left right : K) (distinct : left ≠ right)
    (loopLabel : Λ) (equalExit differentExit : Option Λ)
    (program : Λ → TM2.Stmt (Alphabet K) Λ (State σ))
    (atLoop : program loopLabel = loop left right loopLabel equalExit differentExit)
    (base : K → List Bool) (leftWord rightWord : List Bool) (ambient : σ) (flag : Bool)
    (leftRegister rightRegister : Option Bool) :
    (MachineComposition.advance (TM2.step program))^[max leftWord.length rightWord.length + 1]
      (some ⟨some loopLabel, (ambient, flag, leftRegister, rightRegister),
        tapesAt left right base leftWord rightWord⟩) =
      some ⟨if mismatch flag leftWord rightWord then differentExit else equalExit,
        (ambient, false, none, none), tapesAt left right base [] []⟩ := by
  induction leftWord generalizing rightWord flag leftRegister rightRegister with
  | nil =>
    simpa only [List.length_nil, Nat.zero_max] using
      trace_left_empty left right distinct loopLabel equalExit differentExit program atLoop
        base rightWord ambient flag leftRegister rightRegister
  | cons head tail ih =>
    cases rightWord with
    | nil =>
      rw [List.length_cons, List.length_nil, Nat.max_zero, Function.iterate_succ_apply]
      change (MachineComposition.advance (TM2.step program))^[tail.length + 1]
        (TM2.step program ⟨some loopLabel, (ambient, flag, leftRegister, rightRegister),
          tapesAt left right base (head :: tail) []⟩) = _
      rw [step_cons_nil left right distinct loopLabel equalExit differentExit program atLoop]
      simpa only [List.length_nil, Nat.max_zero, mismatch_true, mismatch_cons_nil] using
        ih [] true none none
    | cons rightHead rightTail =>
      rw [List.length_cons, List.length_cons, Nat.succ_max_succ, Function.iterate_succ_apply]
      change (MachineComposition.advance (TM2.step program))^[max tail.length rightTail.length + 1]
        (TM2.step program ⟨some loopLabel, (ambient, flag, leftRegister, rightRegister),
          tapesAt left right base (head :: tail) (rightHead :: rightTail)⟩) = _
      rw [step_cons_cons left right distinct loopLabel equalExit differentExit program atLoop]
      simpa only [mismatch_cons] using
        ih rightTail (flag || decide (head ≠ rightHead)) none none

theorem compareTrace (left right : K) (distinct : left ≠ right)
    (loopLabel : Λ) (equalExit differentExit : Option Λ)
    (program : Λ → TM2.Stmt (Alphabet K) Λ (State σ))
    (atLoop : program loopLabel = loop left right loopLabel equalExit differentExit)
    (base : K → List Bool) (leftWord rightWord : List Bool) (ambient : σ)
    (leftRegister rightRegister : Option Bool) :
    (MachineComposition.advance (TM2.step program))^[max leftWord.length rightWord.length + 1]
      (some ⟨some loopLabel, (ambient, false, leftRegister, rightRegister),
        tapesAt left right base leftWord rightWord⟩) =
      some ⟨if leftWord = rightWord then equalExit else differentExit,
        (ambient, false, none, none), tapesAt left right base [] []⟩ := by
  have h := compareTrace_flag left right distinct loopLabel equalExit differentExit program
    atLoop base leftWord rightWord ambient false leftRegister rightRegister
  by_cases heq : leftWord = rightWord <;> simpa [mismatch, heq] using h

theorem compareTrace_fromTapes (left right : K) (distinct : left ≠ right)
    (loopLabel : Λ) (equalExit differentExit : Option Λ)
    (program : Λ → TM2.Stmt (Alphabet K) Λ (State σ))
    (atLoop : program loopLabel = loop left right loopLabel equalExit differentExit)
    (base : K → List Bool) (ambient : σ) (leftRegister rightRegister : Option Bool) :
    (MachineComposition.advance (TM2.step program))^[max (base left).length (base right).length + 1]
      (some ⟨some loopLabel, (ambient, false, leftRegister, rightRegister), base⟩) =
      some ⟨if base left = base right then equalExit else differentExit,
        (ambient, false, none, none), tapesAt left right base [] []⟩ := by
  simpa only [tapesAt_self] using
    compareTrace left right distinct loopLabel equalExit differentExit program atLoop base
      (base left) (base right) ambient leftRegister rightRegister

def compareInTime (left right : K) (distinct : left ≠ right)
    (loopLabel : Λ) (equalExit differentExit : Option Λ)
    (program : Λ → TM2.Stmt (Alphabet K) Λ (State σ))
    (atLoop : program loopLabel = loop left right loopLabel equalExit differentExit)
    (base : K → List Bool) (ambient : σ) (leftRegister rightRegister : Option Bool) :
    StateTransition.EvalsToInTime (TM2.step program)
      ⟨some loopLabel, (ambient, false, leftRegister, rightRegister), base⟩
      (some ⟨if base left = base right then equalExit else differentExit,
        (ambient, false, none, none), tapesAt left right base [] []⟩)
      (max (base left).length (base right).length + 1) where
  steps := max (base left).length (base right).length + 1
  evals_in_steps := compareTrace_fromTapes left right distinct loopLabel equalExit differentExit
    program atLoop base ambient leftRegister rightRegister
  steps_le_m := Nat.le_refl _

@[simp] theorem compareInTime_steps (left right : K) (distinct : left ≠ right)
    (loopLabel : Λ) (equalExit differentExit : Option Λ)
    (program : Λ → TM2.Stmt (Alphabet K) Λ (State σ))
    (atLoop : program loopLabel = loop left right loopLabel equalExit differentExit)
    (base : K → List Bool) (ambient : σ) (leftRegister rightRegister : Option Bool) :
    (compareInTime left right distinct loopLabel equalExit differentExit program atLoop base
      ambient leftRegister rightRegister).steps =
        max (base left).length (base right).length + 1 := rfl

end BinPackingGames.Foundations.Complexity.MachineCompare

namespace BinPackingGames.Foundations.Complexity.MachineFieldProfile

open Turing

section Transport
variable {K Λ σ τ : Type} [DecidableEq K]

end Transport

section PreservedComparison
variable {K Λ σ : Type} [DecidableEq K]

end PreservedComparison

end BinPackingGames.Foundations.Complexity.MachineFieldProfile

namespace BinPackingGames.Foundations.Complexity.MachineUnaryEqualityBit

open Turing
open MachineComposition

variable {K Λ A : Type} [DecidableEq K]

abbrev State (A : Type) := (A × Bool × Option Bool) × Option Bool

def clean (ambient : A) : State A := ((ambient, false, none), none)

def compareStateEquiv (A : Type) : MachineCompare.State A ≃ State A where
  toFun s := ((s.1, s.2.1, s.2.2.1), s.2.2.2)
  invFun s := (s.1.1, s.1.2.1, s.1.2.2, s.2)
  left_inv := by rintro ⟨a, b, c, d⟩; rfl
  right_inv := by rintro ⟨⟨a, b, c⟩, d⟩; rfl

inductive Label
  | seedLeft | scanLeft | restoreLeft
  | seedRight | scanRight | restoreRight
  | compare | equal | different
  deriving DecidableEq

protected abbrev Label.enumList : List Label := [.seedLeft, .scanLeft, .restoreLeft, .seedRight,
  .scanRight, .restoreRight, .compare, .equal, .different]

protected theorem Label.enumList_nodup : Label.enumList.Nodup := by decide

instance : Fintype Label where
  elems := ⟨Label.enumList, Label.enumList_nodup⟩
  complete x := by cases x <;> decide

end BinPackingGames.Foundations.Complexity.MachineUnaryEqualityBit

end OAI

end

-- OAI.Computability.BinPacking.Information.SourceFieldArray
section

namespace OAI

namespace BinPackingGames.Foundations.Hastad.SourceMachine

open Turing
open BinPackingGames.Foundations.Complexity

variable {K Λ σ : Type} [DecidableEq K]

abbrev Alphabet (_ : K) := Bool

def fieldLoop (source destination : K) (loopLabel : Λ) (exit : Option Λ) :
    TM2.Stmt (Alphabet (K := K)) Λ (σ × Option Bool) :=
  .pop source (fun state head => (state.1, head))
    (.branch (fun state => state.2.getD false)
      (.push destination (fun _ => true) (.goto fun _ => loopLabel))
      (.load (fun state => (state.1, none))
        (Reduction.MachineTransfer.exitAt destination exit)))

def fieldStart (destination : K) (loopLabel : Λ) :
    TM2.Stmt (Alphabet (K := K)) Λ (σ × Option Bool) :=
  .push destination (fun _ => false) (.goto fun _ => loopLabel)

def fieldTapes (source destination : K) (base : K → List Bool)
    (input output : List Bool) : K → List Bool :=
  Function.update (Function.update base source input) destination output

@[simp] theorem fieldTapes_source (source destination : K) (hne : source ≠ destination)
    (base : K → List Bool) (input output : List Bool) :
    fieldTapes source destination base input output source = input := by
  simp [fieldTapes, hne]

@[simp] theorem fieldTapes_destination (source destination : K)
    (base : K → List Bool) (input output : List Bool) :
    fieldTapes source destination base input output destination = output := by
  simp [fieldTapes]

@[simp] theorem fieldTapes_self (source destination : K) (base : K → List Bool) :
    fieldTapes source destination base (base source) (base destination) = base := by
  simp [fieldTapes]

def fieldNext (start : Fin 4 → Λ) (exit : Option Λ) (j : Fin 4) : Option Λ :=
  match j.val with
  | 0 => some (start 1)
  | 1 => some (start 2)
  | 2 => some (start 3)
  | _ => exit

end BinPackingGames.Foundations.Hastad.SourceMachine

namespace BinPackingGames.Foundations.Hastad.SourceFieldArray

open Turing
open BinPackingGames.Foundations.Complexity SourceMachine

variable {K Λ σ : Type} [DecidableEq K]

def boundedIndex (q j : Nat) : Fin (q + 1) := ⟨min j q, by omega⟩

@[simp] theorem boundedIndex_val {q j : Nat} (hj : j ≤ q) :
    (boundedIndex q j).val = j := Nat.min_eq_left hj

def destination (q j : Nat) : Fin (q + 1) := boundedIndex q (j + 1)

@[simp] theorem destination_eq_succ {q : Nat} (j : Fin q) : destination q j.val = j.succ := by
  apply Fin.ext
  exact boundedIndex_val (Nat.succ_le_iff.mpr j.isLt)

end BinPackingGames.Foundations.Hastad.SourceFieldArray

end OAI

end

-- OAI.Computability.BinPacking.Computation.PoweringMasterState
section

namespace OAI

namespace BinPackingGames.Foundations.Complexity.MachineUnaryCounter

open Turing

variable {K Λ σ : Type} [DecidableEq K]

abbrev Alphabet (_ : K) := Bool

def guard (counter : K) (bodyLabel exitLabel : Λ) :
    TM2.Stmt (Alphabet (K := K)) Λ (σ × Option Bool) :=
  .peek counter (fun state head => (state.1, head))
    (.branch (fun state => state.2.getD false)
      (.pop counter (fun state _ => (state.1, none)) (.goto fun _ => bodyLabel))
      (.load (fun state => (state.1, none)) (.goto fun _ => exitLabel)))

def counterTapes (counter : K) (base : K → List Bool) (n : Nat)
    (suffix : List Bool) : K → List Bool :=
  Function.update base counter (encodeWord n ++ suffix)

@[simp] theorem counterTapes_counter (counter : K) (base : K → List Bool)
    (n : Nat) (suffix : List Bool) :
    counterTapes counter base n suffix counter = encodeWord n ++ suffix := by
  simp [counterTapes]

end BinPackingGames.Foundations.Complexity.MachineUnaryCounter

namespace BinPackingGames.Foundations.Complexity.MachineCountedLoop

open Turing
open scoped BigOperators
open MachineUnaryCounter

variable {K Λ σ : Type} [DecidableEq K]

def totalSteps (cost : Nat → Nat) (n : Nat) : Nat :=
  (∑ r ∈ Finset.range n, cost r) + n + 1

@[simp] theorem totalSteps_zero (cost : Nat → Nat) : totalSteps cost 0 = 1 := by
  simp [totalSteps]

end BinPackingGames.Foundations.Complexity.MachineCountedLoop

namespace BinPackingGames.Foundations.Complexity.MachineLookup

open Turing

variable {K Λ σ : Type} [DecidableEq K]

inductive Label
  | guard | skip | select | copy | accepted | rejected
  deriving DecidableEq

protected abbrev Label.enumList : List Label := [.guard, .skip, .select, .copy, .accepted,
  .rejected]

protected theorem Label.enumList_nodup : Label.enumList.Nodup := by decide

instance : Fintype Label where
  elems := ⟨Label.enumList, Label.enumList_nodup⟩
  complete x := by cases x <;> decide

def tapes (index source destination : K) (base : K → List Bool)
    (counter input output : List Bool) : K → List Bool :=
  Function.update (Function.update (Function.update base index counter) source input)
    destination output

@[simp] theorem tapes_index (index source destination : K)
    (his : index ≠ source) (hid : index ≠ destination)
    (base : K → List Bool) (counter input output : List Bool) :
    tapes index source destination base counter input output index = counter := by
  simp [tapes, his, hid]

@[simp] theorem tapes_source (index source destination : K)
    (hsd : source ≠ destination) (base : K → List Bool)
    (counter input output : List Bool) :
    tapes index source destination base counter input output source = input := by
  simp [tapes, hsd]

@[simp] theorem tapes_destination (index source destination : K)
    (base : K → List Bool) (counter input output : List Bool) :
    tapes index source destination base counter input output destination = output := by
  simp [tapes]

end BinPackingGames.Foundations.Complexity.MachineLookup

namespace BinPackingGames.Foundations.Complexity.PoweringMachineLoop

open Turing

inductive HeaderTape
  | source | counter | vertices | darts
  deriving DecidableEq

protected abbrev HeaderTape.enumList : List HeaderTape := [.source, .counter, .vertices, .darts]

protected theorem HeaderTape.enumList_nodup : HeaderTape.enumList.Nodup := by decide

instance : Fintype HeaderTape where
  elems := ⟨HeaderTape.enumList, HeaderTape.enumList_nodup⟩
  complete x := by cases x <;> decide

def remainingRows (rowBlock : Nat → List Bool) (n r : Nat) : List Bool :=
  (List.range' r (n - r)).flatMap rowBlock

@[simp] theorem remainingRows_top (rowBlock : Nat → List Bool) (n : Nat) :
    remainingRows rowBlock n n = [] := by simp [remainingRows]

variable {K Λ σ : Type} [DecidableEq K]

end BinPackingGames.Foundations.Complexity.PoweringMachineLoop

namespace BinPackingGames.Foundations.Complexity.MachineLookup

open Turing

variable {K Λ σ : Type} [DecidableEq K]

end BinPackingGames.Foundations.Complexity.MachineLookup

namespace BinPackingGames.Foundations.Complexity.PoweringMasterState

open Turing
open MachineFixedBlockMap

abbrev OtherRegisters (N : Nat) := Buffer N × (Bool × Option Bool)
abbrev Master (N : Nat) := OtherRegisters N × Option Bool
abbrev CompareState (N : Nat) := Buffer N × (Bool × (Option Bool × Option Bool))
abbrev RowState (N : Nat) := (Bool × (Option Bool × Option Bool)) × Buffer N

def compareEquiv (N : Nat) : Master N ≃ CompareState N :=
  (MachineUnaryEqualityBit.compareStateEquiv (Buffer N)).symm

def rowEquiv (N : Nat) : Master N ≃ RowState N where
  toFun state := ((state.1.2.1, (state.1.2.2, state.2)), state.1.1)
  invFun state := ((state.2, (state.1.1, state.1.2.1)), state.1.2.2)
  left_inv := by rintro ⟨⟨buffer, ⟨flag, left⟩⟩, right⟩; rfl
  right_inv := by rintro ⟨⟨flag, ⟨left, right⟩⟩, buffer⟩; rfl

@[simp] theorem compareEquiv_apply (N : Nat) (buffer : Buffer N)
    (flag : Bool) (left right : Option Bool) :
    compareEquiv N ((buffer, (flag, left)), right) = (buffer, (flag, (left, right))) := rfl

@[simp] theorem compareEquiv_symm_apply (N : Nat) (buffer : Buffer N)
    (flag : Bool) (left right : Option Bool) :
    (compareEquiv N).symm (buffer, (flag, (left, right))) = ((buffer, (flag, left)), right) := rfl

@[simp] theorem rowEquiv_apply (N : Nat) (buffer : Buffer N)
    (flag : Bool) (left right : Option Bool) :
    rowEquiv N ((buffer, (flag, left)), right) = ((flag, (left, right)), buffer) := rfl

@[simp] theorem rowEquiv_symm_apply (N : Nat) (buffer : Buffer N)
    (flag : Bool) (left right : Option Bool) :
    (rowEquiv N).symm ((flag, (left, right)), buffer) = ((buffer, (flag, left)), right) := rfl

def withBuffer {N : Nat} (buffer : Buffer N) : Master N :=
  ((buffer, (false, none)), none)

def clean (N : Nat) : Master N := withBuffer (emptyBuffer N)

@[simp] theorem equalityBit_clean {N : Nat} (buffer : Buffer N) :
    MachineUnaryEqualityBit.clean buffer = withBuffer buffer := rfl

@[simp] theorem rowEquiv_withBuffer {N : Nat} (buffer : Buffer N) :
    rowEquiv N (withBuffer buffer) = ((false, (none, none)), buffer) := rfl

@[simp] theorem compareEquiv_withBuffer {N : Nat} (buffer : Buffer N) :
    compareEquiv N (withBuffer buffer) = (buffer, (false, (none, none))) := rfl

def clearBuffer {N : Nat} (state : Master N) : Master N :=
  (rowEquiv N).symm ((rowEquiv N state).1, emptyBuffer N)

@[simp] theorem clearBuffer_apply {N : Nat} (buffer : Buffer N)
    (flag : Bool) (left right : Option Bool) :
    clearBuffer ((buffer, (flag, left)), right) =
      ((emptyBuffer N, (flag, left)), right) := rfl

@[simp] theorem clearBuffer_withBuffer {N : Nat} (buffer : Buffer N) :
    clearBuffer (withBuffer buffer) = clean N := rfl

section Row

variable {K Λ : Type} [DecidableEq K] {N M : Nat}

end Row

end BinPackingGames.Foundations.Complexity.PoweringMasterState

end OAI

end

-- OAI.Computability.BinPacking.Reductions.MachineTransducer
section

namespace OAI

namespace BinPackingGames.Reduction.MachineTransducer

open Turing
open BinPackingGames.Foundations.Complexity
open MachineSubstitution (pushWord stepAux_pushWord statementPushBound_pushWord)

def tapeStacks (input output : List Bool) : Bool → List Bool :=
  fun side => if side then output else input

theorem update_input (input output replacement : List Bool) :
    Function.update (tapeStacks input output) false replacement = tapeStacks replacement output := by
  funext side
  cases side <;> simp [tapeStacks]

theorem update_output (input output replacement : List Bool) :
    Function.update (tapeStacks input output) true replacement = tapeStacks input replacement := by
  funext side
  cases side <;> simp [tapeStacks]

variable {Q : Type} [Fintype Q]

def output (transition : Q → Bool → Q) (emit : Q → Bool → List Bool) :
    Q → List Bool → List Bool
  | _, [] => []
  | state, symbol :: input =>
      emit state symbol ++ output transition emit (transition state symbol) input

def loop (initial : Q) :
    TM2.Stmt (fun _ : Bool => Bool) (Option (Q × Bool)) (Q × Option Bool) :=
  .pop false (fun state head => (state.1, head))
    (.branch (fun state => state.2.isSome)
      (.goto fun state => some (state.1, state.2.getD false))
      (.load (fun _ => (initial, none)) .halt))

def program (initial : Q) (transition : Q → Bool → Q) (emit : Q → Bool → List Bool) :
    Option (Q × Bool) →
      TM2.Stmt (fun _ : Bool => Bool) (Option (Q × Bool)) (Q × Option Bool)
  | none => loop initial
  | some (state, symbol) =>
      .load (fun register => (transition state symbol, register.2))
        (pushWord true (emit state symbol) (.goto fun _ => none))

def machine (initial : Q) (transition : Q → Bool → Q) (emit : Q → Bool → List Bool) :
    FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := Option (Q × Bool)
  main := none
  σ := Q × Option Bool
  initialState := (initial, none)
  m := program initial transition emit

def running (initial : Q) (transition : Q → Bool → Q) (emit : Q → Bool → List Bool)
    (state : Q) (input accumulator : List Bool) (register : Option Bool) :
    (machine initial transition emit).Cfg :=
  ⟨some none, (state, register), tapeStacks input accumulator⟩

def emitting (initial : Q) (transition : Q → Bool → Q) (emit : Q → Bool → List Bool)
    (oldState : Q) (symbol : Bool) (input accumulator : List Bool)
    (state : Q × Option Bool) : (machine initial transition emit).Cfg :=
  ⟨some (some (oldState, symbol)), state, tapeStacks input accumulator⟩

def halted (initial : Q) (transition : Q → Bool → Q) (emit : Q → Bool → List Bool)
    (accumulator : List Bool) : (machine initial transition emit).Cfg :=
  ⟨none, (initial, none), tapeStacks [] accumulator⟩

theorem step_empty (initial : Q) (transition : Q → Bool → Q)
    (emit : Q → Bool → List Bool) (state : Q) (accumulator : List Bool)
    (register : Option Bool) :
    (machine initial transition emit).step
        (running initial transition emit state [] accumulator register) =
      some (halted initial transition emit accumulator) := by
  change some (TM2.stepAux (loop initial) (state, register) (tapeStacks [] accumulator)) = _
  simp [loop, TM2.stepAux, tapeStacks, halted]
  exact congrArg (fun tapes => some (⟨none, (initial, none), tapes⟩ :
    (machine initial transition emit).Cfg)) (update_input [] accumulator [])

theorem step_cons (initial : Q) (transition : Q → Bool → Q)
    (emit : Q → Bool → List Bool) (state : Q) (symbol : Bool)
    (input accumulator : List Bool) (register : Option Bool) :
    (machine initial transition emit).step
        (running initial transition emit state (symbol :: input) accumulator register) =
      some (emitting initial transition emit state symbol input accumulator (state, some symbol)) := by
  change some (TM2.stepAux (loop initial) (state, register)
    (tapeStacks (symbol :: input) accumulator)) = _
  simp [loop, TM2.stepAux, tapeStacks, emitting]
  rw [update_input]
  rfl

theorem step_emit (initial : Q) (transition : Q → Bool → Q)
    (emit : Q → Bool → List Bool) (oldState : Q) (symbol : Bool)
    (input accumulator : List Bool) (state : Q × Option Bool) :
    (machine initial transition emit).step
        (emitting initial transition emit oldState symbol input accumulator state) =
      some (running initial transition emit (transition oldState symbol) input
        ((emit oldState symbol).reverse ++ accumulator) state.2) := by
  change some (TM2.stepAux (pushWord true (emit oldState symbol) (.goto fun _ => none))
    (transition oldState symbol, state.2) (tapeStacks input accumulator)) = _
  rw [stepAux_pushWord]
  simp only [TM2.stepAux]
  change some (⟨some none, (transition oldState symbol, state.2),
    Function.update (tapeStacks input accumulator) true
      ((emit oldState symbol).reverse ++ accumulator)⟩ :
    (machine initial transition emit).Cfg) = _
  exact congrArg (fun tapes => some (⟨some none, (transition oldState symbol, state.2), tapes⟩ :
    (machine initial transition emit).Cfg))
    (update_output input accumulator ((emit oldState symbol).reverse ++ accumulator))

def next (initial : Q) (transition : Q → Bool → Q) (emit : Q → Bool → List Bool)
    (configuration : Option (machine initial transition emit).Cfg) :
    Option (machine initial transition emit).Cfg :=
  configuration.bind (machine initial transition emit).step

theorem two_steps_cons (initial : Q) (transition : Q → Bool → Q)
    (emit : Q → Bool → List Bool) (state : Q) (symbol : Bool)
    (input accumulator : List Bool) (register : Option Bool) :
    (next initial transition emit)^[2]
        (some (running initial transition emit state (symbol :: input) accumulator register)) =
      some (running initial transition emit (transition state symbol) input
        ((emit state symbol).reverse ++ accumulator) (some symbol)) := by
  change (machine initial transition emit).step
    (running initial transition emit state (symbol :: input) accumulator register) >>=
      (machine initial transition emit).step = _
  rw [step_cons]
  exact step_emit initial transition emit state symbol input accumulator (state, some symbol)

theorem transduce_steps (initial : Q) (transition : Q → Bool → Q)
    (emit : Q → Bool → List Bool) (state : Q) (input accumulator : List Bool)
    (register : Option Bool) :
    (next initial transition emit)^[2 * input.length + 1]
        (some (running initial transition emit state input accumulator register)) =
      some (halted initial transition emit ((output transition emit state input).reverse ++ accumulator)) := by
  induction input generalizing state accumulator register with
  | nil =>
    simpa only [List.length_nil, Nat.mul_zero, Nat.zero_add, Function.iterate_one, next,
      Option.bind_some, output, List.reverse_nil, List.nil_append]
      using step_empty initial transition emit state accumulator register
  | cons symbol input ih =>
    rw [List.length_cons]
    rw [show 2 * (input.length + 1) + 1 = (2 * input.length + 1) + 2 by omega]
    rw [Function.iterate_add_apply, two_steps_cons, ih]
    simp only [output, List.reverse_append, List.append_assoc]

theorem initList_eq (initial : Q) (transition : Q → Bool → Q)
    (emit : Q → Bool → List Bool) (input : List Bool) :
    initList (machine initial transition emit) input =
      running initial transition emit initial input [] none := by
  unfold initList running
  congr 1
  funext side
  cases side <;> rfl

theorem haltList_eq (initial : Q) (transition : Q → Bool → Q)
    (emit : Q → Bool → List Bool) (accumulator : List Bool) :
    haltList (machine initial transition emit) accumulator =
      halted initial transition emit accumulator := by
  unfold haltList halted
  congr 1

theorem transduce_init_steps (initial : Q) (transition : Q → Bool → Q)
    (emit : Q → Bool → List Bool) (input : List Bool) :
    (next initial transition emit)^[2 * input.length + 1]
        (some (initList (machine initial transition emit) input)) =
      some (haltList (machine initial transition emit) (output transition emit initial input).reverse) := by
  rw [initList_eq, haltList_eq]
  simpa only [List.append_nil] using transduce_steps initial transition emit initial input [] none

def outputsInTime (initial : Q) (transition : Q → Bool → Q)
    (emit : Q → Bool → List Bool) (input : List Bool) :
    TM2OutputsInTime (machine initial transition emit) input
      (some (output transition emit initial input).reverse) (2 * input.length + 1) where
  steps := 2 * input.length + 1
  evals_in_steps := transduce_init_steps initial transition emit input
  steps_le_m := Nat.le_refl _

@[simp] theorem outputsInTime_steps (initial : Q) (transition : Q → Bool → Q)
    (emit : Q → Bool → List Bool) (input : List Bool) :
    (outputsInTime initial transition emit input).steps = 2 * input.length + 1 := rfl

end BinPackingGames.Reduction.MachineTransducer

end OAI

end

-- OAI.Computability.BorderVNP.BranchTarget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate

variable {K T I : Type*} [Field K] [Field T] [Algebra K T] {m d D : ℕ}

/-- Total degree of the target equation used to choose the finite grid. -/
def displacementDegree (h tableDegree rowDegree : ℕ) : ℕ :=
  perronSimplexBound (h+1) ((h*(2*rowDegree)+1)*(tableDegree+1)+1)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchTargetBaseChange
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {I K T L : Type*} [Field K] [Field T] [Field L] [Algebra K T] [Algebra K L]
  [Algebra T L] [IsScalarTower K T L] {m : ℕ}

noncomputable def paramHomogeneous (j : Option (Fin m)) : MvPolynomial (Fin m) K :=
  j.elim 1 X

noncomputable def graphNums (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m)) :
    Option (Fin m) ⊕ I → MvPolynomial (Fin m) K :=
  Sum.elim paramHomogeneous (fun i => Y i * paramHomogeneous k)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchAffineJacobian
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial
open scoped Matrix

variable {K T L : Type*} [Field K] [Field T] [Field L] [Algebra K T] [Algebra T L] {m : ℕ}

/-- Original-affine-coordinate denominator for chart `k`. -/
noncomputable def affineChartDen (k : Option (Fin m)) : MvPolynomial (Fin m) K := k.elim 1 X

/-- Original-affine-coordinate numerator of the `j`th independent chart variable. -/
noncomputable def affineChartNum (k : Option (Fin m)) (j : Fin m) : MvPolynomial (Fin m) K :=
  (chartIndex k j).elim 1 X

/-- Determinant numerator for `Aᵢ(x) / den(x) + t zᵢ(x)`, written in the original
affine variables. -/
noncomputable def affineDisplacementJacobian (k : Option (Fin m)) (t : T)
    (A : Fin m → MvPolynomial (Fin m) T) : MvPolynomial (Fin m) T :=
  (jacobianNumerator 0 (affineChartDen k) (fun i => A i + C t * affineChartNum k i)).det

/-- The original affine row after clearing the common chart denominator. -/
noncomputable def affineRow (k : Option (Fin m)) (t : T) (A : Fin m → MvPolynomial (Fin m) T)
    (v : Fin m → T) (i : Fin m) : MvPolynomial (Fin m) T :=
  A i + C t * affineChartNum k i - C (t*v i) * affineChartDen k

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchAffineTarget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate

variable {I K T L : Type*} [Field K] [Field T] [Field L] [Algebra K T] [Algebra K L]
  [Algebra T L] [IsScalarTower K T L] {m d D : ℕ}

/-- Polynomial on the graph obtained by clearing the affine determinant to degree `s`
and multiplying by the boundary coordinate. -/
noncomputable def affineChartException (k : Option (Fin m)) (t : T) (A : Fin m → MvPolynomial (Fin m) T)
    (s : ℕ) : MvPolynomial (Option (Fin m) ⊕ I) T :=
  X (.inl none) * clearedSubstitution (X (.inl none)) (fun i => X (.inl (some i))) s
    (affineDisplacementJacobian k t A)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeneratorSliceComponents
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Generator

open MvPolynomial Decision Set

variable {E : Type*} [Field E] {I : Type}

/-- The affine Zariski topology in which the component separator is a principal open. -/
noncomputable local instance pointTopologyComponents : TopologicalSpace (I → E) := affineTopology I E

end Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchGraphFiber
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate VPVNP.SliceGeometry

variable {h : ℕ} {ι K : Type*} [Field K] [IsAlgClosed K] [Fintype ι]

/-- An effective degree cutoff for all graph fiber equations. -/
def graphFiberDegree (h d : ℕ) : ℕ := max 3 (2 * perronSimplexBound (h + 2) (d + 3))

/-- The fiber in standard chart `k`, listing the homogeneous parameters in finite order. -/
def graphFiber (Y : ι → MvPolynomial (Fin h) K) (c : ι → K) (k : Option (Fin h)) :
    Set (Fin (h+1) → K) :=
  {z | Sum.elim (z ∘ (_root_.finSuccEquiv h).symm) c ∈ zeroLocus K (RingHom.ker (graphChartMap Y k))}

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchWeightedGraph
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {I J K : Type*} [Field K] [Fintype J]

/-- A polynomial in the slice scalar with graph equations as its coefficients. -/
noncomputable def weightedGraph (e : J → ℕ) (f : J → MvPolynomial I K) :
    Polynomial (MvPolynomial I K) := ∑ j, Polynomial.monomial (e j) (f j)

variable {ι : Type*} {h : ℕ} [Fintype ι]

/-- The graph equations enforce both the output coefficients and the selected coordinate pins. -/
noncomputable def fiberResiduals (c : ι → K) (s : Finset (Fin (h+1))) (a : Fin (h+1) → K) :
    ι ⊕ s → MvPolynomial (Option (Fin h) ⊕ ι) K :=
  Sum.elim (fun j => X (.inr j) - C (c j))
    (fun i => X (.inl ((_root_.finSuccEquiv h) i.val)) - C (a i.val))

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchMixture
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial Incidence

variable {I K : Type*} [Field K] [IsAlgClosed K] [Fintype I] {h : ℕ}

/-- Side length sufficient for the simultaneous incidence coefficient exclusions. -/
def mixtureBound (h B n d : ℕ) : ℕ := B * n * ((h+1) * radius h B d)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchFiniteCuts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.SliceGeometry

variable {E₀ K I : Type*} [Field E₀] [Fintype E₀] [Field K] [IsAlgClosed K] [Algebra E₀ K]
  [Fintype I] {h : ℕ}

/-- Each output has its assigned digit exponent. The extra coordinate equations use the
successive larger powers, as in the second sum of the manuscript's `Dₐ`. -/
noncomputable def residualExponent (e : I → ℕ) (B : ℕ) (s : Finset (Fin (h+1))) : I ⊕ s → ℕ :=
  Sum.elim e (fun j => B + ((Fintype.equivFin s) j).val + 1)

/-- The actual slice on graph coordinates, with scalar `a` and coordinate pins `p`. -/
noncomputable def graphSliceRow {E : Type*} [Field E] (c : I → E) (s : Finset (Fin (h+1)))
    (p : Fin (h+1) → E) (e : I → ℕ) (B : ℕ) (a : E) : MvPolynomial (Option (Fin h) ⊕ I) E :=
  ∑ j, fiberResiduals c s p j * C (a ^ residualExponent e B s j)

/-- Cardinality budget for the single field used for the hyperplanes and weighted rows. -/
def sliceGridBound (h d B n : ℕ) : ℕ :=
  max (fiberPinBound (h+1) (graphFiberDegree h d))
    (mixtureBound h (B+h+1) ((h+1)+n) (d+1))

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchParseFamily
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP ParseTable BranchSpecialization

/-- Label dimension of the universal table on `v` variables and degree `k+1`. -/
abbrev parameterCount (v k s : ℕ) : ℕ :=
  Fintype.card (GrammarLabel (Fin v) (State (Fin v) s) (k+1))

/-- Actual coefficient map over any specified field, with the grammar labels numbered. -/
noncomputable def numberedTable (K : Type*) [Field K] (v k s : ℕ)
    (ν : DegreeMonomial (Fin v) (k+1)) : MvPolynomial (Fin (parameterCount v k s)) K :=
  rename (Fintype.equivFin _) (map (Int.castRingHom K) (table (Fin v) k s ν))

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueNumberedQuery
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Residue ResiduePins Module Matrix MvPolynomial
open scoped BigOperators Matrix Classical

variable {Pin Wire Proc : Type*} [Fintype Wire] [Fintype Proc]

/-- The full degree monomial obtained by numbering the paired input variables. -/
noncomputable def numberedMonomial {n : ℕ} (e : Fin n × Bool ≃ Fin (2*n))
    (d : DegreeMonomial (Fin n × Bool) n) : DegreeMonomial (Fin (2*n)) n :=
  ⟨d.val.mapDomain e, (Finsupp.degree_mapDomain _ _).trans d.property⟩

/-- The polynomial in the numbered parameters used by a substituted row. -/
noncomputable def numberedSubstituted (E : Type*) [Field E] (k s : ℕ)
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (layout : Proc → Fin (k+1) → InputSlot Pin Wire)
    (pins : Pin → Bool) : MvPolynomial (Fin (parameterCount (2*(k+1)) k s)) E :=
  ∑ links, ∏ proc, numberedTable E _ k s (numberedMonomial e (pairedQuery layout pins links proc))

variable {β ι E κ : Type*} [Field E] [Field κ] [Fintype β] [Fintype ι]

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchAffineRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {I K T L : Type*} [Field K] [Field T] [Field L] [Algebra K T] [Algebra K L]
  [Algebra T L] [IsScalarTower K T L] {m d : ℕ}

/-- Graph-coordinate numerators in the original affine parameters. -/
noncomputable def affineGraphNums (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m)) :
    Option (Fin m) ⊕ I → MvPolynomial (Fin m) K :=
  Sum.elim affineChartDen (fun i => Y i * affineChartDen k)

/-- Numerator of a degree-one graph slice expressed in the original affine parameters. -/
noncomputable def affineSlice (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (row : MvPolynomial (Option (Fin m) ⊕ I) K) : MvPolynomial (Fin m) K :=
  clearedSubstitution (affineChartDen k) (affineGraphNums Y k) 1 row

/-- The graph map whose fiber at `v` is the deformation (9.1) at generic `t`. -/
noncomputable def displacementMap (k : Option (Fin m)) (t : T)
    (D : Fin m → MvPolynomial (Option (Fin m) ⊕ I) K) (i : Fin m) :
    MvPolynomial (Option (Fin m) ⊕ I) T :=
  X (.inl (chartIndex k i)) + C t⁻¹ * map (algebraMap K T) (D i)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchAffineDescent
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {I σ K T : Type*} [Field K] [Field T] {m d : ℕ}

/-- The actual polynomial equation in the affine parameters and the extra variable `t`. -/
noncomputable def affineEquation (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (D : Fin m → MvPolynomial (Option (Fin m) ⊕ I) K) (v : Fin m → K) (i : Fin m) :
    MvPolynomial (Option (Fin m)) K :=
  rename some (affineSlice Y k (D i)) + X none * rename some (affineChartNum k i - C (v i) * affineChartDen k)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchFieldEmbedding
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- Rational functions in the deformation parameter over the indicated coefficient field. -/
abbrev DeformationField (E : Type*) [Field E] := FractionRing (Polynomial E)

/-- Scalar extension of rational functions, fixing the deformation parameter. -/
noncomputable def deformationMap {E K : Type*} [Field E] [Field K] (f : E →+* K) :
    DeformationField E →+* DeformationField K :=
  IsFractionRing.lift (g := (algebraMap (Polynomial K) (DeformationField K)).comp
    (Polynomial.mapRingHom f)) ((IsFractionRing.injective (Polynomial K) (DeformationField K)).comp
    (Polynomial.map_injective f f.injective))

/-- A row in variables `(X,t)` considered as a polynomial in `X` over `E(t)`. -/
noncomputable def genericRow {σ E : Type*} [Field E] :
    MvPolynomial (Option σ) E →+* MvPolynomial σ (DeformationField E) :=
  eval₂Hom (C.comp (algebraMap E (DeformationField E)))
    (fun o => o.elim (C (algebraMap (Polynomial E) (DeformationField E) Polynomial.X)) X)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchWeightedAffineEquation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {I E R : Type*} [Field E] [Field R] [Fintype I] {m : ℕ}

/-- Weighted offset from all prescribed coefficients and pinned parameter coordinates. -/
noncomputable def weightedOffset (c : I → E) (s : Finset (Fin (m+1))) (p : Fin (m+1) → E)
    (e : I → ℕ) (B : ℕ) (a : E) : E :=
  ∑ i, c i * a^e i + ∑ j : s, p j.val * a^(residualExponent e B s (.inr j))

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchAdviceBitsTable
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open VPVNP

/-- The paper's digit exponent on all degree-`n` monomials, including non-multilinear
monomials whose prescribed coefficient is zero. -/
def pairedDegreeExponent (n : ℕ) (ν : DegreeMonomial (Fin (2*n)) n) : ℕ :=
  digitExponent (n+1) ν.val

/-- Number of advice input parameters in the genuine universal parse table. -/
def pairedTableParameters (n s : ℕ) : ℕ :=
  Fintype.card (GrammarLabel (Fin (2*n)) (ParseTable.State (Fin (2*n)) s) n)

/-- Combined bit lengths of the two geometric choice thresholds at actual length and gate
budget, before extending the field of constants. -/
noncomputable def pairedChoiceBitBudget (n s : ℕ) : ℕ :=
  let h := pairedTableParameters n s
  let d := 2*n - 1
  Nat.clog 2 (sliceGridBound h d ((n+1)^(2*n)) (Nat.card (DegreeMonomial (Fin (2*n)) n))) +
    Nat.clog 2 (displacementDegree h d (d+1))

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchCurveBoxEliminants
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial ResidueBox Residue.JetRing

variable {E L : Type*} [Field E] [Field L] {h : ℕ}

/-- A uniform degree bound for the cleared coordinate and box quotients. -/
def boxEliminantInputDegree (h H S : ℕ) : ℕ := 2 + H + h * H + S

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchCurveBoxOrder
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Residue ResidueBox ResiduePins Residue.JetRing Module

/-- Uniform pole cutoff in terms of the number of coordinates, the radius,
and the sum of the equation degrees. -/
def chartBoxPoleBudget (h H S : ℕ) : ℕ :=
  let d := boxEliminantInputDegree h H S
  let C := eliminantWidth (h+1) (d+1)
  C * d * C ^ h

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResiduePinsQuantitative
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResiduePins

open Residue ResidueBox Residue.JetRing Branch Module Matrix IsLocalRing
open scoped Matrix BigOperators Classical

variable {E K β : Type*} [Field E] [Fintype E] [Field K] [Fintype β]
  [Algebra E K] [Algebra (Polynomial E) K] [IsScalarTower E (Polynomial E) K]
  [Algebra (FractionRing (Polynomial E)) K] [IsScalarTower (Polynomial E) (FractionRing (Polynomial E)) K]
  (V : ValuationSubring K) [IsDiscreteValuationRing V] (p : ℕ) [Fact p.Prime]
  [CharP V p] [CharP (ResidueField V) p] [Finite (ResidueField V)] [CharP E p] [Algebra (ZMod p) E]

/-- Scalar action of the prime field on the finite residue field. -/
noncomputable local instance chartResidueAlgebra : Algebra (ZMod p) (ResidueField V) := ZMod.algebra _ _

end ResiduePins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryField
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryField

open ExactQuantumFactoring BooleanNetwork BitArithmetic
open scoped BigOperators

variable {n d w p : ℕ}

/-- Natural value of a little-endian bit word. -/
def value (x : Fin w → Bool) : ℕ := (bitsValue x).toNat

/-- A fixed binary limb. This is also how the modulus is supplied to the reduction circuit. -/
def literal (n w a : ℕ) : BooleanNetwork n w := wordConstant (.ofNat w a)

theorem literal_value (a : ℕ) (x : Fin n → Bool) (ha : a < 2^w) :
    value ((literal n w a).eval x) = a := by
  simp [literal, value, wordConstant_eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

theorem literal_count (a : ℕ) : (literal n w a).net.count = w :=
  wordConstant_count _

/-- Polynomial bound for the fixed overhead of a single prime-field operation. -/
def limbCost (w : ℕ) : ℕ := 2000 * (w+1)^2

/-- Multiply two prime-field limbs, returning the least nonnegative representative. -/
def times (p : ℕ) (a b : BooleanNetwork n w) : BooleanNetwork n w :=
  mulMod a b (literal n w p)

/-- Add two prime-field limbs and reduce the result modulo the prime. -/
def plus (p : ℕ) (a b : BooleanNetwork n w) : BooleanNetwork n w :=
  addMod a b (literal n w p)

theorem times_count (a b : BooleanNetwork n w) :
    (times p a b).net.count ≤ a.net.count + b.net.count + limbCost w := by
  have h := mulMod_count a b (literal n w p)
  rw [literal_count] at h
  dsimp only [times, limbCost]
  nlinarith

theorem plus_count (a b : BooleanNetwork n w) :
    (plus p a b).net.count ≤ a.net.count + b.net.count + limbCost w := by
  have h := addMod_count a b (literal n w p)
  rw [literal_count] at h
  dsimp only [plus, limbCost]
  nlinarith

variable [Fact p.Prime]

theorem times_value (hp : p < 2^w) (a b : BooleanNetwork n w) (x : Fin n → Bool)
    (s t : ZMod p) (hs : value (a.eval x) = s.val) (ht : value (b.eval x) = t.val) :
    value ((times p a b).eval x) = (s*t).val := by
  have hm := literal_value p x hp
  have pos := (Fact.out : Nat.Prime p).pos
  unfold times value at *
  rw [mulMod_word _ _ _ _ (hm.symm ▸ pos), hm, hs, ht, ZMod.val_mul]

theorem plus_value (hp : p < 2^w) (a b : BooleanNetwork n w) (x : Fin n → Bool)
    (s t : ZMod p) (hs : value (a.eval x) = s.val) (ht : value (b.eval x) = t.val) :
    value ((plus p a b).eval x) = (s+t).val := by
  have hm := literal_value p x hp
  have pos := (Fact.out : Nat.Prime p).pos
  unfold plus value at *
  rw [addMod_value _ _ _ _ (hm.symm ▸ pos), hm, hs, ht, ZMod.val_add]

/-- Sum a finite table of prime-field limb networks with a linear sequence of modular additions. -/
def sumLimbs (p : ℕ) (f : Fin d → BooleanNetwork n w) : BooleanNetwork n w :=
  sumMod (literal n w p) (List.ofFn f)

theorem sumLimbs_value (hp : p < 2^w) (f : Fin d → BooleanNetwork n w)
    (x : Fin n → Bool) (v : Fin d → ZMod p) (hv : ∀ i, value ((f i).eval x) = (v i).val) :
    value ((sumLimbs p f).eval x) = (∑ i, v i).val := by
  have hm := literal_value p x hp
  have pos := (Fact.out : Nat.Prime p).pos
  unfold sumLimbs value at *
  rw [sumMod_value _ _ _ (hm.symm ▸ pos), hm, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, hv]
  rw [← ZMod.val_natCast]
  simp

omit [Fact p.Prime] in
theorem sumLimbs_count (f : Fin d → BooleanNetwork n w) (c : ℕ)
    (hc : ∀ i, (f i).net.count ≤ c) :
    (sumLimbs p f).net.count ≤ w + d * (c + limbCost w) := by
  have h := sumMod_count (literal n w p) (List.ofFn f) (c := c) (by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact hc i)
  rw [List.length_ofFn, literal_count] at h
  refine h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _)
  dsimp only [limbCost]
  nlinarith

variable {K : Type*} [Field K] [Algebra (ZMod p) K]

/-- All limbs equal the canonical prime-field representatives of the basis coordinates. -/
def Represents (B : Module.Basis (Fin d) (ZMod p) K) (v : Fin (d*w) → Bool) (a : K) : Prop :=
  ∀ i, value (block v i) = (B.coord i a).val

/-- Encode a supplied field constant as its basis coordinates. -/
noncomputable def fieldConst (n w : ℕ) (B : Module.Basis (Fin d) (ZMod p) K) (a : K) :
    BooleanNetwork n (d*w) := wordBlocks fun i => literal n w (B.coord i a).val

/-- Constant advice yields the canonical encoding. -/
theorem fieldConst_value (hp : p < 2^w) (B : Module.Basis (Fin d) (ZMod p) K)
    (a : K) (x : Fin n → Bool) : Represents B ((fieldConst n w B a).eval x) a := by
  intro i
  rw [fieldConst, wordBlocks_eval]
  exact literal_value _ _ ((ZMod.val_lt _).trans hp)

/-- Number of Boolean gates used to materialize a field constant. -/
theorem fieldConst_count (B : Module.Basis (Fin d) (ZMod p) K) (a : K) :
    (fieldConst n w B a).net.count ≤ d*w*w :=
  wordBlocks_count _ (fun _ => (literal_count _).le)

theorem coord_mul (B : Module.Basis (Fin d) (ZMod p) K) (a b : K) (i : Fin d) :
    ∑ j, ∑ k, (B.coord j a * B.coord k b) * B.coord i (B j * B k) = B.coord i (a*b) := by
  conv_rhs => rw [← B.sum_repr a, ← B.sum_repr b]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
    smul_eq_mul, mul_assoc, Module.Basis.coord_apply]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

/-- Circuit for a single output coordinate of a multiplication table. -/
noncomputable def productLimb (B : Module.Basis (Fin d) (ZMod p) K)
    (u v : Fin d → BooleanNetwork n w) (i : Fin d) : BooleanNetwork n w :=
  sumLimbs p fun j => sumLimbs p fun k =>
    times p (times p (u j) (v k)) (literal n w (B.coord i (B j * B k)).val)

theorem productLimb_value (hp : p < 2^w) (B : Module.Basis (Fin d) (ZMod p) K)
    (u v : Fin d → BooleanNetwork n w) (x : Fin n → Bool) (a b : K)
    (hu : ∀ j, value ((u j).eval x) = (B.coord j a).val)
    (hv : ∀ k, value ((v k).eval x) = (B.coord k b).val) (i : Fin d) :
    value ((productLimb B u v i).eval x) = (B.coord i (a*b)).val := by
  rw [← coord_mul B a b i]
  apply sumLimbs_value hp
  intro j
  apply sumLimbs_value hp
  intro k
  apply times_value hp
  · exact times_value hp _ _ _ _ _ (hu _) (hv _)
  · exact literal_value _ _ ((ZMod.val_lt _).trans hp)

/-- Fixed gate budget for one multiplication coordinate with both operands supplied on wires. -/
def productLimbCost (d w : ℕ) : ℕ :=
  w + d * (w + d * (w + 3 * limbCost w) + limbCost w)

theorem productLimb_count (B : Module.Basis (Fin d) (ZMod p) K)
    (u v : Fin d → BooleanNetwork n w) (hu : ∀ j, (u j).net.count = 0)
    (hv : ∀ k, (v k).net.count = 0) (i : Fin d) :
    (productLimb B u v i).net.count ≤ productLimbCost d w := by
  apply sumLimbs_count
  intro j
  refine (sumLimbs_count _ (w + 2*limbCost w) ?_).trans ?_
  · intro k
    have h := times_count (p := p) (u j) (v k)
    rw [hu, hv] at h
    have h' := times_count (p := p) (times p (u j) (v k)) (literal n w (B.coord i (B j*B k)).val)
    rw [literal_count] at h'
    omega
  · apply Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_)
    omega

/-- Apply a supplied prime-field linear projection to a field element. -/
noncomputable def linearLimb (B : Module.Basis (Fin d) (ZMod p) K) (π : K →ₗ[ZMod p] ZMod p) :
    BooleanNetwork (d*w) w := sumLimbs p fun i =>
      times p (blockNet d w i) (literal (d*w) w (π (B i)).val)

def operand (side : Fin (d*w) → Fin (d*w+d*w)) (i : Fin d) :
    BooleanNetwork (d*w+d*w) w := select fun j => side (finProdFinEquiv (i,j))

/-- A field gate on a pair of encoded operands. Subtraction negates the second limb
by a prime-field scalar multiplication. Multiplication contracts the supplied table. -/
noncomputable def fieldGate (w : ℕ) (B : Module.Basis (Fin d) (ZMod p) K)
    (op : VPVNP.BinOp) : BooleanNetwork (d*w+d*w) (d*w) := wordBlocks fun i =>
  let u := operand (Fin.castAdd (d*w))
  let v := operand (Fin.natAdd (d*w))
  match op with
  | .add => plus p (u i) (v i)
  | .sub => plus p (u i) (times p (v i) (literal _ _ (-1 : ZMod p).val))
  | .mul => productLimb B u v i

/-- All three field operations agree on every pair of canonically encoded inputs. -/
theorem fieldGate_value (hp : p < 2^w) (B : Module.Basis (Fin d) (ZMod p) K)
    (op : VPVNP.BinOp) (x y : Fin (d*w) → Bool) (a b : K)
    (hx : Represents B x a) (hy : Represents B y b) :
    Represents B ((fieldGate w B op).eval (Fin.append x y)) (op.apply a b) := by
  let u := operand (Fin.castAdd (d*w))
  let v := operand (Fin.natAdd (d*w))
  have hu (i : Fin d) : value ((u i).eval (Fin.append x y)) = (B.coord i a).val := by
    convert hx i using 2
    funext j
    exact Fin.append_left _ _ _
  have hv (i : Fin d) : value ((v i).eval (Fin.append x y)) = (B.coord i b).val := by
    convert hy i using 2
    funext j
    exact Fin.append_right _ _ _
  intro i
  rw [fieldGate, wordBlocks_eval]
  cases op with
  | add => simpa only [VPVNP.BinOp.apply, map_add] using
      plus_value hp (u i) (v i) _ _ _ (hu i) (hv i)
  | sub =>
    have hs := times_value hp (v i) (literal _ w (-1 : ZMod p).val) (Fin.append x y)
      (B.coord i b) (-1) (hv i) (literal_value _ _ ((ZMod.val_lt _).trans hp))
    simpa only [VPVNP.BinOp.apply, map_sub, map_add, map_neg, mul_neg, mul_one, sub_eq_add_neg] using
      plus_value hp (u i) (times p (v i) (literal _ _ (-1 : ZMod p).val)) _ _ _ (hu i) hs
  | mul => exact productLimb_value hp B u v _ a b hu hv i

/-- A common polynomial gate budget for the field operations. -/
def fieldGateCost (d w : ℕ) : ℕ := d*w*(w + 2*limbCost w + productLimbCost d w)

/-- The bit complexity of one shared arithmetic operation is polynomial in the number of
coordinates and the modulus width, including the cost of reading the advised table. -/
theorem fieldGate_count (B : Module.Basis (Fin d) (ZMod p) K) (op : VPVNP.BinOp) :
    (fieldGate w B op).net.count ≤ fieldGateCost d w := by
  apply wordBlocks_count
  intro i
  let u := operand (Fin.castAdd (d*w))
  let v := operand (Fin.natAdd (d*w))
  have hu (j : Fin d) : (u j).net.count = 0 := rfl
  have hv (j : Fin d) : (v j).net.count = 0 := rfl
  cases op with
  | add =>
    have h := plus_count (p := p) (u i) (v i)
    rw [hu,hv] at h
    exact h.trans (by omega)
  | sub =>
    have h := times_count (p := p) (v i) (literal _ w (-1 : ZMod p).val)
    have hh := plus_count (p := p) (u i) (times p (v i) (literal _ w (-1 : ZMod p).val))
    rw [hv, literal_count] at h
    rw [hu] at hh
    exact hh.trans (by omega)
  | mul => exact (productLimb_count B u v hu hv i).trans (by omega)

end ResidueEntryField

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryFieldProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryField

open ExactQuantumFactoring BooleanNetwork BitArithmetic VPVNP

variable {p s d w k : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]

/-- Additional bit gates allowed per arithmetic gate, including two literal operands. -/
def stepCost (d w : ℕ) : ℕ := 2*(d*w*w) + fieldGateCost d w

structure Bank (B : Module.Basis (Fin d) (ZMod p) K) (w : ℕ)
    (P : Program K (Fin s) k) where
  width : ℕ
  net : BooleanNetwork (s*(d*w)) width
  varWire : Fin s → Fin (d*w) → Fin width
  gateWire : Fin k → Fin (d*w) → Fin width
  cost : net.net.count ≤ k*stepCost d w
  inputs (x : Fin (s*(d*w)) → Bool) (i : Fin s) :
    net.eval x ∘ varWire i = block x i
  gates (x : Fin (s*(d*w)) → Bool) (f : Fin s → K)
    (h : ∀ i, Represents B (block x i) (f i)) (i : Fin k) :
    Represents B (net.eval x ∘ gateWire i) (P.run id f i)

noncomputable def readNet {B : Module.Basis (Fin d) (ZMod p) K} {P : Program K (Fin s) k}
    (A : Bank B w P) : Ref K (Fin s) k → BooleanNetwork A.width (d*w)
  | .var i => select (A.varWire i)
  | .gate j => select (A.gateWire j)
  | .const a => fieldConst A.width w B a

theorem readNet_count {B : Module.Basis (Fin d) (ZMod p) K} {P : Program K (Fin s) k}
    (A : Bank B w P) (r : Ref K (Fin s) k) : (readNet A r).net.count ≤ d*w*w := by
  cases r with
  | var | gate => exact Nat.zero_le _
  | const => exact fieldConst_count _ _

theorem readNet_value {B : Module.Basis (Fin d) (ZMod p) K} {P : Program K (Fin s) k}
    (A : Bank B w P) (hp : p < 2^w) (r : Ref K (Fin s) k) (x : Fin (s*(d*w)) → Bool)
    (f : Fin s → K) (h : ∀ i, Represents B (block x i) (f i)) :
    Represents B ((readNet A r).eval (A.net.eval x)) (r.read id f (P.run id f)) := by
  cases r with
  | var i => simpa only [readNet, eval_select, A.inputs, Ref.read] using h i
  | gate i => exact A.gates _ _ h i
  | const a => exact fieldConst_value hp _ _ _

noncomputable def bank (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (P : Program K (Fin s) k) : Bank B w P := by
  induction P with
  | nil => exact ⟨_, select id, fun i j => finProdFinEquiv (i,j), Fin.elim0,
      by simp, fun _ _ => rfl, fun _ _ _ i => i.elim0⟩
  | @snoc k P op r t A =>
    let new := ((readNet A r).pair (readNet A t)).comp (fieldGate w B op)
    let N := A.net.comp ((select id).pair new)
    let oldVar := fun i => Fin.castAdd (d*w) ∘ A.varWire i
    let oldGate := fun i => Fin.castAdd (d*w) ∘ A.gateWire i
    let gates : Fin (k+1) → Fin (d*w) → Fin (A.width + d*w) :=
      Fin.snoc oldGate (Fin.natAdd A.width)
    have hN (x) : N.eval x = Fin.append (A.net.eval x) (new.eval (A.net.eval x)) := by
      simp only [N, eval_comp, eval_pair, eval_select, Function.comp_id]
    refine ⟨_, N, oldVar, gates, ?_, ?_, ?_⟩
    · have hr := readNet_count A r
      have ht := readNet_count A t
      have hg := fieldGate_count (w := w) B op
      simp only [N, new, count_comp, count_pair, count_select, zero_add, Nat.succ_mul]
      have ha := A.cost
      unfold stepCost at *
      omega
    · intro x i
      rw [hN, ← A.inputs x i]
      funext j
      exact Fin.append_left _ _ _
    · intro x f h i
      rw [hN]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [show gates (Fin.last k) = Fin.natAdd A.width from Fin.snoc_last ..]
        rw [show (Fin.append (A.net.eval x) (new.eval (A.net.eval x)) ∘ Fin.natAdd A.width) =
          new.eval (A.net.eval x) from funext (fun _ => Fin.append_right ..)]
        simp only [new, eval_comp, eval_pair, Program.run, Fin.lastCases_last]
        exact fieldGate_value hp _ _ _ _ _ _ (readNet_value A hp r x f h)
          (readNet_value A hp t x f h)
      · rw [show gates j.castSucc = oldGate j from Fin.snoc_castSucc ..]
        rw [show (Fin.append (A.net.eval x) (new.eval (A.net.eval x)) ∘ oldGate j) =
          A.net.eval x ∘ A.gateWire j from funext (fun _ => Fin.append_left ..)]
        simpa only [Program.run, Fin.lastCases_castSucc] using A.gates x f h j

/-- Simulate an exact field circuit on the guessed basis coordinates. -/
noncomputable def compile (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K (Fin s) k) : BooleanNetwork (s*(d*w)) (d*w) :=
  let A := bank B hp C.program
  A.net.comp (readNet A C.output)

end ResidueEntryField

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryFieldGuess
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryField

open ExactQuantumFactoring BitArithmetic BooleanNetwork
open ResidueFourier

variable {d w n p b : ℕ}

/-- Split a binary guess into little-endian prime-field limb words. -/
def limbWords (d w : ℕ) : (Fin (d*w) → Bool) ≃ LimbWords d w :=
  (finProdFinEquiv.symm.arrowCongr (Equiv.refl _)).trans ((Equiv.curry _ _ _).trans
    ((Equiv.refl _).arrowCongr ((bitsEquiv w).trans BitVec.equivFin.toEquiv)))

/-- Circuit checking that every guessed prime-field limb is in range and at least one is nonzero. -/
def validGuess (d w p : ℕ) : BooleanNetwork (d*w) 1 :=
  (all (List.ofFn fun i => wordLt (blockNet d w i) (literal _ _ p))).band
    (any (List.ofFn fun i => wordLt (literal _ _ 0) (blockNet d w i)))

/-- Widen the final threshold guess to the modulus width, and compare to the prime-field
coordinate computed by the residue-entry evaluator. -/
def threshold (y : BooleanNetwork n b) (coord : BooleanNetwork n w) : BooleanNetwork n 1 :=
  wordLt (y.comp (resizeWord b w)) coord

end ResidueEntryField

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMPins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM.Pins

open Diagonal ResiduePins ResidueEntryField ExactQuantumFactoring ExactQuantumFactoring.BooleanNetwork
open ExactQuantumFactoring.BitArithmetic VPVNP.RAMSerialization

variable {h w β H : ℕ}

/-- Retrieve a chosen field of the packed pin directly from its contiguous wires. -/
def field (i : Fin (h+2)) : BooleanNetwork ((h+2)*w) w :=
  select (fun j => finProdFinEquiv (i,j))

/-- The range guard for an address works even when every bit pattern is legal,
and rejects the empty-basis case. -/
def basisCheck (h w β : ℕ) : BooleanNetwork ((h+2)*w) 1 :=
  if β = 0 then constant false else wordLe (field 0) (literal _ w (β-1))

/-- A parameter coordinate is shifted by H, so its word is in the closed interval [H,2H]. -/
def coordinate (w H : ℕ) (j : Fin h) : BooleanNetwork ((h+2)*w) 1 :=
  (wordLe (literal _ w H) (field j.succ.succ)).band
    (wordLe (field j.succ.succ) (literal _ w (2*H)))

/-- Complete range guard for one actual external pin field. -/
def guard (h w β H : ℕ) : BooleanNetwork ((h+2)*w) 1 :=
  (basisCheck h w β).band ((wordLe (field 1) (literal _ w (2*H))).band
    (all (List.ofFn (coordinate w H : Fin h → _))))

end DiagonalResidueRAM.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.Layout

open VPVNP.UniversalMachine

variable {R r t d link inner n : ℕ} {Edge : Type}

/-- An internal edge name belongs to one team. An exterior bit belongs to an
unordered team pair, one processor number, and one slot of its direct link. -/
abbrev Wire (R r link : ℕ) (Edge : Type) :=
  (Fin (R + 1) × Edge) ⊕ (Routing.Block (R + 1) × Fin r × Fin link)

/-- Both ends of a direct physical link name the same unordered block. -/
def blockOf (u v : Fin (R + 1)) (hne : u ≠ v) : Routing.Block (R + 1) :=
  if huv : u < v then ⟨(u, v), huv⟩ else ⟨(v, u), lt_of_le_of_ne (le_of_not_gt huv) hne.symm⟩

/-- The designated team reads the first `d` available pin bits in processor
order. All later slots and all other teams' pin fields are fixed zeros. -/
def pinSlot (d : ℕ) (u : Fin (R + 1)) (j : Fin r) (a : Fin t) : InputSlot (Fin d) (Wire R r link Edge) :=
  if u = 0 then
    let position := finProdFinEquiv (j, a)
    if h : position.val < d then .pin ⟨position.val, h⟩ else .literal false
  else .literal false

/-- The exterior slot is ordered by the rank of the other team among those
different from the current one, then by its direct-link bit. -/
def exteriorSlot (u : Fin (R + 1)) (j : Fin r) (offset : Fin (R * link)) :
    InputSlot (Fin d) (Wire R r link Edge) :=
  let ij := finProdFinEquiv.symm offset
  .link (.inr (blockOf u (u.succAbove ij.1) (u.ne_succAbove ij.1), j, ij.2))

/-- The tail following the program literal. It includes the remaining
literal values, live pin field, exterior blocks, interior links and padding. -/
def tail (programBits : List Bool) (tailBits : Fin (R + 1) → Fin r → Fin t → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link pad : ℕ)
    (u : Fin (R + 1)) (j : Fin r) : List (InputSlot (Fin d) (Wire R r link Edge)) :=
  (List.ofFn fun a => InputSlot.literal (tailBits u j a)) ++
    (List.ofFn fun a : Fin (R * link) => exteriorSlot u j a) ++
    (List.ofFn fun a : Fin (programBits.length + t) => pinSlot d u j a) ++
    (List.ofFn fun a => (interior j a).elim (.literal false) fun e => .link (.inl (u, e))) ++
    List.replicate pad (.literal false)

/-- The two literal-width fields use precisely their declared lengths. -/
theorem length_raw (programBits : List Bool) (tailBits : Fin (R + 1) → Fin r → Fin t → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link pad : ℕ)
    (u : Fin (R + 1)) (j : Fin r) :
    (programBits.map InputSlot.literal ++ tail programBits tailBits interior d link pad u j).length =
      2 * (programBits.length + t) + R * link + inner + pad := by
  simp [tail]
  omega

/-- Each of the `n` inputs is an actual slot, even if it is only fixed padding. -/
def slots (programBits : List Bool) (tailBits : Fin (R + 1) → Fin r → Fin t → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link : ℕ)
    (fit : 2 * (programBits.length + t) + R * link + inner ≤ n)
    (site : Fin (R + 1) × Fin r) : Fin n → InputSlot (Fin d) (Wire R r link Edge) :=
  let pad := n - (2 * (programBits.length + t) + R * link + inner)
  let raw : List (InputSlot (Fin d) (Wire R r link Edge)) := programBits.map InputSlot.literal ++ tail programBits tailBits interior d link pad site.1 site.2
  have hr : raw.length = n := (length_raw ..).trans (Nat.add_sub_of_le fit)
  fun j => raw.get (j.cast hr.symm)

end Diagonal.Layout

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamContractionLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open Diagonal Diagonal.Layout
open scoped BigOperators Classical

variable {R r t d link inner n : ℕ} {Edge : Type}

/-- A concrete input layout for all teams and processors of a diagonal contraction. -/
structure Wiring (R r t d link inner n : ℕ) (Edge : Type) where
  /-- Literal prefix of the common validator. -/
  program : List Bool
  /-- Pinned or otherwise fixed remainder of each processor's literal. -/
  literal : Fin (R+1) → Fin r → Fin t → Bool
  /-- Actual interior wire read at a processor position, or the constant-zero clamp. -/
  interior : Fin r → Fin inner → Option Edge
  /-- The physical fields all fit before zero padding to the common processor length. -/
  fits : 2*(program.length+t) + R*link + inner ≤ n

variable (G : Wiring R r t d link inner n Edge)

/-- The manuscript's physical slot at each input bit of a processor. -/
def Wiring.slot (site : Fin (R+1) × Fin r) : Fin n → InputSlot (Fin d) (Wire R r link Edge) :=
  Layout.slots G.program G.literal G.interior d link G.fits site

variable [Fintype Edge]

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamLocalClockPC
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClockPC

open VPVNP RAMTape BurstRAM TeamTapeHandoff

variable {w p k : ℕ}

/-- The machine reads the status, PC and an empty scratch stack. -/
inductive Port where
  | tag | pc | tmp
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

def clip (p n : ℕ) : Option (Fin p) :=
  if h : n < p then some ⟨n, h⟩ else none

def extend (b : Bool) : Option (Fin p) → Option (Fin p)
  | some i => clip p (2 * i.val + b.toNat)
  | none => none

end TeamLocalClockPC

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamOpcodeSelect
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamOpcodeSelect

open VPVNP BurstRAM RAMTape

variable {r k w a : ℕ}

/-- A word names a routine exactly when its unsigned value is in the fixed library. -/
def select (a n : ℕ) : Option (Fin a) := if h : n < a then some ⟨n,h⟩ else none

/-- The selected routine has exactly the register's unsigned index. -/
@[simp] theorem select_some_iff (a n : ℕ) (j : Fin a) : select a n = some j ↔ n = j.val := by
  by_cases h : n < a
  · simp [select,h,Fin.ext_iff]
  · have ne : n ≠ j.val := fun eq => h (eq ▸ j.isLt)
    simp [select,h,ne]

/-- Indices outside the fixed table always return the rejecting continuation. -/
@[simp] theorem select_none_iff (a n : ℕ) : select a n = none ↔ a ≤ n := by
  by_cases h : n < a <;> simp [select,h,not_le.mpr,not_lt.mp]

end TeamOpcodeSelect

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamOpcode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamOpcode

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM VPVNP.RAMTape

variable {v w p r k m : ℕ}

/-- Choose the base opcode or one of the two additional kinds of signed team instruction. -/
inductive Tag (p r m : ℕ) where
  | native
  | sign (negative : Bool) (next : Fin p)
  | call (routine : Fin m) (address length : Fin r) (next : Fin p)
  | callReg (routineID address length : Fin r) (next : Fin p)
  deriving DecidableEq

/-- One fixed table, whose literals can be installed at any runtime width. -/
structure Program (p r k m : ℕ) where
  /-- Finite register, arithmetic, conditional, and external probe table. -/
  base : Template p r k
  /-- Signed instructions and read-only private macro calls. -/
  tag : Fin p → Tag p r m

/-- Control and the finite register bank at an instruction boundary. -/
structure State (w p r : ℕ) where
  /-- Instruction counter. -/
  pc : Fin p
  /-- Words carried across instructions and handoffs. -/
  reg : Fin r → Word w

/-- Lift the registers into the existing physical arithmetic dispatcher, with no private log. -/
def State.logged (s : State w p r) : LogConfig w p r := ⟨s.pc, 0, s.reg, []⟩

/-- Register actions dispatched without involving hidden private memory or a return stack. -/
def permitted : Instr v p r k → Bool
  | .loadPrivate .. | .storePrivate .. | .returnState .. => false
  | _ => true

/-- Register requiring a nonzero operand for Euclidean division. -/
def divisor : Instr v p r k → Option (Fin r)
  | .binary .div _ _ y _ | .binary .mod _ _ y _ => some y
  | _ => none

/-- The admissibility check uses the original bank before a binary opcode can overwrite its
own divisor. -/
def enabled (i : Instr v p r k) (s : State w p r) : Bool :=
  permitted i && (divisor i).all fun y => decide (s.reg y ≠ 0)

/-- Translate a decoded ordinary action to the local/shared instructions of §7.2. -/
def nativeAction : CallAction w (LogConfig w p r) → TeamRAM.Instr w (State w p r)
  | .localStep s => .localStep ⟨s.pc, s.reg⟩ .plus
  | .branch f => .choose fun b => ⟨(f b).pc, (f b).reg⟩
  | .read a f => .load a fun v => ⟨(f v).pc, (f v).reg⟩
  | .write a v s => .store a v ⟨s.pc, s.reg⟩
  | .finish none => .accept
  | .finish (some _) | .reject => .reject

/-- The signed private macros have exactly the private word input and choice list in the
manuscript's local call semantics. -/
abbrev Macros (w m : ℕ) := Fin m → List (Word w) → List Bool → Option TeamRAM.Sign

/-- The decoded finite table operating on actual persistent register values. -/
def Program.fetch (P : Program p r k m) (pub : Fin k → Word w) (macros : Macros w m)
    (s : State w p r) : TeamRAM.Instr w (State w p r) :=
  match P.tag s.pc with
  | .native => let i := P.base.code s.pc
               if enabled i s then nativeAction ((i.resize w).runLogged pub s.logged) else .reject
  | .sign minus next => .localStep { s with pc := next } (if minus then .minus else .plus)
  | .call j a l next => .call (s.reg a) (s.reg l).val (macros j) {s with pc := next}
  | .callReg idReg a l next =>
    match TeamOpcodeSelect.select m (s.reg idReg).val with
    | some j => .call (s.reg a) (s.reg l).val (macros j) {s with pc := next}
    | none => .reject

end TeamOpcode

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchConstruction
section

namespace OAI
namespace Computability
namespace BorderVNP

universe u v

namespace Branch

open MvPolynomial

variable {E₀ : Type v} {K : Type u} [Field E₀] [Fintype E₀] [Field K] [IsAlgClosed K]
  [Algebra E₀ K] {I : Type*} [Fintype I] {h : ℕ}

/-- Advice data for the weighted slices and the affine deformation. -/
structure CurveAdvice (E : Type*) (h : ℕ) where
  /-- Index of the chosen standard projective chart. -/
  chart : Option (Fin h)
  /-- Parameter coordinates fixed during the first finite cut. -/
  pins : Finset (Fin (h+1))
  /-- Constants used in these coordinate hyperplanes. -/
  pinValue : Fin (h+1) → E
  /-- Scalars selecting the weighted slices. -/
  scalar : Fin h → E
  /-- Constant displacement yielding a generically nonsingular curve. -/
  target : Fin h → E

/-- The square branch system computed from the advice, before any specialization of t. -/
noncomputable def CurveAdvice.equations {E : Type*} [Field E] (advice : CurveAdvice E h)
    (Y : I → MvPolynomial (Fin h) E) (c : I → E) (e : I → ℕ) (B : ℕ) :
    Fin h → MvPolynomial (Option (Fin h)) E :=
  affineEquation Y advice.chart
    (fun i => graphSliceRow c advice.pins advice.pinValue e B (advice.scalar i)) advice.target

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueSignedBranch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Residue ResidueBox ResiduePins Residue.JetRing Branch Module MvPolynomial IsLocalRing
open scoped Classical BigOperators

variable {Pin Wire Proc β E K : Type*} [Fintype Wire] [Fintype Proc] [Fintype β]
  [Field E] [Fintype E] [Field K] [Algebra E K] [Algebra (Polynomial E) K]
  [IsScalarTower E (Polynomial E) K] [Algebra (FractionRing (Polynomial E)) K]
  [IsScalarTower (Polynomial E) (FractionRing (Polynomial E)) K]
  (V : ValuationSubring K) [IsDiscreteValuationRing V] (p : ℕ) [Fact p.Prime]
  [CharP V p] [CharP (ResidueField V) p] [Finite (ResidueField V)]
  [CharP E p] [Algebra (ZMod p) E] [Algebra (ZMod p) K]

/-- Prime-field scalar action used to read the finite residue field. -/
noncomputable local instance residueScalars : Algebra (ZMod p) (ResidueField V) := ZMod.algebra _ _

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueNumberedClosure
section

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

variable {V W K : Type*} [Field K]

noncomputable def pullIndex (e : V ≃ W) (d : ℕ) (i : DegreeMonomial W d) : DegreeMonomial V d :=
  ⟨i.val.mapDomain e.symm, (Finsupp.degree_mapDomain _ _).trans i.property⟩

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalReduction
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial Crossing BranchSpecialization

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]

/-- The common tuple of shortening and auxiliary table entries preserves every
integral relation. In particular it can specialize each cube identity at fixed widths. -/
def PreservesTables (G : PaidIdentity K D m) (aux : ι → K)
    {E : Type*} [Field E] (y : G.Entry ⊕ ι → E) : Prop :=
  ∀ f : MvPolynomial (G.Entry ⊕ ι) ℤ,
    eval₂Hom (Int.castRingHom K) (Sum.elim G.entry aux) f = 0 →
      eval₂Hom (Int.castRingHom E) y f = 0

/-- All degree coefficients of the signed family lie in the same numbered image closure.
The degree here is the positive length `k+1`. -/
def NumberedClosure (E : Type*) [Field E] (k s : ℕ)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) : Prop :=
  Int.castRingHom (AlgebraicClosure E) ∘ coeffVector (k+1) (rename ord (Pstar (k+1))) ∈
    imageClosure (polynomialImage (Branch.numberedTable (AlgebraicClosure E) (2*(k+1)) k s))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalCommonField
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing MvPolynomial

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type}

/-- The common prime, finite field and scalar entries chosen before any live
or substituted pin in the diagonal program. -/
structure CommonField (G : PaidIdentity K D m) (aux : ι → K) (q k s : ℕ)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) where
  /-- Characteristic of the finite computation. -/
  p : ℕ
  prime : p.Prime
  fixed : q = 0 ∨ p = q
  /-- Finite field containing the common scalar entries. -/
  E₀ : Type
  [field : Field E₀]
  [char_p : CharP E₀ p]
  [finite : Finite E₀]
  /-- Reduction of each fixed shortening and auxiliary table position. -/
  entry : G.Entry ⊕ ι → E₀
  preserves : PreservesTables G aux entry
  closure : NumberedClosure E₀ k s ord

attribute [instance] CommonField.field CommonField.char_p CommonField.finite

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryBasis
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryBasis

open ExactQuantumFactoring BooleanNetwork BitArithmetic BorderVNP.ResidueEntryField

variable {n r m D d w p : ℕ}

def addressMatch (addr : Fin r → Fin n) (i : Fin D) : BooleanNetwork n 1 :=
  ((select addr).pair (literal n r i.val)).comp (wordEq r)

/-- Scan all `D` possible binary indices and select the matching supplied output word.
Every bit is zero when the input index exceeds the last row. -/
def indexed (addr : Fin r → Fin n) (rows : Fin D → BooleanNetwork n m) : BooleanNetwork n m :=
  vector fun b => any (List.ofFn fun i =>
    (addressMatch addr i).band ((rows i).rewire fun _ => b))

/-- The lookup gate cost is polynomial in both table dimensions, the address width,
and the maximum gate count of a supplied row. -/
def lookupBudget (D m r s : ℕ) := m*(D*(97*r+s+26)+1)

/-- Lookup of an arbitrary advised bit table with the minimal binary address width. -/
def adviceLookup (tab : Fin D → Fin m → Bool) : BooleanNetwork (Nat.clog 2 D) m :=
  indexed id fun i => vector fun b => constant (tab i b)

variable {K : Type*} [Field K] [Fact p.Prime] [Algebra (ZMod p) K]

/-- Select a supplied basis element or its image in the interpolation extension. -/
noncomputable def basisLookup (w : ℕ) (B : Module.Basis (Fin d) (ZMod p) K) (u : Fin D → K) :
    BooleanNetwork (Nat.clog 2 D) (d*w) :=
  adviceLookup fun i => (fieldConst 0 w B (u i)).eval Fin.elim0

/-- Select the column's prime-field linear functional using its binary index. The input
is the column index followed by the interpolation-field element. -/
noncomputable def projectionLookup (r w : ℕ) (B : Module.Basis (Fin d) (ZMod p) K)
    (π : Fin D → K →ₗ[ZMod p] ZMod p) : BooleanNetwork (r+d*w) w :=
  indexed (Fin.castAdd (d*w)) fun i => (select (Fin.natAdd r)).comp (linearLimb B (π i))

end ResidueEntryBasis

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BinPacking.Computation.MachineHorner
section

namespace OAI

namespace BinPackingGames.Foundations.Complexity.MachineTransducerCopy

open Turing
open Reduction.MachineSubstitution (pushWord stepAux_pushWord)

variable {K Λ σ Q : Type} [DecidableEq K]

abbrev Alphabet (K : Type) (_ : K) := Bool
abbrev State (σ Q : Type) := (σ × Q) × Option Bool

def scanLoop (source scratch : K) (initial : Q)
    (emitterLabel : Q → Bool → Λ) (restoreLabel : Λ) :
    TM2.Stmt (Alphabet K) Λ (State σ Q) :=
  .pop source (fun state head => (state.1, head))
    (.branch (fun state => state.2.isSome)
      (.push scratch (fun state => state.2.getD false)
        (.goto fun state => emitterLabel state.1.2 (state.2.getD false)))
      (.load (fun state => ((state.1.1, initial), none)) (.goto fun _ => restoreLabel)))

def emitter (destination : K) (transition : Q → Bool → Q)
    (emit : Q → Bool → List Bool) (scanLabel : Λ) (control : Q) (symbol : Bool) :
    TM2.Stmt (Alphabet K) Λ (State σ Q) :=
  .load (fun state => ((state.1.1, transition control symbol), state.2))
    (pushWord destination (emit control symbol) (.goto fun _ => scanLabel))

end BinPackingGames.Foundations.Complexity.MachineTransducerCopy

namespace BinPackingGames.Foundations.Complexity.MachineUnaryMultiply

open Turing
open scoped BigOperators

inductive Label
  | copyDrain | copyFork | seed | guard | scan | emitFalse | emitTrue | restore | finish
  deriving DecidableEq

protected abbrev Label.enumList : List Label := [.copyDrain, .copyFork, .seed, .guard, .scan,
  .emitFalse, .emitTrue, .restore, .finish]

protected theorem Label.enumList_nodup : Label.enumList.Nodup := by decide

instance : Fintype Label where
  elems := ⟨Label.enumList, Label.enumList_nodup⟩
  complete x := by cases x <;> decide

variable {K Λ σ : Type} [DecidableEq K]

abbrev Alphabet (_ : K) := Bool
abbrev State (σ : Type) := (σ × Unit) × Option Bool

def transition (_ : Unit) (_ : Bool) : Unit := ()
def payload (_ : Unit) (bit : Bool) : List Bool := if bit then [true] else []

def emitterLabel (labels : Label → Λ) (_ : Unit) (bit : Bool) : Λ :=
  if bit then labels .emitTrue else labels .emitFalse

def statement (slots : Fin 5 ↪ K) (labels : Label → Λ) (exit : Option Λ) :
    Label → TM2.Stmt (Alphabet (K := K)) Λ (State σ)
  | .copyDrain => Reduction.MachineTransfer.loopAt (slots 1) (slots 4) id false
      (labels .copyDrain) (some (labels .copyFork))
  | .copyFork => MachineCopy.forkLoop (slots 4) (slots 1) (slots 3) false
      (labels .copyFork) (some (labels .seed))
  | .seed => .push (slots 2) (fun _ => false) (.goto fun _ => labels .guard)
  | .guard => MachineUnaryCounter.guard (slots 3) (labels .scan) (labels .finish)
  | .scan => MachineTransducerCopy.scanLoop (slots 0) (slots 4) ()
      (emitterLabel labels) (labels .restore)
  | .emitFalse => MachineTransducerCopy.emitter (slots 2) transition payload (labels .scan) () false
  | .emitTrue => MachineTransducerCopy.emitter (slots 2) transition payload (labels .scan) () true
  | .restore => Reduction.MachineTransfer.loopAt (slots 4) (slots 0) id false
      (labels .restore) (some (labels .guard))
  | .finish => .pop (slots 3) (fun state _ => (state.1, none))
      (Reduction.MachineTransfer.exitAt (slots 2) exit)

def resultTapes (slots : Fin 5 ↪ K) (base : K → List Bool) (product : ℕ) : K → List Bool :=
  Function.update base (slots 2) (encodeWord product ++ base (slots 2))

@[simp] theorem resultTapes_output (slots : Fin 5 ↪ K) (base : K → List Bool) (p : ℕ) :
    resultTapes slots base p (slots 2) = encodeWord p ++ base (slots 2) := by
  simp [resultTapes]

end BinPackingGames.Foundations.Complexity.MachineUnaryMultiply

namespace BinPackingGames.Foundations.Complexity.MachineRadixStep

open Turing

variable {K Λ σ : Type}

def multiplySlots (slots : Fin 6 ↪ K) : Fin 5 ↪ K :=
  (Fin.succAboveEmb (2 : Fin 6)).trans slots

@[simp] theorem multiplySlots_zero (slots : Fin 6 ↪ K) : multiplySlots slots 0 = slots 0 := rfl
@[simp] theorem multiplySlots_one (slots : Fin 6 ↪ K) : multiplySlots slots 1 = slots 1 := rfl
@[simp] theorem multiplySlots_two (slots : Fin 6 ↪ K) : multiplySlots slots 2 = slots 3 := rfl
@[simp] theorem multiplySlots_three (slots : Fin 6 ↪ K) : multiplySlots slots 3 = slots 4 := rfl
@[simp] theorem multiplySlots_four (slots : Fin 6 ↪ K) : multiplySlots slots 4 = slots 5 := rfl

variable [DecidableEq K]

def resultTapes (slots : Fin 6 ↪ K) (base : K → List Bool) (value : ℕ) : K → List Bool :=
  Function.update base (slots 3) (encodeWord value ++ base (slots 3))

@[simp] theorem resultTapes_output (slots : Fin 6 ↪ K) (base : K → List Bool) (value : ℕ) :
    resultTapes slots base value (slots 3) = encodeWord value ++ base (slots 3) := by
  simp [resultTapes]

end BinPackingGames.Foundations.Complexity.MachineRadixStep

namespace BinPackingGames.Foundations.Complexity.MachineHorner

open Turing

variable {K Λ σ : Type} {width : Nat}

abbrev Layout (width : Nat) := Fin 6 ⊕ Fin width

def parity : Nat → Bool
  | 0 => false
  | n + 1 => !(parity n)

def accumulator (flip : Bool) : Fin 6 := if flip then 2 else 1

@[simp] theorem accumulator_ne (flip : Bool) : accumulator flip ≠ accumulator (!flip) := by
  cases flip <;> decide

def radixLayout (flip : Bool) (i : Fin width) : Fin 6 ↪ Layout width where
  toFun
    | 0 => .inl 0
    | 1 => .inl (accumulator flip)
    | 2 => .inr i
    | 3 => .inl (accumulator (!flip))
    | 4 => .inl 4
    | 5 => .inl 5
  inj' := by
    intro a b h
    cases flip <;> fin_cases a <;> fin_cases b <;> simp [accumulator] at h ⊢

def radixSlots (slots : Layout width ↪ K) (i : Fin width) : Fin 6 ↪ K :=
  (radixLayout (parity i.val) i).trans slots

@[simp] theorem radixSlots_base (slots : Layout width ↪ K) (i : Fin width) :
    radixSlots slots i 0 = slots (.inl 0) := rfl
@[simp] theorem radixSlots_acc (slots : Layout width ↪ K) (i : Fin width) :
    radixSlots slots i 1 = slots (.inl (accumulator (parity i.val))) := rfl
@[simp] theorem radixSlots_digit (slots : Layout width ↪ K) (i : Fin width) :
    radixSlots slots i 2 = slots (.inr i) := rfl
@[simp] theorem radixSlots_out (slots : Layout width ↪ K) (i : Fin width) :
    radixSlots slots i 3 = slots (.inl (accumulator (parity (i.val + 1)))) := rfl
@[simp] theorem radixSlots_counter (slots : Layout width ↪ K) (i : Fin width) :
    radixSlots slots i 4 = slots (.inl 4) := rfl
@[simp] theorem radixSlots_scratch (slots : Layout width ↪ K) (i : Fin width) :
    radixSlots slots i 5 = slots (.inl 5) := rfl

variable [DecidableEq K]

def resultTapes (slots : Layout width ↪ K) (base : K → List Bool) (acc : Nat) : K → List Bool :=
  Function.update base (slots (.inl 3)) (encodeWord acc ++ base (slots (.inl 3)))

def perDigitBound (width magnitude : Nat) : Nat :=
  3 * magnitude * (magnitude + 1) ^ width + 9 * (magnitude + 1) ^ width + 3 * magnitude + 14

noncomputable def timePolynomial (width : Nat) : Polynomial Nat :=
  Polynomial.C width *
    (3 * Polynomial.X * (Polynomial.X + 1) ^ width +
      9 * (Polynomial.X + 1) ^ width + 3 * Polynomial.X + 14) +
    2 * (Polynomial.X + 1) ^ width + 5

omit [DecidableEq K] in
@[simp] theorem timePolynomial_eval (width magnitude : Nat) :
    (timePolynomial width).eval magnitude =
      width * perDigitBound width magnitude + 2 * (magnitude + 1) ^ width + 5 := by
  simp [timePolynomial, perDigitBound]

open scoped BigOperators

@[simp] theorem resultTapes_output (slots : Layout width ↪ K) (base : K → List Bool) (acc : Nat) :
    resultTapes slots base acc (slots (.inl 3)) = encodeWord acc ++ base (slots (.inl 3)) := by
  simp [resultTapes]

end BinPackingGames.Foundations.Complexity.MachineHorner

end OAI

end

-- OAI.Computability.BinPacking.CookLevin.CircuitEncodingBridge
section

namespace OAI

namespace BinPackingGames.Foundations.Complexity.CookLevin.CircuitProducerModel

open Turing
open BinPackingGames.Foundations.Hastad
open BinPackingGames.Reduction

def gateTemplate (tag : Fin 5) (position : Fin 9) : Fin 3 × Bool :=
  match tag.val with
  | 0 => (0, false)
  | 1 => (0, true)
  | 2 => [(0, true), (1, true), (1, true),
      (0, false), (1, false), (1, false),
      (0, true), (1, true), (1, true)].get position
  | 3 => [(0, false), (1, true), (1, true),
      (0, false), (2, true), (2, true),
      (0, true), (1, false), (2, false)].get position
  | _ => [(0, true), (1, false), (1, false),
      (0, true), (2, false), (2, false),
      (0, false), (1, true), (2, true)].get position

structure Record where
  tag : Fin 5
  output : Nat
  first : Nat
  second : Nat
  deriving DecidableEq

def Record.slot (r : Record) (j : Fin 3) : Nat :=
  match j.val with
  | 0 => r.output
  | 1 => r.first
  | _ => r.second

def Record.words (r : Record) : List Nat :=
  [r.tag.val, r.output, r.first, r.second]

def Record.bits (r : Record) : List Bool := encodeWords r.words

def outputWords (selected : Nat) : List Nat :=
  [selected, 1, selected, 1, selected, 1]

inductive Tape where
  | input | header | counter | selected | field (slot : Fin 4)
  | scratch | reversed | output
  deriving DecidableEq, Fintype

inductive Context where
  | header (slot : Fin 2)
  | gate (tag : Fin 5) (position : Fin 9)
  | output (position : Fin 3)
  deriving DecidableEq, Fintype

abbrev State := (Unit × Context) × Option Bool
abbrev Alphabet (_ : Tape) := Bool

inductive Label where
  | headerStart (slot : Fin 3)
  | headerLoop (slot : Fin 3)
  | setup (context : Context)
  | scan (context : Context)
  | emit (context control : Context) (symbol : Bool)
  | restore (context : Context)
  | clearHeader | guard
  | fieldStart (slot : Fin 4)
  | fieldLoop (slot : Fin 4)
  | decodeTag
  | cleanup (slot : Fin 4)
  | finalCounter | clearSelected | finalReverse
  deriving DecidableEq, Fintype

def defaultControl : Context := .header 0
def initialState : State := (((), defaultControl), none)

def headerTape (slot : Fin 3) : Tape :=
  match slot.val with
  | 0 => .header
  | 1 => .counter
  | _ => .selected

def headerNext (slot : Fin 3) : Option Label :=
  if h : slot.val + 1 < 3 then some (.headerStart ⟨slot.val + 1, h⟩)
  else some (.setup (.header 0))

def contextSource : Context → Tape
  | .header j => if j.val = 0 then .header else .counter
  | .gate tag j => .field ⟨(gateTemplate tag j).1.val + 1, by
      have := (gateTemplate tag j).1.isLt
      omega⟩
  | .output _ => .selected

def affineEmit (scale offset : Nat) : Bool → List Bool
  | true => List.replicate scale true
  | false => encodeWord offset

def literalEmit (positive : Bool) : Bool → List Bool
  | true => [true]
  | false => [false] ++ encodeWord (if positive then 1 else 0)

def emission : Context → Bool → List Bool
  | .header j => if j.val = 0 then affineEmit 1 0 else affineEmit 3 1
  | .gate tag j => literalEmit (gateTemplate tag j).2
  | .output _ => literalEmit true

def contextNext : Context → Option Label
  | .header j => if j.val = 0 then some (.setup (.header 1)) else some .clearHeader
  | .gate tag j => if h : j.val + 1 < 9 then
      some (.setup (.gate tag ⟨j.val + 1, h⟩)) else some (.cleanup 0)
  | .output j => if h : j.val + 1 < 3 then
      some (.setup (.output ⟨j.val + 1, h⟩)) else some .finalCounter

def cleanupNext (j : Fin 4) : Label :=
  if h : j.val + 1 < 4 then .cleanup ⟨j.val + 1, h⟩ else .guard

def drain (tape : Tape) (again next : Label) : TM2.Stmt Alphabet Label State :=
  .pop tape (fun state head => (state.1, head))
    (.branch (fun state => state.2.isSome)
      (.goto fun _ => again)
      (.load (fun state => (state.1, none)) (.goto fun _ => next)))

def resetGoto (next : Label) : TM2.Stmt Alphabet Label State :=
  .load (fun _ => initialState) (.goto fun _ => next)

def tagDecoder : Nat → Fin 5 → TM2.Stmt Alphabet Label State
  | 0, tag => .pop (.field 0) (fun state head => (state.1, head))
      (.branch (fun state => state.2.getD false) .halt
        (resetGoto (.setup (.gate tag 0))))
  | fuel + 1, tag => .pop (.field 0) (fun state head => (state.1, head))
      (.branch (fun state => state.2.getD false)
        (tagDecoder fuel ⟨min (tag.val + 1) 4, by omega⟩)
        (resetGoto (.setup (.gate tag 0))))

def program : Label → TM2.Stmt Alphabet Label State
  | .headerStart j => SourceMachine.fieldStart (headerTape j) (.headerLoop j)
  | .headerLoop j => SourceMachine.fieldLoop .input (headerTape j) (.headerLoop j)
      (headerNext j)
  | .setup c => .load (fun _ => (((), c), none)) (.goto fun _ => .scan c)
  | .scan c => MachineTransducerCopy.scanLoop (contextSource c) .scratch
      defaultControl (fun q b => .emit c q b) (.restore c)
  | .emit c q b => MachineTransducerCopy.emitter .reversed (fun q _ => q)
      emission (.scan c) q b
  | .restore c => MachineTransfer.loopAt .scratch (contextSource c) id false
      (.restore c) (contextNext c)
  | .clearHeader => drain .header .clearHeader .guard
  | .guard => MachineUnaryCounter.guard .counter (.fieldStart 0) (.setup (.output 0))
  | .fieldStart j => SourceMachine.fieldStart (.field j) (.fieldLoop j)
  | .fieldLoop j => SourceMachine.fieldLoop .input (.field j) (.fieldLoop j)
      (SourceMachine.fieldNext Label.fieldStart (some .decodeTag) j)
  | .decodeTag => tagDecoder 4 0
  | .cleanup j => drain (.field j) (.cleanup j) (cleanupNext j)
  | .finalCounter => .pop .counter (fun state _ => (state.1, none))
      (.goto fun _ => .clearSelected)
  | .clearSelected => drain .selected .clearSelected .finalReverse
  | .finalReverse => MachineTransfer.loopAt .reversed .output id false .finalReverse none

end BinPackingGames.Foundations.Complexity.CookLevin.CircuitProducerModel

namespace BinPackingGames.Foundations.Complexity.CookLevin

open CircuitProducerModel

def gateRecord (output : Nat) : Gate → Record
  | .const false => ⟨0, output, 0, 0⟩
  | .const true => ⟨1, output, 0, 0⟩
  | .not a => ⟨2, output, a, 0⟩
  | .and a b => ⟨3, output, a, b⟩
  | .or a b => ⟨4, output, a, b⟩

def gateRecords (start : Nat) : List Gate → List Record
  | [] => []
  | g :: gs => gateRecord start g :: gateRecords (start + 1) gs

def Circuit.records (C : Circuit) : List Record := gateRecords C.inputs C.gates

def recordsWords (rs : List Record) : List Nat := rs.flatMap Record.words
def recordsBits (rs : List Record) : List Bool := encodeWords (recordsWords rs)

def circuitWords (C : Circuit) : List Nat :=
  [C.wires, C.gates.length, C.output.val] ++ recordsWords C.records

@[simp] theorem gateRecords_length (start : Nat) (gs : List Gate) :
    (gateRecords start gs).length = gs.length := by
  induction gs generalizing start with
  | nil => rfl
  | cons g gs ih => simp [gateRecords, ih]

@[simp] theorem Circuit.records_length (C : Circuit) : C.records.length = C.gates.length :=
  gateRecords_length C.inputs C.gates

@[simp] theorem recordsWords_cons (r : Record) (rs : List Record) :
    recordsWords (r :: rs) = r.words ++ recordsWords rs := rfl

@[simp] theorem recordsBits_cons (r : Record) (rs : List Record) :
    recordsBits (r :: rs) = r.bits ++ recordsBits rs := by
  simp [recordsBits, Record.bits]

@[simp] theorem recordsWords_length (rs : List Record) :
    (recordsWords rs).length = 4 * rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      rw [recordsWords_cons, List.length_append, ih]
      simp only [Record.words, List.length_cons, List.length_nil]
      omega

@[simp] theorem circuitWords_length (C : Circuit) :
    (circuitWords C).length = 3 + 4 * C.gates.length := by
  simp [circuitWords]
  omega

def gateFromFields (tag first second : Nat) : Gate :=
  match tag with
  | 0 => .const false
  | 1 => .const true
  | 2 => .not first
  | 3 => .and first second
  | _ => .or first second

def decodeGateWords : List Nat → List Gate
  | tag :: _ :: first :: second :: rest =>
      gateFromFields tag first second :: decodeGateWords rest
  | _ => []

theorem decodeGateWords_gateRecord (output : Nat) (g : Gate) (rest : List Nat) :
    decodeGateWords ((gateRecord output g).words ++ rest) =
      g :: decodeGateWords rest := by
  cases g with
  | const b => cases b <;> rfl
  | not a => rfl
  | and a b => rfl
  | or a b => rfl

@[simp] theorem decodeGateWords_gateRecords (start : Nat) (gs : List Gate) :
    decodeGateWords (recordsWords (gateRecords start gs)) = gs := by
  induction gs generalizing start with
  | nil => rfl
  | cons g gs ih =>
      rw [gateRecords, recordsWords_cons, decodeGateWords_gateRecord, ih]

end BinPackingGames.Foundations.Complexity.CookLevin

namespace BinPackingGames.Foundations.Complexity.CookLevin.CircuitEmission

open Turing
open BinPackingGames.Reduction
open CircuitProducerModel

theorem contextSource_ne_reversed (context : Context) :
    contextSource context ≠ Tape.reversed := by
  cases context with
  | header slot => simp only [contextSource]; split <;> simp
  | gate tag position => simp [contextSource]
  | output position => simp [contextSource]

def contextOutput (context : Context) (base : Tape → List Bool) : List Bool :=
  MachineTransducer.output (fun control _ => control) emission
    context (base (contextSource context))

def contextSteps (context : Context) (base : Tape → List Bool) : Nat :=
  3 * (base (contextSource context)).length + 3

def contextTapes (context : Context) (base : Tape → List Bool) : Tape → List Bool :=
  Function.update base .reversed ((contextOutput context base).reverse ++ base .reversed)

@[simp] theorem contextTapes_other (context : Context) (base : Tape → List Bool)
    (tape : Tape) (different : tape ≠ .reversed) :
    contextTapes context base tape = base tape := by
  simp [contextTapes, different]

@[simp] theorem contextTapes_source (context other : Context) (base : Tape → List Bool) :
    contextTapes context base (contextSource other) = base (contextSource other) :=
  contextTapes_other context base _ (contextSource_ne_reversed other)

@[simp] theorem contextTapes_scratch (context : Context) (base : Tape → List Bool) :
    contextTapes context base .scratch = base .scratch :=
  contextTapes_other context base _ (by decide)

@[simp] theorem contextOutput_update (context : Context) (base : Tape → List Bool)
    (out : List Bool) :
    contextOutput context (Function.update base .reversed out) = contextOutput context base := by
  simp [contextOutput, contextSource_ne_reversed]

@[simp] theorem contextSteps_update (context : Context) (base : Tape → List Bool)
    (out : List Bool) :
    contextSteps context (Function.update base .reversed out) = contextSteps context base := by
  simp [contextSteps, contextSource_ne_reversed]

def contextListOutput (contexts : List Context) (base : Tape → List Bool) : List Bool :=
  contexts.flatMap (fun context => contextOutput context base)

def contextListSteps (contexts : List Context) (base : Tape → List Bool) : Nat :=
  (contexts.map (fun context => contextSteps context base)).sum

@[simp] theorem contextListOutput_update (contexts : List Context) (base : Tape → List Bool)
    (out : List Bool) :
    contextListOutput contexts (Function.update base .reversed out) = contextListOutput contexts base := by
  simp [contextListOutput]

@[simp] theorem contextListSteps_update (contexts : List Context) (base : Tape → List Bool)
    (out : List Bool) :
    contextListSteps contexts (Function.update base .reversed out) = contextListSteps contexts base := by
  simp [contextListSteps]

end BinPackingGames.Foundations.Complexity.CookLevin.CircuitEmission

namespace BinPackingGames.Foundations.Complexity.CookLevin.PostfixModel

inductive Token where
  | const (value : Bool)
  | not | and | or
  | input (wire : Nat)
  deriving DecidableEq

namespace Token

end Token

end BinPackingGames.Foundations.Complexity.CookLevin.PostfixModel

namespace BinPackingGames.Foundations.Complexity.CookLevin

open Target CircuitProducerModel

@[simp] theorem unitClause_words {n : Nat} (output : Fin n) :
    clauseWords (unitClause output true) = outputWords output.val := rfl

end BinPackingGames.Foundations.Complexity.CookLevin

end OAI

end

-- OAI.Computability.BorderVNP.RoutingISA
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Register bank shared by all fragments of the packed evaluator. -/
abbrev Reg := Fin 64

/-- Fixed public operand indices. Runtime arrays reside in addressed memory. -/
abbrev Arg := Fin 32

/-- Fixed entry points for read-only private routines. -/
abbrev Macro := Fin 8

/-- Structured assembly on the ordinary signed team opcodes. No statement
takes a function of the runtime word bank or shared memory as its operand. -/
inductive Code where
  | nop
  | constant (dst : Reg) (value : Word 8)
  | publicWord (dst : Reg) (arg : Arg)
  | copy (dst src : Reg)
  | binary (op : BinaryOp) (dst x y : Reg)
  | load (dst addr : Reg)
  | store (addr src : Reg)
  | sign (negative : Bool)
  | call (routine : Macro) (addr len : Reg)
  | reject
  | accept
  | seq (first second : Code)
  | ifEq (x y : Reg) (yes no : Code)
  | ifLt (x y : Reg) (yes no : Code)
  | choose (yes no : Code)
  | whileLt (x y : Reg) (body : Code)

/-- A straight-line or branching block whose statements share the same bank. -/
def Code.block : List Code → Code
  | [] => .nop
  | [x] => x
  | x :: y :: tail => .seq x (.block (y :: tail))

/-- The number of fixed opcode slots before the fragment's continuation. -/
def Code.slots : Code → ℕ
  | .seq a b => a.slots + b.slots
  | .ifEq _ _ a b | .ifLt _ _ a b | .choose a b => 1 + a.slots + b.slots
  | .whileLt _ _ a => 1 + a.slots
  | _ => 1

/-- Every statement, including the empty block, has an actual entry slot. -/
theorem Code.slots_pos (c : Code) : 0 < c.slots := by
  induction c <;> simp only [slots] <;> omega

/-- The ordinary opcode and its optional signed/private extension at one PC. -/
abbrev Line (p : ℕ) := Instr 8 p 64 32 × TeamOpcode.Tag p 64 8

/-- Resolve structured labels relative to the start of a fragment and emit one
actual instruction. A sequence exits its first part directly into its second. -/
def Code.emit {p : ℕ} (label : ℕ → Fin p) (pc start finish : ℕ) : Code → Line p
  | .nop => (.jumpEq 0 0 (label finish) (label finish), .native)
  | .constant d v => (.constant d v (label finish), .native)
  | .publicWord d i => (.publicWord d i (label finish), .native)
  | .copy d s => (.copy d s (label finish), .native)
  | .binary op d x y => (.binary op d x y (label finish), .native)
  | .load d a => (.readExternal d a (label finish), .native)
  | .store a s => (.writeExternal a s (label finish), .native)
  | .sign b => (.reject, .sign b (label finish))
  | .call j a l => (.reject, .call j a l (label finish))
  | .reject => (.reject, .native)
  | .accept => (.accept, .native)
  | .seq a b =>
    if pc < start + a.slots then a.emit label pc start (start + a.slots)
    else b.emit label pc (start + a.slots) finish
  | .ifEq x y a b =>
    if pc = start then (.jumpEq x y (label (start+1)) (label (start+1+a.slots)), .native)
    else if pc < start + 1 + a.slots then a.emit label pc (start+1) finish
    else b.emit label pc (start+1+a.slots) finish
  | .ifLt x y a b =>
    if pc = start then (.jumpLt x y (label (start+1)) (label (start+1+a.slots)), .native)
    else if pc < start + 1 + a.slots then a.emit label pc (start+1) finish
    else b.emit label pc (start+1+a.slots) finish
  | .choose a b =>
    if pc = start then (.choose (label (start+1)) (label (start+1+a.slots)), .native)
    else if pc < start + 1 + a.slots then a.emit label pc (start+1) finish
    else b.emit label pc (start+1+a.slots) finish
  | .whileLt x y body =>
    if pc = start then (.jumpLt x y (label (start+1)) (label finish), .native)
    else body.emit label pc (start+1) start

/-- The final program counter accepts normal fall-through from the complete table. -/
def Code.row (c : Code) (pc : Fin (c.slots + 1)) : Line (c.slots + 1) :=
  if pc.val < c.slots then c.emit (fun j ↦ ⟨min j c.slots, by omega⟩) pc.val 0 c.slots
  else (.accept, .native)

/-- Compile the length-independent control graph to the same table the signed
physical processor dispatcher fetches. -/
def Code.program (c : Code) : TeamOpcode.Program (c.slots + 1) 64 32 8 where
  base := { literalWidth := 8, entry := 0, code := fun pc ↦ (c.row pc).1 }
  tag := fun pc ↦ (c.row pc).2

/-- The final fall-through instruction of the emitted table really accepts. -/
theorem Code.fetch_finish (c : Code) {w : ℕ} (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (regs : Reg → Word w) :
    c.program.fetch pub macros ⟨Fin.last c.slots, regs⟩ = .accept := by
  simp [program, row, TeamOpcode.Program.fetch, TeamOpcode.enabled, TeamOpcode.permitted,
    TeamOpcode.divisor, Instr.resize, Instr.runLogged, Instr.run, CallAction.mapState, TeamOpcode.nativeAction]

/-- Read a frame word at `public[0]+field` using an address and constant scratch
register. The frame is shared addressed memory, so dynamically computed values
come from actual earlier stores. -/
def readFrame (dst address scratch : Reg) (field : Word 8) : Code :=
  .block [.publicWord address 0, .constant scratch field, .binary .add address address scratch,
    .load dst address]

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISARuns
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Contents of all 64 word registers. -/
abbrev Bank (w : ℕ) := Reg → Word w

/-- Ordinary no-probe instruction event. -/
def tick (w : ℕ) : TeamRAM.Event w := ⟨.ordinary none, [], [], .plus⟩

/-- One binary guess, retaining its identity in the trace. -/
def choiceTick (w : ℕ) (b : Bool) : TeamRAM.Event w := ⟨.ordinary none, [], [b], .plus⟩

/-- Single instruction with a fall-through destination. -/
def Code.isAtom : Code → Bool
  | .nop | .constant .. | .publicWord .. | .copy .. | .binary .. | .load .. | .store .. |
    .sign .. | .call .. => true
  | _ => false

/-- Data and signed contribution of one primitive statement, ignoring just its
fixed successor PC. Division and remainder reject on a zero divisor. -/
def Code.atom {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) :
    Code → TeamRAM.Instr w (Bank w)
  | .nop => .localStep s .plus
  | .constant d v => .localStep (Function.update s d (Fin.ofNat _ v.val)) .plus
  | .publicWord d i => .localStep (Function.update s d (pub i)) .plus
  | .copy d x => .localStep (Function.update s d (s x)) .plus
  | .binary op d x y =>
    if (op = .div ∨ op = .mod) ∧ s y = 0 then .reject
    else .localStep (Function.update s d (op.eval (s x) (s y))) .plus
  | .load d a => .load (s a) (Function.update s d)
  | .store a v => .store (s a) (s v) s
  | .sign b => .localStep s (if b then .minus else .plus)
  | .call j a l => .call (s a) (s l).val (macros j) s
  | .accept => .accept
  | _ => .reject

/-- Normal return of one fixed assembly fragment. Early rejection or acceptance
does not return to the fragment's continuation. -/
inductive Runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) :
    Code → Bank w → Memory w → List (TeamRAM.Event w) → Bank w → Memory w → Prop where
  | atom {c s m a s' sign bits} (hc : c.isAtom = true)
      (ha : (c.atom pub macros s).action = some a)
      (hs : (c.atom pub macros s).advance bits (TeamRAM.previous m a) = some (s', sign)) :
      Runs pub macros c s m [⟨a, TeamRAM.previous m a, bits, sign⟩] s' (TeamRAM.afterAction m a)
  | seq {a b s m es s' m' fs s'' m''} (first : Runs pub macros a s m es s' m')
      (second : Runs pub macros b s' m' fs s'' m'') :
      Runs pub macros (.seq a b) s m (es ++ fs) s'' m''
  | ifEq {x y a b s m es s' m'} (h : Runs pub macros (if s x = s y then a else b) s m es s' m') :
      Runs pub macros (.ifEq x y a b) s m (tick w :: es) s' m'
  | ifLt {x y a b s m es s' m'} (h : Runs pub macros (if s x < s y then a else b) s m es s' m') :
      Runs pub macros (.ifLt x y a b) s m (tick w :: es) s' m'
  | choose {a b s m es s' m'} (bit : Bool)
      (h : Runs pub macros (if bit then a else b) s m es s' m') :
      Runs pub macros (.choose a b) s m (choiceTick w bit :: es) s' m'
  | whileDone {x y body s m} (h : ¬ s x < s y) :
      Runs pub macros (.whileLt x y body) s m [tick w] s m
  | whileStep {x y body s m es s' m' fs s'' m''} (guard : s x < s y)
      (step : Runs pub macros body s m es s' m')
      (loop : Runs pub macros (.whileLt x y body) s' m' fs s'' m'') :
      Runs pub macros (.whileLt x y body) s m (tick w :: (es ++ fs)) s'' m''

/-- Native execution up to a control-flow join, retaining the final registers
and actual memory. -/
inductive NativePrefix {w : ℕ} {S : Type*} (P : S → TeamRAM.Instr w S) :
    S → Memory w → List (TeamRAM.Event w) → S → Memory w → Prop where
  | nil (s m) : NativePrefix P s m [] s m
  | cons {s m a bits next sign rest z mz}
      (ha : (P s).action = some a)
      (hs : (P s).advance bits (TeamRAM.previous m a) = some (next, sign))
      (tail : NativePrefix P next (TeamRAM.afterAction m a) rest z mz) :
      NativePrefix P s m (⟨a, TeamRAM.previous m a, bits, sign⟩ :: rest) z mz

/-- Sequencing two fetched native paths preserves all the events and states. -/
theorem NativePrefix.append {w : ℕ} {S : Type*} {P : S → TeamRAM.Instr w S} {s m es t mt fs z mz}
    (first : NativePrefix P s m es t mt) (second : NativePrefix P t mt fs z mz) :
    NativePrefix P s m (es ++ fs) z mz := by
  induction first with
  | nil => exact second
  | cons ha hs _ ih => exact .cons ha hs (ih second)

/-- Closing a native prefix at an actual accepting halt gives the exact
shared-memory execute result on the recorded binary choices. -/
theorem NativePrefix.execute {w : ℕ} {S : Type*} {P : S → TeamRAM.Instr w S} {s m es t mt}
    (h : NativePrefix P s m es t mt) (halt : P t = .accept) :
    TeamRAM.execute P s m (es.map TeamRAM.Event.choices) = some es := by
  induction h with
  | nil => simp [TeamRAM.execute, halt]
  | cons ha hs _ ih => simp [TeamRAM.execute, ha, hs, ih halt]

/-- Execute a fixed single instruction which takes an ordinary local tick. -/
theorem Runs.localStep {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s s' : Bank w} (m : Memory w) (hc : c.isAtom = true)
    (h : c.atom pub macros s = .localStep s' .plus) :
    Runs pub macros c s m [tick w] s' m :=
  .atom hc (by rw [h]; rfl) (by rw [h]; rfl)

/-- Load from the actual word address and record its previous contents. -/
theorem Runs.load {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (d a : Reg) (s : Bank w) (m : Memory w) :
    Runs pub macros (.load d a) s m [⟨.ordinary (some ((s a).val, none)), [m (s a).val], [], .plus⟩]
      (Function.update s d (m (s a).val)) m :=
  .atom rfl rfl rfl

/-- Store a shared word, preserving its true prior value in the chronological record. -/
theorem Runs.store {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (a v : Reg) (s : Bank w) (m : Memory w) :
    Runs pub macros (.store a v) s m
      [⟨.ordinary (some ((s a).val, some (s v))), [m (s a).val], [], .plus⟩]
      s (Function.update m (s a).val (s v)) :=
  .atom rfl rfl rfl

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISALink
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w p : ℕ}

/-- Interpret one fixed ordinary/signed opcode row at the current machine state. -/
def fetchLine (row : Line p) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : TeamOpcode.State w p 64) : TeamRAM.Instr w (TeamOpcode.State w p 64) :=
  match row.2 with
  | .native => if TeamOpcode.enabled row.1 s then
      TeamOpcode.nativeAction ((row.1.resize w).runLogged pub s.logged) else .reject
  | .sign b next => .localStep {s with pc := next} (if b then .minus else .plus)
  | .call j a l next => .call (s.reg a) (s.reg l).val (macros j) {s with pc := next}
  | .callReg idReg a l next =>
    match TeamOpcodeSelect.select 8 (s.reg idReg).val with
    | some j => .call (s.reg a) (s.reg l).val (macros j) {s with pc := next}
    | none => .reject

/-- Interpret an indexed table without changing the runtime instruction semantics. -/
def fetch (rows : Fin p → Line p) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : TeamOpcode.State w p 64) : TeamRAM.Instr w (TeamOpcode.State w p 64) :=
  fetchLine (rows s.pc) pub macros s

/-- Fetch of the assembled table uses the standard signed team dispatcher. -/
theorem fetch_row (c : Code) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : TeamOpcode.State w (c.slots+1) 64) :
    fetch c.row pub macros s = c.program.fetch pub macros s := by
  cases h : (c.row s.pc).2 <;> simp [fetch, fetchLine, Code.program, TeamOpcode.Program.fetch, h]
  all_goals first | rfl | (split <;> rename_i he <;> simp [he])

/-- Install a fixed continuation on every successful transition of a primitive
statement. No chronological memory event or private choice changes. -/
def resume (pc : Fin p) : TeamRAM.Instr w (Bank w) → TeamRAM.Instr w (TeamOpcode.State w p 64)
  | .accept => .accept
  | .reject => .reject
  | .localStep next b => .localStep ⟨pc, next⟩ b
  | .choose f => .choose fun b ↦ ⟨pc, f b⟩
  | .load a f => .load a fun v ↦ ⟨pc, f v⟩
  | .store a v s => .store a v ⟨pc, s⟩
  | .call a q run s => .call a q run ⟨pc, s⟩

/-- Installing the next PC preserves the requested memory operation. -/
theorem resume_action (pc : Fin p) (i : TeamRAM.Instr w (Bank w)) :
    (resume pc i).action = i.action := by cases i <;> rfl

/-- A resumed opcode carries exactly the same new bank and path sign. -/
theorem resume_advance (pc : Fin p) (i : TeamRAM.Instr w (Bank w))
    (bits : List Bool) (vs : List (Word w)) :
    (resume pc i).advance bits vs = (i.advance bits vs).map fun (s,b) ↦ (⟨pc,s⟩,b) := by
  cases i <;> cases bits <;> cases vs <;>
    simp [resume, TeamRAM.Instr.advance]
  all_goals first | rename_i tail; cases tail <;> rfl | split <;> simp_all [Function.comp_def]

/-- Fetching a primitive row gives its word operation with the linked continuation. -/
theorem fetch_atom (label : ℕ → Fin p) (pc start finish : ℕ) (c : Code)
    (hc : c.isAtom = true) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) :
    fetchLine (c.emit label pc start finish) pub macros ⟨label pc,s⟩ =
      resume (label finish) (c.atom pub macros s) := by
  cases c <;> try contradiction
  case binary op d x y =>
    cases op <;> by_cases hz : s y = 0 <;>
      simp [Code.emit, Code.atom, fetchLine, TeamOpcode.enabled, TeamOpcode.permitted,
        TeamOpcode.divisor, Instr.resize, Instr.runLogged, Instr.nextLog, Instr.run,
        TeamOpcode.State.logged, TeamOpcode.nativeAction, CallAction.mapState, Config.put,
        LogConfig.denote, resume, hz]
  all_goals
    simp [Code.emit, Code.atom, fetchLine, TeamOpcode.enabled, TeamOpcode.permitted,
      TeamOpcode.divisor, Instr.resize, Instr.runLogged, Instr.nextLog, Instr.run,
      TeamOpcode.State.logged, TeamOpcode.nativeAction, CallAction.mapState, Config.put,
      LogConfig.denote, resume]

/-- The equality test changes only the program counter. -/
theorem fetch_jumpEq (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (pc a b : Fin p) (s : Bank w) (x y : Reg) :
    fetchLine (.jumpEq x y a b, .native) pub macros ⟨pc,s⟩ =
      .localStep ⟨if s x = s y then a else b, s⟩ .plus := by
  rfl

/-- The unsigned less-than test changes only the program counter. -/
theorem fetch_jumpLt (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (pc a b : Fin p) (s : Bank w) (x y : Reg) :
    fetchLine (.jumpLt x y a b, .native) pub macros ⟨pc,s⟩ =
      .localStep ⟨if s x < s y then a else b, s⟩ .plus := by
  rfl

/-- A guess chooses one of two fixed destinations, preserving the registers. -/
theorem fetch_choose (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (pc a b : Fin p) (s : Bank w) :
    fetchLine (.choose a b, .native) pub macros ⟨pc,s⟩ =
      .choose fun v ↦ ⟨if v then a else b, s⟩ := by rfl

/-- All fetched rows in the fragment's interval are the fixed rows emitted
for this fragment, including the jump to its enclosing continuation. -/
def Contains (rows : Fin p → Line p) (label : ℕ → Fin p) (start finish : ℕ) (c : Code) : Prop :=
  ∀ i, start ≤ i → i < start+c.slots → rows (label i) = c.emit label i start finish

theorem NativePrefix.jump {S : Type*} {P : S → TeamRAM.Instr w S} {s m q es z mz}
    (hp : P s = .localStep q .plus) (tail : NativePrefix P q m es z mz) :
    NativePrefix P s m (tick w :: es) z mz :=
  .cons (by rw [hp]; rfl) (by rw [hp]; rfl) tail

theorem NativePrefix.guess {S : Type*} {P : S → TeamRAM.Instr w S} {s m f es z mz} (b : Bool)
    (hp : P s = .choose f) (tail : NativePrefix P (f b) m es z mz) :
    NativePrefix P s m (choiceTick w b :: es) z mz :=
  .cons (by rw [hp]; rfl) (by rw [hp]; rfl) tail

/-- The true branch occupies the interval immediately after its test. -/
theorem Contains.forkLeft {rows : Fin p → Line p} {label : ℕ → Fin p}
    {c a b : Code} {start finish : ℕ} (hc : Contains rows label start finish c)
    (size : c.slots = 1 + a.slots + b.slots)
    (emit : ∀ i, start < i → i < start+1+a.slots →
      c.emit label i start finish = a.emit label i (start+1) finish) :
    Contains rows label (start+1) finish a := by
  intro i hlo hhi
  exact (hc i (by omega) (by omega)).trans (emit i (by omega) hhi)

/-- The false branch follows the test and the entire true branch. -/
theorem Contains.forkRight {rows : Fin p → Line p} {label : ℕ → Fin p}
    {c a b : Code} {start finish : ℕ} (hc : Contains rows label start finish c)
    (size : c.slots = 1 + a.slots + b.slots)
    (emit : ∀ i, start < i → start+1+a.slots ≤ i →
      c.emit label i start finish = b.emit label i (start+1+a.slots) finish) :
    Contains rows label (start+1+a.slots) finish b := by
  intro i hlo hhi
  exact (hc i (by omega) (by omega)).trans (emit i (by omega) hlo)

/-- Fetch the entry of a fragment from the containing table. -/
theorem fetch_entry {rows : Fin p → Line p} {label : ℕ → Fin p} {start finish : ℕ}
    {c : Code} (hc : Contains rows label start finish c) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) :
    fetch rows pub macros ⟨label start,s⟩ =
      fetchLine (c.emit label start start finish) pub macros ⟨label start,s⟩ := by
  exact congrArg (fun l ↦ fetchLine l pub macros ⟨label start,s⟩)
    (hc start le_rfl (Nat.lt_add_of_pos_right c.slots_pos))

/-- Every normal structured execution is the actual word-ISA path in any
instruction table that contains the fragment at the given interval. -/
theorem Runs.nativePrefix {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (run : Runs pub macros c s m es t mt)
    (rows : Fin p → Line p) (label : ℕ → Fin p) {start finish : ℕ}
    (hc : Contains rows label start finish c) :
    NativePrefix (fetch rows pub macros) ⟨label start,s⟩ m es ⟨label finish,t⟩ mt := by
  induction run generalizing start finish with
  | @atom c s m a s' sign bits atomic action advance =>
    have hf := (fetch_entry hc pub macros s).trans
      (fetch_atom label start start finish c atomic pub macros s)
    exact .cons (by rw [hf, resume_action, action])
      (by rw [hf, resume_advance, advance]; rfl) (.nil ..)
  | @seq a b s m es s' m' fs t mt first second ih₁ ih₂ =>
    have left : Contains rows label start (start+a.slots) a := by
      intro i hi hj
      rw [hc i hi (by simp only [Code.slots]; omega)]
      simp [Code.emit, hj]
    have right : Contains rows label (start+a.slots) finish b := by
      intro i hi hj
      rw [hc i (by omega) (by simp only [Code.slots]; omega)]
      simp [Code.emit, not_lt.mpr hi]
    exact (ih₁ left).append (ih₂ right)
  | @ifEq x y a b s m es t mt branch ih =>
    have hf := (fetch_entry hc pub macros s).trans (by
      simp only [Code.emit, ite_true]
      exact fetch_jumpEq pub macros (label start) (label (start+1)) (label (start+1+a.slots)) s x y)
    by_cases hbit : s x = s y
    · have child := hc.forkLeft (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_left (hi)])
      simp only [hbit, ite_true] at ih
      apply NativePrefix.jump _ (ih child)
      simpa only [hbit, ite_true] using hf
    · have child := hc.forkRight (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_right (not_lt.mpr hi)])
      simp only [hbit, ite_false] at ih
      apply NativePrefix.jump _ (ih child)
      simpa only [hbit, ite_false] using hf
  | @ifLt x y a b s m es t mt branch ih =>
    have hf := (fetch_entry hc pub macros s).trans (by
      simp only [Code.emit, ite_true]
      exact fetch_jumpLt pub macros (label start) (label (start+1)) (label (start+1+a.slots)) s x y)
    by_cases hbit : s x < s y
    · have child := hc.forkLeft (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_left (hi)])
      simp only [hbit, ite_true] at ih
      apply NativePrefix.jump _ (ih child)
      simpa only [hbit, ite_true] using hf
    · have child := hc.forkRight (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_right (not_lt.mpr hi)])
      simp only [hbit, ite_false] at ih
      apply NativePrefix.jump _ (ih child)
      simpa only [hbit, ite_false] using hf
  | @choose a b s m es t mt bit branch ih =>
    have hf := (fetch_entry hc pub macros s).trans (by
      simp only [Code.emit, ite_true]
      exact fetch_choose pub macros (label start) (label (start+1)) (label (start+1+a.slots)) s)
    by_cases hb : bit = true
    · have child := hc.forkLeft (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_left (hi)])
      simp only [hb, ite_true] at ih
      apply NativePrefix.guess bit hf
      simpa only [hb, ite_true] using ih child
    · have child := hc.forkRight (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_right (not_lt.mpr hi)])
      simp [hb] at ih
      apply NativePrefix.guess bit hf
      simpa [hb] using ih child
  | @whileDone x y body s m h =>
    have hf := fetch_entry hc pub macros s
    apply NativePrefix.jump _ (.nil ..)
    simpa only [Code.emit, ite_true, fetch_jumpLt, ite_eq_right h] using hf
  | @whileStep x y body s m es s' m' fs t mt guard first loop ih₁ ih₂ =>
    have child : Contains rows label (start+1) start body := by
      intro i hlo hhi
      rw [hc i (by omega) (by simp only [Code.slots]; omega)]
      simp only [Code.emit, ite_eq_right (by omega : i ≠ start)]
    apply NativePrefix.jump _ ((ih₁ child).append (ih₂ hc))
    simpa only [Code.emit, ite_true, fetch_jumpLt, ite_eq_left guard] using fetch_entry hc pub macros s

/-- Closing the emitted top-level table at its accepting continuation gives
exactly the events and private choices of the structured execution. -/
theorem Runs.execute {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (run : Runs pub macros c s m es t mt) :
    TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m (es.map TeamRAM.Event.choices) = some es := by
  let lab (i : ℕ) : Fin (c.slots+1) := ⟨min i c.slots, by omega⟩
  have hc : Contains c.row lab 0 c.slots c := by
    intro i _ hi
    have hlt : i < c.slots := by omega
    simp [lab, Code.row, min_eq_left hlt.le, hlt]
  have pref := run.nativePrefix c.row lab hc
  rw [show fetch c.row pub macros = c.program.fetch pub macros by funext q; exact fetch_row c pub macros q] at pref
  have atZero : lab 0 = 0 := Fin.ext (by simp [lab])
  have atLast : lab c.slots = Fin.last c.slots := Fin.ext (by simp [lab])
  rw [atZero, atLast] at pref
  exact pref.execute (c.fetch_finish pub macros t)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISADeterministic
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- These fragments contain neither a private call nor a branch guess. -/
def Code.deterministic : Code → Bool
  | .choose .. | .call .. => false
  | .seq a b | .ifEq _ _ a b | .ifLt _ _ a b => a.deterministic && b.deterministic
  | .whileLt _ _ a => a.deterministic
  | _ => true

theorem deterministic_atom_bits {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s t : Bank w} {bs : List Bool} {v : List (Word w)} {z : TeamRAM.Sign}
    (h : c.deterministic = true) (ha : (c.atom pub macros s).advance bs v = some (t,z)) : bs = [] := by
  by_contra hn
  obtain ⟨b,bs,rfl⟩ := List.exists_cons_of_ne_nil hn
  cases c <;> simp [Code.atom, TeamRAM.Instr.advance, Code.deterministic] at h ha
  case binary op dst x y =>
    by_cases hz : (op = .div ∨ op = .mod) ∧ s y = 0 <;> simp [hz] at ha

/-- The full event trace and both return values of deterministic assembly are unique.
The claim includes loops whose bounds are held in registers. -/
theorem Runs.unique_of_deterministic {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (r : Runs pub macros c s m es t mt) (hc : c.deterministic = true)
    {fs u mu} (r' : Runs pub macros c s m fs u mu) : es = fs ∧ t = u ∧ mt = mu := by
  induction r generalizing fs u mu with
  | @atom c s m a t z bs atomic action advance =>
    cases r' with
    | @atom _ _ _ a' t' z' bs' _ action' advance' =>
      have he := Option.some.inj (action.symm.trans action')
      subst a'
      have hb := deterministic_atom_bits hc advance
      have hb' := deterministic_atom_bits hc advance'
      subst bs
      subst bs'
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (advance.symm.trans advance'))
      exact ⟨rfl,rfl,rfl⟩
    | _ => contradiction
  | seq first second ih₁ ih₂ =>
    obtain ⟨hd,he⟩ := Bool.and_eq_true_iff.mp hc
    cases r' with
    | atom ha _ _ => cases ha
    | seq a b =>
      obtain ⟨rfl,rfl,rfl⟩ := ih₁ hd a
      obtain ⟨rfl,rfl,rfl⟩ := ih₂ he b
      exact ⟨rfl,rfl,rfl⟩
  | ifEq branch ih =>
    obtain ⟨hd,he⟩ := Bool.and_eq_true_iff.mp hc
    cases r' with
    | atom ha _ _ => cases ha
    | ifEq other =>
      obtain ⟨rfl,rfl,rfl⟩ := ih (by split <;> assumption) other
      exact ⟨rfl,rfl,rfl⟩
  | ifLt branch ih =>
    obtain ⟨hd,he⟩ := Bool.and_eq_true_iff.mp hc
    cases r' with
    | atom ha _ _ => cases ha
    | ifLt other =>
      obtain ⟨rfl,rfl,rfl⟩ := ih (by split <;> assumption) other
      exact ⟨rfl,rfl,rfl⟩
  | choose => contradiction
  | whileDone guard =>
    cases r' with
    | atom ha _ _ => cases ha
    | whileDone => exact ⟨rfl,rfl,rfl⟩
    | whileStep => contradiction
  | whileStep guard first next ih₁ ih₂ =>
    cases r' with
    | atom ha _ _ => cases ha
    | whileDone => contradiction
    | whileStep _ a b =>
      obtain ⟨rfl,rfl,rfl⟩ := ih₁ hc a
      obtain ⟨rfl,rfl,rfl⟩ := ih₂ hc b
      exact ⟨rfl,rfl,rfl⟩

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAM
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

/-- Number of the first valuation cell containing a gate rather than an input. -/
def gateBase (base u v : ℕ) : ℕ := base + 2 + u + v

/-- Absolute address of an input, constant or earlier shared gate. -/
def address {u v k : ℕ} (base : ℕ) : Ref Bool (Fin u ⊕ Fin v) k → ℕ
  | .const b => base + b.toNat
  | .var (.inl i) => base + 2 + i.val
  | .var (.inr j) => base + 2 + u + j.val
  | .gate i => gateBase base u v + i.val

/-- Three consecutive advice words describe a single gate. -/
structure Row where
  /-- Left source address. -/
  left : ℕ
  /-- Right source address. For NOT this repeats the left source. -/
  right : ℕ
  /-- Complement the AND of the two source bits. -/
  invert : Bool

/-- Emit the literal advice words for one gate. -/
def gateRow {u v k : ℕ} (base : ℕ) : Gate (Fin u ⊕ Fin v) k → Row
  | .and a b => ⟨address base a, address base b, false⟩
  | .not a => ⟨address base a, address base a, true⟩

/-- Read the gate at a specified position in the typed program. -/
def rows {u v : ℕ} (base : ℕ) : {k : ℕ} → Program (Fin u ⊕ Fin v) k → Fin k → Row
  | _, .nil => Fin.elim0
  | _, .snoc prog g => Fin.snoc (rows base prog) (gateRow base g)

/-- Set the unit, zero, first guess address and guess counter. -/
def setup : Code := .block [
  .constant 38 1, .constant 39 0, .constant 40 2,
  .binary .add 40 35 40, .binary .add 40 40 37, .copy 41 39]

/-- Guess one input bit, store it, and advance both counters. -/
def guessBody : Code := .block [
  .choose (.copy 42 38) (.copy 42 39),
  .store 40 42, .binary .add 40 40 38, .binary .add 41 41 38]

/-- Execute the three-word advice record, append its value and advance. -/
def gateBody : Code := .block [
  .load 43 42, .binary .add 42 42 38, .load 44 42, .binary .add 42 42 38,
  .load 45 42, .binary .add 42 42 38, .load 43 43, .load 44 44,
  .binary .bitAnd 46 43 44, .binary .bitXor 46 46 45, .store 40 46,
  .binary .add 40 40 38, .binary .add 41 41 38]

/-- The interpreter uses registers 32–46. On entry 32,33 hold the gate and
guess counts, 34,35 the advice and valuation bases, 36 the absolute output
address, and 37 the number of query bits. On return 42 holds the output. -/
def evaluate : Code := .block [
  setup, .whileLt 41 33 guessBody, .copy 41 39, .copy 42 34,
  .whileLt 41 32 gateBody, .load 42 36]

/-- An accepting path falls through. A zero result rejects. -/
def reader : Code := .seq evaluate (.ifEq 42 38 .nop .reject)

/-- The native table is fixed before the circuit, prime, lengths and input. -/
def machine : TeamOpcode.Program (reader.slots + 1) 64 32 8 := reader.program

/-- Exact number of ordinary ticks through the final result test on a
successful path. The fall-through accept occupies the next PC. -/
def ticks (g v : ℕ) : ℕ := 6 * v + 14 * g + 13

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMAdvice
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BooleanTranscript VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w u v : ℕ}

/-- Word encoding of a bit on the external RAM. -/
def wordBit (w : ℕ) (b : Bool) : Word w := Fin.ofNat _ b.toNat

/-- A canonical bit has its own natural representative at every positive width. -/
theorem wordBit_val (hw : 1 < 2^w) (b : Bool) : (wordBit w b).val = b.toNat := by
  cases b <;> simp [wordBit, Nat.mod_eq_of_lt hw]

/-- The raw word arithmetic executed by one row. -/
def Row.value (r : Row) (m : Memory w) : Word w :=
  BinaryOp.bitXor.eval (BinaryOp.bitAnd.eval (m r.left) (m r.right)) (wordBit w r.invert)

theorem bit_ops (hw : 1 < 2^w) (x y z : Bool) :
    BinaryOp.bitXor.eval (BinaryOp.bitAnd.eval (wordBit w x) (wordBit w y)) (wordBit w z) =
      wordBit w (Bool.xor (x && y) z) := by
  cases x <;> cases y <;> cases z <;>
    simp [BinaryOp.eval, wordBit, Nat.mod_eq_of_lt hw]

/-- The input and already materialized gate registers agree with the designated valuation. -/
def Knows {k : ℕ} (base : ℕ) (x : Fin u → Bool) (y : Fin v → Bool)
    (g : Fin k → Bool) (m : Memory w) : Prop :=
  ∀ r : Ref Bool (Fin u ⊕ Fin v) k,
    m (address base r) = wordBit w (r.read id (Sum.elim x y) g)

/-- All possible sources for a gate precede its destination. -/
theorem address_lt {k : ℕ} (base : ℕ) (r : Ref Bool (Fin u ⊕ Fin v) k) :
    address base r < gateBase base u v + k := by
  cases r with
  | const b => cases b <;> simp [address, gateBase] <;> omega
  | var i => cases i <;> simp [address, gateBase] <;> omega
  | gate i => simp [address]

/-- Evaluating two loads and the Boolean word operations computes the specified gate. -/
theorem gateRow_value {k base : ℕ} (hw : 1 < 2^w) {x : Fin u → Bool} {y : Fin v → Bool}
    {g : Fin k → Bool} {m : Memory w} (h : Knows base x y g m) (r : Gate (Fin u ⊕ Fin v) k) :
    (gateRow base r).value m = wordBit w (r.eval (Sum.elim x y) g) := by
  cases r with
  | and a b =>
    simp only [gateRow, Row.value, h a, h b, bit_ops hw, Bool.xor_false, Gate.eval]
  | not a =>
    simp only [gateRow, Row.value, h a, bit_ops hw, Bool.and_self, Bool.xor_true, Gate.eval]

/-- Writing the new gate bit extends the semantic invariant to its snoc. -/
theorem knows_snoc {k base : ℕ} (hw : 1 < 2^w) {x : Fin u → Bool} {y : Fin v → Bool}
    {g : Fin k → Bool} {m : Memory w} (h : Knows base x y g m) (r : Gate (Fin u ⊕ Fin v) k) :
    Knows base x y (Fin.snoc g (r.eval (Sum.elim x y) g))
      (Function.update m (gateBase base u v + k) ((gateRow base r).value m)) := by
  intro source
  cases source with
  | const b =>
    have hne : base + b.toNat ≠ gateBase base u v + k := (address_lt base (.const b : Ref Bool (Fin u ⊕ Fin v) k)).ne
    rw [address, Function.update_of_ne hne]
    exact h (.const b)
  | var i =>
    cases i with
    | inl i =>
      have hne : base + 2 + i.val ≠ gateBase base u v + k :=
        (address_lt base (.var (.inl i) : Ref Bool (Fin u ⊕ Fin v) k)).ne
      rw [address, Function.update_of_ne hne]
      exact h (.var (.inl i))
    | inr i =>
      have hne : base + 2 + u + i.val ≠ gateBase base u v + k :=
        (address_lt base (.var (.inr i) : Ref Bool (Fin u ⊕ Fin v) k)).ne
      rw [address, Function.update_of_ne hne]
      exact h (.var (.inr i))
  | gate i =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [address, Ref.read, gateRow_value hw h]
    · have hne : gateBase base u v + j.val ≠ gateBase base u v + k := by omega
      simp only [address, Fin.val_castSucc, Ref.read, Fin.snoc_castSucc, Function.update_of_ne hne]
      exact h (.gate j)

/-- Gate evaluation in physical memory, in increasing gate order. -/
def executeGates (base : ℕ) (m : Memory w) : {k : ℕ} → Program (Fin u ⊕ Fin v) k → Memory w
  | _, .nil => m
  | k+1, .snoc p r =>
    let prev := executeGates base m p
    Function.update prev (gateBase base u v + k) ((gateRow base r).value prev)

/-- At the end of the row scan the designated output is its Boolean circuit value. -/
theorem executeGates_correct {base : ℕ} (hw : 1 < 2^w) {x : Fin u → Bool} {y : Fin v → Bool}
    {m : Memory w} (h : Knows base x y Fin.elim0 m) {k : ℕ} (p : Program (Fin u ⊕ Fin v) k) :
    Knows base x y (p.run (Sum.elim x y)) (executeGates base m p) := by
  induction p with
  | nil => exact h
  | snoc p r ih => exact knows_snoc hw ih r

/-- Word-level projection to the verifier's final bit after shared-gate evaluation. -/
theorem read_output {base : ℕ} (hw : 1 < 2^w) {x : Fin u → Bool} {y : Fin v → Bool}
    {m : Memory w} (h : Knows base x y Fin.elim0 m) {k : ℕ} (c : Circuit (Fin u ⊕ Fin v) k) :
    executeGates base m c.program (address base c.output) = wordBit w (c.eval (Sum.elim x y)) :=
  executeGates_correct hw h c.program c.output

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISABlockAppend
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Normal execution of a sequence splits at the state reached by the first statement. -/
theorem Runs.seq_iff {a b : Code} {s m es t mt} :
    Runs pub macros (.seq a b) s m es t mt ↔
      ∃ u mu fs gs, es = fs ++ gs ∧ Runs pub macros a s m fs u mu ∧
        Runs pub macros b u mu gs t mt := by
  constructor
  · intro run
    cases run with
    | atom ha _ _ => cases ha
    | seq first second => exact ⟨_, _, _, _, rfl, first, second⟩
  · rintro ⟨_, _, _, _, rfl, first, second⟩
    exact first.seq second

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalCommonBranch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial Crossing Branch
open scoped Classical

variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} {G : PaidIdentity K D m}
variable {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}

/-- The entire signed target vector, using the variable numbering of the actual branch. -/
noncomputable abbrev signedTarget (E : Type*) [Field E] (k : ℕ)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) :=
  Int.castRingHom E ∘ coeffVector (k+1) (rename ord (Pstar (k+1)))

/-- The advised chart equations on the full signed universal table. -/
noncomputable def signedEquations (E : Type*) [Field E] (k s : ℕ)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (advice : CurveAdvice E (pairedTableParameters (k+1) s)) :=
  let n := k+1
  letI := Fintype.ofFinite (DegreeMonomial (Fin (2*n)) n)
  advice.equations (numberedTable E (2*n) k s) (signedTarget E k ord)
    (pairedDegreeExponent n) ((n+1)^(2*n))

/-- The finite extension, scalar advice and actual nonsingular geometric branch
used for every query at this length. -/
structure AdvisedBranch (R : CommonField G aux q k s ord) where
  /-- Finite extension in which all the advised rows are defined. -/
  E : IntermediateField R.E₀ (AlgebraicClosure R.E₀)
  [finite : Finite E]
  /-- Chosen chart, slicing scalars, coordinate pins and displacement. -/
  advice : CurveAdvice E (pairedTableParameters (k+1) s)
  degree : ∀ i, (signedEquations E k s ord advice i).totalDegree ≤ 2*k+3
  /-- The nonsingular function-field branch through the prescribed coefficients. -/
  branch : GeometricBranch (numberedTable E (2*(k+1)) k s) (signedTarget E k ord)
    (fun i => genericRow (signedEquations E k s ord advice i))
  [finiteResidue : Finite (IsLocalRing.ResidueField branch.place)]

attribute [instance] AdvisedBranch.finite AdvisedBranch.finiteResidue

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalCommonAdvice
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing MvPolynomial Branch VPVNP
open scoped Classical

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]

/-- Scalar storage for the fixed tables and the advised chart rows, including
the output offset of each weighted row. One extra bit per field word allows a
positive word width. The chart index and its pinned-coordinate mask are counted
in the final summand. -/
noncomputable def chartBitBudget (u h fieldBits primeBits : ℕ) : ℕ :=
  primeBits + (u + h*(h+3)+1)*(fieldBits+1) + 2*(h+1)

variable {a b h copies width : ℕ}

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueAdviceCircuit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open VPVNP ParseTable MvPolynomial
open scoped BigOperators Classical

variable {E : Type*} [Field E]

/-- Bound on the gate count of a selected full affine row, including its chart pins. -/
def adviceGateBudget (v k s : ℕ) :=
  tableGateBudget v (v+s+1) (k+1) + 2*(parameterCount v k s + 1) + 7

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalBranchScale
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Branch MvPolynomial
open scoped Classical

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]

/-- Every monomial from the chosen unary powers, including unrestricted choices,
fits this Section 11 degree bound. -/
def batchDegree (teams h r k : ℕ) : ℕ :=
  teams * h * (2 ^ Nat.clog 2 (r*(2*k+1)+1) - 1)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryVerifierCore
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryVerifierCore

open ExactQuantumFactoring BooleanNetwork BitArithmetic VPVNP
open BorderVNP.ResidueEntryField

variable {I K : Type*} [Fintype I] {p n d w k b : ℕ} [Fact p.Prime]
  [Field K] [Algebra (ZMod p) K]

/-- Evaluate the given field SLP on its supplied operand circuits. The bijection of the
finite variable type with numbered registers preserves every gate. -/
noncomputable def evaluate (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K I k) (inputs : I → BooleanNetwork n (d*w)) : BooleanNetwork n (d*w) :=
  let e := Fintype.equivFin I
  (wordBlocks fun i => inputs (e.symm i)).comp (compile B hp (C.subst (Sum.inl ∘ e) id))

/-- The full residue verifier network, including the indexed projection and binary guess test. -/
noncomputable def verifier (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K I k) (inputs : I → BooleanNetwork n (d*w)) (valid : BooleanNetwork n 1)
    (y : BooleanNetwork n b) (project : BooleanNetwork (n+d*w) w) : BooleanNetwork n 1 :=
  valid.band (threshold y (((select id).pair (evaluate B hp C inputs)).comp project))

/-- Return the validity-filtered threshold bit in the processor's shared AND/NOT gate model. -/
noncomputable def build (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K I k) (inputs : I → BooleanNetwork n (d*w)) (valid : BooleanNetwork n 1)
    (y : BooleanNetwork n b) (project : BooleanNetwork (n+d*w) w) :
    BooleanTranscript.Circuit (Fin n) (verifier B hp C inputs valid y project).net.count :=
  Transcript.circuit _ 0

end ResidueEntryVerifierCore

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryFieldGridGuard
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryFieldGrid

open ExactQuantumFactoring BitArithmetic BooleanNetwork VPVNP
open ResidueEntryField ResidueEntryVerifierCore ResidueFourier
open scoped BigOperators Classical

variable {p s d w k b n : ℕ} {K : Type*} [Field K]

/-- Test a list of field registers for grid membership, in parallel on the query tape. -/
def gridGuard (p : ℕ) (inputs : Fin s → BooleanNetwork n (d*w)) : BooleanNetwork n 1 :=
  all (List.ofFn fun i => (inputs i).comp (validGuess d w p))

end ResidueEntryFieldGrid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResiduePinRates
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueRates

open Branch ResidueBox ResiduePins VPVNP

/-- Bit bound for the chosen extraction power on inputs with common size ceiling M. -/
def powerBits (M : ℕ) :=
  let b := 2*M+7
  let c := ((b+2)*(4*(M+3))+2)*(M+1)
  M+(c+b)+c*M

/-- Bit and dimension ceiling for the interpolation field, the power and the box. -/
def gridBits (M : ℕ) := powerBits M + 2*M + 8

end ResidueRates

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAAddress
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Input registers 30 and 31 name the physical partner and flat block position.
The emitted instructions return the true shared-memory bit address in register
48. Registers 0 through 29 are preserved. -/
def physicalAddress : Code := .block [
  readFrame 36 62 63 0, readFrame 37 62 63 1,
  readFrame 38 62 63 4, readFrame 39 62 63 3,
  .constant 51 1, .constant 52 2,
  .binary .sub 53 37 51, .binary .mul 53 53 38,
  .binary .mul 54 39 52, .binary .add 53 53 54,
  .binary .div 48 31 38, .binary .mul 48 48 53, .binary .add 48 48 39,
  .ifLt 30 36 (.copy 54 30) (.binary .sub 54 30 51),
  .binary .mul 54 54 38, .binary .add 48 48 54,
  .binary .mod 54 31 38, .binary .add 48 48 54]

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAInverse
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w p : ℕ}

/-- A structured path that stops inside a fragment at an explicit accept instruction. -/
inductive EarlyAccept {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) :
    Code → Bank w → Memory w → List (TeamRAM.Event w) → Prop where
  | accept {s m} : EarlyAccept pub macros .accept s m []
  | seqLeft {a b s m es} (h : EarlyAccept pub macros a s m es) :
      EarlyAccept pub macros (.seq a b) s m es
  | seqRight {a b s m es t mt fs} (r : Runs pub macros a s m es t mt)
      (h : EarlyAccept pub macros b t mt fs) : EarlyAccept pub macros (.seq a b) s m (es ++ fs)
  | ifEq {x y a b s m es} (h : EarlyAccept pub macros (if s x = s y then a else b) s m es) :
      EarlyAccept pub macros (.ifEq x y a b) s m (tick w :: es)
  | ifLt {x y a b s m es} (h : EarlyAccept pub macros (if s x < s y then a else b) s m es) :
      EarlyAccept pub macros (.ifLt x y a b) s m (tick w :: es)
  | choose {a b s m es} (bit : Bool)
      (h : EarlyAccept pub macros (if bit then a else b) s m es) :
      EarlyAccept pub macros (.choose a b) s m (choiceTick w bit :: es)
  | whileBody {x y a s m es} (guard : s x < s y) (h : EarlyAccept pub macros a s m es) :
      EarlyAccept pub macros (.whileLt x y a) s m (tick w :: es)
  | whileNext {x y a s m es t mt fs} (guard : s x < s y)
      (r : Runs pub macros a s m es t mt) (h : EarlyAccept pub macros (.whileLt x y a) t mt fs) :
      EarlyAccept pub macros (.whileLt x y a) s m (tick w :: (es ++ fs))

/-- A fragment whose successful paths can only leave by normal return. -/
def Code.withoutAccept : Code → Bool
  | .accept => false
  | .seq a b | .ifEq _ _ a b | .ifLt _ _ a b | .choose a b => a.withoutAccept && b.withoutAccept
  | .whileLt _ _ a => a.withoutAccept
  | _ => true

/-- Successful early termination requires an explicit accept somewhere in the fragment. -/
theorem EarlyAccept.containsAccept {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c s m es} (h : EarlyAccept pub macros c s m es) : c.withoutAccept = false := by
  induction h with
  | accept => rfl
  | seqLeft _ ih | seqRight _ _ ih | whileBody _ _ ih =>
    simp [Code.withoutAccept, ih]
  | whileNext _ _ _ ih => exact ih
  | ifEq _ ih | ifLt _ ih | choose _ _ ih =>
    split at ih <;> simp [Code.withoutAccept, ih]

/-- An accepting native trace with every previous word recovered from memory. -/
abbrev Path {S : Type*} (P : S → TeamRAM.Instr w S) (s : S) (m : Memory w)
    (es : List (TeamRAM.Event w)) := TeamRAM.Local P s es ∧ TeamRAM.Correct m es

theorem Path.halt {S : Type*} {P : S → TeamRAM.Instr w S} {s m es}
    (h : Path P s m es) (ha : P s = .accept) : es = [] := by
  cases es with
  | nil => rfl
  | cons e es => simpa [TeamRAM.Local, ha, TeamRAM.Instr.action] using h.1

theorem Path.reject {S : Type*} {P : S → TeamRAM.Instr w S} {s m es}
    (h : Path P s m es) (ha : P s = .reject) : False := by
  cases es <;> simpa [TeamRAM.Local, ha, TeamRAM.Instr.action] using h.1

theorem Path.uncons {S : Type*} {P : S → TeamRAM.Instr w S} {s m es}
    (h : Path P s m es) (hne : P s ≠ .accept) :
    ∃ a bits next sign fs, (P s).action = some a ∧
      (P s).advance bits (TeamRAM.previous m a) = some (next, sign) ∧
      Path P next (TeamRAM.afterAction m a) fs ∧ es = ⟨a, TeamRAM.previous m a, bits, sign⟩ :: fs := by
  cases es with
  | nil => exact (hne h.1).elim
  | cons e es =>
    obtain ⟨ha, next, hn, hl⟩ := h.1
    obtain ⟨ho, hm⟩ := h.2
    rcases e with ⟨a,vs,bs,sg⟩
    change vs = TeamRAM.previous m a at ho
    subst vs
    exact ⟨a,bs,next,sg,es,ha,hn,⟨hl,hm⟩,rfl⟩

theorem Path.jump {S : Type*} {P : S → TeamRAM.Instr w S} {s m es next}
    (h : Path P s m es) (hp : P s = .localStep next .plus) :
    ∃ fs, es = tick w :: fs ∧ Path P next m fs := by
  obtain ⟨a,bits,t,sign,fs,ha,hn,ht,rfl⟩ := h.uncons (by simp [hp])
  rw [hp] at ha hn
  have := Option.some.inj ha
  subst a
  cases bits <;> simp [TeamRAM.Instr.advance, TeamRAM.previous] at hn
  obtain ⟨rfl,rfl⟩ := hn
  exact ⟨fs,rfl,ht⟩

theorem Path.guess {S : Type*} {P : S → TeamRAM.Instr w S} {s m es} {next : Bool → S}
    (h : Path P s m es) (hp : P s = .choose next) :
    ∃ b fs, es = choiceTick w b :: fs ∧ Path P (next b) m fs := by
  obtain ⟨a,bits,t,sign,fs,ha,hn,ht,rfl⟩ := h.uncons (by simp [hp])
  rw [hp] at ha hn
  have := Option.some.inj ha
  subst a
  cases bits with
  | nil => simp [TeamRAM.Instr.advance] at hn
  | cons b bs =>
    cases bs <;> simp [TeamRAM.Instr.advance, TeamRAM.previous] at hn
    obtain ⟨rfl,rfl⟩ := hn
    exact ⟨b,fs,rfl,ht⟩

/-- Either a fragment reaches an explicit accepting instruction or its normal
trace ends at the prescribed continuation, where the remaining native trace accepts. -/
def Parsed (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (P : TeamOpcode.State w p 64 → TeamRAM.Instr w (TeamOpcode.State w p 64))
    (finish : Fin p) (c : Code) (s : Bank w) (m : Memory w) (es : List (TeamRAM.Event w)) :=
  EarlyAccept pub macros c s m es ∨ ∃ gs t mt fs, es = gs ++ fs ∧
    Runs pub macros c s m gs t mt ∧ Path P ⟨finish,t⟩ mt fs

theorem Parsed.wrap {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {P : TeamOpcode.State w p 64 → TeamRAM.Instr w (TeamOpcode.State w p 64)}
    {finish c d s m z mz es} (h : Parsed pub macros P finish c s m es)
    (front : List (TeamRAM.Event w))
    (early : ∀ {gs}, EarlyAccept pub macros c s m gs → EarlyAccept pub macros d z mz (front ++ gs))
    (normal : ∀ {gs t mt}, Runs pub macros c s m gs t mt → Runs pub macros d z mz (front ++ gs) t mt) :
    Parsed pub macros P finish d z mz (front ++ es) := by
  rcases h with ha | ⟨gs,t,mt,fs,rfl,hr,hp⟩
  · exact .inl (early ha)
  · exact .inr ⟨front ++ gs,t,mt,fs,List.append_assoc .. |>.symm,normal hr,hp⟩

theorem atom_ne_accept {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} (s : Bank w) (h : c.isAtom = true) (pc : Fin p) :
    resume pc (c.atom pub macros s) ≠ .accept := by
  cases c <;> try contradiction
  case binary op d x y =>
    by_cases bad : (op = .div ∨ op = .mod) ∧ s y = 0 <;> simp [Code.atom, bad, resume]
  all_goals simp [Code.atom, resume]

theorem parseAtom {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {rows : Fin p → Line p} {label : ℕ → Fin p} {start finish : ℕ}
    {c : Code} {s m es} (hc : Contains rows label start finish c)
    (ha : c.isAtom = true) (path : Path (fetch rows pub macros) ⟨label start,s⟩ m es) :
    Parsed pub macros (fetch rows pub macros) (label finish) c s m es := by
  have hf := (fetch_entry hc pub macros s).trans
    (fetch_atom label start start finish c ha pub macros s)
  obtain ⟨act,bits,z,sign,fs,hact,hstep,ht,rfl⟩ :=
    path.uncons (hf ▸ atom_ne_accept s ha _)
  rw [hf, resume_action] at hact
  rw [hf, resume_advance, Option.map_eq_some_iff] at hstep
  obtain ⟨⟨t,sg⟩,hadv,he⟩ := hstep
  cases he
  exact .inr ⟨[_],t,_,fs,rfl,.atom ha hact hadv,ht⟩

theorem parse {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {rows : Fin p → Line p} {label : ℕ → Fin p} (k : ℕ) :
    ∀ {c : Code} {start finish : ℕ} {s : Bank w} {m es},
      es.length + c.slots = k → Contains rows label start finish c →
      Path (fetch rows pub macros) ⟨label start,s⟩ m es →
      Parsed pub macros (fetch rows pub macros) (label finish) c s m es := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro c start finish s m es hk hc hp
    by_cases hatom : c.isAtom = true
    · exact parseAtom hc hatom hp
    cases c <;> try contradiction
    case accept =>
      have hf : fetch rows pub macros ⟨label start,s⟩ = .accept := fetch_entry hc pub macros s
      obtain rfl := hp.halt hf
      exact .inl .accept
    case reject =>
      have hf : fetch rows pub macros ⟨label start,s⟩ = .reject := fetch_entry hc pub macros s
      exact (hp.reject hf).elim
    case seq a b =>
      have hca : Contains rows label start (start+a.slots) a := by
        intro i hi hj
        rw [hc i hi (by simp only [Code.slots]; omega)]
        simp [Code.emit, hj]
      have hcb : Contains rows label (start+a.slots) finish b := by
        intro i hi hj
        rw [hc i (by omega) (by simp only [Code.slots]; omega)]
        simp [Code.emit, not_lt.mpr hi]
      simp only [Code.slots] at hk
      have hleft := ih _ (by have := b.slots_pos; omega) rfl hca hp
      rcases hleft with early | ⟨gs,t,mt,fs,rfl,hr,hp'⟩
      · exact .inl (.seqLeft early)
      · have hright := ih _ (by simp only [List.length_append] at hk; have := a.slots_pos; omega)
          rfl hcb hp'
        exact hright.wrap gs (.seqRight hr ·) (.seq hr ·)
    case ifEq x y a b =>
      have hf := (fetch_entry hc pub macros s).trans (by
        simp only [Code.emit, ite_true]
        exact fetch_jumpEq pub macros (label start) (label (start+1)) (label (start+1+a.slots)) s x y)
      obtain ⟨fs,rfl,ht⟩ := hp.jump hf
      have hca := hc.forkLeft (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_left hi])
      have hcb := hc.forkRight (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_right (not_lt.mpr hi)])
      simp only [List.length_cons, Code.slots] at hk
      have hchild : Parsed pub macros (fetch rows pub macros) (label finish)
          (if s x = s y then a else b) s m fs := by
        split <;> rename_i hb
        · simp only [hb, ite_true] at ht
          exact ih _ (by omega) rfl hca ht
        · simp only [hb, ite_false] at ht
          exact ih _ (by omega) rfl hcb ht
      exact hchild.wrap [tick w] (.ifEq ·) (.ifEq ·)
    case ifLt x y a b =>
      have hf := (fetch_entry hc pub macros s).trans (by
        simp only [Code.emit, ite_true]
        exact fetch_jumpLt pub macros (label start) (label (start+1)) (label (start+1+a.slots)) s x y)
      obtain ⟨fs,rfl,ht⟩ := hp.jump hf
      have hca := hc.forkLeft (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_left hi])
      have hcb := hc.forkRight (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_right (not_lt.mpr hi)])
      simp only [List.length_cons, Code.slots] at hk
      have hchild : Parsed pub macros (fetch rows pub macros) (label finish)
          (if s x < s y then a else b) s m fs := by
        split <;> rename_i hb
        · simp only [hb, ite_true] at ht
          exact ih _ (by omega) rfl hca ht
        · simp only [hb, ite_false] at ht
          exact ih _ (by omega) rfl hcb ht
      exact hchild.wrap [tick w] (.ifLt ·) (.ifLt ·)
    case choose a b =>
      have hf := (fetch_entry hc pub macros s).trans (by
        simp only [Code.emit, ite_true]
        exact fetch_choose pub macros (label start) (label (start+1)) (label (start+1+a.slots)) s)
      obtain ⟨bit,fs,rfl,ht⟩ := hp.guess hf
      have hca := hc.forkLeft (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_left hi])
      have hcb := hc.forkRight (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_right (not_lt.mpr hi)])
      simp only [List.length_cons, Code.slots] at hk
      have hchild : Parsed pub macros (fetch rows pub macros) (label finish)
          (if bit then a else b) s m fs := by
        split <;> rename_i hb
        · simp only [hb, ite_true] at ht
          exact ih _ (by omega) rfl hca ht
        · simp only [hb] at ht
          exact ih _ (by omega) rfl hcb ht
      exact hchild.wrap [choiceTick w bit] (.choose bit ·) (.choose bit ·)
    case whileLt x y body =>
      have hf := (fetch_entry hc pub macros s).trans (by
        simp only [Code.emit, ite_true]
        exact fetch_jumpLt pub macros (label start) (label (start+1)) (label finish) s x y)
      obtain ⟨fs,rfl,ht⟩ := hp.jump hf
      by_cases guard : s x < s y
      · simp only [guard, ite_true] at ht
        have child : Contains rows label (start+1) start body := by
          intro i hlo hhi
          rw [hc i (by omega) (by simp only [Code.slots]; omega)]
          simp only [Code.emit, ite_eq_right (by omega : i ≠ start)]
        have bodyPath := ih _ (by simp only [List.length_cons, Code.slots] at hk; omega) rfl child ht
        rcases bodyPath with early | ⟨gs,t,mt,fs',rfl,hr,hp'⟩
        · exact .inl (.whileBody guard early)
        · have loopPath := ih _ (by simp only [List.length_cons, List.length_append] at hk; omega)
            rfl hc hp'
          exact loopPath.wrap (tick w :: gs) (.whileNext guard hr ·) (.whileStep guard hr ·)
      · simp only [guard, ite_false] at ht
        exact .inr ⟨[tick w],s,m,fs,rfl,.whileDone guard,ht⟩

/-- An accepting native execution is either an early structured accept or a full
structured run to the table's accepting continuation. The event choices are the
exact supplied choice tape. -/
theorem Code.of_execute {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s : Bank w} {m bits es}
    (he : TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m bits = some es) :
    (EarlyAccept pub macros c s m es ∨ ∃ t mt, Runs pub macros c s m es t mt) ∧
      es.map TeamRAM.Event.choices = bits := by
  obtain ⟨hl,hm,hbits⟩ := TeamRAM.execute_spec he
  refine ⟨?_, hbits⟩
  let lab (i : ℕ) : Fin (c.slots+1) := ⟨min i c.slots, by omega⟩
  have hc : Contains c.row lab 0 c.slots c := by
    intro i _ hi
    have hlt : i < c.slots := by omega
    simp [lab, Code.row, min_eq_left hlt.le, hlt]
  have atZero : lab 0 = 0 := Fin.ext (by simp [lab])
  have atLast : lab c.slots = Fin.last c.slots := Fin.ext (by simp [lab])
  have fetchEq : fetch c.row pub macros = c.program.fetch pub macros := by
    funext q
    exact fetch_row c pub macros q
  have hp : Path (fetch c.row pub macros) ⟨lab 0,s⟩ m es := by
    rw [fetchEq, atZero]; exact ⟨hl,hm⟩
  rcases parse _ rfl hc hp with early | ⟨gs,t,mt,fs,rfl,hr,ht⟩
  · exact .inl early
  · obtain rfl := ht.halt (by rw [fetchEq,atLast]; exact c.fetch_finish pub macros t)
    exact .inr ⟨t,mt,by simpa using hr⟩

/-- For a table with only fall-through success, native acceptance coincides with
structured execution at exactly the given sequence of private choices. -/
theorem Code.execute_iff_runs {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} (hc : c.withoutAccept = true) {s : Bank w} {m bits es} :
    TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m bits = some es ↔
      (∃ t mt, Runs pub macros c s m es t mt) ∧ es.map TeamRAM.Event.choices = bits := by
  constructor
  · intro he
    obtain ⟨early | h, hbits⟩ := of_execute he
    · simp [early.containsAccept] at hc
    · exact ⟨h,hbits⟩
  · rintro ⟨⟨t,mt,h⟩, rfl⟩
    exact h.execute

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATableState
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Unbounded natural readings of a register bank and its addressed shared memory. -/
structure NatState where
  /-- All 64 register values. -/
  reg : Reg → ℕ
  /-- Value at each shared-memory address. -/
  mem : ℕ → ℕ

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMSteps
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA

/-- Result of one straight-line assembly fragment on a specified branch. -/
structure Effect (w : ℕ) where
  /-- Register bank at the next program counter. -/
  bank : Bank w
  /-- Shared memory at the next program counter. -/
  mem : Memory w
  /-- Ordinary and choice instructions in chronological order. -/
  trace : List (TeamRAM.Event w)

/-- Instructions used inside the three finite straight-line fragments. -/
def straight : Code → Bool
  | .constant .. | .copy .. | .load .. | .store .. | .nop => true
  | .binary op .. => !(op == .div || op == .mod)
  | .seq a b | .choose a b => straight a && straight b
  | _ => false

/-- Symbolic native execution of straight-line code, at a specified Boolean
branch. For a compound containing multiple guesses it chooses this bit at
each of them. The interpreter uses this only for fragments with at most one. -/
def effect {w : ℕ} (b : Bool) (s : Bank w) (m : Memory w) : Code → Effect w
  | .nop => ⟨s, m, [tick w]⟩
  | .constant d v => ⟨Function.update s d (Fin.ofNat _ v.val), m, [tick w]⟩
  | .copy d x => ⟨Function.update s d (s x), m, [tick w]⟩
  | .binary op d x y => ⟨Function.update s d (op.eval (s x) (s y)), m, [tick w]⟩
  | .load d a => ⟨Function.update s d (m (s a).val), m,
    [⟨.ordinary (some ((s a).val, none)), [m (s a).val], [], .plus⟩]⟩
  | .store a x => ⟨s, Function.update m (s a).val (s x),
    [⟨.ordinary (some ((s a).val, some (s x))), [m (s a).val], [], .plus⟩]⟩
  | .seq a c =>
    let e := effect b s m a
    let f := effect b e.bank e.mem c
    { f with trace := e.trace ++ f.trace }
  | .choose a c =>
    let e := if b then effect b s m a else effect b s m c
    { e with trace := choiceTick w b :: e.trace }
  | _ => ⟨s,m,[]⟩

/-- Every supported symbolic execution is an execution of the actual
structured ISA, with exactly the same events and final registers. -/
theorem effect_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (b : Bool) (s : Bank w) (m : Memory w) (c : Code) (hc : straight c = true) :
    let e := effect b s m c
    Runs pub macros c s m e.trace e.bank e.mem := by
  induction c generalizing s m with
  | nop | constant | copy => exact Runs.localStep _ rfl rfl
  | binary op d x y =>
    exact Runs.localStep _ rfl (by
      cases op <;> simp [straight] at hc <;> rfl)
  | load d a => exact Runs.load _ _ d a _ _
  | store a x => exact Runs.store _ _ a x _ _
  | seq a c iha ihc =>
    have hh : straight a = true ∧ straight c = true := by simpa [straight] using hc
    exact .seq (iha _ _ hh.1) (ihc _ _ hh.2)
  | choose a c iha ihc =>
    have hh : straight a = true ∧ straight c = true := by simpa [straight] using hc
    cases b with
    | false => exact .choose false (ihc _ _ hh.2)
    | true => exact .choose true (iha _ _ hh.1)
  | _ => contradiction

/-- Correctness of straight-line setup for the residue reader. -/
theorem setup_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :
    let e := effect false s m setup
    Runs pub macros setup s m e.trace e.bank e.mem :=
  effect_runs pub macros false s m setup (by decide)

/-- Correctness of the nondeterministic single-bit store. -/
theorem guessBody_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (b : Bool) (s : Bank w) (m : Memory w) :
    let e := effect b s m guessBody
    Runs pub macros guessBody s m e.trace e.bank e.mem :=
  effect_runs pub macros b s m guessBody (by decide)

/-- Correctness of the two indirect loads, two word operations and gate store. -/
theorem gateBody_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :
    let e := effect false s m gateBody
    Runs pub macros gateBody s m e.trace e.bank e.mem :=
  effect_runs pub macros false s m gateBody (by decide)

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA

variable {w : ℕ}

/-- All recorded signs are positive, with exactly the given sequence of
binary choices and the given number of ticks. -/
def TraceOK (es : List (TeamRAM.Event w)) (bits : List Bool) (ticks : ℕ) : Prop :=
  es.length = ticks ∧ es.flatMap TeamRAM.Event.choices = bits ∧ ∀ e ∈ es, e.sign = .plus

/-- Combining two fragments concatenates choices and adds ticks. -/
theorem TraceOK.append {es fs : List (TeamRAM.Event w)} {bs cs : List Bool} {k l : ℕ}
    (h : TraceOK es bs k) (j : TraceOK fs cs l) : TraceOK (es ++ fs) (bs ++ cs) (k+l) := by
  rcases h with ⟨he,hb,hs⟩
  rcases j with ⟨je,jb,js⟩
  exact ⟨by simp [he,je], by simp [hb,jb], fun e h => (List.mem_append.mp h).elim (hs e) (js e)⟩

/-- An ordinary branch test contributes one tick and no guess. -/
theorem TraceOK.cons_tick {es : List (TeamRAM.Event w)} {bs : List Bool} {k : ℕ}
    (h : TraceOK es bs k) : TraceOK (tick w :: es) bs (k+1) := by
  rcases h with ⟨he,hb,hs⟩
  exact ⟨by simp [he], by simp [tick, hb], by simp [tick]; exact hs⟩

/-- Embed a natural address or counter into the current machine width. -/
def word (w n : ℕ) : Word w := Fin.ofNat _ n

@[simp] theorem word_zero (w : ℕ) : word w 0 = 0 := rfl

@[simp] theorem word_one (w : ℕ) : word w 1 = 1 := rfl

@[simp] theorem word_two (w : ℕ) : word w 2 = 2 := rfl

@[simp] theorem word_add (w i j : ℕ) : word w (i+j) = word w i + word w j := Fin.ext (Nat.add_mod ..)

theorem word_val (w n : ℕ) (h : n < 2^w) : (word w n).val = n := Nat.mod_eq_of_lt h

/-- The six externally supplied registers of the reader. -/
structure Frame where
  /-- Number of Boolean gates. -/
  gates : ℕ
  /-- Number of private binary guesses. -/
  guesses : ℕ
  /-- Address of the first three-word gate record. -/
  advice : ℕ
  /-- Address of the constant zero, at the start of the valuation bank. -/
  base : ℕ
  /-- Absolute address selected as output. -/
  output : ℕ
  /-- Number of query bits before the private guesses. -/
  query : ℕ

/-- The input frame is installed in the agreed register bank. -/
def Frame.loaded (d : Frame) (s : Bank w) : Prop :=
  s 32 = word w d.gates ∧ s 33 = word w d.guesses ∧ s 34 = word w d.advice ∧ s 35 = word w d.base ∧ s 36 = word w d.output ∧
    s 37 = word w d.query

/-- The invariant common to both loops: operand registers and scratch constants. -/
def Frame.stable (d : Frame) (s : Bank w) : Prop := d.loaded s ∧ s 38 = 1 ∧ s 39 = 0

/-- The valuation bank precedes the advice bank, and the end sentinel for the
last three-word record fits in a word. -/
def Frame.fits (d : Frame) (w : ℕ) : Prop :=
  gateBase d.base d.query d.guesses + d.gates ≤ d.advice ∧ d.advice + 3 * d.gates < 2^w

/-- The six setup instructions put the first guess address and the zero
counter into their live registers. -/
theorem setup_effect (d : Frame) (s : Bank w) (m : Memory w) (hs : d.loaded s) :
    let e := effect false s m setup
    d.stable e.bank ∧ e.bank 40 = word w (d.base + 2 + d.query) ∧ e.bank 41 = 0 ∧
      e.mem = m ∧ TraceOK e.trace [] 6 := by
  rcases hs with ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩
  simp [setup, Code.block, effect, Frame.stable, Frame.loaded, Function.update, BinaryOp.eval,
    TraceOK, tick, h₀,h₁,h₂,h₃,h₄,h₅]; rfl

/-- Guess body writes one raw bit at the current cursor and increments both
counters. Its branch takes five ticks for either bit value. -/
theorem guess_effect (d : Frame) (s : Bank w) (m : Memory w) (b : Bool) (hs : d.stable s)
    (cursor i : ℕ) (hc : s 40 = word w cursor) (hi : s 41 = word w i) (hfit : cursor < 2^w) :
    let e := effect b s m guessBody
    d.stable e.bank ∧ e.bank 40 = word w (cursor + 1) ∧ e.bank 41 = word w (i + 1) ∧
      e.mem = Function.update m cursor (wordBit w b) ∧ TraceOK e.trace [b] 5 := by
  rcases hs with ⟨⟨h₀,h₁,h₂,h₃,h₄,h₅⟩, h₆, h₇⟩
  cases b <;>
    simp [guessBody, Code.block, effect, Frame.stable, Frame.loaded, Function.update, BinaryOp.eval,
      TraceOK, tick, choiceTick, wordBit, h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hc,hi, word_val _ _ hfit]; rfl

/-- The three actual shared words at a gate's instruction pointer. -/
def Row.atAddress (r : Row) (m : Memory w) (ip : ℕ) : Prop :=
  m ip = word w r.left ∧ m (ip + 1) = word w r.right ∧ m (ip + 2) = wordBit w r.invert

/-- Word-level implementation of a row using its three advised operands and
the two indirectly addressed values. -/
theorem gate_effect (d : Frame) (s : Bank w) (m : Memory w) (hs : d.stable s)
    (cursor i ip : ℕ) (hc : s 40 = word w cursor) (hi : s 41 = word w i) (hp : s 42 = word w ip)
    (r : Row) (hr : r.atAddress m ip) (hl : r.left < 2^w) (hright : r.right < 2^w)
    (hfit : cursor < 2^w) (hip : ip + 2 < 2^w) :
    let e := effect false s m gateBody
    d.stable e.bank ∧ e.bank 40 = word w (cursor + 1) ∧ e.bank 41 = word w (i + 1) ∧
      e.bank 42 = word w (ip + 3) ∧ e.mem = Function.update m cursor (r.value m) ∧
      TraceOK e.trace [] 13 := by
  rcases hs with ⟨⟨h₀,h₁,h₂,h₃,h₄,h₅⟩, h₆, h₇⟩
  rcases hr with ⟨hr₀,hr₁,hr₂⟩
  have ip₀ : ip < 2^w := by omega
  have ip₁ : ip+1 < 2^w := by omega
  have hstep (j : ℕ) : word w j + 1 = word w (j+1) := (word_add w j 1).symm
  simp only [gateBody, Code.block, effect]
  simp [Frame.stable, Frame.loaded, Function.update, BinaryOp.eval,
    TraceOK, tick, Row.value, h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hc,hi,hp,
    hstep, -word_add, word_val _ _ hfit, word_val _ _ hip, word_val _ _ ip₀, word_val _ _ ip₁,
    word_val _ _ hl, word_val _ _ hright, hr₀,hr₁,hr₂, Nat.add_assoc]

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMScan
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BurstRAM RoutingISA
variable {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

/-- One complete structured execution with prescribed positive weight, binary
choices, clock and final memory. -/
def Exact (c : Code) (s : Bank w) (m : Memory w) (bs : List Bool) (k : ℕ)
    (z : Bank w) (mz : Memory w) : Prop :=
  ∃ es, Runs pub macros c s m es z mz ∧ TraceOK es bs k

variable {pub macros}

/-- Concatenation of positive-weight executions. -/
theorem Exact.seq {c d : Code} {s t z : Bank w} {m mt mz : Memory w} {bs cs : List Bool}
    {a b : ℕ} (h : Exact pub macros c s m bs a t mt)
    (j : Exact pub macros d t mt cs b z mz) :
    Exact pub macros (.seq c d) s m (bs++cs) (a+b) z mz := by
  obtain ⟨es,he,ke⟩ := h
  obtain ⟨fs,hf,kf⟩ := j
  exact ⟨es++fs,.seq he hf,ke.append kf⟩

/-- Sequentially store the guessed words at consecutive addresses. -/
def putBits (m : Memory w) (start : ℕ) : List Bool → Memory w
  | [] => m
  | b :: bs => putBits (Function.update m start (wordBit w b)) (start+1) bs

/-- Sequentially evaluate gate rows, assigning their fresh destinations. -/
def putRows (m : Memory w) (start : ℕ) : List Row → Memory w
  | [] => m
  | r :: rs => putRows (Function.update m start (r.value m)) (start+1) rs

/-- Advice records at the given start and all their source addresses fit. -/
def loadedRows (m : Memory w) (ip : ℕ) : List Row → Prop
  | [] => True
  | r :: rs => r.atAddress m ip ∧ r.left < 2^w ∧ r.right < 2^w ∧ loadedRows m (ip+3) rs

/-- Memory strictly below the first record is independent of all advice words. -/
theorem loadedRows_congr {m m' : Memory w} (ip : ℕ) (rs : List Row)
    (h : ∀ j ≥ ip, m' j = m j) (hs : loadedRows m ip rs) : loadedRows m' ip rs := by
  induction rs generalizing ip with
  | nil => trivial
  | cons r rs ih =>
    rcases hs with ⟨⟨h₀,h₁,h₂⟩, hl, hr, rest⟩
    exact ⟨⟨(h _ le_rfl).trans h₀, (h _ (by omega)).trans h₁, (h _ (by omega)).trans h₂⟩, hl, hr,
      ih _ (fun j hj => h _ (by omega)) rest⟩

variable (pub macros)

/-- The loop over private binary words has exactly one execution for the
specified choices, including its final guard test. -/
theorem guess_loop (d : Frame) (bs : List Bool) (s : Bank w) (m : Memory w) (i start : ℕ)
    (hs : d.stable s) (hi : s 41 = word w i) (hc : s 40 = word w start)
    (hn : i + bs.length = d.guesses) (hbound : d.guesses < 2^w)
    (hspace : start + bs.length < 2^w) :
    ∃ z, Exact pub macros (.whileLt 41 33 guessBody) s m bs (6 * bs.length + 1) z
      (putBits m start bs) ∧ d.stable z ∧ z 40 = word w (start+bs.length) := by
  induction bs generalizing s m i start with
  | nil =>
    have eq : i = d.guesses := by simpa using hn
    have endLoop : ¬s 41 < s 33 := by simp [hi,hs.1.2.1,eq]
    exact ⟨s, ⟨[tick w], .whileDone endLoop, by simp [TraceOK,tick]⟩, hs, by simpa using hc⟩
  | cons b bs ih =>
    have hit : i < d.guesses := by simp at hn; omega
    have guard : s 41 < s 33 := by
      change (s 41).val < (s 33).val
      rw [hi,hs.1.2.1,word_val _ _ (hit.trans hbound),word_val _ _ hbound]
      exact hit
    let e := effect b s m guessBody
    obtain ⟨hs', hc', hi', hm', ht⟩ := guess_effect d s m b hs start i hc hi (by simp at hspace; omega)
    obtain ⟨z,⟨es,hr,he⟩,hstable,hcursor⟩ := ih e.bank e.mem (i+1) (start+1) hs' hi' hc'
      (by simp at hn; omega) (by simp at hspace; omega)
    have step := Runs.whileStep guard (guessBody_runs pub macros b s m) hr
    have tr := (ht.append he).cons_tick
    refine ⟨z, ⟨tick w :: (e.trace ++ es), ?_, ?_⟩, hstable, ?_⟩
    · simpa only [putBits, ← hm'] using step
    · rw [show 6 * (b :: bs).length + 1 = 5 + (6*bs.length+1) + 1 by simp; omega]
      exact tr
    · simpa [Nat.add_assoc, Nat.add_comm 1] using hcursor

/-- The deterministic loop scans the actual three-word gate records.
Writes to the preceding valuation bank preserve the remaining advice. -/
theorem gate_loop (d : Frame) (rs : List Row) (s : Bank w) (m : Memory w) (i start ip : ℕ)
    (hs : d.stable s) (hi : s 41 = word w i) (hc : s 40 = word w start) (hp : s 42 = word w ip)
    (hn : i + rs.length = d.gates) (hbound : d.gates < 2^w)
    (hspace : start + rs.length ≤ ip) (hip : ip + 3 * rs.length < 2^w)
    (ha : loadedRows m ip rs) :
    ∃ z, Exact pub macros (.whileLt 41 32 gateBody) s m [] (14 * rs.length + 1) z
      (putRows m start rs) ∧ d.stable z := by
  induction rs generalizing s m i start ip with
  | nil =>
    have eq : i = d.gates := by simpa using hn
    have endLoop : ¬s 41 < s 32 := by simp [hi,hs.1.1,eq]
    exact ⟨s, ⟨[tick w], .whileDone endLoop, by simp [TraceOK,tick]⟩, hs⟩
  | cons r rs ih =>
    have hit : i < d.gates := by simp at hn; omega
    have guard : s 41 < s 32 := by
      change (s 41).val < (s 32).val
      rw [hi,hs.1.1,word_val _ _ (hit.trans hbound),word_val _ _ hbound]
      exact hit
    rcases ha with ⟨hrow, hl, hright, htail⟩
    let e := effect false s m gateBody
    obtain ⟨hs', hc', hi', hp', hm', ht⟩ := gate_effect d s m hs start i ip hc hi hp r hrow hl hright
      (by simp at hspace hip; omega) (by simp [Nat.mul_succ] at hip; omega)
    have ha' : loadedRows e.mem (ip+3) rs := by
      apply loadedRows_congr _ _ _ htail
      intro j hj
      rw [show e.mem = _ from hm', Function.update_of_ne (by simp at hspace; omega : j ≠ start)]
    obtain ⟨z,⟨es,hr,he⟩,hstable⟩ := ih e.bank e.mem (i+1) (start+1) (ip+3) hs' hi' hc' hp'
      (by simp at hn; omega) (by simp at hspace; omega) (by simp [Nat.mul_succ] at hip; omega) ha'
    have step := Runs.whileStep guard (gateBody_runs pub macros s m) hr
    have tr := (ht.append he).cons_tick
    refine ⟨z, ⟨tick w :: (e.trace ++ es), ?_, ?_⟩, hstable⟩
    · simpa only [putRows, ← hm'] using step
    · rw [show 14 * (r :: rs).length + 1 = 13 + (14*rs.length+1) + 1 by simp; omega]
      exact tr

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BinPacking.CookLevin.OutputOrder
section

namespace OAI

namespace BinPackingGames.Foundations.Complexity.CookLevin.TransitionTemplate

inductive Position where
  | current
  | zero
  | succ (p : Position)
  | pred (p : Position)
  deriving DecidableEq

def Position.eval (cursor : Nat) : Position → Nat
  | .current => cursor
  | .zero => 0
  | .succ p => p.eval cursor + 1
  | .pred p => p.eval cursor - 1

end BinPackingGames.Foundations.Complexity.CookLevin.TransitionTemplate

namespace BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch

open StatementCircuit

namespace Batch

variable {ι : Type*}

end Batch

namespace Fragment

variable {inputs : Nat}

end Fragment

namespace Frame

variable {inputs width oldWidth newWidth : Nat}

end Frame

end BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch

namespace BinPackingGames.Foundations.Complexity.CookLevin.PositionMachine

open Turing MachineComposition TransitionTemplate

section Statements

variable {K Λ σ : Type} [DecidableEq K]

inductive Label where
  | start
  | scan
  | restore
  | finish
  deriving DecidableEq

instance : Fintype Label where
  elems := { .start, .scan, .restore, .finish }
  complete l := by cases l <;> simp

end Statements

end BinPackingGames.Foundations.Complexity.CookLevin.PositionMachine

namespace BinPackingGames.Foundations.Complexity.CookLevin.PostfixAlignment

open StatementCircuit CircuitBatch PostfixModel

variable {ι : Type*}

def exprTokens (wire : ι → Nat) : Expr ι → List Token
  | .input i => [.input (wire i)]
  | .const b => [.const b]
  | .not e => exprTokens wire e ++ [.not]
  | .and e f => exprTokens wire e ++ exprTokens wire f ++ [.and]
  | .or e f => exprTokens wire e ++ exprTokens wire f ++ [.or]

def forestTokens (wire : ι → Nat) (es : List (Expr ι)) : List Token :=
  es.flatMap (exprTokens wire)

@[simp] theorem exprTokens_length (wire : ι → Nat) (e : Expr ι) :
    (exprTokens wire e).length = e.size := by
  induction e <;> simp_all [exprTokens, Expr.size, Nat.add_assoc]

@[simp] theorem exprTokens_rename {κ : Type*} (f : ι → κ) (wire : κ → Nat) (e : Expr ι) :
    exprTokens wire (e.rename f) = exprTokens (fun i => wire (f i)) e := by
  induction e <;> simp_all [Expr.rename, exprTokens]

@[simp] theorem forestTokens_nil (wire : ι → Nat) :
    forestTokens wire ([] : List (Expr ι)) = [] := rfl

@[simp] theorem forestTokens_cons (wire : ι → Nat) (e : Expr ι) (es : List (Expr ι)) :
    forestTokens wire (e :: es) = exprTokens wire e ++ forestTokens wire es := rfl

@[simp] theorem forestTokens_length (wire : ι → Nat) (es : List (Expr ι)) :
    (forestTokens wire es).length = Batch.cost es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [forestTokens_cons, List.length_append, exprTokens_length,
      ih, Batch.cost_cons]

end BinPackingGames.Foundations.Complexity.CookLevin.PostfixAlignment

namespace BinPackingGames.Foundations.Complexity.CookLevin.TransitionTemplate

open Turing StatementCircuit

variable {K : Type} (Γ : K → Type) (σ : Type)

inductive Term where
  | state (v : σ)
  | cell (k : K) (position : Position) (symbol : Option (Γ k))
  | const (value : Bool)
  | not (arg : Term)
  | and (left right : Term)
  | or (left right : Term)
  | atZero (position : Position) (yes no : Term)
  | within (position : Position) (yes no : Term)

variable {Γ σ} [∀ k, DecidableEq (Γ k)]

def Term.instantiate (S cursor : Nat) : Term Γ σ → Expr (InputBit Γ σ S)
  | .state v => .input (.inl v)
  | .cell k p a => if h : p.eval cursor < S then .input (.inr ⟨k, ⟨p.eval cursor, h⟩, a⟩)
      else .const (decide ((none : Option (Γ k)) = a))
  | .const b => .const b
  | .not e => .not (e.instantiate S cursor)
  | .and e f => .and (e.instantiate S cursor) (f.instantiate S cursor)
  | .or e f => .or (e.instantiate S cursor) (f.instantiate S cursor)
  | .atZero p yes no => if p.eval cursor = 0 then yes.instantiate S cursor
      else no.instantiate S cursor
  | .within p yes no => if p.eval cursor < S then yes.instantiate S cursor
      else no.instantiate S cursor

def Term.disjoin : List (Term Γ σ) → Term Γ σ
  | [] => .const false
  | e :: rest => .or e (disjoin rest)

def Term.mux (condition yes no : Term Γ σ) : Term Γ σ :=
  .or (.and condition yes) (.and (.not condition) no)

omit [∀ tape, DecidableEq (Γ tape)] in
@[simp] theorem instantiate_disjoin (S cursor : Nat) (es : List (Term Γ σ)) :
    (Term.disjoin es).instantiate S cursor =
      Expr.disjoin (es.map (Term.instantiate S cursor)) := by
  induction es <;> simp_all [Term.disjoin, Term.instantiate, Expr.disjoin]

omit [∀ tape, DecidableEq (Γ tape)] in
@[simp] theorem instantiate_mux (S cursor : Nat) (c x y : Term Γ σ) :
    (Term.mux c x y).instantiate S cursor =
      Expr.mux (c.instantiate S cursor) (x.instantiate S cursor) (y.instantiate S cursor) := rfl

noncomputable def finiteTable {A B : Type} [Fintype A] [DecidableEq B]
    (f : A → B) (x : A → Term Γ σ) (b : B) : Term Γ σ :=
  Term.disjoin (Finset.univ.toList.map fun a => .and (x a) (.const (decide (f a = b))))

noncomputable def finiteTable₂ {A B C : Type} [Fintype A] [Fintype B] [DecidableEq C]
    (f : A → B → C) (x : A → Term Γ σ) (y : B → Term Γ σ) (c : C) : Term Γ σ :=
  finiteTable (fun p : A × B => f p.1 p.2) (fun p => .and (x p.1) (y p.2)) c

omit [∀ tape, DecidableEq (Γ tape)] in
@[simp] theorem instantiate_table {A B : Type} [Fintype A] [DecidableEq B]
    (S cursor : Nat) (f : A → B) (x : A → Term Γ σ) (b : B) :
    (finiteTable f x b).instantiate S cursor =
      table f (fun a => (x a).instantiate S cursor) b := by
  simp [finiteTable, table, List.map_map, Term.instantiate, Function.comp_def]

omit [∀ tape, DecidableEq (Γ tape)] in
@[simp] theorem instantiate_table₂ {A B C : Type} [Fintype A] [Fintype B] [DecidableEq C]
    (S cursor : Nat) (f : A → B → C) (x : A → Term Γ σ) (y : B → Term Γ σ) (c : C) :
    (finiteTable₂ f x y c).instantiate S cursor =
      table₂ f (fun a => (x a).instantiate S cursor)
        (fun b => (y b).instantiate S cursor) c := by
  simp [finiteTable₂, table₂, Term.instantiate]

structure Data where
  state : σ → Term Γ σ
  cells : ∀ k, Position → Option (Γ k) → Term Γ σ

structure Result (Λ : Type) extends Data (Γ := Γ) (σ := σ) where
  label : Option Λ → Term Γ σ

def initial : Data (Γ := Γ) (σ := σ) where
  state := Term.state
  cells := Term.cell

def read (bits : Data (Γ := Γ) (σ := σ)) (k : K) (p : Position) (a : Option (Γ k)) :
    Term Γ σ :=
  .within p (bits.cells k p a) (.const (decide ((none : Option (Γ k)) = a)))

variable {Λ : Type} [DecidableEq K] [Fintype σ] [DecidableEq σ]
variable [∀ k, Fintype (Γ k)] [DecidableEq Λ]

noncomputable def push (bits : Data (Γ := Γ) (σ := σ)) (k : K) (f : σ → Γ k) :
    Data (Γ := Γ) (σ := σ) where
  state := bits.state
  cells := Function.update bits.cells k (fun p a =>
    .atZero p (finiteTable (fun v => some (f v)) bits.state a) (bits.cells k (.pred p) a))

noncomputable def peek (bits : Data (Γ := Γ) (σ := σ)) (k : K)
    (f : σ → Option (Γ k) → σ) : Data (Γ := Γ) (σ := σ) where
  state := finiteTable₂ f bits.state (read bits k .zero)
  cells := bits.cells

noncomputable def pop (bits : Data (Γ := Γ) (σ := σ)) (k : K)
    (f : σ → Option (Γ k) → σ) : Data (Γ := Γ) (σ := σ) where
  state := finiteTable₂ f bits.state (read bits k .zero)
  cells := Function.update bits.cells k (fun p a => read bits k (.succ p) a)

noncomputable def load (bits : Data (Γ := Γ) (σ := σ)) (f : σ → σ) :
    Data (Γ := Γ) (σ := σ) where
  state := finiteTable f bits.state
  cells := bits.cells

def mux (condition : Term Γ σ) (yes no : Result (Γ := Γ) (σ := σ) Λ) :
    Result (Γ := Γ) (σ := σ) Λ where
  state := fun v => .mux condition (yes.state v) (no.state v)
  cells := fun k p a => .mux condition (yes.cells k p a) (no.cells k p a)
  label := fun l => .mux condition (yes.label l) (no.label l)

noncomputable def compile : TM2.Stmt Γ Λ σ → Data (Γ := Γ) (σ := σ) →
    Result (Γ := Γ) (σ := σ) Λ
  | .push k f next, bits => compile next (push bits k f)
  | .peek k f next, bits => compile next (peek bits k f)
  | .pop k f next, bits => compile next (pop bits k f)
  | .load f next, bits => compile next (load bits f)
  | .branch guard yes no, bits =>
      mux (finiteTable guard bits.state true) (compile yes bits) (compile no bits)
  | .goto label, bits =>
      { toData := bits, label := finiteTable (fun v => some (label v)) bits.state }
  | .halt, bits =>
      { toData := bits, label := fun l => .const (decide ((none : Option Λ) = l)) }

abbrev OutputKind (Γ : K → Type) (Λ σ : Type) :=
  Option Λ ⊕ (σ ⊕ (Σ k, Option (Γ k)))

def select (bits : Result (Γ := Γ) (σ := σ) Λ) : OutputKind Γ Λ σ → Term Γ σ
  | .inl l => bits.label l
  | .inr (.inl v) => bits.state v
  | .inr (.inr ⟨k, a⟩) => bits.cells k .current a

noncomputable def transition (stmt : TM2.Stmt Γ Λ σ) (kind : OutputKind Γ Λ σ) : Term Γ σ :=
  select (compile stmt initial) kind

inductive Global where
  | label (value : Option Λ)
  | data (term : Term Γ σ)
  | const (value : Bool)
  | and (left right : Global)
  | or (left right : Global)

def Global.instantiate (S cursor : Nat) : Global (Γ := Γ) (Λ := Λ) (σ := σ) →
    Expr (ConfigBit Γ Λ σ S)
  | .label l => .input (.inl l)
  | .data e => (e.instantiate S cursor).rename Sum.inr
  | .const b => .const b
  | .and e f => .and (e.instantiate S cursor) (f.instantiate S cursor)
  | .or e f => .or (e.instantiate S cursor) (f.instantiate S cursor)

def Global.disjoin : List (Global (Γ := Γ) (Λ := Λ) (σ := σ)) →
    Global (Γ := Γ) (Λ := Λ) (σ := σ)
  | [] => .const false
  | e :: es => .or e (disjoin es)

omit [∀ tape, DecidableEq (Γ tape)] [DecidableEq K] [Fintype σ] [DecidableEq σ]
  [∀ tape, Fintype (Γ tape)] [DecidableEq Λ] in
@[simp] theorem instantiate_global_disjoin (S cursor : Nat)
    (es : List (Global (Γ := Γ) (Λ := Λ) (σ := σ))) :
    (Global.disjoin es).instantiate S cursor =
      Expr.disjoin (es.map (Global.instantiate S cursor)) := by
  induction es <;> simp_all [Global.disjoin, Global.instantiate, Expr.disjoin]

def self : OutputKind Γ Λ σ → Global (Γ := Γ) (Λ := Λ) (σ := σ)
  | .inl l => .label l
  | .inr (.inl v) => .data (.state v)
  | .inr (.inr ⟨k, a⟩) => .data (.cell k .current a)

variable [Fintype Λ]

noncomputable def sticky (program : Λ → TM2.Stmt Γ Λ σ) (kind : OutputKind Γ Λ σ) :
    Global (Γ := Γ) (Λ := Λ) (σ := σ) :=
  .or (.and (.label none) (self kind))
    (Global.disjoin (Finset.univ.toList.map fun l =>
      .and (.label (some l)) (.data (transition (program l) kind))))

def kindIndexEquiv (indexing : ConfigIndex.Indexing Γ Λ σ) :
    OutputKind Γ Λ σ ≃
      Fin (indexing.labelCount + indexing.stateCount + indexing.symbolCount) :=
  (Equiv.sumCongr indexing.labels (Equiv.sumCongr indexing.states indexing.symbols)).trans
    ((Equiv.sumAssoc (Fin indexing.labelCount) (Fin indexing.stateCount)
      (Fin indexing.symbolCount)).symm.trans
      ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin indexing.symbolCount))).trans
        finSumFinEquiv))

noncomputable def templateBank (indexing : ConfigIndex.Indexing Γ Λ σ)
    (program : Λ → TM2.Stmt Γ Λ σ)
    (i : Fin (indexing.labelCount + indexing.stateCount + indexing.symbolCount)) :
    Global (Γ := Γ) (Λ := Λ) (σ := σ) :=
  sticky program ((kindIndexEquiv indexing).symm i)

@[simp] theorem templateBank_select (indexing : ConfigIndex.Indexing Γ Λ σ)
    (program : Λ → TM2.Stmt Γ Λ σ) (kind : OutputKind Γ Λ σ) :
    templateBank indexing program (kindIndexEquiv indexing kind) = sticky program kind := by
  simp [templateBank]

def outputOrder (indexing : ConfigIndex.Indexing Γ Λ σ) (S : Nat) :
    List (ConfigBit Γ Λ σ S) :=
  (List.finRange (indexing.width S)).map (indexing.configIndexEquiv S).symm

omit [∀ tape, DecidableEq (Γ tape)] [DecidableEq K] [Fintype σ] [DecidableEq σ]
  [∀ tape, Fintype (Γ tape)] [DecidableEq Λ] [Fintype Λ] in
@[simp] theorem outputOrder_length (indexing : ConfigIndex.Indexing Γ Λ σ) (S : Nat) :
    (outputOrder indexing S).length = indexing.width S := by
  simp [outputOrder]

end BinPackingGames.Foundations.Complexity.CookLevin.TransitionTemplate

namespace BinPackingGames.Foundations.Complexity.CookLevin.OutputOrder

open StatementCircuit

variable {K : Type} {Γ : K → Type} {Λ σ : Type}

end BinPackingGames.Foundations.Complexity.CookLevin.OutputOrder

end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchSortCompare
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP.VerifierNetwork

/-- Numeric value of a fixed-width binary record with most significant bit first. -/
def value : {w : ℕ} → (Fin w → Bool) → ℕ
  | 0, _ => 0
  | w + 1, x => (x 0).toNat * 2 ^ w + value (fun i => x i.succ)

/-- All fixed-width records fit in the corresponding range of natural numbers. -/
theorem value_lt {w : ℕ} (x : Fin w → Bool) : value x < 2 ^ w := by
  induction w with
  | zero => simp [value]
  | succ w ih =>
    have h := ih (fun i => x i.succ)
    cases hx : x 0 <;> simp only [value, hx, Bool.toNat_false, Bool.toNat_true,
      zero_mul, one_mul, zero_add, pow_succ] <;> omega

/-- Numeric sorting retains all bits, including fields used to break equal-key ties. -/
theorem value_injective (w : ℕ) : Function.Injective (@value w) := by
  induction w with
  | zero => exact fun _ _ _ => Subsingleton.elim ..
  | succ w ih =>
    intro x y h
    have hx := value_lt (fun i : Fin w => x i.succ)
    have hy := value_lt (fun i : Fin w => y i.succ)
    have hheads : x 0 = y 0 := by
      cases h₀ : x 0 <;> cases h₁ : y 0 <;> simp_all [value]
      omega
    have ht : (fun i : Fin w => x i.succ) = (fun i : Fin w => y i.succ) := by
      apply ih
      simpa only [value, hheads, Nat.add_right_inj] using h
    funext i
    exact Fin.cases hheads (fun j => congrFun ht j) i

def sameBit {ι : Type*} (a b : Expr ι) : Expr ι :=
  .or (.and a b) (.and (.not a) (.not b))

/-- Boolean expression comparing the two complete records. The recursive comparison
occurs only once in each bit's expression. -/
def leExpr {ι : Type*} : {w : ℕ} → (Fin w → ι) → (Fin w → ι) → Expr ι
  | 0, _, _ => .const true
  | _ + 1, x, y =>
    let a : Expr ι := .input (x 0)
    let b : Expr ι := .input (y 0)
    .or (.and (.not a) b) (.and (sameBit a b) (leExpr (fun i => x i.succ) (fun i => y i.succ)))

/-- Multiplexer over expressions. -/
def mux {ι : Type*} (flag yes no : Expr ι) : Expr ι :=
  .or (.and flag yes) (.and (.not flag) no)

end ParseBatchSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryFrame

open ExactQuantumFactoring (BooleanNetwork)
open ExactQuantumFactoring.BooleanNetwork
open BinPackingGames.Foundations.Complexity.CookLevin
open VPVNP.VerifierNetwork (Frame)

def gate {n : ℕ} : (g : Gate) → g.Bounded n → BooleanNetwork n 1
  | .const b, _ => constant b
  | .not j, h => (bit ⟨j,h⟩).bnot
  | .and j k, h => (bit ⟨j,h.1⟩).band (bit ⟨k,h.2⟩)
  | .or j k, h => (bit ⟨j,h.1⟩).bor (bit ⟨k,h.2⟩)

def push {n : ℕ} (g : Gate) (h : g.Bounded n) : BooleanNetwork n (n+1) :=
  (select id).pair (gate g h)

def gates (n : ℕ) : (gs : List Gate) → Ordered n gs →
    BooleanNetwork n (n + gs.length)
  | [], _ => select id
  | g :: gs, h =>
    let hs := (ordered_cons n g gs).mp h
    ((push g hs.1).comp (gates (n+1) gs hs.2)).rewire (Fin.cast (by simp; omega))

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

/-- Compile a frame with named wires to one shared ordinal-indexed network. -/
def network (f : Frame σ τ) : BooleanNetwork (Fintype.card σ) (Fintype.card τ) :=
  (gates _ f.core.fragment.gates f.core.fragment.ordered).rewire f.core.wires

end ResidueEntryFrame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierConjunction
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin

variable {σ : Type*}

/-- Test every member of a fixed finite list of predicates. -/
def every : {k : ℕ} → (Fin k → Expr σ) → Expr σ
  | 0, _ => .const true
  | _+1, f => .and (f 0) (every (fun i => f i.succ))

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalReaderInputs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial VPVNP
open scoped Classical

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type} {G : PaidIdentity K D m}
variable {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
variable {R : CommonField G aux q k s ord}

/-- Sum of the degrees of the actual chosen deformation equations. -/
noncomputable def AdvisedBranch.degreeSum (chart : AdvisedBranch R) : ℕ :=
  ∑ i, (signedEquations chart.E k s ord chart.advice i).totalDegree

/-- A ceiling for each input of the uniform finite-field matrix reader. -/
structure ReaderInputs [Fintype ι] (chart : AdvisedBranch R) (teams r multBits T : ℕ) : Prop where
  parameters : pairedTableParameters (k+1) s ≤ T
  degrees : Nat.clog 2 (chart.degreeSum + 1) ≤ T
  monomials : Nat.clog 2 (batchDegree teams (pairedTableParameters (k+1) s) r k + 1) ≤ T
  fieldBits : Nat.clog 2 (Nat.card chart.E) ≤ T
  gates : adviceGateBudget (2*(k+1)) k s ≤ T
  labels : Fintype.card (G.Entry ⊕ ι) ≤ T
  multiplicities : multBits ≤ T

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyBits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyBits
open scoped Fin.CommRing

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (word word_val TraceOK effect effect_runs)

/-- Consume one Boolean digit and advance its address, power of two, and position. -/
def digitUpdate : Code := .block [.binary .mul 60 59 57, .binary .add 56 56 60,
  .binary .add 57 57 57, .binary .add 50 50 63, .binary .add 55 55 63]

/-- Read and reject a nonbinary digit before arithmetic uses it. -/
def bitBody : Code := .seq (.load 59 50) (.ifLt 63 59 .reject digitUpdate)

/-- Start a subtotal with zero bits, accumulator zero, and place value one. -/
def startWord : Code := .block [.constant 55 0, .constant 56 0, .copy 57 63]

/-- Store the packed word and advance the destination and completed-word counter. -/
def finishWord : Code := .block [.store 53 56, .binary .add 53 53 63, .binary .add 54 54 63]

/-- Pack one word from its low bit upwards. -/
def wordBody : Code := .seq startWord (.seq (.whileLt 55 52 bitBody) finishWord)

/-- For positive width test the highest requested place value. Shifting beyond the
physical word width gives zero, which rejects. Zero requested bits always fit. -/
def widthGuard : Code := .seq (.constant 60 0) (.ifEq 52 60 .nop
  (.seq (.binary .sub 61 52 63) (.seq (.binary .shiftLeft 61 63 61)
    (.ifEq 61 60 .reject .nop))))

/-- Validate the width and pack every claimed subtotal. -/
def pack : Code := .seq widthGuard (.seq (.constant 54 0) (.whileLt 54 51 wordBody))

/-- Bits laid out consecutively in the physical input memory, one full word each. -/
def BitsAt {w : ℕ} (m : Memory w) : ℕ → List Bool → Prop
  | _, [] => True
  | p, b :: bs => (m p).val = b.toNat ∧ BitsAt m (p+1) bs

/-- Register bank agreement outside a finite list of destinations. -/
def Preserves {w : ℕ} (d : List Reg) (s t : Bank w) : Prop := ∀ i ∉ d, t i = s i

/-- Word registers touched by the digit loop. -/
def digitScratch : List Reg := [50,55,56,57,59,60]

/-- Word registers touched by the complete packing fragment. -/
def scratch : List Reg := [50,53,54,55,56,57,59,60,61]

end DiagonalTallyBits

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyBitsLoop
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyBits

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (word word_val TraceOK effect effect_runs)
open VPVNP.TapeWord (value value_lt)

variable {w : ℕ}

/-- The input buffer is a list of consecutive little-endian words. -/
def WordsAt (m : Memory w) : ℕ → List (List Bool) → Prop
  | _, [] => True
  | p, b::bs => BitsAt m p b ∧ WordsAt m (p+b.length) bs

/-- Write the decoded words at successive destination addresses. -/
def outputMemory : Memory w → ℕ → List (List Bool) → Memory w
  | m, _, [] => m
  | m, d, b::bs => outputMemory (Function.update m d (word w (value b))) (d+1) bs

end DiagonalTallyBits

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyBitsWidth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyBits

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (TraceOK effect effect_runs)

/-- Width zero takes the short branch. Positive width performs a highest-bit test. -/
def widthTicks (width : ℕ) := if width = 0 then 3 else 6

end DiagonalTallyBits

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchSort
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP VPVNP.VerifierNetwork VPVNP.RAMSort
open BinPackingGames.Foundations.Complexity.CookLevin

/-- Live bits in a padded batch of fixed-width records. -/
abbrev Pins (b w : ℕ) := Fin (2 ^ b) × Fin w

variable {σ : Type*} [Fintype σ] {b w : ℕ}

def mate (j : ℕ) (hj : j < b) (i : Fin (2 ^ b)) : Fin (2 ^ b) :=
  ⟨partner j i.val, partner_lt i.isLt hj⟩

def flags (j : ℕ) (hj : j < b) : Pins b w ⊕ Fin (2 ^ b) → Expr (Pins b w)
  | .inl z => .input z
  | .inr i => leExpr (fun k => (i, k)) (fun k => (mate j hj i, k))

def move (j : ℕ) (hj : j < b) (dir : ℕ → Bool) (i : Pins b w) :
    Expr (Pins b w ⊕ Fin (2 ^ b)) :=
  let p := mate j hj i.1
  let first := if i.1.val < p.val then dir i.1.val else !(dir i.1.val)
  let own : Expr (Pins b w ⊕ Fin (2 ^ b)) := .input (.inl i)
  let other : Expr (Pins b w ⊕ Fin (2 ^ b)) := .input (.inl (p, i.2))
  if first then mux (.input (.inr i.1)) own other else mux (.input (.inr i.1)) other own

/-- One addressed comparator layer. The first expression batch computes the
comparison flags. The second reads them by fanout to route each payload bit. -/
noncomputable def layer (f : Frame σ (Pins b w)) (j : ℕ) (hj : j < b)
    (dir : ℕ → Bool) : Frame σ (Pins b w) := (f.step (flags j hj)).step (move j hj dir)

/-- Compile the decreasing strides of one Batcher merge phase. -/
noncomputable def strides (dir : ℕ → Bool) : (k : ℕ) → k ≤ b →
    Frame σ (Pins b w) → Frame σ (Pins b w)
  | 0, _, f => f
  | k + 1, hk, f => strides dir k (by omega) (layer f k (by omega) dir)

/-- Compile all phases in increasing order of block size. -/
noncomputable def phases : (k : ℕ) → k ≤ b → Frame σ (Pins b w) → Frame σ (Pins b w)
  | 0, _, f => f
  | k + 1, hk, f => strides (phaseDirection (k + 1)) (k + 1) hk (phases k (by omega) f)

end ParseBatchSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchLookup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLookup

open BorderVNP.ParseBatchSort

/-- Concatenate high bits with a lower field. The width is written with the lower field
first in the addition so that recursion exposes the high bits in order. -/
def prepend {α : Type*} {w : ℕ} : {a : ℕ} → (Fin a → α) → (Fin w → α) → Fin (w + a) → α
  | 0, _, tail => tail
  | _ + 1, head, tail => Fin.cons (head 0) (prepend (fun i => head i.succ) tail)

end ParseBatchLookup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierCountWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchCounts

open ParseBatchSort VPVNP.VerifierNetwork

/-- The standard numerical enumeration of fixed-width, most-significant-first words. -/
noncomputable def numberWords (w : ℕ) : (Fin w → Bool) ≃ Fin (2^w) :=
  Equiv.ofBijective (fun v => ⟨value v, value_lt v⟩) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ e => value_injective w (congrArg Fin.val e), by simp⟩

@[simp] theorem value_encode {w : ℕ} (i : Fin (2^w)) :
    value ((numberWords w).symm i) = i.val :=
  congrArg Fin.val ((numberWords w).apply_symm_apply i)

def cat {T : Type*} {w : ℕ} : {a : ℕ} → (Fin a → T) → (Fin w → T) → Fin (w+a) → T
  | 0, _, tail => tail
  | _+1, head, tail => Fin.cons (head 0) (cat (fun i => head i.succ) tail)

def suffix {w : ℕ} : (a : ℕ) → Fin w → Fin (w+a)
  | 0, i => i
  | a+1, i => (suffix a i).succ

theorem cat_suffix {T : Type*} {a w : ℕ} (v : Fin a → T) (t : Fin w → T) (j : Fin w) :
    cat v t (suffix a j) = t j := by
  induction a with
  | zero => rfl
  | succ a ih => simpa [cat, suffix] using ih (fun i => v i.succ)

/-- Padding tag, parameter label, end-marker tag, and claimed sorted position. -/
def word {T : Type*} {a b : ℕ} (pad : T) (label : Fin a → T) (endTag : T) (pos : Fin b → T) :
    Fin ((b+1+a)+1) → T := Fin.cons pad (cat label (Fin.cons endTag pos))

/-- The end marker bit sits just after the label. -/
def tagPin (a b : ℕ) : Fin ((b+1+a)+1) := (suffix a (0 : Fin (b+1))).succ

/-- Payload bits carry the candidate position within the complete sorted array. -/
def positionPin (a b : ℕ) (j : Fin b) : Fin ((b+1+a)+1) := (suffix a j.succ).succ

@[simp] theorem word_tag {T : Type*} {a b : ℕ} (p : T) (l : Fin a → T) (m : T) (v : Fin b → T) :
    word p l m v (tagPin a b) = m := by simp [word, tagPin, cat_suffix]

@[simp] theorem word_position {T : Type*} {a b : ℕ} (p : T) (l : Fin a → T) (m : T)
    (v : Fin b → T) (j : Fin b) : word p l m v (positionPin a b j) = v j := by
  simp [word, positionPin, cat_suffix]

end ParseBatchCounts

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchWordArithmetic
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ : Type*} {w : ℕ}

/-- Unsigned numerical interpretation of a word of Boolean formulas. -/
def wordValue (z : σ → Bool) (a : Fin w → Expr σ) : ℕ := value (fun i => (a i).eval z)

def xorBit (a b : Expr σ) : Expr σ := .and (.or a b) (.not (.and a b))

def nextCarry (a b c : Expr σ) : Expr σ :=
  .or (.and a b) (.and (.or a b) c)

/-- Carry out of a pair of words with a specified initial carry. -/
def carryWord (cin : Bool) : {w : ℕ} → (Fin w → Expr σ) → (Fin w → Expr σ) → Expr σ
  | 0, _, _ => .const cin
  | _+1, a, b => nextCarry (a 0) (b 0) (carryWord cin (fun i => a i.succ) (fun i => b i.succ))

/-- The low bits of a sum with a specified carry into the least significant bit. -/
def sumWord (cin : Bool) : {w : ℕ} → (Fin w → Expr σ) → (Fin w → Expr σ) → Fin w → Expr σ
  | 0, _, _ => fun i => i.elim0
  | _+1, a, b =>
    let atail := fun i => a i.succ
    let btail := fun i => b i.succ
    Fin.cons (xorBit (xorBit (a 0) (b 0)) (carryWord cin atail btail))
      (sumWord cin atail btail)

/-- Addition of two unsigned binary records. -/
def addWord (a b : Fin w → Expr σ) : Fin w → Expr σ := sumWord false a b

/-- Unsigned subtraction in two's complement, including the final carry into the low bit. -/
def subWord (a b : Fin w → Expr σ) : Fin w → Expr σ :=
  sumWord true a (fun i => .not (b i))

def firstBit : {w : ℕ} → (Fin w → Expr σ) → Expr σ
  | 0, _ => .const false
  | _+1, a => a 0

/-- Shift left by one. This is just rewiring followed by a zero in the low position. -/
def doubleWord : {w : ℕ} → (Fin w → Expr σ) → Fin w → Expr σ
  | 0, _ => fun i => i.elim0
  | _+1, a =>
    let tail := fun i => a i.succ
    Fin.cons (firstBit tail) (doubleWord tail)

end ParseBatchSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchRawWord
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VerifierNetwork ParseBatchSort

/-- A constant width-`w` word in most-significant-bit-first order. -/
def constWord {ι : Type*} (w a : ℕ) : Fin w → Expr ι :=
  fun i => .const (a.testBit (w-1-i.val))

end ParseRecords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueIndexScale
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueIndex

open VPVNP.VerifierNetwork ParseBatchSort ParseRecords
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

variable {I : Type*} [Fintype I] {w : ℕ}

def digit (q : ℕ) (i : I) : Fin w → Expr ((I × Fin w) ⊕ (I × Fin w)) :=
  let acc : Fin w → Expr ((I × Fin w) ⊕ (I × Fin w)) := fun j => .input (.inr (i,j))
  let src : Fin w → Expr ((I × Fin w) ⊕ (I × Fin w)) := fun j => .input (.inl (i,j))
  if q % 2 = 1 then addWord (doubleWord acc) src else doubleWord acc

/-- Horner multiplication of every word by the same fixed `t`-bit natural number.
Each Horner step has its own gates and shares the preceding accumulator. -/
noncomputable def scale (I : Type*) [Fintype I] (w : ℕ) :
    ℕ → ℕ → Frame (I × Fin w) (I × Fin w)
  | 0, _ => (Frame.initial id).step fun _ => .const false
  | t+1, q => (scale I w t (q / 2)).withInput.step fun (i,j) => digit q i j

end ResidueIndex

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchExprSubstitution
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin

variable {ι κ : Type*} {w : ℕ}

/-- Replace each input pin by a supplied Boolean expression. -/
def plugExpr (f : ι → Expr κ) : Expr ι → Expr κ
  | .input i => f i
  | .const b => .const b
  | .not e => .not (plugExpr f e)
  | .and e g => .and (plugExpr f e) (plugExpr f g)
  | .or e g => .or (plugExpr f e) (plugExpr f g)

/-- Compare the values of two computed words. -/
def wordLE (a b : Fin w → Expr ι) : Expr ι :=
  plugExpr (Sum.elim a b) (leExpr (fun k => Sum.inl k) (fun k => Sum.inr k))

end ParseBatchSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierCountArithmetic
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchCounts

open BorderVNP.ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {k b : ℕ}

/-- Key, count-selector (false for rank), and MSB-first bit position. -/
abbrev ArithmeticPin (k b : ℕ) := Fin k × Bool × Fin b

/-- Previous key, with zero used at the left boundary. -/
def previousKey (i : Fin k) : Fin k := ⟨i.val - 1, by have := i.isLt; omega⟩

def extendedWord (i : Fin k) (count : Bool) : Fin (b + 1) → Expr (ArithmeticPin k b) :=
  Fin.cons (.const false) (fun j => .input (i, count, j))

def expected (i : Fin k) : Fin (b + 1) → Expr (ArithmeticPin k b) :=
  if i.val = 0 then extendedWord i true
  else sumWord true (extendedWord (previousKey i) false) (extendedWord i true)

def checkKey (i : Fin k) : Expr (ArithmeticPin k b) :=
  .and (wordLE (extendedWord i false) (expected i)) (wordLE (expected i) (extendedWord i false))

def allKeys (k b : ℕ) : Expr (ArithmeticPin k b) :=
  .not (StatementCircuit.Expr.disjoin (List.ofFn fun i : Fin k => .not (checkKey i)))

/-- Physical verification of the entire binary histogram, with one designated output. -/
noncomputable def countArithmeticFrame (k b : ℕ) : Frame (ArithmeticPin k b) Unit :=
  (Frame.initial id).step fun _ => allKeys k b

end ParseBatchCounts

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMLoad
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ}

/-- A bit scan changes only its own interval. -/
theorem putBits_outside (m : Memory w) (start : ℕ) (bs : List Bool) (j : ℕ)
    (hj : j < start ∨ start + bs.length ≤ j) : putBits m start bs j = m j := by
  induction bs generalizing m start with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at hj
    rw [putBits, ih _ _ (by omega), Function.update_of_ne (by omega : j ≠ start)]

/-- Every bit is stored in the designated word of the input interval. -/
theorem putBits_get (m : Memory w) (start : ℕ) (bs : List Bool) (i : Fin bs.length) :
    putBits m start bs (start+i.val) = wordBit w bs[i.val] := by
  induction bs generalizing m start with
  | nil => exact i.elim0
  | cons b bs ih =>
    rcases i with ⟨i,hi⟩
    cases i with
    | zero =>
      rw [putBits, putBits_outside _ _ _ _ (Or.inl (by simp))]
      simp
    | succ j =>
      have hj : j < bs.length := by simpa using hi
      simpa only [putBits, List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 j] using
        ih (Function.update m start (wordBit w b)) (start+1) ⟨j,hj⟩

/-- The memory initially contains both constant bits and the query. -/
def queryLoaded (m : Memory w) (base : ℕ) (x : Fin u → Bool) : Prop :=
  (∀ b : Bool, m (base+b.toNat) = wordBit w b) ∧
  ∀ i, m (base+2+i.val) = wordBit w (x i)

/-- Appending a complete private guess vector produces exactly the input
valuation expected by the shared gate evaluator. -/
theorem putBits_knows (m : Memory w) (base : ℕ) (x : Fin u → Bool) (y : Fin v → Bool)
    (hx : queryLoaded m base x) :
    Knows base x y Fin.elim0 (putBits m (base+2+u) (List.ofFn y)) := by
  intro r
  cases r with
  | const b =>
    change putBits m _ _ (base+b.toNat) = _
    rw [putBits_outside _ _ _ _ (Or.inl (by cases b <;> simp <;> omega))]
    exact hx.1 b
  | var t =>
    cases t with
    | inl i =>
      change putBits m _ _ (base+2+i.val) = _
      rw [putBits_outside _ _ _ _ (Or.inl (by omega))]
      exact hx.2 i
    | inr j =>
      have h := putBits_get m (base+2+u) (List.ofFn y) ⟨j.val, by simp⟩
      simpa [address, Ref.read] using h
  | gate i => exact i.elim0

/-- Gate writes change only their consecutive output cells. -/
theorem putRows_outside (m : Memory w) (start : ℕ) (rs : List Row) (a : ℕ)
    (h : a < start ∨ start+rs.length ≤ a) : putRows m start rs a = m a := by
  induction rs generalizing start m with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.length_cons] at h
    rw [putRows,ih _ _ (by omega),Function.update_of_ne (by omega)]

/-- Sequential scans can be split at any gate boundary. -/
theorem putRows_append (m : Memory w) (start : ℕ) (a b : List Row) :
    putRows m start (a++b) = putRows (putRows m start a) (start+a.length) b := by
  induction a generalizing m start with
  | nil => simp [putRows]
  | cons r rs ih => simp [putRows, ih, Nat.add_assoc, Nat.add_comm 1]

/-- Scanning the three-word advice for the given shared-gate program computes
the same memory as its typed, snoc-indexed execution. -/
theorem putRows_typed (m : Memory w) (base : ℕ) (p : Program (Fin u ⊕ Fin v) k) :
    putRows m (gateBase base u v) (List.ofFn (rows base p)) = executeGates base m p := by
  induction p with
  | nil => simp [rows, putRows, executeGates]
  | snoc p r ih =>
    simp only [rows, List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append,
      putRows_append, putRows, List.length_ofFn, ih, executeGates]

/-- All gates reference only cells within the finite valuation bank. -/
theorem rows_addresses (base : ℕ) (p : Program (Fin u ⊕ Fin v) k) (i : Fin k) :
    (rows base p i).left < gateBase base u v + k ∧
      (rows base p i).right < gateBase base u v + k := by
  induction p with
  | nil => exact i.elim0
  | @snoc k p g ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [rows, Fin.snoc_last]
      cases g with
      | and a b => exact ⟨(address_lt base a).trans (by omega), (address_lt base b).trans (by omega)⟩
      | not a => exact ⟨(address_lt base a).trans (by omega), (address_lt base a).trans (by omega)⟩
    · simp only [rows, Fin.snoc_castSucc]
      exact ⟨(ih j).1.trans (by omega),(ih j).2.trans (by omega)⟩

/-- Serialize the gate records as three words per gate. -/
def adviceData (rs : List Row) : List (Word w) :=
  rs.flatMap fun r => [word w r.left, word w r.right, wordBit w r.invert]

/-- A packed advice array supplies exactly the required sequential records. -/
theorem loadedRows_of_packed (m : Memory w) (a : ℕ) (rs : List Row)
    (hdata : ∀ i : Fin (adviceData (w := w) rs).length, m (a+i.val) = (adviceData rs)[i.val])
    (hfit : ∀ r ∈ rs, r.left < 2^w ∧ r.right < 2^w) : loadedRows m a rs := by
  induction rs generalizing a with
  | nil => trivial
  | cons r rs ih =>
    have hrow := hfit r (by simp)
    have get (i : ℕ) (hi : i < 3) := hdata ⟨i, by simp [adviceData]; omega⟩
    refine ⟨⟨?_,?_,?_⟩,hrow.1,hrow.2,ih (a+3) ?_ (fun z hz => hfit z (by simp [hz]))⟩
    · simpa [adviceData] using get 0 (by decide)
    · simpa [adviceData] using get 1 (by decide)
    · simpa [adviceData] using get 2 (by decide)
    · intro i
      have hi := i.isLt
      have h := hdata ⟨i.val+3, by simp [adviceData] at hi ⊢; omega⟩
      simpa [adviceData, Nat.add_assoc, Nat.add_comm 3] using h

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMEvaluate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

/-- Six native operand words for the selected bit verifier. -/
def frame (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k) : Frame :=
  ⟨k,v,advice,base,address base c.output,u⟩

/-- Memory supplies the compiled gate records packed in consecutive words. -/
def hasAdvice (m : Memory w) (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k) : Prop :=
  let data := adviceData (w := w) (List.ofFn (rows base c.program))
  ∀ i : Fin data.length, m (advice+i.val) = data[i.val]

/-- Each of the six operands and the compiled advice fit, so the gate reader
reaches the designated value after the two complete loops. Its count of ordinary
instructions is exact for each private tape, independently of its bits. -/
theorem evaluate_stores_preserves (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k)
    (x : Fin u → Bool) (y : Fin v → Bool) (s : Bank w) (m : Memory w)
    (hf : (frame base advice c).fits w) (hs : (frame base advice c).loaded s)
    (hx : queryLoaded m base x) (ha : hasAdvice m base advice c) :
    ∃ z mz, Exact pub macros evaluate s m (List.ofFn y) (6*v+14*k+11) z mz ∧
      z 42 = wordBit w (c.eval (Sum.elim x y)) ∧ z 38 = 1 ∧
      Knows base x y (c.program.run (Sum.elim x y)) mz ∧
      ∀ a, a < base+2+u ∨ gateBase base u v+k ≤ a → mz a = m a := by
  let d := frame base advice c
  let bs := List.ofFn y
  let rs := List.ofFn (rows base c.program)
  let start := base + 2 + u
  let dest := gateBase base u v
  have hspace : dest + k ≤ advice := hf.1
  have hlimit : advice + 3*k < 2^w := hf.2
  have hword : 1 < 2^w := by dsimp only [dest,gateBase] at hspace; omega
  let e := effect false s m setup
  obtain ⟨hstable,hcursor,hcounter,hmem,htrace⟩ := setup_effect d s m hs
  have hsetup : Exact pub macros setup s m [] 6 e.bank m :=
    ⟨e.trace, by simpa only [hmem] using setup_runs pub macros s m, htrace⟩
  obtain ⟨t,hrguess,ht,hc⟩ := guess_loop pub macros d bs e.bank m 0 start hstable hcounter hcursor
    (by simp [d,frame,bs]) (by dsimp only [d,frame,dest,gateBase] at *; omega)
    (by simp [bs,start]; dsimp only [dest,gateBase] at hspace; omega)
  let mt := putBits m start bs
  let t₁ := Function.update t (41 : Reg) (t 39)
  let t₂ := Function.update t₁ (42 : Reg) (t₁ 34)
  have cp₁ : Exact pub macros (.copy 41 39) t mt [] 1 t₁ mt :=
    ⟨_, Runs.localStep mt rfl rfl, by simp [TraceOK,tick]⟩
  have cp₂ : Exact pub macros (.copy 42 34) t₁ mt [] 1 t₂ mt :=
    ⟨_, Runs.localStep mt rfl rfl, by simp [TraceOK,tick]⟩
  have ht₂ : d.stable t₂ := by
    rcases ht with ⟨⟨h₀,h₁,h₂,h₃,h₄,h₅⟩,h₆,h₇⟩
    simp [Frame.stable, Frame.loaded, t₂, t₁, Function.update,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇]
  have hi₂ : t₂ 41 = word w 0 := by simp [t₂,t₁,Function.update,ht.2.2]
  have hc₂ : t₂ 40 = word w dest := by simpa [t₂,t₁,Function.update,dest,gateBase,start,bs] using hc
  have hp₂ : t₂ 42 = word w advice := by simpa [t₂,t₁,Function.update] using (show t 34 = word w advice from ht.1.2.2.1)
  have hrows : loadedRows mt advice rs := by
    apply loadedRows_congr _ _ (fun j hj => putBits_outside m start bs j (Or.inr (by
      simp [bs,start]; dsimp only [dest,gateBase] at hspace; omega)))
    apply loadedRows_of_packed m advice rs ha
    intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    have h := rows_addresses base c.program i
    change _ < dest+k ∧ _ < dest+k at h
    exact ⟨h.1.trans_le (by omega),h.2.trans_le (by omega)⟩
  obtain ⟨z,hgate,hz⟩ := gate_loop pub macros d rs t₂ mt 0 dest advice ht₂ hi₂ hc₂ hp₂
    (by simp [rs,d,frame]) (by dsimp only [d,frame]; omega) (by simpa [rs] using hspace)
    (by simpa [rs] using hlimit) hrows
  let mz := putRows mt dest rs
  let z' := Function.update z (42 : Reg) (mz (z 36).val)
  have hload : Exact pub macros (.load 42 36) z mz [] 1 z' mz :=
    ⟨_,Runs.load pub macros _ _ z mz,by simp [TraceOK]⟩
  have full := hsetup.seq (hrguess.seq (cp₁.seq (cp₂.seq (hgate.seq hload))))
  refine ⟨z',mz,?_,?_,?_,?_,?_⟩
  · convert full using 1 <;> simp [evaluate,Code.block,bs,rs]
    omega
  · have houtput := read_output hword (putBits_knows m base x y hx) c
    have haddr := address_lt base c.output
    have hreg : z 36 = word w (address base c.output) := hz.1.2.2.2.2.1
    rw [show z' 42 = mz (z 36).val by simp [z'], hreg, word_val _ _ (by change _ < dest+k at haddr; omega)]
    exact (congrFun (putRows_typed mt base c.program) _).trans houtput
  · simp [z',hz.2.1]
  · change Knows base x y _ (putRows mt (gateBase base u v) (List.ofFn (rows base c.program)))
    rw [putRows_typed]
    exact executeGates_correct hword (putBits_knows m base x y hx) c.program

  · intro a ha
    change putRows mt dest rs a = m a
    rw [putRows_outside mt dest rs a (by simp [dest,rs,gateBase] at *; omega)]
    exact putBits_outside m start bs a (by simp [start,bs,gateBase] at *; omega)

/-- Normal execution materializes every shared input and output wire, including
those read by a subsequent multi-output decoder. -/
theorem evaluate_stores (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k)
    (x : Fin u → Bool) (y : Fin v → Bool) (s : Bank w) (m : Memory w)
    (hf : (frame base advice c).fits w) (hs : (frame base advice c).loaded s)
    (hx : queryLoaded m base x) (ha : hasAdvice m base advice c) :
    ∃ z mz, Exact pub macros evaluate s m (List.ofFn y) (6*v+14*k+11) z mz ∧
      z 42 = wordBit w (c.eval (Sum.elim x y)) ∧ z 38 = 1 ∧
      Knows base x y (c.program.run (Sum.elim x y)) mz := by
  obtain ⟨z,mz,r,b,one,values,_⟩ := evaluate_stores_preserves pub macros base advice c x y s m hf hs hx ha
  exact ⟨z,mz,r,b,one,values⟩

/-- Normal evaluation returns the circuit's selected output in register 42. -/
theorem evaluate_checked (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k)
    (x : Fin u → Bool) (y : Fin v → Bool) (s : Bank w) (m : Memory w)
    (hf : (frame base advice c).fits w) (hs : (frame base advice c).loaded s)
    (hx : queryLoaded m base x) (ha : hasAdvice m base advice c) :
    ∃ z mz, Exact pub macros evaluate s m (List.ofFn y) (6*v+14*k+11) z mz ∧
      z 42 = wordBit w (c.eval (Sum.elim x y)) ∧ z 38 = 1 := by
  obtain ⟨z,mz,run,answer,one,_⟩ := evaluate_stores pub macros base advice c x y s m hf hs hx ha
  exact ⟨z,mz,run,answer,one⟩

/-- A verifier returning one passes the guard and the physical program accepts
after precisely the advertised number of ticks. -/
theorem reader_accepts (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k)
    (x : Fin u → Bool) (y : Fin v → Bool) (s : Bank w) (m : Memory w)
    (hf : (frame base advice c).fits w) (hs : (frame base advice c).loaded s)
    (hx : queryLoaded m base x) (ha : hasAdvice m base advice c) (hy : c.eval (Sum.elim x y) = true) :
    ∃ es, TeamRAM.execute (machine.fetch pub macros) ⟨0,s⟩ m (es.map TeamRAM.Event.choices) = some es ∧
      TraceOK es (List.ofFn y) (ticks k v) := by
  obtain ⟨z,mz,⟨es,run,htr⟩,hz,hone⟩ := evaluate_checked pub macros base advice c x y s m hf hs hx ha
  have accept : z 42 = z 38 := by rw [hz,hone,hy]; rfl
  have ok : Runs pub macros (.ifEq 42 38 .nop .reject) z mz [tick w,tick w] z mz :=
    .ifEq (by rw [ite_eq_left accept]; exact Runs.localStep mz rfl rfl)
  have whole : Runs pub macros reader s m (es++[tick w,tick w]) z mz := .seq run ok
  have finalTrace : TraceOK [tick w,tick w] [] 2 := by simp [TraceOK,tick]
  exact ⟨_,whole.execute,by simpa [ticks,Nat.add_assoc] using htr.append finalTrace⟩

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BurstRAM RoutingISA

variable {w : ℕ} {S : Type*}

/-- A native instruction does not call a private machine with a separate choice tape. -/
def ordinary (i : TeamRAM.Instr w S) : Bool :=
  match i with
  | .call .. => false
  | _ => true

theorem guess_agrees (i : TeamRAM.Instr w S) (h : ordinary i = true)
    {bs cs rest rest' : List Bool} {old : List (Word w)} {v v' : S × TeamRAM.Sign}
    (hb : i.advance bs old = some v) (hc : i.advance cs old = some v')
    (ht : bs ++ rest = cs ++ rest') : bs = cs := by
  cases i with
  | accept | reject => contradiction
  | call => contradiction
  | localStep | load | store =>
    cases bs <;> cases cs <;> first | rfl | contradiction
  | choose f =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      cases cs with
      | nil => contradiction
      | cons c cs =>
        cases bs <;> cases cs <;> first | contradiction | simpa using (List.cons.inj ht).1

/-- Native execution without private calls has at most one terminating trace
compatible with a given extended stream of binary guesses. -/
theorem native_unique {P : S → TeamRAM.Instr w S} (ordinaryTable : ∀ s, ordinary (P s) = true)
    {s m es t mt} (a : NativePrefix P s m es t mt) (endA : P t = .accept)
    {fs z mz} (b : NativePrefix P s m fs z mz) (endB : P z = .accept)
    {tail tail' : List Bool}
    (shared : es.flatMap TeamRAM.Event.choices ++ tail = fs.flatMap TeamRAM.Event.choices ++ tail') :
    es = fs ∧ t = z ∧ mt = mz := by
  induction a generalizing fs z mz tail tail' with
  | nil =>
    cases b with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons ha _ _ => simp [endA,TeamRAM.Instr.action] at ha
  | @cons s m act bits next sign rs t mt ha hs _ ih =>
    cases b with
    | nil => simp [endB,TeamRAM.Instr.action] at ha
    | @cons _ _ act' bits' next' sign' rs' _ _ ha' hs' run' =>
      have he := Option.some.inj (ha.symm.trans ha')
      subst act'
      simp only [List.flatMap_cons, List.append_assoc] at shared
      obtain rfl := guess_agrees (P s) (ordinaryTable s) hs hs' shared
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans hs'))
      obtain ⟨rfl,rfl,rfl⟩ := ih endA run' endB (List.append_cancel_left shared)
      exact ⟨rfl,rfl,rfl⟩

/-- An execution of a whole structured program ends at the last native PC
with the very same post-state. -/
theorem at_last {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (r : Runs pub macros c s m es t mt) :
    NativePrefix (c.program.fetch pub macros) ⟨0,s⟩ m es ⟨Fin.last c.slots,t⟩ mt := by
  let lab (i : ℕ) : Fin (c.slots+1) := ⟨min i c.slots, by omega⟩
  have hc : Contains c.row lab 0 c.slots c := by
    intro i _ hi
    have hlt : i < c.slots := by omega
    simp [lab, Code.row, min_eq_left hlt.le, hlt]
  have h := r.nativePrefix c.row lab hc
  rw [show fetch c.row pub macros = c.program.fetch pub macros by funext q; exact fetch_row c pub macros q] at h
  simpa only [show lab 0 = 0 by ext; simp [lab], show lab c.slots = Fin.last c.slots by ext; simp [lab]] using h

/-- For an all-ordinary opcode table, structured returns on compatible guess
streams agree, including final registers. -/
theorem unique_returns {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} (h : ∀ pc, c.program.tag pc = .native)
    {s m es t mt} (a : Runs pub macros c s m es t mt)
    {fs z mz} (b : Runs pub macros c s m fs z mz) {tail tail' : List Bool}
    (shared : es.flatMap TeamRAM.Event.choices ++ tail = fs.flatMap TeamRAM.Event.choices ++ tail') :
    es = fs ∧ t = z ∧ mt = mz := by
  have ordinaryTable (q) : ordinary (c.program.fetch pub macros q) = true := by
    simp only [TeamOpcode.Program.fetch,h]
    split
    · cases ((c.program.base.code q.pc).resize w).runLogged pub q.logged <;> simp [TeamOpcode.nativeAction,ordinary]
      rename_i result
      cases result <;> rfl
    · rfl
  obtain ⟨he, hs, hm⟩ := native_unique ordinaryTable (at_last a) (c.fetch_finish pub macros t)
    (at_last b) (c.fetch_finish pub macros z) shared
  exact ⟨he,congrArg TeamOpcode.State.reg hs,hm⟩

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMGather
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA

/-- Initialize the valuation bank with its two constants and calculate the address
of the gather list immediately following the gate records. -/
def gatherSetup : Code := .block [
  .constant 38 1, .constant 39 0, .copy 40 35, .store 40 39,
  .binary .add 40 40 38, .store 40 38, .binary .add 40 40 38,
  .constant 42 3, .binary .mul 42 32 42, .binary .add 42 34 42, .copy 41 39]

/-- Gather a bit from the indicated actual shared address. -/
def gatherBody : Code := .block [
  .load 43 42, .load 44 43, .store 40 44,
  .binary .add 40 40 38, .binary .add 42 42 38, .binary .add 41 41 38]

/-- Materialize the full query using the number of bits in the installed frame. -/
def gather : Code := .seq gatherSetup (.whileLt 41 37 gatherBody)

variable {w : ℕ}

/-- The two constant writes at the start of the valuation bank. -/
def setConstants (m : Memory w) (base : ℕ) : Memory w :=
  Function.update (Function.update m base 0) (base+1) 1

/-- The input lists are an address stream and a canonical bit at each referenced
physical source. -/
def sourcesAt (m : Memory w) (ip : ℕ) : List (ℕ × Bool) → Prop
  | [] => True
  | (addr,b)::xs => m ip = word w addr ∧ addr < 2^w ∧ m addr = wordBit w b ∧ sourcesAt m (ip+1) xs

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyBitsPack
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyBits

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (word word_val TraceOK)
open VPVNP.TapeWord (value value_lt)

variable {w : ℕ}

/-- The exact number of ticks through the width guard, setup, and both packing loops. -/
def ticks (count width : ℕ) := widthTicks width + 1 + (count*(8*width+8)+1)

end DiagonalTallyBits

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryAdviceStripe
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvice

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Read geometry locations and form the processor stride and occupied bit count. -/
def beginStripe : Code := .block [
  .constant 0 0,.constant 1 1,.constant 17 2,
  readFrame 2 62 63 1,readFrame 3 62 63 2,readFrame 4 62 63 3,readFrame 5 62 63 4,
  readFrame 6 62 63 96,readFrame 7 62 63 97,readFrame 8 62 63 98,
  readFrame 9 62 63 100,readFrame 10 62 63 101,
  .binary .sub 11 2 1,.binary .mul 11 11 5,.binary .mul 16 4 17,.binary .add 11 16 11,
  .binary .mul 12 9 10,.copy 13 0]

end GeometryAdvice

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMPayload
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ}

/-- The six word operands consumed by the fixed entry evaluator. -/
def headerWords (w : ℕ) (d : Frame) : List (Word w) :=
  [word w d.gates,word w d.guesses,word w d.advice,word w d.base,word w d.output,word w d.query]

/-- The single packed literal payload: frame words, gate records, gather addresses. -/
def payload (w base start : ℕ) (c : Circuit (Fin u ⊕ Fin v) k) (src : Fin u → ℕ) : List (Word w) :=
  headerWords w (frame base (start+6) c) ++
    adviceData (List.ofFn (rows base c.program)) ++ List.ofFn (word w ∘ src)

/-- All words are present in memory at successive addresses. -/
def Words (m : Memory w) (start : ℕ) (xs : List (Word w)) : Prop :=
  ∀ i : Fin xs.length, m (start+i.val) = xs[i.val]

/-- The list of address/bit pairs is independent of private branch choices. -/
def pairs (src : Fin u → ℕ) (x : Fin u → Bool) : List (ℕ × Bool) :=
  List.ofFn (fun i => (src i,x i))

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMStage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM VPVNP.BooleanTranscript RoutingISA

/-- Load a shared frame word through register 47, using 60 as address scratch. -/
def readField (dst : Reg) (f : Word 8) : Code := .block [
  .constant 60 f, .binary .add 60 47 60, .load dst 60]

/-- Complete register initialization for the existing ordinary bit-packing routine. -/
def packRegisters : Code := .block [
  readField 50 28, readField 53 19, readField 51 29, readField 52 30,
  .copy 48 53, .constant 63 1]

/-- Get the public frame address before reading any shared header word. -/
def beginPack : Code := .seq (.publicWord 47 0) packRegisters

/-- Load one decoded operand, retaining the pointer to the next operand. -/
def operand (r : Reg) : Code := .seq (.load r 48) (.binary .add 48 48 63)

/-- Read the six operands from the front of the packed literal data. -/
def loadHeader : Code := .block [operand 32, operand 33, operand 34, operand 35, operand 36, operand 37]

/-- Before entry evaluation the team runs only fixed finite operations. -/
def prepare : Code := .seq beginPack (.seq DiagonalTallyBits.pack (.seq loadHeader gather))

/-- The complete staged reader, including its residue query's final true-bit guard. -/
def stagedReader : Code := .seq prepare reader

variable {w u v k : ℕ}

/-- Physical memory frame operands for the packed, delivered bit payload. -/
def packFrame (pub : Arg → Word w) (m : Memory w) (dense start count : ℕ) : Prop :=
  let b := (pub 0).val
  m (b+28) = word w dense ∧ m (b+19) = word w start ∧
    m (b+29) = word w count ∧ m (b+30) = word w w

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedScan
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM Finset

/-- Natural image of one unsigned cursor increment. -/
def increment (r : Reg) (z : NatState) : NatState :=
  ⟨Function.update z.reg r (z.reg r + 1), z.mem⟩

/-- The callback must preserve the cursor and its unit increment register
and establish the next invariant after the scanner advances. -/
def nextAt (I : ℕ → NatState → Prop) (r : Reg) (i : ℕ) (z : NatState) : Prop :=
  z.reg 1 = 1 ∧ z.reg r = i ∧ I (i+1) (increment r z)

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMCount
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
variable (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k) (x : Fin u → Bool)
variable (s : Bank w) (m : Memory w)
variable (hf : (frame base advice c).fits w) (hs : (frame base advice c).loaded s)
variable (hx : queryLoaded m base x) (ha : hasAdvice m base advice c)

include hf hs hx ha in
theorem eval_cover {es t mt} (r : Runs pub macros evaluate s m es t mt) :
    ∃ y : Fin v → Bool, TraceOK es (List.ofFn y) (6*v+14*k+11) ∧
      t 42 = wordBit w (c.eval (Sum.elim x y)) ∧ t 38 = 1 := by
  let read := es.flatMap TeamRAM.Event.choices
  let stream := read ++ List.replicate v false
  have hlen : v ≤ stream.length := by simp [stream]
  let y (i : Fin v) := stream[i.val]'(i.isLt.trans_le hlen)
  have cut : List.ofFn y = stream.take v := by
    apply List.ext_getElem (by simp [hlen])
    intro i _ _
    simp [y]
  obtain ⟨z,mz,⟨fs,rr,tr⟩,hbit,hone⟩ :=
    evaluate_checked pub macros base advice c x y s m hf hs hx ha
  have ht : es.flatMap TeamRAM.Event.choices ++ List.replicate v false =
      fs.flatMap TeamRAM.Event.choices ++ stream.drop v := by
    rw [tr.2.1,cut,List.take_append_drop]
  obtain ⟨rfl,rfl,rfl⟩ := unique_returns (c := evaluate) (by decide) r rr ht
  exact ⟨y,tr,hbit,hone⟩

include hf hs hx ha in
/-- Every native accepting trace comes from one accepting verifier witness;
its signed weight is positive and its exact tick count is independent of the
witness. The result covers every native tape, including malformed blocks. -/
theorem reader_complete {tape es} (ok : TeamRAM.execute (machine.fetch pub macros)
    ⟨0,s⟩ m tape = some es) :
    ∃ y : Fin v → Bool, c.eval (Sum.elim x y) = true ∧ TraceOK es (List.ofFn y) (ticks k v) := by
  obtain ⟨⟨z,mz,run⟩,_⟩ := (Code.execute_iff_runs (c := reader) (by decide)).mp ok
  change Runs pub macros (.seq evaluate (.ifEq 42 38 .nop .reject)) s m es z mz at run
  cases run with
  | atom h => contradiction
  | @seq _ _ _ _ ds t mt fs _ _ ev guard =>
    obtain ⟨y,tr,hbit,hone⟩ := eval_cover pub macros base advice c x s m hf hs hx ha ev
    have equal : t 42 = t 38 := by
      by_contra hn
      cases guard with
      | atom h => contradiction
      | ifEq branch =>
        rw [ite_eq_right hn] at branch
        cases branch with
        | atom h => contradiction
    have bit : c.eval (Sum.elim x y) = true := by
      cases he : c.eval (Sum.elim x y) with
      | true => rfl
      | false =>
        have bound := hf.1.trans_lt ((Nat.le_add_right advice _).trans_lt hf.2)
        change base + 2 + u + v + k < 2^w at bound
        have hh : 1 < 2^w := by omega
        rw [hbit,hone,he] at equal
        have h₀ : (wordBit w false).val = 0 := wordBit_val hh false
        have h₁ : (1 : Word w).val = 1 := word_val w 1 hh
        exact False.elim (by rw [equal,h₁] at h₀; contradiction)
    have good : Runs pub macros (.ifEq 42 38 .nop .reject) t mt [tick w,tick w] t mt :=
      .ifEq (by rw [ite_eq_left equal]; exact Runs.localStep mt rfl rfl)
    obtain ⟨rfl,rfl,rfl⟩ := good.unique_of_deterministic (by decide) guard
    have endTrace : TraceOK [tick w,tick w] [] 2 := by simp [TraceOK,tick]
    exact ⟨y,bit,by simpa [ticks,Nat.add_assoc] using tr.append endTrace⟩

/-- The actual accepting event lists, including every shared load, store
and private binary guess. -/
def Paths (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :=
  {es : List (TeamRAM.Event w) //
    TeamRAM.execute (machine.fetch pub macros) ⟨0,s⟩ m (es.map TeamRAM.Event.choices) = some es}

/-- The accepted native event traces are in bijection with the accepting
Boolean witnesses, even when different branch choices coincide later. -/
noncomputable def witnessEquiv : {y : Fin v → Bool // c.eval (Sum.elim x y) = true} ≃ Paths pub macros s m := by
  classical
  let path (y : {y : Fin v → Bool // c.eval (Sum.elim x y) = true}) :=
    reader_accepts pub macros base advice c x y.val s m hf hs hx ha y.property
  let f (y : {y : Fin v → Bool // c.eval (Sum.elim x y) = true}) : Paths pub macros s m :=
    ⟨(path y).choose,(path y).choose_spec.1⟩
  have ht (y) : TraceOK (f y).val (List.ofFn y.val) (ticks k v) := (path y).choose_spec.2
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b h
    have hb := (ht a).2.1.symm.trans ((congrArg (fun z : Paths pub macros s m =>
      z.val.flatMap TeamRAM.Event.choices) h).trans (ht b).2.1)
    exact Subtype.ext (List.ofFn_injective hb)
  · intro p
    obtain ⟨y,hy,tr⟩ := reader_complete pub macros base advice c x s m hf hs hx ha p.property
    let a : {y : Fin v → Bool // c.eval (Sum.elim x y) = true} := ⟨y,hy⟩
    refine ⟨a,Subtype.ext ?_⟩
    obtain ⟨⟨z,mz,h₁⟩,_⟩ := (Code.execute_iff_runs (c := reader) (by decide)).mp (f a).property
    obtain ⟨⟨z',mz',h₂⟩,_⟩ := (Code.execute_iff_runs (c := reader) (by decide)).mp p.property
    exact (unique_returns (c := reader) (by decide) h₁ h₂ (tail := []) (tail' := [])
      (by rw [(ht a).2.1,tr.2.1])).1

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMInputs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ} {σ τ : Type*}

def renameRef (f : σ → τ) (a : Ref Bool σ k) : Ref Bool τ k := a.subst (Sum.inl ∘ f) id

def renameGate (f : σ → τ) : Gate σ k → Gate τ k
  | .and a b => .and (renameRef f a) (renameRef f b)
  | .not a => .not (renameRef f a)

def renameProgram (f : σ → τ) : {k : ℕ} → Program σ k → Program τ k
  | _, .nil => .nil
  | _, .snoc p g => .snoc (renameProgram f p) (renameGate f g)

/-- Relabel arbitrary input pins without changing any shared gate. -/
def relabelCircuit (f : σ → τ) (c : Circuit σ k) : Circuit τ k :=
  ⟨renameProgram f c.program, renameRef f c.output⟩

/-- Install a word array in a consecutive interval of existing memory. -/
def install (m : Memory w) (start : ℕ) (data : List (Word w)) (j : ℕ) : Word w :=
  if h : start ≤ j ∧ j-start < data.length then data[j-start] else m j

/-- Initial valuation words contain false, true and the query bits. -/
def queryData (w : ℕ) (x : Fin u → Bool) : List (Word w) :=
  wordBit w false :: wordBit w true :: List.ofFn (wordBit w ∘ x)

/-- Lay down the query and gate advice, preserving all other memory. -/
def initialMemory (m : Memory w) (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k)
    (x : Fin u → Bool) : Memory w :=
  install (install m base (queryData w x)) advice (adviceData (List.ofFn (rows base c.program)))

/-- The RAM operand bank is initialized from the six explicit scalar words. -/
def initialBank (s : Bank w) (d : Frame) : Bank w :=
  fun j => if j = 32 then word w d.gates else if j = 33 then word w d.guesses
    else if j = 34 then word w d.advice else if j = 35 then word w d.base
    else if j = 36 then word w d.output else if j = 37 then word w d.query else s j

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMTyped
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BooleanTranscript VPVNP.BurstRAM RoutingISA
open scoped Classical

variable {Q G : Type*} [Fintype Q] [Fintype G] {w k : ℕ}

/-- The original joint numbering, followed by independent ordinal numbering of each input bank. -/
noncomputable def splitNumbering (Q G : Type*) [Fintype Q] [Fintype G] :
    Fin (Fintype.card (Q ⊕ G)) ≃ Fin (Fintype.card Q) ⊕ Fin (Fintype.card G) :=
  (Fintype.equivFin (Q ⊕ G)).symm.trans ((Fintype.equivFin Q).sumCongr (Fintype.equivFin G))

/-- Gate records specialized to the query and guess memory banks of the native machine. -/
noncomputable def typedCircuit (Q G : Type*) [Fintype Q] [Fintype G]
    (c : Circuit (Fin (Fintype.card (Q ⊕ G))) k) :
    Circuit (Fin (Fintype.card Q) ⊕ Fin (Fintype.card G)) k :=
  relabelCircuit (splitNumbering Q G) c

/-- Native event paths with the loaded query and three-word gate advice. -/
noncomputable def typedPaths (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (base advice : ℕ) (c : Circuit (Fin (Fintype.card (Q ⊕ G))) k) (x : Q → Bool)
    (s : Bank w) (m : Memory w) :=
  let C := typedCircuit Q G c
  Paths pub macros (initialBank s (frame base advice C))
    (initialMemory m base advice C (x ∘ (Fintype.equivFin Q).symm))

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.JointScalarCore
section

namespace OAI
namespace Computability
namespace VPVNP

namespace JointScalar

open VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit (Expr.eval Expr.size Expr.disjoin Expr.eval_disjoin_true Expr.size_disjoin_le Expr.input)

/-- Evaluate two verifier frames on a shared input and expose both sets of outputs, indexed by
their disjoint union. -/
noncomputable def parallel {X A B : Type*} [Fintype X] [Fintype A] [Fintype B]
    (p : Frame X A) (q : Frame X B) : Frame X (A ⊕ B) :=
  let retained := (q.subst (Frame.initial (Sum.inl : X → X ⊕ A))).withInput.subst p.withInput
  retained.select (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr)

@[simp] theorem parallel_eval {X A B : Type*} [Fintype X] [Fintype A] [Fintype B]
    (p : Frame X A) (q : Frame X B) (x : X → Bool) (i : A ⊕ B) :
    (parallel p q).eval x i = Sum.elim (p.eval x) (q.eval x) i := by
  cases i with
  | inl i => simp [parallel]
  | inr i =>
    simp only [parallel, Frame.select_eval, Sum.elim_inr, Frame.subst_eval, Frame.withInput_eval_inr]
    congr 1
    funext j
    simp

@[simp] theorem parallel_size {X A B : Type*} [Fintype X] [Fintype A] [Fintype B]
    (p : Frame X A) (q : Frame X B) : (parallel p q).size = p.size + q.size := by simp [parallel]

/-- A linear-size conjunction checking that every specified bit is zero. -/
def allZero {X : Type*} {k : ℕ} (wire : Fin k → X) : Expr X :=
  .not (Expr.disjoin (List.ofFn fun j => .input (wire j)))

/-- Number of bits for the sign selector, equation address and fixed-width array of formal
exponents. -/
abbrev queryWidth (n high t W : ℕ) := 1 + ((n + high) + t * W)
/-- Combined width of the parse flags, clocked computation choices and motif coefficient
witness. -/
abbrev witnessWidth (flags clock motif : ℕ) := flags + (clock + motif)
/-- Input addresses of the signed coefficient checker, divided between the coefficient query
and its witness. -/
abbrev Input (n high t W flags clock motif : ℕ) :=
  Fin (queryWidth n high t W) ⊕ Fin (witnessWidth flags clock motif)

section

variable {n high t W flags clock motif : ℕ}

/-- First query wire, which selects the positive or negative part of the requested coefficient. -/
def polarity : Input n high t W flags clock motif := .inl 0

/-- Query wire carrying a specified little-endian bit of the joint equation address. -/
def rowWire (j : Fin (n + high)) : Input n high t W flags clock motif :=
  .inl ((j.castAdd (t*W)).natAdd 1)

/-- Query wire carrying bit `b` of the fixed-width exponent of formal label `j`. -/
def exponentWire (j : Fin t) (b : Fin W) : Input n high t W flags clock motif :=
  .inl (((finProdFinEquiv (j,b)).natAdd (n+high)).natAdd 1)

/-- Witness wire carrying one parse-event flag at the start of the witness array. -/
def flagWire (j : Fin flags) : Input n high t W flags clock motif := .inr (j.castAdd (clock+motif))
/-- Witness wire carrying one clocked machine choice after the parse-event flags. -/
def choiceWire (j : Fin clock) : Input n high t W flags clock motif := .inr ((j.castAdd motif).natAdd flags)
/-- Witness wire carrying one bit of the motif coefficient witness after the parse and
clocked-choice fields. -/
def motifWire (j : Fin motif) : Input n high t W flags clock motif := .inr ((j.natAdd clock).natAdd flags)

/-- Physical little-endian row and exponent words. The sign bit is the head. -/
def query (negative : Bool) (row : ℕ) (a : Fin t → ℕ) : Fin (queryWidth n high t W) → Bool :=
  Fin.append (fun _ : Fin 1 => negative)
    (Fin.append (fun j : Fin (n + high) => row.testBit j.val)
      (fun j : Fin (t*W) => (a (finProdFinEquiv.symm j).1).testBit (finProdFinEquiv.symm j).2.val))

/-- The physical witness bit string has the three banks in this order. -/
def witnesses (f : Fin flags → Bool) (u : Fin clock → Bool) (m : Fin motif → Bool) :
    Fin (witnessWidth flags clock motif) → Bool := Fin.append f (Fin.append u m)

/-- Supply the signed row and exponent query together with the parse, clock and motif witness
bits to the checker. -/
def assignment (negative : Bool) (row : ℕ) (a : Fin t → ℕ) (f : Fin flags → Bool)
    (u : Fin clock → Bool) (m : Fin motif → Bool) : Input n high t W flags clock motif → Bool :=
  Sum.elim (query negative row a) (witnesses f u m)

variable (negative : Bool) (row : ℕ) (a : Fin t → ℕ) (f : Fin flags → Bool)
  (u : Fin clock → Bool) (m : Fin motif → Bool)

@[simp] theorem assignment_polarity :
    assignment (n := n) (high := high) (W := W) negative row a f u m polarity = negative := rfl

@[simp] theorem assignment_rowWire (j : Fin (n+high)) :
    assignment (W := W) negative row a f u m (rowWire j) = row.testBit j.val := by
  simp [assignment, query, rowWire]

@[simp] theorem assignment_exponentWire (j : Fin t) (b : Fin W) :
    assignment (n := n) (high := high) negative row a f u m (exponentWire j b) = (a j).testBit b.val := by
  simp only [assignment, exponentWire, query, Sum.elim_inl, Fin.append_right, Equiv.symm_apply_apply]

@[simp] theorem assignment_flagWire (j : Fin flags) :
    assignment (n := n) (high := high) (W := W) negative row a f u m (flagWire j) = f j := by
  simp [assignment, witnesses, flagWire]

@[simp] theorem assignment_choiceWire (j : Fin clock) :
    assignment (n := n) (high := high) (W := W) negative row a f u m (choiceWire j) = u j := by
  simp [assignment, witnesses, choiceWire]

@[simp] theorem assignment_motifWire (j : Fin motif) :
    assignment (n := n) (high := high) (W := W) negative row a f u m (motifWire j) = m j := by
  simp [assignment, witnesses, motifWire]

end

end JointScalar

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierMarkerSort
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchCounts

open VPVNP.VerifierNetwork ParseBatchVerifier ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

variable {U P : Type*} {a b : ℕ}

/-- Binary use labels followed by one guessed rank word per possible label. -/
abbrev MarkerPins (U : Type*) (a b : ℕ) := (U × Fin a) ⊕ (Fin (2^a) × Fin b)

def zeroCode (w : ℕ) : Fin (2^w) := ⟨0, Nat.two_pow_pos _⟩

noncomputable def prepare (row : Rows U (2^a) P) :
    Fin ((b+1+a)+1) → Expr (MarkerPins U a b) :=
  match row with
  | .inl u => word (.const false) (fun j => .input (.inl (u,j))) (.const false)
      (fun _ => .const false)
  | .inr (.inl i) => word (.const false) (fun j => .const ((numberWords a).symm i j)) (.const true)
      (fun j => .input (.inr (i,j)))
  | .inr (.inr _) => word (.const true) (fun j => .const ((numberWords a).symm (zeroCode a) j))
      (.const false) (fun _ => .const false)

noncomputable def positionCheck (i : Fin (2^b)) : Expr (Pins b ((b+1+a)+1)) :=
  .or (.not (.input (i, tagPin a b))) <| every (fun j : Fin b =>
    let bit : Expr (Pins b ((b+1+a)+1)) := .input (i, positionPin a b j)
    if (numberWords b).symm i j then bit else .not bit)

variable [Fintype U] [Fintype P]

/-- The physical histogram sorting circuit checks all ranks with one sorting network. -/
noncomputable def markerFrame (layout : Fin (2^b) ≃ Rows U (2^a) P) :
    Frame (MarkerPins U a b) Unit :=
  let raw := (Frame.initial id).step (fun ij : Pins b ((b+1+a)+1) => prepare (layout ij.1) ij.2)
  ((phases b le_rfl raw).step positionCheck).step (fun _ => every fun i => .input i)

end ParseBatchCounts

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CrossingParallelFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open VPVNP.VerifierNetwork

variable {σ τ ρ : Type*} [Fintype σ] [Fintype τ] [Fintype ρ]

/-- Run two verifier frames on the same input and expose both output arrays. -/
noncomputable def parallelFrame (f : Frame σ τ) (g : Frame σ ρ) : Frame σ (τ ⊕ ρ) :=
  VPVNP.JointScalar.parallel f g

@[simp] theorem parallelFrame_size (f : Frame σ τ) (g : Frame σ ρ) :
    (parallelFrame f g).size = f.size + g.size := by simp [parallelFrame]

@[simp] theorem parallelFrame_eval_inl (f : Frame σ τ) (g : Frame σ ρ) (x : σ → Bool) (i : τ) :
    (parallelFrame f g).eval x (.inl i) = f.eval x i := by simp [parallelFrame]

@[simp] theorem parallelFrame_eval_inr (f : Frame σ τ) (g : Frame σ ρ) (x : σ → Bool) (j : ρ) :
    (parallelFrame f g).eval x (.inr j) = g.eval x j := by simp [parallelFrame]

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierLeaves
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLeaves

open VPVNP VPVNP.VerifierNetwork BorderVNP.ParseRecords BorderVNP.ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

variable {m g n rows b : ℕ}

/-- Query bits followed by all guessed bits of the preorder records. -/
abbrev Inputs (m g n rows : ℕ) := Fin m ⊕ (Fin rows × BitSlot (recordWidth m g n))

end ParseBatchLeaves

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierHistogram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchCounts

open VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {U P : Type*} {a b : ℕ}

/-- Input labels of all occurrences, followed by both guessed words for every label. -/
abbrev HistogramPin (U : Type*) (a b : ℕ) := (U × Fin a) ⊕ ArithmeticPin (2 ^ a) b

def rankPin : MarkerPins U a b → HistogramPin U a b
  | .inl x => .inl x
  | .inr (i, j) => .inr (i, false, j)

variable [Fintype U] [Fintype P]

/-- Conjoin the sorting and nonwrapping arithmetic circuits on the same guessed rank words. -/
noncomputable def histogramFrame (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P) :
    Frame (HistogramPin U a b) Unit :=
  (Crossing.parallelFrame ((markerFrame layout).subst (Frame.initial rankPin))
    ((countArithmeticFrame (2 ^ a) b).subst (Frame.initial Sum.inr))).step
      fun _ => .and (.input (.inl ())) (.input (.inr ()))

end ParseBatchCounts

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierKeys
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP ParseRecords ParseBatchCounts ParseBatchSort ParseBatch

/-- Number of bits in a raw fixed-width parse record. -/
abbrev labelWidth (m g n : ℕ) := 2 + 6 * recordWidth m g n

/-- The fixed ordering of the fields used as sort-key bits. -/
noncomputable def labelPins (m g n : ℕ) : Fin (labelWidth m g n) ≃ BitSlot (recordWidth m g n) :=
  (Fintype.equivFinOfCardEq (card_bitSlot _)).symm

/-- The unsigned numerical key of an entire binary record. -/
noncomputable def recordKey {m g n : ℕ} (v : BitSlot (recordWidth m g n) → Bool) :
    Fin (2 ^ labelWidth m g n) :=
  numberWords _ (v ∘ labelPins m g n)

/-- Flat occurrences retain the tree index and the position within its preorder block. -/
abbrev Use {n : ℕ} (r : ℕ) (d : Fin n) := Fin r × Fin (2*d.val+1)

/-- Width of a marker-position or count word in the padded histogram sort. -/
abbrev histogramWidth {n : ℕ} (m g r : ℕ) (d : Fin n) :=
  Nat.clog 2 (r * (2*d.val+1) + 2 ^ labelWidth m g n)

/-- The padded sorting array contains every use row and exactly one marker per
possible binary key; every remaining row is an explicitly prescribed dummy. -/
noncomputable def histogramLayout {n : ℕ} (m g r : ℕ) (d : Fin n) :
    Fin (2 ^ histogramWidth m g r d) ≃
      Rows (Use r d) (2 ^ labelWidth m g n)
        (Fin (2 ^ histogramWidth m g r d - (r*(2*d.val+1) + 2^labelWidth m g n))) := by
  apply (Fintype.equivFinOfCardEq _).symm
  have h := Nat.le_pow_clog (by decide : 1 < 2) (r*(2*d.val+1) + 2 ^ labelWidth m g n)
  simp only [Rows, Use, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, histogramWidth]
  omega

/-- Every bit of an occurrence multiplicity fits into the histogram word. -/
theorem countWidth_le {n : ℕ} (m g r : ℕ) (d : Fin n) :
    Nat.clog 2 (r*(2*d.val+1)+1) ≤ histogramWidth m g r d :=
  Nat.clog_mono_right 2 (Nat.add_le_add_left Nat.one_le_two_pow _)

/-- The guessed count wire carrying the factor `X_t ^ (2^j)`. -/
noncomputable def weightPin {m g n r : ℕ} (d : Fin n)
    (t : GrammarLabel (Fin m × Bool) (Fin g) n) (j : Fin (Nat.clog 2 (r*(2*d.val+1)+1))) :
    ArithmeticPin (2 ^ labelWidth m g n) (histogramWidth m g r d) :=
  (recordKey (packBits t), true, (j.castLE (countWidth_le m g r d)).rev)

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryCircuitIndex
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueIndex

open VPVNP.VerifierNetwork ParseBatchSort ParseRecords ResidueBox ResidueFourier
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

/-- Three signed Laurent exponent vectors, stored with a common offset, MSB first. -/
abbrev Raw (σ : Type*) (w : ℕ) := Fin 3 × Option σ × Fin w

/-- A validity flag and one little-endian exponent word per grid coordinate. -/
abbrev Out (σ : Type*) (w : ℕ) := Unit ⊕ Option σ × Fin w

/-- Range condition on a signed index before adding the encoding offset. -/
def Fits {σ : Type*} (H : ℕ) (e : Exponent σ) : Prop :=
  ∀ i, -(H : ℤ) ≤ e i ∧ e i ≤ H

/-- Canonical binary query input for the row, multiplier and column exponent. -/
def encode {σ : Type*} (w H : ℕ) (e μ k : Exponent σ) : Raw σ w → Bool := fun (s,i,b) =>
  let a := if s = 0 then e i else if s = 1 then μ i else k i
  (a+H).toNat.testBit (w-1-b.val)

variable {σ : Type*} [Fintype σ] {w : ℕ}

abbrev Words (σ : Type*) (w : ℕ) := (Fin 3 × Option σ) × Fin w

noncomputable def scaled (q w : ℕ) : Frame (Raw σ w) (Words σ w) :=
  (scale (Fin 3 × Option σ) w w q).subst (Frame.initial fun ((s,i),b) => (s,i,b))

def arithmetic (q H width : ℕ) (i : Option σ) (s : Fin 3) :
    Fin w → Expr (Raw σ w ⊕ Words σ w) :=
  let qa : Fin w → Expr _ := fun b => .input (.inr ((2,i),b))
  let qm : Fin w → Expr _ := fun b => .input (.inr ((1,i),b))
  let e : Fin w → Expr _ := fun b => .input (.inl (0,i,b))
  let bword := addWord qm e
  if s = 0 then addWord qa (constWord w (q-1+H))
    else if s = 1 then bword else addWord bword (constWord w width)

noncomputable def limits (q H width w : ℕ) : Frame (Raw σ w) (Words σ w) :=
  (scaled q w).withInput.step fun ((s,i),b) => arithmetic q H width i s b

abbrev Local (σ : Type*) (w : ℕ) := Option σ ⊕ Option σ × Fin w

def pin (s : Fin 3) (i : Option σ) (b : Fin w) : Words σ w := ((s,i),b)

def localBits : Local σ w → Expr (Words σ w)
  | .inl i => .not (.and (leExpr (pin 1 i) (pin 0 i)) (leExpr (pin 0 i) (pin 2 i)))
  | .inr (i,b) => subWord (fun l => .input (pin 0 i l)) (fun l => .input (pin 1 i l)) b.rev

noncomputable def gather : Out σ w → Expr (Local σ w)
  | .inl _ => VPVNP.JointScalar.allZero (Sum.inl ∘ (Fintype.equivFin (Option σ)).symm)
  | .inr j => .input (.inr j)

/-- Joint Boolean circuit producing the shifted-box flag and all bits of the nonnegative
difference required to raise the inverse grid point to the correct Laurent power. -/
noncomputable def frame (σ : Type*) [Fintype σ] (q H width w : ℕ) : Frame (Raw σ w) (Out σ w) :=
  ((limits q H width w).step localBits).step gather

def offset (H : ℕ) (a : ℤ) : ℕ := (a+H).toNat

def left (q H : ℕ) (k : ℤ) := q * offset H k + (q-1+H)
def right (q H : ℕ) (μ e : ℤ) := q * offset H μ + offset H e

/-- A sufficient word width, logarithmic even when the extraction power and chart
degree are singly exponential. -/
def workWidth (q H width : ℕ) : ℕ := Nat.clog 2 (2*H*q+3*H+q+width+2)

/-- Explicit bound for the shared binary preprocessor, with `h` including the parameter
coordinate and `w` the working width. -/
def budget (h w : ℕ) : ℕ :=
  (w+1)*(3*h*w*(64*(w+1))) + 3*h*w*(512*(w+1)^2) +
    (h+h*w)*(64*(w+1)) + (1+h*w)*(2*h+2)

end ResidueIndex

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryCircuitRaw
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open VPVNP ResidueBox ResidueIndex
open scoped Classical

/-- Connect the output wires of the binary query preprocessor to the field circuit. -/
noncomputable def queryAssignment {σ K : Type*} [Fintype σ] [Field K]
    (q H width w : ℕ) (x : Option σ → Kˣ) (raw : Raw σ w → Bool) (a b : K) :
    EntryInput σ w → K :=
  let y := (frame σ q H width w).eval raw
  entryAssignment x (fun i j => y (.inr (i,j))) (y (.inl ())) a b

end ResidueFourier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryCircuitGadget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open VPVNP Homogenize ResidueBox ResidueIndex MvPolynomial
open scoped Classical

/-- Joint inputs with a little-endian multiplicity word for each advised gadget value. -/
abbrev GadgetInput (σ : Type*) (w : ℕ) (J : Type*) (m : ℕ) := EntryInput σ w ⊕ J × Fin m

variable {σ J ι E K : Type*} [Fintype J] [Fintype σ] [Fintype ι] [Field E] [Field K] [Fintype K]

/-- Multiply the advised gadget values raised to input-controlled exponents. -/
noncomputable def gadgetProduct (σ : Type*) (w m : ℕ) (gadgets : J → K) :
    MvPolynomial (GadgetInput σ w J m) K :=
  ∏ j, binaryPower (C (gadgets j)) m (fun t => X (.inr (j,t)))

end ResidueFourier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMPrepare
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ}

/-- Separated physical source and destination regions for a fixed payload.
The locations may be before or after either writable interval. -/
structure Layout (base start dense : ℕ) (src : Fin u → ℕ) (v k w : ℕ) : Prop where
  /-- All valuation words precede the decoded literal region. -/
  valuation : gateBase base u v + k ≤ start
  /-- End of the packed word region, including the gather list. -/
  packed : start+(6+3*k+u) < 2^w
  /-- End of the source bit stream in the physical memory. -/
  denseFit : dense+(6+3*k+u)*w < 2^w
  /-- Packed output words cannot overwrite unread literal bits. -/
  denseSeparate : dense+(6+3*k+u)*w ≤ start ∨ start+(6+3*k+u) ≤ dense
  /-- Query source addresses fit the actual address bank. -/
  sourceFit : ∀ i, src i < 2^w
  /-- The query gather never overwrites an unread query source. -/
  sourceQuery : ∀ i, src i < base ∨ base+2+u ≤ src i
  /-- The advice unpack never overwrites a query source. -/
  sourcePacked : ∀ i, src i < start ∨ start+(6+3*k+u) ≤ src i

/-- Precise instruction cost before the first verifier instruction. -/
def prepareTicks (u k w : ℕ) := 15 + DiagonalTallyBits.ticks (6+3*k+u) w + 12 + 11 + 7*u + 1

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMStagedCount
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BooleanTranscript VPVNP.BurstRAM RoutingISA

variable {w u v k : ℕ}

/-- Accepting native event histories for the entry reader including all of its staging code. -/
def StagedPaths (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :=
  {es : List (TeamRAM.Event w) //
    TeamRAM.execute (stagedReader.program.fetch pub mac) ⟨0,s⟩ m (es.map TeamRAM.Event.choices) = some es}

/-- Removing the uniquely executed staging prefix preserves every native path. -/
noncomputable def prefixEquiv {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} (prep : Runs pub mac prepare s m es t mt) :
    Paths pub mac t mt ≃ StagedPaths pub mac s m := by
  let f (z : Paths pub mac t mt) : StagedPaths pub mac s m := ⟨es++z.val,by
    obtain ⟨⟨q,mq,r⟩,_⟩ := (Code.execute_iff_runs (c := reader) (by decide)).mp z.property
    exact (show Runs pub mac stagedReader s m (es++z.val) q mq from .seq prep r).execute⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b he
    exact Subtype.ext (List.append_cancel_left (congrArg Subtype.val he))
  · intro z
    obtain ⟨⟨q,mq,r⟩,_⟩ := (Code.execute_iff_runs (c := stagedReader) (by decide)).mp z.property
    obtain ⟨t',mt',pre,tail,he,hr,rest⟩ := Runs.seq_iff.mp r
    obtain ⟨rfl,rfl,rfl⟩ := prep.unique_of_deterministic (by decide) hr
    exact ⟨⟨tail,rest.execute⟩,Subtype.ext he.symm⟩

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryInput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryInput

open ExactQuantumFactoring BooleanNetwork BitArithmetic
open ResidueIndex ResidueFourier ResidueEntryField ResidueBox

/-- Query bits. The Boolean selector labels the row address by false and the column by true. -/
abbrev Query (σ : Type*) (idx D : ℕ) (J : Type*) (m : ℕ) :=
  Raw σ idx ⊕ ((Bool × Fin (Nat.clog 2 D)) ⊕ J × Fin m)

/-- Guess bits. Each coordinate gets one extension-field word, followed by a threshold word. -/
abbrev Guess (σ : Type*) (d w b : ℕ) := (Option σ × Fin (d*w)) ⊕ Fin b

/-- Named wires of the joint query and guess. -/
abbrev Input (σ : Type*) (idx D : ℕ) (J : Type*) (m d w b : ℕ) :=
  Query σ idx D J m ⊕ Guess σ d w b

variable {σ J K : Type*} {idx D m d w b p : ℕ}

/-- Encode an in-range row or column in the minimal little-endian address width. -/
def addressWord (i : Fin D) : Fin (Nat.clog 2 D) → Bool :=
  fun j => (BitVec.ofNat (Nat.clog 2 D) i.val).getLsbD j.val

/-- Serialize all fixed query fields, with multiplicities in little-endian order. -/
def encodeQuery (idx H m : ℕ) (e μ k : Exponent σ) (row col : Fin D) (δ : J → ℕ) :
    Query σ idx D J m → Bool :=
  Sum.elim (encode idx H e μ k) (Sum.elim
    (fun (side,j) => addressWord (if side then col else row) j)
    (fun (j,i) => (δ j).testBit i.val))

/-- Serialize the guessed grid and threshold words. -/
def encodeGuess (grid : Option σ → Fin (d*w) → Bool) (y : Fin b → Bool) :
    Guess σ d w b → Bool := Sum.elim (fun (i,j) => grid i j) y

/-- Row or column address on the joint tape. -/
def addressWire (side : Bool) (j : Fin (Nat.clog 2 D)) : Input σ idx D J m d w b := .inl (.inr (.inl (side,j)))

/-- A bit of one guessed grid coordinate. -/
def gridWire (i : Option σ) (j : Fin (d*w)) : Input σ idx D J m d w b := .inr (.inl (i,j))

/-- A bit of the final threshold. -/
def thresholdWire (j : Fin b) : Input σ idx D J m d w b := .inr (.inr j)

/-- Number a named assignment by the finite equivalence used by the Boolean interpreter. -/
noncomputable def number {S : Type*} [Fintype S] (a : S → Bool) : Fin (Fintype.card S) → Bool :=
  a ∘ (Fintype.equivFin S).symm

/-- Zero-cost selection of named wires from a numbered input. -/
noncomputable def route {S : Type*} [Fintype S] {l : ℕ} (f : Fin l → S) :
    BooleanNetwork (Fintype.card S) l := select (Fintype.equivFin S ∘ f)

variable [Fintype σ] [Fintype J]

local notation "Tape" => Input σ idx D J m d w b

noncomputable def indexBit (q H width : ℕ) (pin : Out σ idx) :
    BooleanNetwork (Fintype.card Tape) 1 :=
  let raw (j : Fin (Fintype.card (Raw σ idx))) : Tape :=
    .inl (.inl ((Fintype.equivFin _).symm j))
  ((route raw).comp (ResidueEntryFrame.network (frame σ q H width idx))).rewire
    fun _ => Fintype.equivFin _ pin

variable [Field K] [Fact p.Prime] [Algebra (ZMod p) K]

noncomputable def liftBit {n : ℕ} (w : ℕ) (B : Module.Basis (Fin d) (ZMod p) K)
    (v : BooleanNetwork n 1) : BooleanNetwork n (d*w) :=
  wordMux v (fieldConst n w B 1) (fieldConst n w B 0)

/-- Each input of the single arithmetic entry circuit is read as a field register. The
old scalar slot is one because the gadget multiplicities provide the scalar separately. -/
noncomputable def fieldNet (q H width : ℕ) (B : Module.Basis (Fin d) (ZMod p) K)
    (u : Fin D → K) : GadgetInput σ idx J m → BooleanNetwork (Fintype.card Tape) (d*w)
  | .inl (.inl i) => route (gridWire i)
  | .inl (.inr (.inl (i,j))) => liftBit w B (indexBit q H width (.inr (i,j)))
  | .inl (.inr (.inr t)) => Fin.cases (liftBit w B (indexBit q H width (.inl ())))
      (Fin.cases (fieldConst _ w B 1) (fun _ =>
        (route (addressWire false)).comp (ResidueEntryBasis.basisLookup w B u))) t
  | .inr (j,i) => liftBit w B (route fun _ => (.inl (.inr (.inr (j,i))) : Tape))

/-- Gate bound for any one input register, with no field-cardinality enumeration. -/
def budget (h idx D d w : ℕ) : ℕ :=
  4*ResidueIndex.budget h idx + 2*(d*w*w) + 7*(d*w) +
    ResidueEntryBasis.lookupBudget D (d*w) (Nat.clog 2 D) (d*w)

end ResidueEntryInput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMBoard
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM.Board

open Diagonal ResidueEntryInput ResidueEntryField ExactQuantumFactoring BooleanNetwork BitArithmetic
open ResiduePins ResidueBox VPVNP.RAMSerialization
open scoped Classical

/-- The row and column pin fields and the team's serialized parameter and gadget tallies. -/
abbrev Physical (h pin tally : ℕ) (J : Type*) :=
  (Bool × Fin ((h+2)*pin)) ⊕ ((Fin h ⊕ J) × Fin tally)

variable {h pin tally idx m D H : ℕ} {J G : Type*} [Fintype J] [Fintype G]

set_option maxHeartbeats 2000000

local notation "BoardTape" => Physical h pin tally J ⊕ G
local notation "Net" => BooleanNetwork (Fintype.card BoardTape)

/-- The actual public bits are packed pin fields and unsigned team tallies.
There is no tally for the distinguished time coordinate. -/
def physicalInput (row col : Fin ((h+2)*pin) → Bool) (μ : Fin h → ℕ) (δ : J → ℕ) :
    Physical h pin tally J → Bool :=
  Sum.elim (fun (side,j) => (if side then col else row) j)
    (fun (t,j) => (Sum.elim μ δ t).testBit j.val)

/-- Pin field zero holds the basis address, field one the time exponent. -/
def exponentField : Option (Fin h) → Fin (h+2)
  | none => 1
  | some j => j.succ.succ

/-- A physical packed pin selected from the joint input. -/
noncomputable def pinBits (side : Bool) : Net ((h+2)*pin) :=
  route (fun j => (.inl (.inl (side,j)) : BoardTape))

/-- A physical tally word selected from the joint input. -/
noncomputable def tallyBits (tag : Fin h ⊕ J) : Net tally :=
  route (fun j => (.inl (.inr (tag,j)) : BoardTape))

/-- The shifted unsigned multiplier at index width. Its time-coordinate power is zero. -/
noncomputable def offsetNet (idx H : ℕ) (i : Option (Fin h)) : Net idx :=
  match i with
  | none => literal _ idx H
  | some j => ((((tallyBits (.inl j)).comp (resizeWord tally idx)).pair (literal _ idx H)).comp (add idx))

/-- Select one bit of an already computed shared word. -/
def pick {n k : ℕ} (A : BooleanNetwork n k) (i : Fin k) : BooleanNetwork n 1 :=
  A.rewire (fun _ => i)

/-- A complete joint verifier input bit, routed from the physical packet.
Taking a bit after resizing zero-extends small fields and reverses the
exponent words to the preprocessor's high-bit-first convention. -/
noncomputable def queryBit (H : ℕ) : (Query (Fin h) idx D J m ⊕ G) → Net 1
  | .inl (.inl (tag,i,j)) =>
    if tag = 1 then pick (offsetNet idx H i) j.rev
    else pick (((pinBits (tag != 0)).comp (Pins.field (exponentField i))).comp
      (resizeWord pin idx)) j.rev
  | .inl (.inr (.inl (side,j))) =>
    pick (((pinBits side).comp (Pins.field 0)).comp (resizeWord pin (Nat.clog 2 D))) j
  | .inl (.inr (.inr (l,j))) => pick ((tallyBits (.inr l)).comp (resizeWord tally m)) j
  | .inr g => bit (Fintype.equivFin BoardTape (.inr g))

end DiagonalResidueRAM.Board

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMBoardNetwork
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM.Board

open Diagonal ResidueEntryInput ResidueEntryField ResiduePins ExactQuantumFactoring BooleanNetwork BitArithmetic
open scoped Classical

variable {h pin tally idx m D H : ℕ} {J G : Type*} [Fintype J] [Fintype G]

local notation "Source" => Physical h pin tally J ⊕ G
local notation "Target" => Query (Fin h) idx D J m ⊕ G

/-- All joint input pins, numbered exactly as in the chart verifier. -/
noncomputable def inputNet (H : ℕ) : BooleanNetwork (Fintype.card Source) (Fintype.card Target) :=
  vector (fun i => queryBit H ((Fintype.equivFin Target).symm i))

/-- Reject each invalid padded pin, and otherwise run the field verifier on
the prepared input. -/
noncomputable def guarded (H : ℕ) (N : BooleanNetwork (Fintype.card Target) 1) :
    BooleanNetwork (Fintype.card Source) 1 :=
  (((pinBits false).comp (Pins.guard h pin D H)).band ((pinBits true).comp (Pins.guard h pin D H))).band
    ((inputNet H).comp N)

end DiagonalResidueRAM.Board

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryOutput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryOutput

open ExactQuantumFactoring BooleanNetwork BitArithmetic
open ResidueEntryField ResidueEntryFieldGrid ResidueEntryInput ResidueFourier ResidueBox
open scoped Classical

variable {σ J K : Type*} [Fintype σ] [Fintype J] {idx D m d w b p : ℕ}
local notation "Tape" => Input σ idx D J m d w b

/-- A grid tuple is accepted only if all limb vectors encode nonzero field elements. -/
noncomputable def valid (p : ℕ) : BooleanNetwork (Fintype.card Tape) 1 :=
  gridGuard p fun i => route (gridWire ((Fintype.equivFin (Option σ)).symm i))

/-- Final threshold word as supplied by the private guess. -/
noncomputable def yNet : BooleanNetwork (Fintype.card Tape) b := route thresholdWire

variable [Field K] [Fact p.Prime] [Algebra (ZMod p) K]

/-- Feed the raw column address followed by the terminal register to the
advised table of prime-field coordinate functionals. -/
noncomputable def project (width : ℕ) (B : Module.Basis (Fin d) (ZMod p) K)
    (π : Fin D → K →ₗ[ZMod p] ZMod p) : BooleanNetwork (Fintype.card (Input σ idx D J m d width b)+d*width) width :=
  let T := Input σ idx D J m d width b
  let column := select fun j => ((Fintype.equivFin T) (addressWire true j)).castAdd (d*width)
  let register := select (Fin.natAdd (Fintype.card T))
  (column.pair register).comp (ResidueEntryBasis.projectionLookup _ width B π)

end ResidueEntryOutput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryInputWidths
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryInput

open ResidueFourier ResidueEntryField ExactQuantumFactoring

variable {σ J : Type*} {idx D m d w b : ℕ}

/-- The private named tape enumerates every tuple of candidate limb words and every
threshold word exactly once, including invalid candidates rejected by the grid guard. -/
def guessEquiv (σ : Type*) (d w b : ℕ) :
    (Guess σ d w b → Bool) ≃ ((Option σ → LimbWords d w) × Fin (2^b)) :=
  let grid := (Equiv.curry _ _ _).trans ((Equiv.refl _).arrowCongr (limbWords d w))
  (Equiv.sumArrowEquivProdArrow _ _ _).trans
    (grid.prodCongr ((bitsEquiv b).trans BitVec.equivFin.toEquiv))

end ResidueEntryInput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryBudget

open VPVNP ResidueFourier ResidueEntryField ResidueEntryInput

/-- Query bit count for the three exponents, two basis addresses and gadget multiplicities. -/
def queryWidth (h idx D labels m : ℕ) := 3*(h*idx) + 2*Nat.clog 2 D + labels*m

/-- Private grid and threshold guess width. -/
def guessWidth (h d w b : ℕ) := h*(d*w)+b

/-- Number of field inputs to the joint gadget DAG. -/
def fieldArity (h idx labels m : ℕ) := h + (h*idx+3) + labels*m

/-- Number of gates in the shared field DAG including its input-controlled gadget product. -/
def gadgetBudget (charts h s qBits fieldBits idx labels m : ℕ) :=
  entryGateBudget charts h s qBits fieldBits idx + labels*(5*m+1)+1

/-- Boolean cost of verifying that each interpolation coordinate is nonzero and canonical. -/
def guardBudget (h d w : ℕ) := h*((d*(49*w+9)+d*(49*w+12)+3)+1)+1

/-- Boolean cost of selecting the addressed prime-field projection. -/
def projectBudget (D d w : ℕ) :=
  ResidueEntryBasis.lookupBudget D w (Nat.clog 2 D) (w+d*(w+limbCost w+limbCost w))

/-- Gate budget of the complete joint checker, with the Fourier/gadget arithmetic DAG
supplied at gate count `dag`. The result measures AND/NOT transcript gates. -/
def jointBudget (h idx D d w labels m dag : ℕ) :=
  fieldArity h idx labels m * (d*w) * ResidueEntryInput.budget h idx D d w +
    dag*stepCost d w + d*w*w + guardBudget h d w + projectBudget D d w + 49*w + 9

end ResidueEntryBudget

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierTreesAssembly
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchTrees

open VPVNP VPVNP.VerifierNetwork BorderVNP.ParseRecords
open BorderVNP.ParseBatchLeaves (Inputs)
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {m g n r : ℕ}

/-- Free bits of the structure verifier for one block. -/
abbrev RowPins (m g n : ℕ) (d : Fin n) := Fin (2*d.val+1) × BitSlot (recordWidth m g n)

/-- External query ports and private raw record ports of the whole batch. -/
abbrev BatchPins (m g n r : ℕ) (d : Fin n) :=
  (Fin r × Fin m) ⊕ (Fin r × RowPins m g n d)

end ParseBatchTrees

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierJoined
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP.VerifierNetwork ParseBatchCounts ParseBatchTrees ParseBatch
open BinPackingGames.Foundations.Complexity.CookLevin

variable {m g n r : ℕ}

/-- Actual free inputs, in the order external query, guessed records, guessed marker data. -/
abbrev Pins (m g n r : ℕ) (d : Fin n) :=
  (Fin r × Fin m) ⊕ ((Fin r × RowPins m g n d) ⊕
    ArithmeticPin (2^labelWidth m g n) (histogramWidth m g r d))

def treeInput (d : Fin n) : BatchPins m g n r d → Pins m g n r d :=
  Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)

noncomputable def histogramInput (d : Fin n) :
    HistogramPin (Use r d) (labelWidth m g n) (histogramWidth m g r d) → Pins m g n r d
  | .inl ((i,j),k) => .inr (.inl (i,j,labelPins m g n k))
  | .inr v => .inr (.inr v)

/-- Compile one AND of both accepting wires. All occurrence bits are shared
between the two verifiers, including all repeated input uses inside each verifier. -/
noncomputable def joined (d : Fin n) (trees : Frame (BatchPins m g n r d) Unit) :
    Frame (Pins m g n r d) Unit :=
  (Crossing.parallelFrame
    (trees.subst (Frame.initial (treeInput d)))
    ((histogramFrame (histogramLayout m g r d)).subst (Frame.initial (histogramInput d)))).step
    (fun _ => .and (.input (.inl ())) (.input (.inr ())))

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierWeightedSum
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open MvPolynomial VPVNP VPVNP.ParseGrammar ParseRecords ParseBatch ParseBatchCounts
open scoped Classical

variable {m g n r : ℕ}

/-- A flat physical parse-guess bit indexed by query, preorder row, and field position. -/
abbrev RawPin {n : ℕ} (m g r : ℕ) (d : Fin n) :=
  Fin r × Fin (2 * d.val + 1) × BitSlot (recordWidth m g n)

/-- The complete auxiliary input with a rank word and a count word for each potential key. -/
abbrev AuxPin {n : ℕ} (m g r : ℕ) (d : Fin n) :=
  ArithmeticPin (2 ^ labelWidth m g n) (histogramWidth m g r d)

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierNetwork
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP VPVNP.ParseGrammar VPVNP.VerifierNetwork
open ParseBatchTrees ParseBatch ParseBatchCounts MvPolynomial

variable {m g n r : ℕ}

/-- One and only one unary site for each parameter and each significant exponent bit. -/
abbrev WeightSites (m g r : ℕ) {n : ℕ} (d : Fin n) :=
  GrammarLabel (Fin m × Bool) (Fin g) n × Fin (Nat.clog 2 (r*(2*d.val+1)+1))

/-- Feed the physical guess carrying each exponent bit into its unary site. -/
noncomputable def weightedPin {d : Fin n} (j : WeightSites m g r d) :
    RawPin m g r d ⊕ AuxPin m g r d := .inr (weightPin d j.1 j.2)

/-- The two entries at a weighted vertex are exactly `1` and `X_t^(2^j)`. -/
noncomputable def unaryWeight {d : Fin n} (j : WeightSites m g r d) (b : Bool) :
    MvPolynomial (GrammarLabel (Fin m × Bool) (Fin g) n) ℤ :=
  if b then X j.1 ^ (2^j.2.val) else 1

/-- All external bits and private guesses enter one shared binary-gate table. -/
noncomputable def verifier (d : Fin n) (trees : Frame (BatchPins m g n r d) Unit) :=
  (joined d trees).circuit ()

/-- The physical, degree-three network for a verified parse circuit. -/
noncomputable abbrev queryLayout (d : Fin n) (trees : Frame (BatchPins m g n r d) Unit) :=
  BooleanLayout.layout (verifier d trees) (weightedPin (d := d))

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryReaderExtension
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryVerifier

open ExactQuantumFactoring Module ResidueFourier ResidueBox ResiduePins
open ResidueEntryInput ResidueEntryBudget ResidueIndex VPVNP
open scoped BigOperators Classical

universe u

noncomputable def gridBasis (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Finite K]
    [Algebra (ZMod p) K] : Basis (Fin (Module.finrank (ZMod p) K)) (ZMod p) K :=
  Module.finBasis _ _

/-- A common polynomially bounded binary reader for the multiplicative gadget query
at one scale, with explicit interpolation-field and bit-width bounds. -/
def GadgetEntryReader {σ ι J E : Type*} [Fintype σ] [Fintype ι] [Fintype J] [Field E] [Fintype E]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) E] {D : ℕ} (BE : Basis (Fin D) (ZMod p) E)
    (q : ℕ) (hq : 0 < q) (H s : ℕ) (g : ι → MvPolynomial (Option σ) E)
    (m : ℕ) (gadgets : J → E) : Prop :=
    let width := (q-1) * ∑ t, (g t).totalDegree
    let idx := workWidth q H width
    let h := Fintype.card (Option σ)
    let b := Nat.clog 2 p
    let w := b+1
    ∃ N ≤ Fintype.card E * (width+1), width < N-1 ∧
      ∃ d, D ≤ Nat.clog 2 N ∧ d ≤ Nat.clog 2 N ∧ p ≤ N ∧
      ∃ circuit : BooleanNetwork (Fintype.card (Input σ idx D J m d w b)) 1,
        circuit.net.count ≤ jointBudget h idx D d w (Fintype.card J) m
          (gadgetBudget (Fintype.card ι) h s (q-1).size (N-1-1).size idx (Fintype.card J) m) ∧
        ∀ (i j : Index (Fin D) σ H) (μ : Exponent σ), Fits H μ →
        ∀ δ : J → ℕ, (∀ l, δ l < 2^m) →
          (∑ guess : Guess σ d w b → Bool, if circuit.eval (number (Sum.elim
            (encodeQuery idx H m i.2.val μ j.2.val i.1 j.1 δ) guess)) 0 then
              (1 : ZMod p) else 0) =
          weights BE H q hq g (.id E) μ (∏ l, gadgets l ^ δ l) i j

end ResidueEntryVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryScalar
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryVerifier

open ResiduePins ResidueFourier ResidueBox ResidueIndex ResidueEntryInput ResidueEntryBudget
open ResidueEntryOutput ResidueEntryVerifierCore ResidueEntryField
open VPVNP ExactQuantumFactoring MvPolynomial
open scoped BigOperators Classical

/-- Little-endian base-two reconstruction using ring-valued bits. -/
def binaryValue {R : Type*} [Ring R] : (m : ℕ) → (Fin m → R) → R
  | 0, _ => 0
  | m+1, b => 2 * binaryValue m (b ∘ Fin.succ) + b 0

variable {σ ι E K : Type*} [Fintype σ] [Fintype ι] [Field E] [Field K] [Fintype K]
variable {p idx D d w : ℕ} [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) K]

/-- The input coordinate words, interpreted through the field basis and embedding. -/
noncomputable def scalarPolynomial (σ : Type*) (idx m : ℕ) (BE : Module.Basis (Fin D) (ZMod p) E)
    (φ : E →+* K) : MvPolynomial (GadgetInput σ idx (Fin D) m) K :=
  ∑ j, C (φ (BE j)) * binaryValue m (fun i => X (.inr (j,i)))

end ResidueEntryVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMPhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM RoutingISA ResiduePins ResidueBox ResidueIndex ResidueFourier
open ResidueEntryInput ResidueEntryBudget ResidueEntryField Diagonal ExactQuantumFactoring
open scoped BigOperators Classical

variable {h p idx D d w m pin tally : ℕ} {ι J E K : Type*} [Fintype ι] [Fintype J]
  [Field E] [Field K] [Fintype K] [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) K]

/-- Boolean gates for the padded-pin guards, exponent offset, bit wiring and
the shared field verifier together. All charged dimensions are word lengths
or field-basis ranks, never the cardinality of the matrix index set. -/
def boardBudget (h idx D m pin namedBits fieldGates : ℕ) : ℕ :=
  fieldGates + namedBits * (100*(idx+m+Nat.clog 2 D+1)) + 2*((h+3)*(100*pin+25)) + 2

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMSources
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM RoutingISA ResidueEntryInput

variable {h pin tally w : ℕ} {J : Type*} [Fintype J]

/-- The actual shared source address of each query wire. The tally bank holds
parameter counts first and then numbered gadget counts. -/
noncomputable def sourceAddress (row col tallies : ℕ) : Board.Physical h pin tally J → ℕ
  | .inl (side,j) => (if side then col else row)+j.val
  | .inr (.inl i,j) => tallies+i.val*tally+j.val
  | .inr (.inr l,j) => tallies+(h+(Fintype.equivFin J l).val)*tally+j.val

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAExtendedFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ExtendedFrame

open VPVNP VPVNP.BurstRAM
open DiagonalTallyBits

/-- Read the delivered bit-bank base, residue payload word count, and machine
width. Compute the suffix address and initialize the ordinary packing ABI. -/
def setup : Code := .block [
  readFrame 48 62 63 28, readFrame 49 62 63 29, readFrame 52 62 63 30,
  .binary .mul 49 49 52, .binary .add 50 48 49, .publicWord 53 0,
  .constant 51 31, .binary .add 53 53 51, .constant 51 81, .constant 63 1]

end RoutingISA.ExtendedFrame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueReaderRates
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueRates

open VPVNP ResidueEntryBudget ResidueIndex DiagonalResidueRAM

/-- Numerical inputs to the board reader. The nine small inputs are the chart
dimension, chart gate count, gadget count, multiplicity width, padded pin width,
tally width, two finite-field ranks, and native word width. The five possibly
large inputs are the characteristic, extraction power, radius, interpolation
interval and interpolation field cardinality. -/
structure ReaderSizes where
  /-- Number of affine branch coordinates and chart equations. -/
  h : ℕ
  /-- Gate bound for each cleared equation. -/
  chartSize : ℕ
  /-- Number of entries in the multiplicative coefficient table. -/
  labels : ℕ
  /-- Binary exponent width for a coefficient-table entry. -/
  multiplicity : ℕ
  /-- Bits in one field of a padded row or column address. -/
  pin : ℕ
  /-- Binary width of a received unsigned team tally. -/
  tally : ℕ
  /-- Prime-field dimension of the branch constants. -/
  groundRank : ℕ
  /-- Prime-field dimension of the interpolation extension. -/
  gridRank : ℕ
  /-- Word width of the native advice loader. -/
  word : ℕ
  /-- Prime characteristic of the finite fields. -/
  p : ℕ
  /-- Selected Cartier extraction power. -/
  q : ℕ
  /-- Radius of the signed Laurent test box. -/
  H : ℕ
  /-- Degree interval of the powered chart product. -/
  width : ℕ
  /-- Cardinality of the interpolation field. -/
  gridCard : ℕ

/-- Named query wires of the shared residue matrix verifier. -/
def ReaderSizes.namedBits (x : ReaderSizes) :=
  queryWidth (x.h+1) (workWidth x.q x.H x.width) x.groundRank x.labels x.multiplicity

/-- Independent binary guesses of the finite grid and threshold counter. -/
def ReaderSizes.guessBits (x : ReaderSizes) :=
  guessWidth (x.h+1) x.gridRank (Nat.clog 2 x.p+1) (Nat.clog 2 x.p)

/-- Actual board addresses for the two pins and the serialized tally words. -/
def ReaderSizes.publicBits (x : ReaderSizes) :=
  2*((x.h+2)*x.pin)+(x.h+x.labels)*x.tally

/-- Gate bound for the native board, including its input decoder. -/
def ReaderSizes.boardGates (x : ReaderSizes) :=
  let h := x.h+1
  let idx := workWidth x.q x.H x.width
  let dag := gadgetBudget x.h h x.chartSize (x.q-1).size (x.gridCard-1-1).size idx x.labels x.multiplicity
  let gates := jointBudget h idx x.groundRank x.gridRank (Nat.clog 2 x.p+1) x.labels x.multiplicity dag
  boardBudget x.h idx x.groundRank x.multiplicity x.pin (x.namedBits+x.guessBits) gates

/-- Public board inputs, private guesses, actual gates, packed literal bits
and native time, charged together for a circuit with k gates. -/
def ReaderSizes.stagedCharge (x : ReaderSizes) (k : ℕ) :=
  let advice := (6+3*k+x.publicBits)*x.word
  let time := 128*(x.publicBits+x.guessBits+k+x.word+1)^2
  x.namedBits+x.guessBits+k+x.publicBits+advice+time

/-- Full worst-case cost for a single physical matrix-entry program. -/
def readerCharge (x : ReaderSizes) := x.stagedCharge x.boardGates

abbrev InputBox (M : ℕ) := (Fin 9 → Fin (M+1)) × (Fin 5 → Fin (2^M+1))

def sizesOfBox {M : ℕ} (x : InputBox M) : ReaderSizes :=
  ⟨x.1 0,x.1 1,x.1 2,x.1 3,x.1 4,x.1 5,x.1 6,x.1 7,x.1 8,x.2 0,x.2 1,x.2 2,x.2 3,x.2 4⟩

end ResidueRates

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMRealization
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM RoutingISA ResidueEntryInput ResiduePins ResidueBox ResidueIndex ResidueFourier
open ResidueEntryBudget Diagonal
open scoped BigOperators Classical

variable {w h pin tally p m D k : ℕ} {J Q G : Type*} [Fintype J] [Fintype Q] [Fintype G]

variable {E ι : Type*} [Fintype ι] [Field E] [Fact p.Prime] [Algebra (ZMod p) E]

/-- The actual native code, executed on physical sources, realizes one
padded matrix entry for all monomial indices and all initial scratch. -/
def StagedEntries (G : Type*) [Fintype G] (BE : Module.Basis (Fin D) (ZMod p) E)
    (q H : ℕ) (hq : 0 < q) (hβ : D ≤ 2^pin) (hH : 2*H < 2^pin)
    (g : ι → MvPolynomial (Option (Fin h)) E) (gadgets : J → E) (m tally : ℕ)
    (C : BooleanTranscript.Circuit (Fin (Fintype.card (Board.Physical h pin tally J ⊕ G))) k) : Prop :=
  let P := Board.Physical h pin tally J
  let codec := boxPinCodec h hβ hH
  ∀ (W : ℕ) (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (s : Bank W) (mem : Memory W)
    (base start dense row col tallies : ℕ),
    let src : Fin (Fintype.card P) → ℕ := sourceAddress row col tallies ∘ (Fintype.equivFin P).symm
    Layout base start dense src (Fintype.card G) k W → (pub 0).val+30 < 2^W →
    packFrame pub mem dense start (6+3*k+Fintype.card P) →
    DiagonalTallyBits.WordsAt mem dense ((payload W base start (typedCircuit P G C) src).map BurstRAM.wordBits) →
    ∀ (r c : Fin ((h+2)*pin) → Bool) (μ : Fin h →₀ ℕ) (δ : J → ℕ),
      (∀ j, mem (row+j.val) = wordBit W (r j)) → (∀ j, mem (col+j.val) = wordBit W (c j)) →
      (∀ (i : Fin h) (j : Fin tally), mem (tallies+i.val*tally+j.val) = wordBit W ((μ i).testBit j.val)) →
      (∀ (l : J) (j : Fin tally), mem (tallies+(h+(Fintype.equivFin J l).val)*tally+j.val) =
        wordBit W ((δ l).testBit j.val)) →
      Fits H (parameterShift μ) → (∀ i, μ i < 2^tally) → (∀ l, δ l < 2^m) → (∀ l, δ l < 2^tally) →
      (Nat.card (StagedPaths pub mac s mem) : ZMod p) =
        (codec.decode r).elim 0 fun i => (codec.decode c).elim 0 fun j =>
          weights BE H q hq g (.id E) (parameterShift μ) (∏ l, gadgets l ^ δ l) i j

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchInitialTags
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP VPVNP.VerifierNetwork MvPolynomial ParseBatch ParseBatchTrees
open Diagonal.CellEntries
open scoped Classical

variable {m g n r : ℕ} {Gadget E : Type*} [CommRing E]
variable (d : Fin n) (trees : Frame (BatchPins m g n r d) Unit)

abbrev Param (m g n : ℕ) := GrammarLabel (Fin m × Bool) (Fin g) n

/-- The checker sees a single power event at each designated unary vertex, and
a Boolean check at every other vertex. The site and the supplying wire are
the actual incidences of the shared Boolean verifier network. -/
noncomputable def initialLeaf : (queryLayout d trees).network.Tables (Leaf (Param m g n) Gadget) :=
  fun v a x => if hw : ∃ j : WeightSites m g r d,
        BooleanLayout.weightSite (verifier d trees) weightedPin j = v then
    let j := hw.choose
    let edge := BooleanLayout.weightEdge (verifier d trees) weightedPin j
    have atSite : (queryLayout d trees).network.dst edge = v :=
      (BooleanLayout.weightEdge_dst ..).trans hw.choose_spec
    .power j.1 j.2.val (a ⟨edge, Or.inr atSite⟩ 0)
  else
    .check (decide ((queryLayout d trees).tables
      (BooleanLayout.factor (verifier d trees) unaryWeight) v a x = 1))

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueEntryScalarReader
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryVerifier

open VPVNP ExactQuantumFactoring Module ResidueEntryBudget ResidueEntryInput
open ResidueFourier ResiduePins ResidueBox ResidueIndex ResidueEntryOutput
open ResidueEntryVerifierCore ResidueEntryField
open scoped BigOperators Classical

/-- A single shared bounded Boolean circuit for all arbitrary scalar queries at the
given scale, with canonical additive basis coordinates and an exact prime-field count. -/
def ScalarEntryReader {σ ι E : Type*} [Fintype σ] [Fintype ι] [Field E] [Fintype E]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) E] {D : ℕ} (BE : Basis (Fin D) (ZMod p) E)
    (q : ℕ) (hq : 0 < q) (H s : ℕ) (g : ι → MvPolynomial (Option σ) E) : Prop :=
    let width := (q-1) * ∑ t, (g t).totalDegree
    let idx := workWidth q H width
    let h := Fintype.card (Option σ)
    let b := Nat.clog 2 p
    let w := b+1
    ∃ N ≤ Fintype.card E * (width+1), width < N-1 ∧
      ∃ d, D ≤ Nat.clog 2 N ∧ d ≤ Nat.clog 2 N ∧ p ≤ N ∧
      ∃ circuit : BooleanNetwork (Fintype.card (Input σ idx D (Fin D) b d w b)) 1,
        circuit.net.count ≤ jointBudget h idx D d w D b
          (entryGateBudget (Fintype.card ι) h s (q-1).size (N-1-1).size idx + D*(2*b+2)+1) ∧
        ∀ (a : E) (μ : Exponent σ), Fits H μ → ∀ i j : Index (Fin D) σ H,
          (∑ guess : Guess σ d w b → Bool, if circuit.eval (number (Sum.elim
            (encodeQuery idx H b i.2.val μ j.2.val i.1 j.1 (fun l => (BE.coord l a).val)) guess)) 0
            then (1 : ZMod p) else 0) = weights BE H q hq g (.id E) μ a i j

end ResidueEntryVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueGeometricReader
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch ResidueBox ResiduePins ResidueEntryVerifier Module IsLocalRing MvPolynomial
open scoped BigOperators Classical

universe u

variable {Pin Wire Proc E : Type*} [Fintype Wire] [Fintype Proc]
  [Field E] [Fintype E] (p : ℕ) [Fact p.Prime] [CharP E p] [Algebra (ZMod p) E]

/-- The literal equations used for the arithmetic branch of the signed paired family. -/
noncomputable abbrev signedAdviceEquations (k s : ℕ)
    [Fintype (DegreeMonomial (Fin (2*(k+1))) (k+1))]
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (advice : CurveAdvice E (parameterCount (2*(k+1)) k s)) :=
  advice.equations (numberedTable E (2*(k+1)) k s)
    (Int.castRingHom E ∘ coeffVector (k+1) (rename e (Pstar (k+1))))
    (pairedDegreeExponent (k+1)) ((k+2)^(2*(k+1)))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalStagedChart
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResiduePins ResidueBox ResidueEntryInput
open DiagonalResidueRAM ResidueRates
open scoped Classical BigOperators

variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]
variable {G : PaidIdentity K D m} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField G aux q k s ord}

/-- The scalar read at a fixed shortening or cube table position in the chart field. -/
noncomputable def AdvisedBranch.gadgets (chart : AdvisedBranch R) : G.Entry ⊕ ι → chart.E :=
  algebraMap R.E₀ chart.E ∘ R.entry

variable {Pin Wire : Type} [Fintype Wire]

/-- For this distinguished index, the paper's unit-plus-column rule fails on
some live input of every exact path expansion of the substituted network. -/
def ColumnFailure {E : Type} [Field E] {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) E]
    (B : Module.Basis (Fin d) (ZMod p) E) (H Q : ℕ) (hQ : 0 < Q)
    (teams r k s : ℕ) (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (g : Fin (pairedTableParameters (k+1) s) → MvPolynomial (Option (Fin (pairedTableParameters (k+1) s))) E)
    (star : Index (Fin d) (Fin (pairedTableParameters (k+1) s)) H) : Prop :=
  let h := pairedTableParameters (k+1) s
  ∀ (layout : Fin teams × Fin r → Fin (k+1) → InputSlot Pin Wire)
    (encode : Index (Fin d) (Fin h) H → Pin → Bool) (Path : Index (Fin d) (Fin h) H → Type)
    [∀ i, Fintype (Path i)] (μ : ∀ i, Path i → Fin h →₀ ℕ) (a : ∀ i, Path i → E),
    (∀ i, numberedSubstituted E k s ord layout (encode i) =
      ∑ j, monomial (μ i j) (a i j)) →
    ∃ j, (signedContraction layout (encode j) : ZMod p) ≠
      (if j = star then 1 else 0) + ∑ i, ∑ l, entryWeight p B H Q hQ g (μ i l) i j (a i l)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalRealizedColumn
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch ResiduePins ResidueBox MvPolynomial
open scoped Classical BigOperators

variable {E Gadget Edge : Type} [Field E] [Fintype Gadget] [Fintype Edge]
variable {p d k s H Q pin : ℕ} [Fact p.Prime] [Algebra (ZMod p) E]

/-- Output required of the physical processor construction. The same placed
and programmed wiring computes the live universal-machine counts and the
numbered table polynomial. -/
structure RealizedBranchColumn (B : Module.Basis (Fin d) (ZMod p) E) (hQ : 0 < Q)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (g : Fin (pairedTableParameters (k+1) s) →
      MvPolynomial (Option (Fin (pairedTableParameters (k+1) s))) E)
    (values : Gadget → E) (hd : d ≤ 2^pin) (hH : 2*H < 2^pin)
    (star : Index (Fin d) (Fin (pairedTableParameters (k+1) s)) H)
    (teamsPred r t link inner : ℕ) (Edge : Type) [Fintype Edge] where
  /-- Literal bits and every real wire index of the programmed processor input. -/
  wiring : TeamContraction.Wiring teamsPred r t ((pairedTableParameters (k+1) s+2)*pin)
    link inner (k+1) Edge
  /-- Choices left free after fixing the substituted pin. -/
  Path : Index (Fin d) (Fin (pairedTableParameters (k+1) s)) H → Type
  [pathFinite : ∀ i, Fintype (Path i)]
  /-- Powers and table occurrences seen on each physical assignment. -/
  assigned : ∀ i, Path i → Tally (Fin (teamsPred+1)) (Fin (pairedTableParameters (k+1) s))
    Gadget (Nat.clog 2 (r*(2*k+1)+1))
  /-- Equation (11.2) on the substituted pin. -/
  expansion : ∀ i, numberedSubstituted E k s ord wiring.slot
    ((boxPinCodec (pairedTableParameters (k+1) s) hd hH).encode i) =
      ∑ j, monomial (assigned i j).exponents ((assigned i j).coefficient values)
  /-- Equation (11.3) on the live pin, evaluated by the same literal program. -/
  column : ∀ j, (signedContraction wiring.slot
      ((boxPinCodec (pairedTableParameters (k+1) s) hd hH).encode j) : ZMod p) =
      (if j = star then 1 else 0) + ∑ i, ∑ a, entryWeight p B H Q hQ g
        (assigned i a).exponents i j ((assigned i a).coefficient values)

attribute [instance] RealizedBranchColumn.pathFinite

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalChosenReader
section

namespace OAI
namespace Computability
namespace BorderVNP

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput
open DiagonalResidueRAM ResidueRates VPVNP
open scoped Classical BigOperators

variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
variable {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
variable {R : CommonField G aux q k s ord}

/-- The box radius used simultaneously for the live and substituted pin. -/
noncomputable abbrev AdvisedBranch.pinRadius (chart : AdvisedBranch R) (teams r : ℕ) : ℕ :=
  radius (batchDegree teams (pairedTableParameters (k+1) s) r k) chart.degreeSum

/-- A field and pin reader, with all its concrete counting and memory resources.
The basis is shared with the matrix action. The pin only names the distinguished
coordinate, and the finite verifier accepts the matrix-entry witnesses. -/
structure ChosenReader (chart : AdvisedBranch R) [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
    (teams r multBits tally word pin : ℕ) where
  /-- Exponent in the extraction power of the prime characteristic. -/
  power : ℕ
  positive : 0 < power
  fixes : ∀ a : chart.E, a^(R.p^power) = a
  /-- The one index that the unit branch is programmed to recognize. -/
  star : Index (Fin (Module.finrank (ZMod R.p) chart.E)) (Fin (pairedTableParameters (k+1) s))
    (chart.pinRadius teams r)
  rankFits : Module.finrank (ZMod R.p) chart.E ≤ 2^pin
  boxFits : 2*(chart.pinRadius teams r) < 2^pin
  /-- Cardinality of the finite interpolation field. -/
  gridCard : ℕ
  /-- Number of prime-field limbs in an interpolation-grid element. -/
  gridRank : ℕ
  /-- Length of the actual gate program supplied in the literals. -/
  gates : ℕ
  /-- Shared Boolean program reading the two pins, subtotals and finite-field guesses. -/
  circuit : BooleanTranscript.Circuit (Fin (Fintype.card
    (Board.Physical (pairedTableParameters (k+1) s) pin tally (G.Entry ⊕ ι) ⊕
      Guess (Fin (pairedTableParameters (k+1) s)) gridRank (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)))) gates
  counts : StagedEntries
    (Guess (Fin (pairedTableParameters (k+1) s)) gridRank (Nat.clog 2 R.p+1) (Nat.clog 2 R.p))
    (Module.finBasis (ZMod R.p) chart.E) (R.p^power) (chart.pinRadius teams r)
    (pow_pos R.prime.pos power) rankFits boxFits
    (signedEquations chart.E k s ord chart.advice) chart.gadgets multBits tally circuit

variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally word pin : ℕ}

/-- The bit, register and execution cost of the actual selected reader. -/
noncomputable def ChosenReader.charge (reader : ChosenReader chart teams r multBits tally word pin) : ℕ :=
  let Q := R.p^reader.power
  let sizes : ReaderSizes :=
    ⟨pairedTableParameters (k+1) s, adviceGateBudget (2*(k+1)) k s, Fintype.card (G.Entry ⊕ ι),
      multBits, pin, tally, Module.finrank (ZMod R.p) chart.E, reader.gridRank, word, R.p, Q,
      chart.pinRadius teams r,(Q-1)*chart.degreeSum,reader.gridCard⟩
  sizes.stagedCharge reader.gates

/-- The exact typed certificate that the native packing and evaluation program
must supply on the chosen chart and reader. -/
abbrev ChosenReader.Realization {teamsPred : ℕ}
    (reader : ChosenReader chart (teamsPred+1) r multBits tally word pin)
    (t link inner : ℕ) (Edge : Type) [Fintype Edge] :=
  RealizedBranchColumn (Module.finBasis (ZMod R.p) chart.E) (pow_pos R.prime.pos reader.power)
    ord (signedEquations chart.E k s ord chart.advice) chart.gadgets reader.rankFits reader.boxFits
    reader.star teamsPred r t link inner Edge

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalStretchAssembly
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial VPVNP Filter
open scoped Classical BigOperators

/-- Public physical sizes chosen for the stretch proof before the later field
and matrix pin. A team count is positive by construction. -/
structure StretchSchedule where
  /-- Exponent in the candidate gate count. -/
  σ : ℝ
  /-- Exponent in the number of processors per team. -/
  ρ : ℝ
  positive : 0 < σ
  separated : σ < ρ
  /-- One less than the number of teams. -/
  teamsPred : ℕ → ℕ
  /-- Bits on each direct exterior link per processor. -/
  link : ℕ → ℕ
  /-- Binary width of each table-entry occurrence count. -/
  multBits : ℕ → ℕ
  /-- Width of the transmitted global subtotals. -/
  tally : ℕ → ℕ
  /-- Word width of the physical RAM. -/
  word : ℕ → ℕ
  /-- Interior wire names of a single team of processors. -/
  Edge : ℕ → Type
  [finiteEdge : ∀ n, Fintype (Edge n)]
  resources : ∃ W e : ℕ, ∀ᶠ n : ℕ in atTop,
    teamsPred n + 1 + multBits n + tally n + word n ≤ W*(adviceScale σ ρ n+1)^e

attribute [instance] StretchSchedule.finiteEdge

variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]

/-- Native target for a fixed shortening and cube. For every sufficiently
large length, the actual packed layout, local programs and transmitted data
must produce a finite signed-path certificate. The chart and entry circuit
have a shared, length-independent polynomial resource estimate. -/
def NativeColumns (q : ℕ) (G : PaidIdentity K D m) (aux : ι → K) (S : StretchSchedule) : Prop :=
  ∀ f : ℕ → ℕ, PolynomiallyBounded f → ∀ A C : ℕ, ∀ᶠ n : ℕ in atTop,
    let r := stretch S.ρ n
    let s := stretch S.σ n
    let T := f (adviceScale S.σ S.ρ n)
    ∀ k, k+1 = n → ∀ (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
      (R : CommonField G aux q k s ord) (chart : AdvisedBranch R),
      letI : Fact R.p.Prime := ⟨R.prime⟩
      letI : Algebra (ZMod R.p) chart.E := ZMod.algebra _ _
      ReaderInputs chart (S.teamsPred n+1) r (S.multBits n) T →
      S.tally n ≤ T → S.word n ≤ T →
      ∀ reader : ChosenReader chart (S.teamsPred n+1) r (S.multBits n) (S.tally n) (S.word n) (T+6),
        reader.charge ≤ A*(T+1)^C →
        ∃ t inner, Nonempty (reader.Realization t (S.link n) inner (S.Edge n))

end Diagonal

end BorderVNP
end Computability
end OAI

end


