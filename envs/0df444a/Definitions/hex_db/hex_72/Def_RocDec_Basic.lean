-- Prove2me | Definitions.hex_db.hex_72.Def_RocDec_Basic
-- name    : RocDec_Basic
-- status  : Definition
-- author  : @xuanji
-- created : 2026-12-04T11:51:13.301163+00:00
-- url     : https://prove2.me/theorems/db724154-3dad-5239-8f5e-0de976024ada
-- title:
--   Roc Dec model: basic types (Dec, bounded integers, Try, Iter)
-- statement:
--   Basic types for a shallow Lean embedding of the `Dec` type of the Roc programming language.
--
--   1. **Crashes.** A Roc computation that may crash is a value of `RocM α := Except String α`; a Roc `crash "msg"` or an overflow panic is `Except.error msg`.
--   2. **Try.** Roc's `Try(a, e)` is the inductive `Try α ε` with constructors `ok` and `err`, kept separate from crashes.
--   3. **Fixed-width integers.** `Bnd lo hi` is the type of integers $n$ with $\mathrm{lo} \le n < \mathrm{hi}$; `I8`, …, `I128` and `U8`, …, `U128` are the usual two's-complement and unsigned ranges, e.g. `I128 = Bnd (-2^127) (2^127)`.
--   4. **Dec.** A Roc `Dec` is a fixed-point decimal stored as a signed 128-bit count of *attos* (units of $10^{-18}$). In Lean, `Dec` is a structure with an integer field `attos` and a proof that $-2^{127} \le \mathrm{attos} < 2^{127}$; its value is
--   $$\mathrm{val}(d) = \frac{\mathrm{attos}(d)}{10^{18}} \in \mathbb Q .$$
--   5. **Tag unions** such as `[Overflow]`, `[AwayFromZero, ToEven]`, `[Exclusive, Inclusive]`, `[To, From]` become Lean inductives with the same constructor names.
--   6. **Iterators.** A Roc `Iter(α)` is modelled as a state machine: a state type `σ`, a start state, the `len_if_known` field of the iterator in each state, and a `step` function returning `one item rest`, `skip rest` or `done` (possibly crashing). `Iter.Yields it L` means that consuming `it` terminates without crashing and yields exactly the list `L`; `Iter.Crashes it` means consuming it crashes. `Iter.custom seed known_len advance` is the translation of Roc's `Iter.custom`: when `known_len = Ok n`, the iterator crashes if it produces more than $n$ items (Roc decrements the count with a checked `U64` subtraction).
--
--   These are the foundation of the Roc `Dec` verification missions.
-- source:
--   roc-lang/roc @ 21861f7, src/build/roc/Builtin.roc — https://github.com/roc-lang/roc/blob/21861f7/src/build/roc/Builtin.roc#L3200-L3233

import Mathlib

/-!
# Roc `Dec`: basic types

Shallow embedding of the types used by the Roc implementation of `Dec`
(`roc-lang/roc` @ `21861f7`, `src/build/roc/Builtin.roc`).

* `RocM` is the crash effect: `crash "…"` and overflow panics become `throw`.
* `Try α ε` is Roc's `Try`, kept separate from crashes.
* Fixed-width integers are integers with range proofs (`Bnd lo hi`).
* `Dec` is a signed 128-bit count of attos (units of `10⁻¹⁸`).
* Roc tag unions become Lean inductives with the same tag names.
-/

set_option linter.dupNamespace false

namespace RocDec

/-- The crash effect. `Except.error msg` is a Roc `crash` (or a panic such as
integer overflow in a checked operation). -/
abbrev RocM := Except String

/-- Roc's `Try(a, e)`. -/
inductive Try (α ε : Type) where
  | ok (a : α)
  | err (e : ε)
  deriving DecidableEq, Repr

/-- Integers in `[lo, hi)`. -/
structure Bnd (lo hi : ℤ) where
  val : ℤ
  ge : lo ≤ val
  lt : val < hi

instance {lo hi : ℤ} : DecidableEq (Bnd lo hi) := fun a b =>
  if h : a.val = b.val then isTrue (by cases a; cases b; simp_all)
  else isFalse (by intro e; exact h (congrArg Bnd.val e))

instance {lo hi : ℤ} : Repr (Bnd lo hi) := ⟨fun a _ => repr a.val⟩

abbrev I8 := Bnd (-2 ^ 7) (2 ^ 7)
abbrev I16 := Bnd (-2 ^ 15) (2 ^ 15)
abbrev I32 := Bnd (-2 ^ 31) (2 ^ 31)
abbrev I64 := Bnd (-2 ^ 63) (2 ^ 63)
abbrev I128 := Bnd (-2 ^ 127) (2 ^ 127)
abbrev U8 := Bnd 0 (2 ^ 8)
abbrev U16 := Bnd 0 (2 ^ 16)
abbrev U32 := Bnd 0 (2 ^ 32)
abbrev U64 := Bnd 0 (2 ^ 64)
abbrev U128 := Bnd 0 (2 ^ 128)

/-- `n` fits in a signed 128-bit integer. -/
def InI128 (n : ℤ) : Prop := -2 ^ 127 ≤ n ∧ n < 2 ^ 127

instance : DecidablePred InI128 := fun n => by unfold InI128; infer_instance

/-- Roc's `Dec`: a fixed-point decimal stored as a signed 128-bit number of
attos, i.e. units of `10⁻¹⁸`. -/
structure Dec where
  attos : ℤ
  h : InI128 attos

instance : DecidableEq Dec := fun a b =>
  if h : a.attos = b.attos then isTrue (by cases a; cases b; simp_all)
  else isFalse (by intro e; exact h (congrArg Dec.attos e))

instance : Repr Dec := ⟨fun a _ => "Dec.attos " ++ repr a.attos⟩

/-- Attos per whole unit: `10¹⁸`. -/
def scale : ℤ := 10 ^ 18

/-- The rational number denoted by a `Dec`. -/
def Dec.val (d : Dec) : ℚ := (d.attos : ℚ) / (scale : ℚ)

/-- Checked construction of a bounded integer: `none` when out of range. -/
def Bnd.ofInt? {lo hi : ℤ} (n : ℤ) : Option (Bnd lo hi) :=
  if h : lo ≤ n ∧ n < hi then some ⟨n, h.1, h.2⟩ else none

/-- Checked construction of a bounded integer that crashes when out of range. -/
def Bnd.ofIntM {lo hi : ℤ} (msg : String) (n : ℤ) : RocM (Bnd lo hi) :=
  match Bnd.ofInt? (lo := lo) (hi := hi) n with
  | some b => pure b
  | none => throw msg

/-- A literal of a bounded type (range checked at elaboration). -/
def Bnd.lit {lo hi : ℤ} (n : ℤ) (h : lo ≤ n ∧ n < hi := by decide) : Bnd lo hi :=
  ⟨n, h.1, h.2⟩

/-- Checked construction of a `Dec` from attos. -/
def Dec.ofAttos? (n : ℤ) : Option Dec :=
  if h : InI128 n then some ⟨n, h⟩ else none

/-- Checked construction of a `Dec` that crashes when out of range. -/
def Dec.ofAttosM (msg : String) (n : ℤ) : RocM Dec :=
  match Dec.ofAttos? n with
  | some d => pure d
  | none => throw msg

/-- A `Dec` literal given by its attos (range checked at elaboration). The Roc
literal `2.5` is `Dec.lit 2500000000000000000`. -/
def Dec.lit (n : ℤ) (h : InI128 n := by decide) : Dec := ⟨n, h⟩

/-! ## Tag unions -/

/-- `[Overflow]` -/
inductive Overflow where | Overflow
  deriving DecidableEq, Repr

/-- `[OutOfRange]` -/
inductive OutOfRange where | OutOfRange
  deriving DecidableEq, Repr

/-- `[NoMore]` -/
inductive NoMore where | NoMore
  deriving DecidableEq, Repr

/-- `[Unknown]` -/
inductive Unknown where | Unknown
  deriving DecidableEq, Repr

/-- `[SqrtOfNegative]` -/
inductive SqrtOfNegative where | SqrtOfNegative
  deriving DecidableEq, Repr

/-- `[BadNumStr]` -/
inductive BadNumStr where | BadNumStr
  deriving DecidableEq, Repr

/-- `[OutOfRange, NotANumber]` -/
inductive PrefixErr where
  | OutOfRange
  | NotANumber
  deriving DecidableEq, Repr

/-- `[InvalidNumeral(Str)]` -/
inductive InvalidNumeral where
  | InvalidNumeral (msg : String)
  deriving DecidableEq, Repr

/-- `[AwayFromZero, ToEven]` -/
inductive Ties where
  | AwayFromZero
  | ToEven
  deriving DecidableEq, Repr

/-- `[Before, Same, After]` -/
inductive Order where
  | Before
  | Same
  | After
  deriving DecidableEq, Repr

/-- `Num.RawOrder` -/
inductive RawOrder where
  | Before
  | Same
  | After
  deriving DecidableEq, Repr

/-- `[Exclusive, Inclusive]` -/
inductive UpperBound where
  | Exclusive
  | Inclusive
  deriving DecidableEq, Repr

/-- `[To, From]` -/
inductive Direction where
  | To
  | From
  deriving DecidableEq, Repr

/-! ## Iterators

Roc's `Iter(item)` is a record `{ len_if_known, step }` whose `step` thunk
returns `One({ item, rest })`, `Skip({ rest })` or `Done`. We model an iterator
by an explicit state machine (the closures are defunctionalized into the state
type `σ`): `step s` is the result of forcing the thunk of the iterator in state
`s`, and `len_if_known s` is that iterator's `len_if_known` field. -/

/-- The result of forcing an iterator's `step` thunk. -/
inductive IterStep (α σ : Type) where
  | one (item : α) (rest : σ)
  | skip (rest : σ)
  | done

/-- A Roc `Iter(α)`, as a state machine started in state `start`. -/
structure Iter (α : Type) : Type 1 where
  σ : Type
  start : σ
  len_if_known : σ → Try U64 Unknown
  step : σ → RocM (IterStep α σ)

/-- Run an iterator from state `s` for at most `fuel` steps. `ok (some l)`:
the iterator finished and yielded `l`; `ok none`: out of fuel; `error`: it
crashed. -/
def Iter.runFrom {α : Type} (it : Iter α) : ℕ → it.σ → RocM (Option (List α))
  | 0, _ => pure none
  | n + 1, s => do
    match ← it.step s with
    | .one a s' => do
      let r ← it.runFrom n s'
      pure (r.map (a :: ·))
    | .skip s' => it.runFrom n s'
    | .done => pure (some [])

/-- The iterator terminates without crashing and yields exactly `l`. -/
def Iter.Yields {α : Type} (it : Iter α) (l : List α) : Prop :=
  ∃ fuel, it.runFrom fuel it.start = .ok (some l)

/-- Consuming the iterator crashes. -/
def Iter.Crashes {α : Type} (it : Iter α) : Prop :=
  ∃ fuel msg, it.runFrom fuel it.start = .error msg

/-- `Iter.custom(seed, known_len, advance)` (Builtin.roc 3209–3233):
```roc
custom = |seed, known_len, advance|
  iter_from_step(
    known_len,
    ||
      match advance(seed) {
        Ok((item, next_seed)) =>
          One({
            item,
            rest: Iter.custom(
              next_seed,
              match known_len {
                Ok(l) => Ok(l - 1)
                Err(Unknown) => Err(Unknown)
              },
              advance,
            ),
          })
        Err(NoMore) => Done
      },
  )
```
The state is `(seed, known_len)`. The `U64` subtraction `l - 1` crashes when
`l = 0`, so a source that yields more items than its `Ok` length crashes. -/
def Iter.custom {α σ : Type} (seed : σ) (known_len : Try U64 Unknown)
    (advance : σ → RocM (Try (α × σ) NoMore)) : Iter α where
  σ := σ × Try U64 Unknown
  start := (seed, known_len)
  len_if_known := Prod.snd
  step := fun ⟨s, l⟩ => do
    match ← advance s with
    | .ok (item, s') =>
      match l with
      | .ok n =>
        if h : 1 ≤ n.val then
          pure (.one item (s', .ok ⟨n.val - 1, by have := n.ge; omega, by have := n.lt; omega⟩))
        else throw "U64 subtraction overflowed"
      | .err u => pure (.one item (s', .err u))
    | .err .NoMore => pure .done

end RocDec


