-- Prove2me | Definitions.hex_6e.hex_54.Def_NCTBatch083
-- name    : NCTBatch083
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:22:12.631164+00:00
-- url     : https://prove2.me/theorems/6e548c93-9de3-5c01-af57-e05b9cef1184
-- title:
--   Succinct formulas for three input windows
-- statement:
--   A decider with three input windows is represented by a finite clause system. Boolean formulas are converted into circuits and flattened so that the local tests can read the required inputs directly.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/SAT/FmlLib.lean
--   Companion modules in the same revision include MIPRE.Foundations.SAT.Decoupled6, MIPRE.Foundations.SAT.Formula, MIPRE.Foundations.SAT.Flatten.

import Mathlib.Tactic.Linarith
import Definitions.hex_3f.hex_38.Def_NCTBatch047
import Definitions.hex_3e.hex_2b.Def_NCTCompose01
import Definitions.hex_9b.hex_64.Def_NCTBatch078
import Definitions.hex_94.hex_aa.Def_NCTSof01

/- MIPRE.Foundations.SAT.Decoupled6 -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Succinct decoupled 6SAT descriptions of deciders with three input windows: the statement

Paper II's `prop:explicit-padded-succinct-deciders` (II:8675, a proof sketch), in the form the
Aldous–Lyons track's answer reduction needs (`planning/aldous-lyons-track.md`, slice P4g). Its
output indicator `L*` reads three strings — the two readable answers and the encoding `O` of the
decoupled linear system — and the PCP must hold each of them in its own block of variables: the
isolated player `B`, compared with the second, cannot hold a block containing `O`, which depends
on both readable answers. `lem:decoupled-5sat` (`MIPRE.SAT.DecoupledDescriber`) has two answer
blocks; this statement has three *windows*.

A decider reads `(n, x, y, a, b)`; the tableau of `thm:succinct-sat` has the tape encoding of `a`
on its variables `[0, 2T)` and that of `b` on `[2T, 4T)`. The describer outputs a circuit with
three index inputs of lengths `ℓa, ℓb, ℓc`, three of length `r` and six signs, describing a
decoupled 6SAT formula (`Circuit.formula6`) on blocks of `2^ℓa`, `2^ℓb`, `2^ℓc` and three times
`2^r` variables, such that three tables `A, B, C` extend to a satisfying 6-tuple exactly when
there are strings `a, b` of length at most `T` that the decider accepts within cost `T`, with `A`
and `C` the consecutive windows of lengths `2^ℓa` and `2^ℓc` at the start of the tape encoding
of `a`, and `B` the first `2^ℓb` bits of that of `b` (`Circuit.DescribesWindows`). The third
window starts at `2^ℓa`, a power of two, so that the describer computes its offset without
binary addition. `L*` reads `a = a^R ++ O` and `b = b^R`. A decider that
accepts only strings filling their windows exactly is then described completely by the windows:
that is how `L*`, which checks the lengths of its inputs, is used.

The window lengths are inputs, in unary, since a polynomial-time program must be polynomial in
its input on every input; the answer reduction computes them from its parameters.
-/

namespace MIPRE.SAT

open Cost Cost.PolyTimeFun

/-! ## Decoupled 6SAT -/

/-- A decoupled 6SAT clause: one literal from each of six blocks. -/
structure Clause6 (V₁ V₂ V₃ V₄ V₅ V₆ : Type*) where
  l₁ : Lit V₁
  l₂ : Lit V₂
  l₃ : Lit V₃
  l₄ : Lit V₄
  l₅ : Lit V₅
  l₆ : Lit V₆

/-- The value of a decoupled clause on six assignments. -/
def Clause6.eval {V₁ V₂ V₃ V₄ V₅ V₆ : Type*} (w₁ : V₁ → Bool) (w₂ : V₂ → Bool)
    (w₃ : V₃ → Bool) (w₄ : V₄ → Bool) (w₅ : V₅ → Bool) (w₆ : V₆ → Bool)
    (c : Clause6 V₁ V₂ V₃ V₄ V₅ V₆) : Bool :=
  c.l₁.eval w₁ || c.l₂.eval w₂ || c.l₃.eval w₃ || c.l₄.eval w₄ || c.l₅.eval w₅ || c.l₆.eval w₆

/-- A decoupled 6SAT formula. -/
abbrev Cnf6 (V₁ V₂ V₃ V₄ V₅ V₆ : Type*) := Set (Clause6 V₁ V₂ V₃ V₄ V₅ V₆)

/-- The six assignments satisfy every clause of `φ`. -/
def Cnf6.Sat {V₁ V₂ V₃ V₄ V₅ V₆ : Type*} (φ : Cnf6 V₁ V₂ V₃ V₄ V₅ V₆) (w₁ : V₁ → Bool)
    (w₂ : V₂ → Bool) (w₃ : V₃ → Bool) (w₄ : V₄ → Bool) (w₅ : V₅ → Bool) (w₆ : V₆ → Bool) :
    Prop :=
  ∀ c ∈ φ, c.eval w₁ w₂ w₃ w₄ w₅ w₆ = true

/-- The blocks of a decoupled clause of the describer: three windows, three witness blocks. -/
abbrev Clause6W (ℓa ℓb ℓc r : ℕ) : Type :=
  Clause6 (Fin (2 ^ ℓa)) (Fin (2 ^ ℓb)) (Fin (2 ^ ℓc)) (Fin (2 ^ r)) (Fin (2 ^ r)) (Fin (2 ^ r))

/-- The input bits presenting a decoupled clause: the three window indices, the three witness
indices, then the six signs. -/
def clauseInput6 (ℓa ℓb ℓc r : ℕ) (c : Clause6W ℓa ℓb ℓc r) : List Bool :=
  bitsOfNat ℓa c.l₁.var ++ bitsOfNat ℓb c.l₂.var ++ bitsOfNat ℓc c.l₃.var ++
    bitsOfNat r c.l₄.var ++ bitsOfNat r c.l₅.var ++ bitsOfNat r c.l₆.var ++
    [c.l₁.pos, c.l₂.pos, c.l₃.pos, c.l₄.pos, c.l₅.pos, c.l₆.pos]

@[simp] theorem length_clauseInput6 (ℓa ℓb ℓc r : ℕ) (c : Clause6W ℓa ℓb ℓc r) :
    (clauseInput6 ℓa ℓb ℓc r c).length = ℓa + ℓb + ℓc + 3 * r + 6 := by
  simp [clauseInput6]; omega

/-- The decoupled 6SAT formula that `C` succinctly describes. -/
def Circuit.formula6 (C : Circuit) (ℓa ℓb ℓc r : ℕ) :
    Cnf6 (Fin (2 ^ ℓa)) (Fin (2 ^ ℓb)) (Fin (2 ^ ℓc)) (Fin (2 ^ r)) (Fin (2 ^ r)) (Fin (2 ^ r)) :=
  {c | C.evalBits (clauseInput6 ℓa ℓb ℓc r c) = true}

/-! ## The description -/

/-- `C` **succinctly describes the decider `𝒟` through three windows**, on `n, x, y` and time
`T`: three tables `A, B, C` complete to a satisfying 6-tuple of the described formula exactly
when the decider accepts, within cost `T`, strings `a, b` of length at most `T` whose tape
encodings start with `A` then `C` (for `a`) and with `B` (for `b`). -/
def Circuit.DescribesWindows (Cc : Circuit) (ℓa ℓb ℓc r : ℕ) (D : Decider) (n : ℕ)
    (x y : Cost.BitStr) (T : ℕ) : Prop :=
  ∀ (A : Fin (2 ^ ℓa) → Bool) (B : Fin (2 ^ ℓb) → Bool) (C : Fin (2 ^ ℓc) → Bool),
    (∃ w₁ w₂ w₃ : Fin (2 ^ r) → Bool, (Cc.formula6 ℓa ℓb ℓc r).Sat A B C w₁ w₂ w₃) ↔
      ∃ ap bp : Cost.BitStr, ap.length ≤ T ∧ bp.length ≤ T ∧
        (∀ j : Fin (2 ^ ℓa), A j = tapeBits ap j) ∧ (∀ j : Fin (2 ^ ℓb), B j = tapeBits bp j) ∧
        (∀ j : Fin (2 ^ ℓc), C j = tapeBits ap (2 ^ ℓa + j)) ∧ D.AcceptsWithin n x y ap bp T

/-- The input of the windowed describer: the three window lengths in unary, then the input of
the 3SAT describer. -/
abbrev Desc6Input : Type := (Unary × Unary × Unary) × DescInput

/-- **Succinct decoupled descriptions of deciders through three windows**
(`prop:explicit-padded-succinct-deciders`, in the form of slice P4g). An instance of this
structure is the proposition. -/
structure WindowDescriber where
  /-- `r₀(T, σ)`, the index length of the three witness blocks. -/
  r₀ : ℕ → ℕ → ℕ
  /-- `s₀(n, T, Q, σ)`, the gate bound. -/
  s₀ : ℕ → ℕ → ℕ → ℕ → ℕ
  /-- The algorithm, in polynomial time. -/
  describe : PolyTimeFun Desc6Input Circuit
  /-- The parameters, in polynomial time from `(n, T, Q, σ)`. -/
  params : PolyTimeFun (ℕ × ℕ × ℕ × ℕ) (ℕ × ℕ)
  params_eq : ∀ n T Q σ, params (n, T, Q, σ) = (r₀ T σ, s₀ n T Q σ)
  /-- `r₀ = O(log T + log σ)`. -/
  r₀_le : ∃ c, ∀ T σ, r₀ T σ ≤ c * (Nat.size T + Nat.size σ + 1)
  /-- `4T ≤ 2^{r₀}`: the witness blocks hold the tableau's two input regions. -/
  four_mul_le : ∀ T σ, 4 * T ≤ 2 ^ r₀ T σ
  /-- `s₀ = poly(log n, log T, Q, σ)`. -/
  s₀_le : ∃ P : Polynomial ℕ, ∀ n T Q σ, s₀ n T Q σ ≤ P.eval (Nat.size n + Nat.size T + Q + σ)
  /-- The describer has `ℓa + ℓb + ℓc + 3 r₀ + 6` inputs. -/
  inputs_eq : ∀ (ua ub uc : Unary) D n T Q σ x y,
    (describe ((ua, ub, uc), (D, n, T, Q, σ), x, y)).inputs =
      ua.length + ub.length + uc.length + 3 * r₀ T σ + 6
  /-- The describer is a well-formed circuit. -/
  wellFormed : ∀ inp, (describe inp).WellFormed
  /-- At most `s₀` gates on valid inputs whose windows fit the witness indices. -/
  size_le : ∀ (ua ub uc : Unary) D n T Q σ x y, Valid D n T Q σ x y →
    ua.length ≤ r₀ T σ → ub.length ≤ r₀ T σ → uc.length ≤ r₀ T σ →
    (describe ((ua, ub, uc), (D, n, T, Q, σ), x, y)).size ≤ s₀ n T Q σ
  /-- The describer describes the decider through the windows, when the windows fit the two
  input regions of the tableau and the witness indices. -/
  describes : ∀ (ua ub uc : Unary) (D : Decider) n T Q σ x y, Valid D.prog n T Q σ x y →
    2 ^ ua.length + 2 ^ uc.length ≤ 2 * T → 2 ^ ub.length ≤ 2 * T →
    ua.length ≤ r₀ T σ → ub.length ≤ r₀ T σ → uc.length ≤ r₀ T σ →
    (describe ((ua, ub, uc), (D.prog, n, T, Q, σ), x, y)).DescribesWindows ua.length ub.length
      uc.length (r₀ T σ) D n x y T

end MIPRE.SAT

end

/- MIPRE.Foundations.SAT.Formula -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Boolean formulas and their circuits

A formula (`Fml`) is a tree of `and`, `or`, `not` over input bits and constants. Its
post-order flattening (`Fml.flattenAt`) is a circuit in which every gate is read at most once
(input bits are read through fresh `input` gates, which `Circuit.WellFormed` does not count),
so a formula's circuit is well-formed whatever the formula (`Fml.toCircuit_wellFormed`), and
computes the formula (`Fml.eval_toCircuit`). The describer of the succinct Cook–Levin
theorem is built as a formula, which confines the circuit bookkeeping to this file
(`planning/succinct-cook-levin.md`, S3).
-/

namespace MIPRE.SAT

open Cost

/-- Boolean formulas over input bits. -/
inductive Fml where
  | inp (i : ℕ)
  | const (b : Bool)
  | and (f g : Fml)
  | or (f g : Fml)
  | not (f : Fml)
  deriving DecidableEq, Repr, Inhabited

namespace Fml

/-- The value of a formula on the input bits `x`. -/
def eval (x : ℕ → Bool) : Fml → Bool
  | inp i => x i
  | const b => b
  | and f g => f.eval x && g.eval x
  | or f g => f.eval x || g.eval x
  | not f => !f.eval x

/-- The number of nodes: the number of gates of the circuit. -/
def size : Fml → ℕ
  | inp _ => 1
  | const _ => 1
  | and f g => f.size + g.size + 1
  | or f g => f.size + g.size + 1
  | not f => f.size + 1

theorem size_pos (f : Fml) : 0 < f.size := by cases f <;> simp [size]

/-- Every input bit read is below `n`. -/
def InputsLt (n : ℕ) : Fml → Prop
  | inp i => i < n
  | const _ => True
  | and f g => f.InputsLt n ∧ g.InputsLt n
  | or f g => f.InputsLt n ∧ g.InputsLt n
  | not f => f.InputsLt n

theorem InputsLt.mono {n m : ℕ} (h : n ≤ m) {f : Fml} (hf : f.InputsLt n) : f.InputsLt m := by
  induction f with
  | inp _ => exact lt_of_lt_of_le hf h
  | const _ => trivial
  | and _ _ ihf ihg => exact ⟨ihf hf.1, ihg hf.2⟩
  | or _ _ ihf ihg => exact ⟨ihf hf.1, ihg hf.2⟩
  | not _ ihf => exact ihf hf

/-! ## Formulas as data: the post-order serialization -/

/-- The nodes of the post-order (reverse Polish) serialization of a formula. -/
inductive Node where
  | inp (i : ℕ)
  | const (b : Bool)
  | and
  | or
  | not
  deriving DecidableEq, Repr, Inhabited

namespace Node

/-- Nodes as data: a unary tag and the payload. -/
def toData : Node → Data
  | inp i => .cons (.ofNat 0) (encode i)
  | const b => .cons (.ofNat 1) (encode b)
  | and => .cons (.ofNat 2) .nil
  | or => .cons (.ofNat 3) .nil
  | not => .cons (.ofNat 4) .nil

/-- Decoding nodes. -/
def ofData? : Data → Option Node
  | .cons .nil p => (decode p : Option ℕ).map inp
  | .cons (.cons .nil .nil) p => (decode p : Option Bool).map const
  | .cons (.cons .nil (.cons .nil .nil)) .nil => some and
  | .cons (.cons .nil (.cons .nil (.cons .nil .nil))) .nil => some or
  | .cons (.cons .nil (.cons .nil (.cons .nil (.cons .nil .nil)))) .nil => some not
  | _ => none

theorem ofData?_toData : ∀ nd : Node, ofData? nd.toData = some nd
  | inp i => by simp [toData, ofData?, Data.ofNat, SizedEncoding.decode_encode]
  | const b => by cases b <;> rfl
  | and => rfl
  | or => rfl
  | not => rfl

instance : SizedEncoding Node where
  encode := toData
  decode := ofData?
  decode_encode := ofData?_toData

theorem encode_inp (i : ℕ) : (encode (inp i) : Data) = .cons (.ofNat 0) (encode i) := rfl
theorem encode_const (b : Bool) : (encode (const b) : Data) = .cons (.ofNat 1) (encode b) := rfl
theorem encode_and : (encode and : Data) = .cons (.ofNat 2) .nil := rfl
theorem encode_or : (encode or : Data) = .cons (.ofNat 3) .nil := rfl
theorem encode_not : (encode not : Data) = .cons (.ofNat 4) .nil := rfl

end Node

/-- The post-order serialization of a formula. -/
def rpn : Fml → List Node
  | inp i => [.inp i]
  | const b => [.const b]
  | and f g => f.rpn ++ g.rpn ++ [.and]
  | or f g => f.rpn ++ g.rpn ++ [.or]
  | not f => f.rpn ++ [.not]

@[simp] theorem length_rpn : ∀ f : Fml, f.rpn.length = f.size
  | inp _ => rfl
  | const _ => rfl
  | and f g => by simp [rpn, size, length_rpn f, length_rpn g]; omega
  | or f g => by simp [rpn, size, length_rpn f, length_rpn g]; omega
  | not f => by simp [rpn, size, length_rpn f]

/-- One step of parsing a post-order serialization with a stack of formulas (a malformed
input leaves the stack unchanged). -/
def parseStep (st : List Fml) : Node → List Fml
  | .inp i => inp i :: st
  | .const b => const b :: st
  | .and => match st with
    | g :: f :: st => and f g :: st
    | _ => st
  | .or => match st with
    | g :: f :: st => or f g :: st
    | _ => st
  | .not => match st with
    | f :: st => not f :: st
    | _ => st

theorem foldl_parseStep_rpn : ∀ (f : Fml) (rest : List Node) (st : List Fml),
    (f.rpn ++ rest).foldl parseStep st = rest.foldl parseStep (f :: st)
  | inp _, rest, st => rfl
  | const _, rest, st => rfl
  | and f g, rest, st => by
    simp only [rpn, List.append_assoc]
    rw [foldl_parseStep_rpn f, foldl_parseStep_rpn g]
    rfl
  | or f g, rest, st => by
    simp only [rpn, List.append_assoc]
    rw [foldl_parseStep_rpn f, foldl_parseStep_rpn g]
    rfl
  | not f, rest, st => by
    simp only [rpn, List.append_assoc]
    rw [foldl_parseStep_rpn f]
    rfl

/-- Parsing a post-order serialization. -/
def parse (l : List Node) : Option Fml :=
  match l.foldl parseStep [] with
  | [f] => some f
  | _ => none

theorem parse_rpn (f : Fml) : parse f.rpn = some f := by
  unfold parse
  have := foldl_parseStep_rpn f [] []
  rw [List.append_nil] at this
  rw [this]
  rfl

/-- Formulas encode as their post-order serializations, so that a program builds a formula
by appending lists. -/
instance : SizedEncoding Fml where
  encode f := encode f.rpn
  decode d := (decode d : Option (List Node)).bind parse
  decode_encode f := by simp [SizedEncoding.decode_encode, parse_rpn]

theorem encode_fml (f : Fml) : (encode f : Data) = encode f.rpn := rfl

/-- The serialization, as a polynomial-time function (the encoding is the same). -/
noncomputable def rpnF : PolyTimeFun Fml (List Node) := PolyTimeFun.ofEncodeEq rpn fun _ => rfl

@[simp] theorem rpnF_apply (f : Fml) : rpnF f = f.rpn := rfl

/-- The constructors as polynomial-time functions. -/
noncomputable def inpF : PolyTimeFun ℕ Fml :=
  PolyTimeFun.cast (PolyTimeFun.cons (PolyTimeFun.tagged 0 Node.inp Node.encode_inp)
    (PolyTimeFun.const [])) inp fun _ => rfl

noncomputable def constF : PolyTimeFun Bool Fml :=
  PolyTimeFun.cast (PolyTimeFun.cons (PolyTimeFun.tagged 1 Node.const Node.encode_const)
    (PolyTimeFun.const [])) const fun _ => rfl

noncomputable def andF : PolyTimeFun (Fml × Fml) Fml :=
  PolyTimeFun.cast (PolyTimeFun.append.comp
    ((PolyTimeFun.append.comp ((rpnF.comp PolyTimeFun.fst).pair (rpnF.comp PolyTimeFun.snd))).pair
      (PolyTimeFun.const [Node.and])))
    (fun p => and p.1 p.2) fun _ => rfl

noncomputable def orF : PolyTimeFun (Fml × Fml) Fml :=
  PolyTimeFun.cast (PolyTimeFun.append.comp
    ((PolyTimeFun.append.comp ((rpnF.comp PolyTimeFun.fst).pair (rpnF.comp PolyTimeFun.snd))).pair
      (PolyTimeFun.const [Node.or])))
    (fun p => or p.1 p.2) fun _ => rfl

noncomputable def notF : PolyTimeFun Fml Fml :=
  PolyTimeFun.cast (PolyTimeFun.append.comp (rpnF.pair (PolyTimeFun.const [Node.not]))) not
    fun _ => rfl

@[simp] theorem inpF_apply (i : ℕ) : inpF i = inp i := rfl
@[simp] theorem constF_apply (b : Bool) : constF b = const b := rfl
@[simp] theorem andF_apply (p : Fml × Fml) : andF p = and p.1 p.2 := rfl
@[simp] theorem orF_apply (p : Fml × Fml) : orF p = or p.1 p.2 := rfl
@[simp] theorem notF_apply (f : Fml) : notF f = not f := rfl

/-! ## Flattening to a circuit -/

/-- The post-order gate list of a formula whose first gate is at position `base`: the output
gate is the last one, at `base + size - 1`. -/
def flattenAt (base : ℕ) : Fml → List Gate
  | inp i => [.input i]
  | const b => [.const b]
  | and f g => f.flattenAt base ++ g.flattenAt (base + f.size) ++
      [.and (base + f.size - 1) (base + f.size + g.size - 1)]
  | or f g => f.flattenAt base ++ g.flattenAt (base + f.size) ++
      [.or (base + f.size - 1) (base + f.size + g.size - 1)]
  | not f => f.flattenAt base ++ [.not (base + f.size - 1)]

@[simp] theorem length_flattenAt (base : ℕ) : ∀ f : Fml, (f.flattenAt base).length = f.size
  | inp _ => rfl
  | const _ => rfl
  | and f g => by
    simp only [flattenAt, size, List.length_append, List.length_singleton, length_flattenAt base f,
      length_flattenAt _ g]
  | or f g => by
    simp only [flattenAt, size, List.length_append, List.length_singleton, length_flattenAt base f,
      length_flattenAt _ g]
  | not f => by
    simp only [flattenAt, size, List.length_append, List.length_singleton, length_flattenAt base f]

/-- The circuit of a formula on `n` inputs. -/
def toCircuit (n : ℕ) (f : Fml) : Circuit := ⟨n, f.flattenAt 0⟩

@[simp] theorem toCircuit_inputs (n : ℕ) (f : Fml) : (f.toCircuit n).inputs = n := rfl

@[simp] theorem toCircuit_size (n : ℕ) (f : Fml) : (f.toCircuit n).size = f.size := by
  simp [toCircuit, Circuit.size]

/-- Every reference of the gate at position `k` of `flattenAt base f` lies in `[base, base + k)`. -/
theorem refs_flattenAt (base : ℕ) : ∀ (f : Fml) (k : ℕ) (hk : k < (f.flattenAt base).length),
    ∀ u ∈ (f.flattenAt base)[k].refs, base ≤ u ∧ u < base + k
  | inp _, k, hk, u, hu => by
    simp only [flattenAt, List.length_singleton] at hk
    obtain rfl : k = 0 := by omega
    simp [flattenAt, Gate.refs] at hu
  | const _, k, hk, u, hu => by
    simp only [flattenAt, List.length_singleton] at hk
    obtain rfl : k = 0 := by omega
    simp [flattenAt, Gate.refs] at hu
  | and f g, k, hk, u, hu => by
    have hf := length_flattenAt base f
    have hg := length_flattenAt (base + f.size) g
    have hfp := f.size_pos
    have hgp := g.size_pos
    simp only [flattenAt] at hk hu
    rw [List.getElem_append] at hu
    split at hu
    · rename_i h1
      rw [List.getElem_append] at hu
      split at hu
      · rename_i h2
        have := refs_flattenAt base f k (by omega) u hu
        omega
      · rename_i h2
        have := refs_flattenAt (base + f.size) g (k - (f.flattenAt base).length)
          (by simp only [List.length_append, hf, hg, List.length_singleton] at hk h1 ⊢; omega) u hu
        simp only [List.length_append, hf] at h1
        omega
    · rename_i h1
      simp only [List.length_append, hf, hg, List.length_singleton] at h1 hk
      have : k - (f.size + g.size) = 0 := by omega
      simp [this, Gate.refs] at hu
      rcases hu with rfl | rfl <;> omega
  | or f g, k, hk, u, hu => by
    have hf := length_flattenAt base f
    have hg := length_flattenAt (base + f.size) g
    have hfp := f.size_pos
    have hgp := g.size_pos
    simp only [flattenAt] at hk hu
    rw [List.getElem_append] at hu
    split at hu
    · rename_i h1
      rw [List.getElem_append] at hu
      split at hu
      · rename_i h2
        have := refs_flattenAt base f k (by omega) u hu
        omega
      · rename_i h2
        have := refs_flattenAt (base + f.size) g (k - (f.flattenAt base).length)
          (by simp only [List.length_append, hf, hg, List.length_singleton] at hk h1 ⊢; omega) u hu
        simp only [List.length_append, hf] at h1
        omega
    · rename_i h1
      simp only [List.length_append, hf, hg, List.length_singleton] at h1 hk
      have : k - (f.size + g.size) = 0 := by omega
      simp [this, Gate.refs] at hu
      rcases hu with rfl | rfl <;> omega
  | not f, k, hk, u, hu => by
    have hf := length_flattenAt base f
    have hfp := f.size_pos
    simp only [flattenAt] at hk hu
    rw [List.getElem_append] at hu
    split at hu
    · rename_i h1
      have := refs_flattenAt base f k (by omega) u hu
      omega
    · rename_i h1
      simp only [List.length_append, hf, List.length_singleton] at h1 hk
      have : k - f.size = 0 := by omega
      simp [this, Gate.refs] at hu
      omega

/-- The number of references to `u` in a gate list. -/
def refCount (gs : List Gate) (u : ℕ) : ℕ := (gs.map fun g => g.refs.count u).sum

@[simp] theorem refCount_nil (u : ℕ) : refCount [] u = 0 := rfl

@[simp] theorem refCount_append (gs hs : List Gate) (u : ℕ) :
    refCount (gs ++ hs) u = refCount gs u + refCount hs u := by
  simp [refCount]

@[simp] theorem refCount_singleton (g : Gate) (u : ℕ) : refCount [g] u = g.refs.count u := by
  simp [refCount]

/-- A gate list whose references at position `k` are in `[base, base + k)` references no `u`
outside `[base, base + length - 1)`. -/
theorem refCount_eq_zero_of_forall (gs : List Gate) (u : ℕ)
    (h : ∀ (k : ℕ) (hk : k < gs.length), u ∉ gs[k].refs) : refCount gs u = 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [refCount, List.map_cons, List.sum_cons]
    have h0 : u ∉ g.refs := h 0 (by simp)
    rw [List.count_eq_zero.mpr h0, Nat.zero_add]
    exact ih fun k hk => h (k + 1) (by simpa using hk)

theorem refCount_flattenAt_eq_zero (base : ℕ) (f : Fml) (u : ℕ)
    (hu : u < base ∨ base + f.size - 1 ≤ u) : refCount (f.flattenAt base) u = 0 := by
  apply refCount_eq_zero_of_forall
  intro k hk hmem
  have := refs_flattenAt base f k hk u hmem
  simp only [length_flattenAt] at hk
  omega

/-- Every gate of the circuit of a formula is read at most once, and the output gate is read
by no gate. -/
theorem refCount_flattenAt_le (base : ℕ) : ∀ (f : Fml) (u : ℕ), refCount (f.flattenAt base) u ≤ 1
  | inp _, u => by simp [flattenAt, Gate.refs]
  | const _, u => by simp [flattenAt, Gate.refs]
  | and f g, u => by
    have hfp := f.size_pos
    have hgp := g.size_pos
    simp only [flattenAt, refCount_append, refCount_singleton, Gate.refs]
    have hf := refCount_flattenAt_le base f u
    have hg := refCount_flattenAt_le (base + f.size) g u
    have hf0 := refCount_flattenAt_eq_zero base f u
    have hg0 := refCount_flattenAt_eq_zero (base + f.size) g u
    by_cases h1 : u = base + f.size - 1
    · rw [hf0 (by omega), hg0 (by omega)]
      subst h1
      simp only [List.count_cons, List.count_nil, beq_iff_eq]
      split_ifs <;> omega
    · by_cases h2 : u = base + f.size + g.size - 1
      · rw [hf0 (by omega), hg0 (by omega)]
        subst h2
        simp only [List.count_cons, List.count_nil, beq_iff_eq]
        split_ifs <;> omega
      · have : List.count u [base + f.size - 1, base + f.size + g.size - 1] = 0 := by
          simp [Ne.symm h1, Ne.symm h2]
        rw [this]
        by_cases h3 : u < base + f.size
        · rw [hg0 (by omega)]; omega
        · rw [hf0 (by omega)]; omega
  | or f g, u => by
    have hfp := f.size_pos
    have hgp := g.size_pos
    simp only [flattenAt, refCount_append, refCount_singleton, Gate.refs]
    have hf := refCount_flattenAt_le base f u
    have hg := refCount_flattenAt_le (base + f.size) g u
    have hf0 := refCount_flattenAt_eq_zero base f u
    have hg0 := refCount_flattenAt_eq_zero (base + f.size) g u
    by_cases h1 : u = base + f.size - 1
    · rw [hf0 (by omega), hg0 (by omega)]
      subst h1
      simp only [List.count_cons, List.count_nil, beq_iff_eq]
      split_ifs <;> omega
    · by_cases h2 : u = base + f.size + g.size - 1
      · rw [hf0 (by omega), hg0 (by omega)]
        subst h2
        simp only [List.count_cons, List.count_nil, beq_iff_eq]
        split_ifs <;> omega
      · have : List.count u [base + f.size - 1, base + f.size + g.size - 1] = 0 := by
          simp [Ne.symm h1, Ne.symm h2]
        rw [this]
        by_cases h3 : u < base + f.size
        · rw [hg0 (by omega)]; omega
        · rw [hf0 (by omega)]; omega
  | not f, u => by
    have hfp := f.size_pos
    simp only [flattenAt, refCount_append, refCount_singleton, Gate.refs]
    have hf := refCount_flattenAt_le base f u
    have hf0 := refCount_flattenAt_eq_zero base f u
    by_cases h1 : u = base + f.size - 1
    · rw [hf0 (by omega)]; subst h1; simp
    · have : List.count u [base + f.size - 1] = 0 := by simp [List.count_cons, Ne.symm h1]
      rw [this]; omega

theorem inputsLt_of_mem_flattenAt {n : ℕ} (base : ℕ) :
    ∀ (f : Fml), f.InputsLt n → ∀ i, Gate.input i ∈ f.flattenAt base → i < n
  | inp j, hf, i, hi => by simp [flattenAt] at hi; subst hi; exact hf
  | const _, _, i, hi => by simp [flattenAt] at hi
  | and f g, ⟨hf, hg⟩, i, hi => by
    simp only [flattenAt, List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at hi
    rcases hi with hi | hi
    · exact inputsLt_of_mem_flattenAt base f hf i hi
    · exact inputsLt_of_mem_flattenAt _ g hg i hi
  | or f g, ⟨hf, hg⟩, i, hi => by
    simp only [flattenAt, List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at hi
    rcases hi with hi | hi
    · exact inputsLt_of_mem_flattenAt base f hf i hi
    · exact inputsLt_of_mem_flattenAt _ g hg i hi
  | not f, hf, i, hi => by
    simp only [flattenAt, List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at hi
    exact inputsLt_of_mem_flattenAt base f hf i hi

/-- **The circuit of a formula is well-formed.** -/
theorem toCircuit_wellFormed {n : ℕ} (f : Fml) (hf : f.InputsLt n) : (f.toCircuit n).WellFormed where
  refs_lt k hk u hu := by have := (refs_flattenAt 0 f k hk u hu).2; omega
  inputs_lt i hi := inputsLt_of_mem_flattenAt 0 f hf i hi
  fanout_le u := (refCount_flattenAt_le 0 f u).trans (by omega)
  output_terminal := by
    show refCount (f.flattenAt 0) ((f.flattenAt 0).length - 1) = 0
    rw [length_flattenAt]
    exact refCount_flattenAt_eq_zero 0 f _ (Or.inr (by omega))
  nonempty := by
    intro h
    have h1 := length_flattenAt 0 f
    have h2 := f.size_pos
    have h' : f.flattenAt 0 = [] := h
    rw [h'] at h1
    simp only [List.length_nil] at h1
    omega

/-! ## Evaluation -/

/-- The value of a gate depends only on the gates up to it: appending gates changes nothing. -/
theorem Circuit.valueAt_append (n : ℕ) (gs post : List Gate) (x : ℕ → Bool) (k : ℕ)
    (hk : k < gs.length) :
    (Circuit.mk n (gs ++ post)).valueAt x k = (Circuit.mk n gs).valueAt x k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [Circuit.valueAt_eq, Circuit.valueAt_eq]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left hk]
    congr 1
    congr 1
    funext i
    exact ih i i.isLt (lt_trans i.isLt hk)

/-- The values of the earlier gates, as read by a gate. -/
theorem Circuit.getD_ofFn_valueAt (C : Circuit) (x : ℕ → Bool) (k u : ℕ) (hu : u < k) :
    (List.ofFn fun i : Fin k => C.valueAt x i).getD u false = C.valueAt x u := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hu]
  rfl

/-- The output gate of `flattenAt` placed after `pre` computes the formula, whatever follows. -/
theorem valueAt_flattenAt (n : ℕ) (x : ℕ → Bool) :
    ∀ (f : Fml) (pre post : List Gate),
      (Circuit.mk n (pre ++ f.flattenAt pre.length ++ post)).valueAt x (pre.length + f.size - 1) =
        f.eval x
  | inp i, pre, post => by
    simp only [flattenAt, size, Nat.add_sub_cancel]
    rw [Circuit.valueAt_eq]
    simp [List.getD_eq_getElem?_getD, eval, Gate.eval]
  | const b, pre, post => by
    simp only [flattenAt, size, Nat.add_sub_cancel]
    rw [Circuit.valueAt_eq]
    simp [List.getD_eq_getElem?_getD, eval, Gate.eval]
  | and f g, pre, post => by
    have hfp := f.size_pos
    have hgp := g.size_pos
    have hf : (Circuit.mk n (pre ++ (f.flattenAt pre.length ++ (g.flattenAt (pre.length + f.size) ++
        ([Gate.and (pre.length + f.size - 1) (pre.length + f.size + g.size - 1)] ++ post))))).valueAt x
          (pre.length + f.size - 1) = f.eval x := by
      have := valueAt_flattenAt n x f pre (g.flattenAt (pre.length + f.size) ++
        [Gate.and (pre.length + f.size - 1) (pre.length + f.size + g.size - 1)] ++ post)
      simp only [List.append_assoc] at this
      exact this
    have hg : (Circuit.mk n (pre ++ (f.flattenAt pre.length ++ (g.flattenAt (pre.length + f.size) ++
        ([Gate.and (pre.length + f.size - 1) (pre.length + f.size + g.size - 1)] ++ post))))).valueAt x
          (pre.length + f.size + g.size - 1) = g.eval x := by
      have := valueAt_flattenAt n x g (pre ++ f.flattenAt pre.length)
        ([Gate.and (pre.length + f.size - 1) (pre.length + f.size + g.size - 1)] ++ post)
      simp only [List.length_append, length_flattenAt, List.append_assoc] at this
      exact this
    have hlist : pre ++ (and f g).flattenAt pre.length ++ post =
        pre ++ (f.flattenAt pre.length ++ (g.flattenAt (pre.length + f.size) ++
          ([Gate.and (pre.length + f.size - 1) (pre.length + f.size + g.size - 1)] ++ post))) := by
      simp [flattenAt]
    rw [hlist]
    rw [Circuit.valueAt_eq]
    simp only [size, List.getD_eq_getElem?_getD]
    have hk : pre.length + (f.size + g.size + 1) - 1 = pre.length + f.size + g.size := by omega
    rw [hk]
    have hget : (pre ++ (f.flattenAt pre.length ++ (g.flattenAt (pre.length + f.size) ++
        ([Gate.and (pre.length + f.size - 1) (pre.length + f.size + g.size - 1)] ++ post))))[
          pre.length + f.size + g.size]? =
        some (Gate.and (pre.length + f.size - 1) (pre.length + f.size + g.size - 1)) := by
      rw [List.getElem?_append_right (by (try simp only [length_flattenAt]); omega),
        List.getElem?_append_right (by (try simp only [length_flattenAt]); omega),
        List.getElem?_append_right (by (try simp only [length_flattenAt]); omega)]
      have h0 : pre.length + f.size + g.size - pre.length - (f.flattenAt pre.length).length -
          (g.flattenAt (pre.length + f.size)).length = 0 := by
        simp only [length_flattenAt]; omega
      rw [h0]; rfl
    rw [hget]
    simp only [Option.getD_some, Gate.eval, eval]
    rw [Circuit.getD_ofFn_valueAt _ _ _ _ (by omega), Circuit.getD_ofFn_valueAt _ _ _ _ (by omega),
      hf, hg]
  | or f g, pre, post => by
    have hfp := f.size_pos
    have hgp := g.size_pos
    have hf : (Circuit.mk n (pre ++ (f.flattenAt pre.length ++ (g.flattenAt (pre.length + f.size) ++
        ([Gate.or (pre.length + f.size - 1) (pre.length + f.size + g.size - 1)] ++ post))))).valueAt x
          (pre.length + f.size - 1) = f.eval x := by
      have := valueAt_flattenAt n x f pre (g.flattenAt (pre.length + f.size) ++
        [Gate.or (pre.length + f.size - 1) (pre.length + f.size + g.size - 1)] ++ post)
      simp only [List.append_assoc] at this
      exact this
    have hg : (Circuit.mk n (pre ++ (f.flattenAt pre.length ++ (g.flattenAt (pre.length + f.size) ++
        ([Gate.or (pre.length + f.size - 1) (pre.length + f.size + g.size - 1)] ++ post))))).valueAt x
          (pre.length + f.size + g.size - 1) = g.eval x := by
      have := valueAt_flattenAt n x g (pre ++ f.flattenAt pre.length)
        ([Gate.or (pre.length + f.size - 1) (pre.length + f.size + g.size - 1)] ++ post)
      simp only [List.length_append, length_flattenAt, List.append_assoc] at this
      exact this
    have hlist : pre ++ (or f g).flattenAt pre.length ++ post =
        pre ++ (f.flattenAt pre.length ++ (g.flattenAt (pre.length + f.size) ++
          ([Gate.or (pre.length + f.size - 1) (pre.length + f.size + g.size - 1)] ++ post))) := by
      simp [flattenAt]
    rw [hlist]
    rw [Circuit.valueAt_eq]
    simp only [size, List.getD_eq_getElem?_getD]
    have hk : pre.length + (f.size + g.size + 1) - 1 = pre.length + f.size + g.size := by omega
    rw [hk]
    have hget : (pre ++ (f.flattenAt pre.length ++ (g.flattenAt (pre.length + f.size) ++
        ([Gate.or (pre.length + f.size - 1) (pre.length + f.size + g.size - 1)] ++ post))))[
          pre.length + f.size + g.size]? =
        some (Gate.or (pre.length + f.size - 1) (pre.length + f.size + g.size - 1)) := by
      rw [List.getElem?_append_right (by (try simp only [length_flattenAt]); omega),
        List.getElem?_append_right (by (try simp only [length_flattenAt]); omega),
        List.getElem?_append_right (by (try simp only [length_flattenAt]); omega)]
      have h0 : pre.length + f.size + g.size - pre.length - (f.flattenAt pre.length).length -
          (g.flattenAt (pre.length + f.size)).length = 0 := by
        simp only [length_flattenAt]; omega
      rw [h0]; rfl
    rw [hget]
    simp only [Option.getD_some, Gate.eval, eval]
    rw [Circuit.getD_ofFn_valueAt _ _ _ _ (by omega), Circuit.getD_ofFn_valueAt _ _ _ _ (by omega),
      hf, hg]
  | not f, pre, post => by
    have hfp := f.size_pos
    have hf : (Circuit.mk n (pre ++ (f.flattenAt pre.length ++
        ([Gate.not (pre.length + f.size - 1)] ++ post)))).valueAt x (pre.length + f.size - 1) =
          f.eval x := by
      have := valueAt_flattenAt n x f pre ([Gate.not (pre.length + f.size - 1)] ++ post)
      simp only [List.append_assoc] at this
      exact this
    have hlist : pre ++ (not f).flattenAt pre.length ++ post =
        pre ++ (f.flattenAt pre.length ++ ([Gate.not (pre.length + f.size - 1)] ++ post)) := by
      simp [flattenAt]
    rw [hlist]
    rw [Circuit.valueAt_eq]
    simp only [size, List.getD_eq_getElem?_getD]
    have hk : pre.length + (f.size + 1) - 1 = pre.length + f.size := by omega
    rw [hk]
    have hget : (pre ++ (f.flattenAt pre.length ++ ([Gate.not (pre.length + f.size - 1)] ++ post)))[
          pre.length + f.size]? = some (Gate.not (pre.length + f.size - 1)) := by
      rw [List.getElem?_append_right (by (try simp only [length_flattenAt]); omega),
        List.getElem?_append_right (by (try simp only [length_flattenAt]); omega)]
      have h0 : pre.length + f.size - pre.length - (f.flattenAt pre.length).length = 0 := by
        simp only [length_flattenAt]; omega
      rw [h0]; rfl
    rw [hget]
    simp only [Option.getD_some, Gate.eval, eval]
    rw [Circuit.getD_ofFn_valueAt _ _ _ _ (by omega), hf]

/-- **The circuit of a formula computes it.** -/
theorem eval_toCircuit (n : ℕ) (f : Fml) (x : ℕ → Bool) : (f.toCircuit n).eval x = f.eval x := by
  have h : (Circuit.mk n (f.flattenAt 0)).valueAt x (0 + f.size - 1) = f.eval x := by
    have := valueAt_flattenAt n x f [] []
    rwa [List.append_nil] at this
  rw [Nat.zero_add] at h
  unfold Circuit.eval
  have hne : f.flattenAt 0 ≠ [] := by
    intro h'
    have h1 := length_flattenAt 0 f
    rw [h'] at h1
    have h2 := f.size_pos
    simp only [List.length_nil] at h1
    omega
  simp only [toCircuit, hne, ↓reduceIte, length_flattenAt]
  exact h

theorem evalBits_toCircuit (n : ℕ) (f : Fml) (l : List Bool) :
    (f.toCircuit n).evalBits l = f.eval fun i => l.getD i false :=
  eval_toCircuit n f _

end Fml

end MIPRE.SAT

end

/- MIPRE.Foundations.SAT.Flatten -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# Flattening a formula to a circuit, in polynomial time

A formula is encoded as its post-order serialization (`Fml.rpn`), and the circuit of a
formula (`Fml.flattenAt 0`) is computed from that serialization by a single left-to-right
scan with a stack of gate indices (`flStep`, `flatten`): an input or constant node emits its
gate and pushes the gate's index; a connective pops the indices of its arguments, emits the
gate and pushes the new index. The scan is a fold, so the program is a `PolyTimeFun.foldl`
of the step (`PolyTimeFun.casesNode` dispatches on the node), and `Fml.toCircuitF` is the
circuit of a formula on a given number of inputs as a polynomial-time function
(`planning/succinct-cook-levin.md`, S3).
-/

namespace MIPRE.SAT

open Cost Polynomial

/-! ## The scan -/

/-- The state of the scan: the stack of gate indices, the gates so far (reversed), and the
number of gates so far. -/
abbrev FlState : Type := List ℕ × List Gate × ℕ

/-- One step of the scan. -/
def flStep (s : FlState) : Fml.Node → FlState
  | .inp i => (s.2.2 :: s.1, Gate.input i :: s.2.1, s.2.2 + 1)
  | .const b => (s.2.2 :: s.1, Gate.const b :: s.2.1, s.2.2 + 1)
  | .and => match s.1 with
    | g :: f :: vs => (s.2.2 :: vs, Gate.and f g :: s.2.1, s.2.2 + 1)
    | _ => s
  | .or => match s.1 with
    | g :: f :: vs => (s.2.2 :: vs, Gate.or f g :: s.2.1, s.2.2 + 1)
    | _ => s
  | .not => match s.1 with
    | f :: vs => (s.2.2 :: vs, Gate.not f :: s.2.1, s.2.2 + 1)
    | _ => s

/-- The scan of the serialization of `f` from a state pushes the output index of `f` and
emits its gates. -/
theorem foldl_flStep_rpn : ∀ (f : Fml) (rest : List Fml.Node) (vs : List ℕ) (out : List Gate) (cnt : ℕ),
    (f.rpn ++ rest).foldl flStep (vs, out, cnt) =
      rest.foldl flStep ((cnt + f.size - 1) :: vs, (f.flattenAt cnt).reverse ++ out, cnt + f.size)
  | .inp i, rest, vs, out, cnt => by
    simp [Fml.rpn, Fml.flattenAt, Fml.size, flStep]
  | .const b, rest, vs, out, cnt => by
    simp [Fml.rpn, Fml.flattenAt, Fml.size, flStep]
  | .and f g, rest, vs, out, cnt => by
    have hfp := f.size_pos
    have hgp := g.size_pos
    simp only [Fml.rpn, List.append_assoc]
    rw [foldl_flStep_rpn f, foldl_flStep_rpn g, List.singleton_append, List.foldl_cons]
    simp only [flStep, Fml.flattenAt, Fml.size, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.append_assoc]
    have e1 : cnt + (f.size + g.size + 1) - 1 = cnt + f.size + g.size := by omega
    have e2 : cnt + (f.size + g.size + 1) = cnt + f.size + g.size + 1 := by omega
    rw [e1, e2, List.cons_append]
  | .or f g, rest, vs, out, cnt => by
    have hfp := f.size_pos
    have hgp := g.size_pos
    simp only [Fml.rpn, List.append_assoc]
    rw [foldl_flStep_rpn f, foldl_flStep_rpn g, List.singleton_append, List.foldl_cons]
    simp only [flStep, Fml.flattenAt, Fml.size, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.append_assoc]
    have e1 : cnt + (f.size + g.size + 1) - 1 = cnt + f.size + g.size := by omega
    have e2 : cnt + (f.size + g.size + 1) = cnt + f.size + g.size + 1 := by omega
    rw [e1, e2, List.cons_append]
  | .not f, rest, vs, out, cnt => by
    have hfp := f.size_pos
    simp only [Fml.rpn, List.append_assoc]
    rw [foldl_flStep_rpn f, List.singleton_append, List.foldl_cons]
    simp only [flStep, Fml.flattenAt, Fml.size, List.reverse_append, List.reverse_singleton,
      List.singleton_append]
    have e1 : cnt + (f.size + 1) - 1 = cnt + f.size := by omega
    have e2 : cnt + (f.size + 1) = cnt + f.size + 1 := by omega
    rw [e1, e2, List.cons_append]

/-- The gates of a serialization. -/
def flatten (l : List Fml.Node) : List Gate := ((l.foldl flStep ([], [], 0)).2.1).reverse

theorem flatten_rpn (f : Fml) : flatten f.rpn = f.flattenAt 0 := by
  unfold flatten
  have := foldl_flStep_rpn f [] [] [] 0
  rw [List.append_nil] at this
  rw [this]
  simp

/-! ## The size of the state along the scan -/

/-- The payload of a gate: the input index of an input gate. -/
def Gate.payload : Gate → ℕ
  | .input i => esize i
  | _ => 0

theorem esize_gate_le (g : Gate) : esize g ≤ (g.refs.map esize).sum + g.payload + 12 := by
  cases g with
  | input i =>
    show (Data.cons (.ofNat 0) (encode i)).size ≤ _
    simp [Gate.refs, Gate.payload, esize, Data.ofNat]; omega
  | const b =>
    show (Data.cons (.ofNat 1) (encode b)).size ≤ _
    cases b <;> simp [Gate.refs, Gate.payload, encode, Data.ofNat, Data.ofBool]
  | and u v =>
    show (Data.cons (.ofNat 2) (encode (u, v))).size ≤ _
    simp [Gate.refs, Gate.payload, esize, encode_prod, Data.ofNat]; omega
  | or u v =>
    show (Data.cons (.ofNat 3) (encode (u, v))).size ≤ _
    simp [Gate.refs, Gate.payload, esize, encode_prod, Data.ofNat]; omega
  | not u =>
    show (Data.cons (.ofNat 4) (encode u)).size ≤ _
    simp [Gate.refs, Gate.payload, esize, Data.ofNat]; omega

theorem esize_inp_node (i : ℕ) : esize (Fml.Node.inp i) = esize i + 2 := by
  show (Data.cons (.ofNat 0) (encode i)).size = _
  simp [esize, Data.ofNat]; omega

theorem esize_nat_add_le (n k : ℕ) : esize (n + k) ≤ esize n + 4 * k := by
  induction k with
  | zero => simp
  | succ k ih => have := esize_succ_le (n + k); rw [← Nat.add_assoc]; omega

/-- Along the scan, every index on the stack is bounded, and so is the state. -/
theorem flStep_bounded (l : List Fml.Node) (E : ℕ) (hE : ∀ nd ∈ l, esize nd ≤ E) : ∀ (vs : List ℕ) (out : List Gate) (cnt D : ℕ),
    (∀ v ∈ vs, esize v ≤ D) → esize cnt ≤ D →
    let s := l.foldl flStep (vs, out, cnt)
    (∀ v ∈ s.1, esize v ≤ D + 4 * l.length) ∧ esize s.2.2 ≤ D + 4 * l.length ∧
      esize s.1 ≤ esize vs + l.length * (D + 4 * l.length + 1) ∧
      esize s.2.1 ≤ esize out + l.length * (2 * (D + 4 * l.length) + E + 13) := by
  induction l with
  | nil => intro vs out cnt D hvs hcnt; simpa using ⟨hvs, hcnt⟩
  | cons nd l ih =>
    intro vs out cnt D hvs hcnt
    have hnd : esize nd ≤ E := hE nd (List.mem_cons_self ..)
    have hE' : ∀ nd ∈ l, esize nd ≤ E := fun x hx => hE x (List.mem_cons_of_mem _ hx)
    simp only [List.foldl_cons, List.length_cons]
    -- the new state after one step is bounded with `D + 4`
    have key : ∀ (vs' : List ℕ) (out' : List Gate) (cnt' : ℕ),
        flStep (vs, out, cnt) nd = (vs', out', cnt') →
        (∀ v ∈ vs', esize v ≤ D + 4) ∧ esize cnt' ≤ D + 4 ∧
          esize vs' ≤ esize vs + (D + 4 + 1) ∧ esize out' ≤ esize out + (2 * (D + 4) + E + 13) := by
      intro vs' out' cnt' h
      have hc : esize (cnt + 1) ≤ D + 4 := (esize_succ_le cnt).trans (by omega)
      cases nd with
      | inp i =>
        simp only [flStep, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨?_, hc, ?_, ?_⟩
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · omega
          · exact (hvs v hv).trans (by omega)
        · simp only [esize_list_cons]; omega
        · have := esize_gate_le (Gate.input i)
          simp only [Gate.refs, Gate.payload, List.map_nil, List.sum_nil] at this
          rw [esize_inp_node] at hnd
          show esize (Gate.input i) + esize out + 1 ≤ _
          omega
      | const b =>
        simp only [flStep, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨?_, hc, ?_, ?_⟩
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · omega
          · exact (hvs v hv).trans (by omega)
        · simp only [esize_list_cons]; omega
        · have := esize_gate_le (Gate.const b)
          simp only [Gate.refs, Gate.payload, List.map_nil, List.sum_nil] at this
          show esize (Gate.const b) + esize out + 1 ≤ _
          omega
      | and =>
        simp only [flStep] at h
        rcases vs with _ | ⟨g, _ | ⟨f, vs⟩⟩
        · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨fun v hv => (hvs v hv).trans (by omega), hcnt.trans (by omega), by omega, by omega⟩
        · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨fun v hv => (hvs v hv).trans (by omega), hcnt.trans (by omega), by omega, by omega⟩
        · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          have hg := hvs g (by simp)
          have hf := hvs f (by simp)
          refine ⟨?_, hc, ?_, ?_⟩
          · intro v hv
            rcases List.mem_cons.mp hv with rfl | hv
            · omega
            · exact (hvs v (by simp [hv])).trans (by omega)
          · simp only [esize_list_cons]; omega
          · have := esize_gate_le (Gate.and f g)
            simp only [Gate.refs, Gate.payload, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil] at this
            show esize (Gate.and f g) + esize out + 1 ≤ _
            omega
      | or =>
        simp only [flStep] at h
        rcases vs with _ | ⟨g, _ | ⟨f, vs⟩⟩
        · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨fun v hv => (hvs v hv).trans (by omega), hcnt.trans (by omega), by omega, by omega⟩
        · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨fun v hv => (hvs v hv).trans (by omega), hcnt.trans (by omega), by omega, by omega⟩
        · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          have hg := hvs g (by simp)
          have hf := hvs f (by simp)
          refine ⟨?_, hc, ?_, ?_⟩
          · intro v hv
            rcases List.mem_cons.mp hv with rfl | hv
            · omega
            · exact (hvs v (by simp [hv])).trans (by omega)
          · simp only [esize_list_cons]; omega
          · have := esize_gate_le (Gate.or f g)
            simp only [Gate.refs, Gate.payload, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil] at this
            show esize (Gate.or f g) + esize out + 1 ≤ _
            omega
      | not =>
        simp only [flStep] at h
        rcases vs with _ | ⟨f, vs⟩
        · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨fun v hv => (hvs v hv).trans (by omega), hcnt.trans (by omega), by omega, by omega⟩
        · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          have hf := hvs f (by simp)
          refine ⟨?_, hc, ?_, ?_⟩
          · intro v hv
            rcases List.mem_cons.mp hv with rfl | hv
            · omega
            · exact (hvs v (by simp [hv])).trans (by omega)
          · simp only [esize_list_cons]; omega
          · have := esize_gate_le (Gate.not f)
            simp only [Gate.refs, Gate.payload, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil] at this
            show esize (Gate.not f) + esize out + 1 ≤ _
            omega
    rcases hstep : flStep (vs, out, cnt) nd with ⟨vs', out', cnt'⟩
    obtain ⟨h1, h2, h3, h4⟩ := key vs' out' cnt' hstep
    obtain ⟨i1, i2, i3, i4⟩ := ih hE' vs' out' cnt' (D + 4) h1 h2
    refine ⟨fun v hv => (i1 v hv).trans (by omega), i2.trans (by omega), ?_, ?_⟩
    · refine i3.trans ?_
      have : l.length * (D + 4 + 4 * l.length + 1) ≤ l.length * (D + 4 * (l.length + 1) + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [Nat.add_mul, Nat.one_mul]
      generalize l.length * (D + 4 + 4 * l.length + 1) = P at *
      generalize l.length * (D + 4 * (l.length + 1) + 1) = Q at *
      omega
    · refine i4.trans ?_
      have : l.length * (2 * (D + 4 + 4 * l.length) + E + 13) ≤
          l.length * (2 * (D + 4 * (l.length + 1)) + E + 13) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.add_mul, Nat.one_mul]
      generalize l.length * (2 * (D + 4 + 4 * l.length) + E + 13) = P at *
      generalize l.length * (2 * (D + 4 * (l.length + 1)) + E + 13) = Q at *
      omega


/-! ## Dispatch on a node -/

namespace FlProg

/-- The branches of `casesNodeProg`, in the environments described there. -/
def cnInp (Fi : Prog) : Prog := .let_ (.cons (.var 2) (.var 1)) Fi
def cnConst (Fc : Prog) : Prog := .let_ (.cons (.var 4) (.var 3)) Fc
def cnRest3 (Fo Fn : Prog) : Prog := .elim 1 (Prog.callVar 8 Fo) (Prog.callVar 10 Fn)
def cnRest2 (Fa Fo Fn : Prog) : Prog := .elim 1 (Prog.callVar 6 Fa) (cnRest3 Fo Fn)
def cnRest1 (Fc Fa Fo Fn : Prog) : Prog := .elim 1 (cnConst Fc) (cnRest2 Fa Fo Fn)
def cnTag (Fi Fc Fa Fo Fn : Prog) : Prog := .elim 0 (cnInp Fi) (cnRest1 Fc Fa Fo Fn)

/-- Dispatch on the node of an input `(a, nd)`: the environment after the two `elim`s is
`[tag, payload, a, nd, input]`, and the unary tag is inspected one `nil` at a time. -/
def casesNodeProg (Fi Fc Fa Fo Fn : Prog) : Prog :=
  .elim 0 .nil (.elim 1 .nil (cnTag Fi Fc Fa Fo Fn))

theorem casesNodeProg_wellScoped {Fi Fc Fa Fo Fn : Prog} (hi : Fi.WellScoped 1)
    (hc : Fc.WellScoped 1) (ha : Fa.WellScoped 1) (ho : Fo.WellScoped 1) (hn : Fn.WellScoped 1) :
    (casesNodeProg Fi Fc Fa Fo Fn).WellScoped 1 := by
  simp [casesNodeProg, cnTag, cnRest1, cnRest2, cnRest3, cnInp, cnConst, Prog.callVar,
    Prog.WellScoped, hi.mono (show 1 ≤ 6 by omega) _, hc.mono (show 1 ≤ 8 by omega) _,
    ha.mono (show 1 ≤ 10 by omega) _, ho.mono (show 1 ≤ 12 by omega) _, hn.mono (show 1 ≤ 14 by omega) _]

variable {Fi Fc Fa Fo Fn : Prog}

theorem casesNodeProg_inp (hi : Fi.WellScoped 1) (ea : Data) (i : ℕ) {r : Data} {t : ℕ}
    (h : Eval [.cons ea (encode i)] Fi r t) :
    Eval [.cons ea (encode (Fml.Node.inp i))] (casesNodeProg Fi Fc Fa Fo Fn) r
      (ea.size + esize i + t + 7) := by
  have e := Eval.elim_cons (env := [Data.cons ea (encode (Fml.Node.inp i))]) (i := 0) (n := .nil)
    (a := ea) (b := encode (Fml.Node.inp i)) (by simp)
    (Eval.elim_cons (i := 1) (n := .nil) (a := .ofNat 0) (b := encode i) (by simp [Fml.Node.encode_inp])
      (Eval.elim_nil (i := 0) (c := cnRest1 Fc Fa Fo Fn) (by simp [Data.ofNat])
        (show Eval _ (cnInp Fi) _ _ from
          Eval.let_ (Eval.cons (Eval.var_of_get (i := 2) (v := ea) (by simp))
            (Eval.var_of_get (i := 1) (v := encode i) (by simp)))
            (Eval.append_of_wellScoped h hi _))))
  exact e.cast_cost (by simp only [esize]; omega)

theorem casesNodeProg_const (hc : Fc.WellScoped 1) (ea : Data) (b : Bool) {r : Data} {t : ℕ}
    (h : Eval [.cons ea (encode b)] Fc r t) :
    Eval [.cons ea (encode (Fml.Node.const b))] (casesNodeProg Fi Fc Fa Fo Fn) r
      (ea.size + esize b + t + 8) := by
  have e := Eval.elim_cons (env := [Data.cons ea (encode (Fml.Node.const b))]) (i := 0) (n := .nil)
    (a := ea) (b := encode (Fml.Node.const b)) (by simp)
    (Eval.elim_cons (i := 1) (n := .nil) (a := .ofNat 1) (b := encode b)
      (by simp [Fml.Node.encode_const])
      (Eval.elim_cons (i := 0) (n := cnInp Fi) (a := .nil) (b := .nil) (by simp [Data.ofNat])
        (Eval.elim_nil (i := 1) (c := cnRest2 Fa Fo Fn) (by simp)
          (show Eval _ (cnConst Fc) _ _ from
            Eval.let_ (Eval.cons (Eval.var_of_get (i := 4) (v := ea) (by simp))
              (Eval.var_of_get (i := 3) (v := encode b) (by simp)))
              (Eval.append_of_wellScoped h hc _)))))
  exact e.cast_cost (by simp only [esize]; omega)

theorem casesNodeProg_and (ha : Fa.WellScoped 1) (ea : Data) {r : Data} {t : ℕ}
    (h : Eval [ea] Fa r t) :
    Eval [.cons ea (encode Fml.Node.and)] (casesNodeProg Fi Fc Fa Fo Fn) r (ea.size + t + 7) := by
  have e := Eval.elim_cons (env := [Data.cons ea (encode Fml.Node.and)]) (i := 0) (n := .nil)
    (a := ea) (b := encode Fml.Node.and) (by simp)
    (Eval.elim_cons (i := 1) (n := .nil) (a := .ofNat 2) (b := .nil) (by simp [Fml.Node.encode_and])
      (Eval.elim_cons (i := 0) (n := cnInp Fi) (a := .nil) (b := .ofNat 1) (by simp [Data.ofNat])
        (Eval.elim_cons (i := 1) (n := cnConst Fc) (a := .nil) (b := .nil) (by simp [Data.ofNat])
          (Eval.elim_nil (i := 1) (c := cnRest3 Fo Fn) (by simp)
            (Prog.callVar_eval (i := 6) ha (by simp) h)))))
  exact e.cast_cost (by omega)

theorem casesNodeProg_or (ho : Fo.WellScoped 1) (ea : Data) {r : Data} {t : ℕ}
    (h : Eval [ea] Fo r t) :
    Eval [.cons ea (encode Fml.Node.or)] (casesNodeProg Fi Fc Fa Fo Fn) r (ea.size + t + 8) := by
  have e := Eval.elim_cons (env := [Data.cons ea (encode Fml.Node.or)]) (i := 0) (n := .nil)
    (a := ea) (b := encode Fml.Node.or) (by simp)
    (Eval.elim_cons (i := 1) (n := .nil) (a := .ofNat 3) (b := .nil) (by simp [Fml.Node.encode_or])
      (Eval.elim_cons (i := 0) (n := cnInp Fi) (a := .nil) (b := .ofNat 2) (by simp [Data.ofNat])
        (Eval.elim_cons (i := 1) (n := cnConst Fc) (a := .nil) (b := .ofNat 1) (by simp [Data.ofNat])
          (Eval.elim_cons (i := 1) (n := Prog.callVar 6 Fa) (a := .nil) (b := .nil)
            (by simp [Data.ofNat])
            (Eval.elim_nil (i := 1) (c := Prog.callVar 10 Fn) (by simp)
              (Prog.callVar_eval (i := 8) ho (by simp) h))))))
  exact e.cast_cost (by omega)

theorem casesNodeProg_not (hn : Fn.WellScoped 1) (ea : Data) {r : Data} {t : ℕ}
    (h : Eval [ea] Fn r t) :
    Eval [.cons ea (encode Fml.Node.not)] (casesNodeProg Fi Fc Fa Fo Fn) r (ea.size + t + 8) := by
  have e := Eval.elim_cons (env := [Data.cons ea (encode Fml.Node.not)]) (i := 0) (n := .nil)
    (a := ea) (b := encode Fml.Node.not) (by simp)
    (Eval.elim_cons (i := 1) (n := .nil) (a := .ofNat 4) (b := .nil) (by simp [Fml.Node.encode_not])
      (Eval.elim_cons (i := 0) (n := cnInp Fi) (a := .nil) (b := .ofNat 3) (by simp [Data.ofNat])
        (Eval.elim_cons (i := 1) (n := cnConst Fc) (a := .nil) (b := .ofNat 2) (by simp [Data.ofNat])
          (Eval.elim_cons (i := 1) (n := Prog.callVar 6 Fa) (a := .nil) (b := .ofNat 1)
            (by simp [Data.ofNat])
            (Eval.elim_cons (i := 1) (n := Prog.callVar 8 Fo) (a := .nil) (b := .nil)
              (by simp [Data.ofNat])
              (Prog.callVar_eval (i := 10) hn (by simp) h))))))
  exact e.cast_cost (by omega)

end FlProg

theorem esize_node_inp (i : ℕ) : esize (Fml.Node.inp i) = esize i + 2 := esize_inp_node i

theorem esize_node_const (b : Bool) : esize (Fml.Node.const b) = esize b + 4 := by
  show (Data.cons (.ofNat 1) (encode b)).size = _
  simp [esize, Data.ofNat]; omega

namespace PolyTimeFun

variable {α β : Type*} [SizedEncoding α] [SizedEncoding β]

/-- The function of `casesNode`. -/
def casesNodeFun (Fi : α × ℕ → β) (Fc : α × Bool → β) (Fa Fo Fn : α → β) : α × Fml.Node → β
  | (a, .inp i) => Fi (a, i)
  | (a, .const b) => Fc (a, b)
  | (a, .and) => Fa a
  | (a, .or) => Fo a
  | (a, .not) => Fn a

/-- Case analysis on a node component. -/
noncomputable def casesNode (Fi : PolyTimeFun (α × ℕ) β) (Fc : PolyTimeFun (α × Bool) β)
    (Fa Fo Fn : PolyTimeFun α β) : PolyTimeFun (α × Fml.Node) β where
  toFun := casesNodeFun Fi Fc Fa Fo Fn
  code := FlProg.casesNodeProg Fi.code Fc.code Fa.code Fo.code Fn.code
  closed := FlProg.casesNodeProg_wellScoped Fi.closed Fc.closed Fa.closed Fo.closed Fn.closed
  timeBound := X + Fi.timeBound + Fc.timeBound + Fa.timeBound + Fo.timeBound + Fn.timeBound + C 8
  computes p := by
    obtain ⟨a, nd⟩ := p
    cases nd with
    | inp i =>
      obtain ⟨t, ht, e⟩ := Fi.computes (a, i)
      refine ⟨esize a + esize i + t + 7, ?_, FlProg.casesNodeProg_inp Fi.closed _ i e⟩
      have := polynomial_eval_mono Fi.timeBound
        (show esize (a, i) ≤ esize (a, Fml.Node.inp i) by simp only [esize_prod, esize_node_inp]; omega)
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, esize_prod,
        esize_node_inp] at this ht ⊢
      omega
    | const b =>
      obtain ⟨t, ht, e⟩ := Fc.computes (a, b)
      refine ⟨esize a + esize b + t + 8, ?_, FlProg.casesNodeProg_const Fc.closed _ b e⟩
      have := polynomial_eval_mono Fc.timeBound
        (show esize (a, b) ≤ esize (a, Fml.Node.const b) by
          simp only [esize_prod, esize_node_const]; omega)
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, esize_prod,
        esize_node_const] at this ht ⊢
      omega
    | and =>
      obtain ⟨t, ht, e⟩ := Fa.computes a
      refine ⟨esize a + t + 7, ?_, FlProg.casesNodeProg_and Fa.closed _ e⟩
      have := polynomial_eval_mono Fa.timeBound
        (show esize a ≤ esize (a, Fml.Node.and) by simp only [esize_prod]; omega)
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, esize_prod] at this ⊢
      omega
    | or =>
      obtain ⟨t, ht, e⟩ := Fo.computes a
      refine ⟨esize a + t + 8, ?_, FlProg.casesNodeProg_or Fo.closed _ e⟩
      have := polynomial_eval_mono Fo.timeBound
        (show esize a ≤ esize (a, Fml.Node.or) by simp only [esize_prod]; omega)
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, esize_prod] at this ⊢
      omega
    | not =>
      obtain ⟨t, ht, e⟩ := Fn.computes a
      refine ⟨esize a + t + 8, ?_, FlProg.casesNodeProg_not Fn.closed _ e⟩
      have := polynomial_eval_mono Fn.timeBound
        (show esize a ≤ esize (a, Fml.Node.not) by simp only [esize_prod]; omega)
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, esize_prod] at this ⊢
      omega

@[simp] theorem casesNode_inp (Fi : PolyTimeFun (α × ℕ) β) (Fc : PolyTimeFun (α × Bool) β)
    (Fa Fo Fn : PolyTimeFun α β) (a : α) (i : ℕ) :
    casesNode Fi Fc Fa Fo Fn (a, .inp i) = Fi (a, i) := rfl
@[simp] theorem casesNode_const (Fi : PolyTimeFun (α × ℕ) β) (Fc : PolyTimeFun (α × Bool) β)
    (Fa Fo Fn : PolyTimeFun α β) (a : α) (b : Bool) :
    casesNode Fi Fc Fa Fo Fn (a, .const b) = Fc (a, b) := rfl
@[simp] theorem casesNode_and (Fi : PolyTimeFun (α × ℕ) β) (Fc : PolyTimeFun (α × Bool) β)
    (Fa Fo Fn : PolyTimeFun α β) (a : α) : casesNode Fi Fc Fa Fo Fn (a, .and) = Fa a := rfl
@[simp] theorem casesNode_or (Fi : PolyTimeFun (α × ℕ) β) (Fc : PolyTimeFun (α × Bool) β)
    (Fa Fo Fn : PolyTimeFun α β) (a : α) : casesNode Fi Fc Fa Fo Fn (a, .or) = Fo a := rfl
@[simp] theorem casesNode_not (Fi : PolyTimeFun (α × ℕ) β) (Fc : PolyTimeFun (α × Bool) β)
    (Fa Fo Fn : PolyTimeFun α β) (a : α) : casesNode Fi Fc Fa Fo Fn (a, .not) = Fn a := rfl

end PolyTimeFun

/-! ## The scan as a polynomial-time function -/

/-- The gate constructors as polynomial-time functions. -/
noncomputable def Gate.inputF : PolyTimeFun ℕ Gate := PolyTimeFun.tagged 0 Gate.input fun _ => rfl
noncomputable def Gate.constF : PolyTimeFun Bool Gate := PolyTimeFun.tagged 1 Gate.const fun _ => rfl
noncomputable def Gate.andF : PolyTimeFun (ℕ × ℕ) Gate :=
  PolyTimeFun.tagged 2 (fun p => Gate.and p.1 p.2) fun _ => rfl
noncomputable def Gate.orF : PolyTimeFun (ℕ × ℕ) Gate :=
  PolyTimeFun.tagged 3 (fun p => Gate.or p.1 p.2) fun _ => rfl
noncomputable def Gate.notF : PolyTimeFun ℕ Gate := PolyTimeFun.tagged 4 Gate.not fun _ => rfl

open PolyTimeFun in
/-- The step of the scan on a leaf: push the counter, emit the gate, increment. -/
noncomputable def flLeafF {γ : Type*} [SizedEncoding γ] (G : PolyTimeFun γ Gate) :
    PolyTimeFun (FlState × γ) FlState :=
  ((snd.comp (snd.comp fst)).cons (fst.comp fst)).pair
    (((G.comp snd).cons (fst.comp (snd.comp fst))).pair (inc.comp (snd.comp (snd.comp fst))))

open PolyTimeFun in
/-- The step of the scan on a binary connective: pop two indices, emit the gate, push. The
state is presented as `((out, cnt), vs)` to `casesList`. -/
noncomputable def flBinF (G : PolyTimeFun (ℕ × ℕ) Gate) : PolyTimeFun FlState FlState :=
  (casesList ((const []).pair (PolyTimeFun.id _))
    ((casesList ((snd.cons (const [])).pair fst)
        (((snd.comp (fst.comp fst)).cons (snd.comp snd)).pair
          (((G.comp ((fst.comp snd).pair (snd.comp fst))).cons (fst.comp (fst.comp fst))).pair
            (inc.comp (snd.comp (fst.comp fst)))))).comp
      ((fst.pair (fst.comp snd)).pair (snd.comp snd)))).comp (snd.pair fst)

open PolyTimeFun in
/-- The step of the scan on a negation. -/
noncomputable def flNotF : PolyTimeFun FlState FlState :=
  (casesList ((const []).pair (PolyTimeFun.id _))
    (((snd.comp fst).cons (snd.comp snd)).pair
      (((Gate.notF.comp (fst.comp snd)).cons (fst.comp fst)).pair (inc.comp (snd.comp fst))))).comp
    (snd.pair fst)

theorem flBinF_apply_and (s : FlState) : flBinF Gate.andF s = flStep s .and := by
  obtain ⟨vs, out, cnt⟩ := s
  rcases vs with _ | ⟨g, _ | ⟨f, vs⟩⟩ <;> rfl

theorem flBinF_apply_or (s : FlState) : flBinF Gate.orF s = flStep s .or := by
  obtain ⟨vs, out, cnt⟩ := s
  rcases vs with _ | ⟨g, _ | ⟨f, vs⟩⟩ <;> rfl

theorem flNotF_apply (s : FlState) : flNotF s = flStep s .not := by
  obtain ⟨vs, out, cnt⟩ := s
  rcases vs with _ | ⟨f, vs⟩ <;> rfl

/-- The step of the scan, as a polynomial-time function. -/
noncomputable def flStepF : PolyTimeFun (FlState × Fml.Node) FlState :=
  PolyTimeFun.congr (PolyTimeFun.casesNode (flLeafF Gate.inputF) (flLeafF Gate.constF)
      (flBinF Gate.andF) (flBinF Gate.orF) flNotF)
    (fun p => flStep p.1 p.2) (by
      rintro ⟨s, nd⟩
      cases nd with
      | inp i => rfl
      | const b => rfl
      | and => exact flBinF_apply_and s
      | or => exact flBinF_apply_or s
      | not => exact flNotF_apply s)

@[simp] theorem flStepF_apply (p : FlState × Fml.Node) : flStepF p = flStep p.1 p.2 := rfl

theorem esize_flState (vs : List ℕ) (out : List Gate) (cnt : ℕ) :
    esize ((vs, out, cnt) : FlState) = esize vs + (esize out + esize cnt + 1) + 1 := rfl

/-- The Cobham condition of the scan. -/
theorem flStepF_bounded : PolyTimeFun.FoldBounded flStepF (C 40 * (X + 1) * (X + 1)) := by
  intro l s₀ pre xs hl
  obtain ⟨vs, out, cnt⟩ := s₀
  set N := esize (l, ((vs, out, cnt) : FlState)) with hN
  have hNe : N = esize l + (esize vs + (esize out + esize cnt + 1) + 1) + 1 := by
    simp [hN]
  have hpre : pre.length ≤ esize l := by
    have := congrArg List.length hl
    have := length_le_esize_list l
    simp only [List.length_append] at *; omega
  have hE : ∀ nd ∈ pre, esize nd ≤ esize l := fun nd hnd =>
    (by have := esize_mem_le (show nd ∈ l by rw [hl]; exact List.mem_append_left _ hnd); omega)
  have hvs : ∀ v ∈ vs, esize v ≤ N := fun v hv => by
    have := esize_mem_le hv; omega
  obtain ⟨-, h2, h3, h4⟩ := flStep_bounded pre (esize l) hE vs out cnt N hvs (by omega)
  show esize (List.foldl (fun s a => flStep s a) (vs, out, cnt) pre) ≤ _
  rcases hs : List.foldl (fun s a => flStep s a) (vs, out, cnt) pre with ⟨vs', out', cnt'⟩
  simp only [hs] at h2 h3 h4
  rw [esize_flState]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one]
  have hk : pre.length ≤ N := by omega
  have hl' : esize l ≤ N := by omega
  have hv0 : esize vs ≤ N := by omega
  have ho0 : esize out ≤ N := by omega
  have b1 : pre.length * (N + 4 * pre.length + 1) ≤ N * (6 * N) :=
    Nat.mul_le_mul hk (by omega)
  have b2 : pre.length * (2 * (N + 4 * pre.length) + esize l + 13) ≤ N * (24 * N) :=
    Nat.mul_le_mul hk (by omega)
  have b3 : N * (6 * N) + N * (24 * N) ≤ 30 * ((N + 1) * (N + 1)) := by
    have : N * (6 * N) + N * (24 * N) = 30 * (N * N) := by ring
    rw [this]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  have b4 : 8 * N + 3 ≤ 10 * ((N + 1) * (N + 1)) := by
    have : N + 1 ≤ (N + 1) * (N + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  rw [Nat.mul_assoc]
  omega

/-- The gates of a serialization, in polynomial time. -/
noncomputable def flattenF : PolyTimeFun (List Fml.Node) (List Gate) :=
  PolyTimeFun.congr (PolyTimeFun.reverse.comp ((PolyTimeFun.fst.comp PolyTimeFun.snd).comp
      ((PolyTimeFun.foldl flStepF _ flStepF_bounded).comp
        ((PolyTimeFun.id _).pair (PolyTimeFun.const (([], [], 0) : FlState))))))
    flatten (fun _ => rfl)

@[simp] theorem flattenF_apply (l : List Fml.Node) : flattenF l = flatten l := rfl

/-- **The circuit of a formula on `n` inputs, in polynomial time.** -/
noncomputable def Fml.toCircuitF : PolyTimeFun (ℕ × Fml) Circuit :=
  PolyTimeFun.cast (PolyTimeFun.fst.pair (flattenF.comp (Fml.rpnF.comp PolyTimeFun.snd)))
    (fun p => p.2.toCircuit p.1) (by
      rintro ⟨n, f⟩
      show encode (n, (f.toCircuit n).gates) = encode (n, flatten f.rpn)
      rw [flatten_rpn]; rfl)

@[simp] theorem Fml.toCircuitF_apply (p : ℕ × Fml) : Fml.toCircuitF p = p.2.toCircuit p.1 := rfl

end MIPRE.SAT

end

/- MIPRE.Foundations.SAT.FmlLib -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# Formulas on bit vectors

The vocabulary in which the describer of the succinct Cook–Levin theorem is written
(`planning/succinct-cook-levin.md`, S3): a *field* is a list of formulas read as a binary
number, least significant bit first (`Fml.val`); the fields of an index are slices of the
input bits (`Fml.field`); and the tests on fields are conjunctions and disjunctions
(`andList`, `orList`), equality with a constant or another field (`eqConst`, `eqFields`),
comparison (`ltConst`, `ltFields`), addition of a constant with its carry (`addBits`,
`addConstRel`), subtraction of a constant by the two's complement (`subConstBits`), padding
(`padTo`) and a multiplexer (`mux`). Every test is defined by a fold or a structural
recursion whose program is the same fold (`FmlProg.lean`), and every semantics lemma is an
equation on `val`.
-/

namespace MIPRE.SAT

open Cost

/-! ## Values of bit strings -/

theorem bitsVal_cons' (b : Bool) (l : BitStr) : bitsVal (b :: l) = 2 * bitsVal l + b.toNat := by
  rw [bitsVal_cons]; cases b <;> simp [Nat.bit]

theorem bitsVal_lt (l : BitStr) : bitsVal l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsVal_nil]
  | cons b l ih => rw [bitsVal_cons', List.length_cons, Nat.pow_succ]; cases b <;> simp <;> omega

theorem bitsVal_append (l₁ l₂ : BitStr) :
    bitsVal (l₁ ++ l₂) = bitsVal l₁ + 2 ^ l₁.length * bitsVal l₂ := by
  induction l₁ with
  | nil => simp [bitsVal_nil]
  | cons b l ih =>
    rw [List.cons_append, bitsVal_cons', bitsVal_cons', ih, List.length_cons, Nat.pow_succ]; ring

theorem bitsVal_replicate_false (n : ℕ) : bitsVal (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, bitsVal_cons', ih]; rfl

/-- Equal-length bit strings with equal values are equal. -/
theorem bitsVal_injective : ∀ {l₁ l₂ : BitStr}, l₁.length = l₂.length → bitsVal l₁ = bitsVal l₂ →
    l₁ = l₂
  | [], [], _, _ => rfl
  | b₁ :: l₁, b₂ :: l₂, hl, hv => by
    rw [bitsVal_cons', bitsVal_cons'] at hv
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp at hv ⊢ <;> omega
    subst hb
    have : bitsVal l₁ = bitsVal l₂ := by cases b₁ <;> simp at hv <;> omega
    rw [bitsVal_injective hl this]

theorem bitsVal_take (l : BitStr) (n : ℕ) : bitsVal (l.take n) = bitsVal l % 2 ^ n := by
  induction l generalizing n with
  | nil => simp [bitsVal_nil]
  | cons b l ih =>
    cases n with
    | zero => simp [bitsVal_nil, Nat.mod_one]
    | succ n =>
      rw [List.take_succ_cons, bitsVal_cons', bitsVal_cons', ih, Nat.pow_succ, Nat.mul_comm (2 ^ n) 2]
      have h2 : 0 < 2 ^ n := Nat.two_pow_pos n
      generalize bitsVal l = a
      obtain ⟨q, r, rfl, hr⟩ : ∃ q r, a = q * 2 ^ n + r ∧ r < 2 ^ n :=
        ⟨a / 2 ^ n, a % 2 ^ n, (Nat.div_add_mod' a (2 ^ n)).symm, Nat.mod_lt a h2⟩
      rw [Nat.add_comm (q * 2 ^ n) r, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
      cases b
      · simp only [Bool.toNat_false, Nat.add_zero]
        rw [show 2 * (r + q * 2 ^ n) = 2 * r + q * (2 * 2 ^ n) by ring, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by omega)]
      · simp only [Bool.toNat_true]
        rw [show 2 * (r + q * 2 ^ n) + 1 = (2 * r + 1) + q * (2 * 2 ^ n) by ring,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

theorem bitsVal_map_not (l : BitStr) : bitsVal (l.map not) + bitsVal l + 1 = 2 ^ l.length := by
  induction l with
  | nil => simp [bitsVal_nil]
  | cons b l ih =>
    rw [List.map_cons, bitsVal_cons', bitsVal_cons', List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

theorem length_incBits_ge (l : BitStr) : l.length ≤ (incBits l).length := by
  induction l with
  | nil => simp [incBits]
  | cons b l ih => cases b <;> simp only [incBits, List.length_cons] <;> omega

theorem bitsVal_incBits (l : BitStr) : bitsVal (incBits l) = bitsVal l + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp only [incBits, bitsVal_cons', ih] <;> simp <;> omega

/-- The bits of a number, padded to `W` bits with zeros (least significant bit first). -/
def padBits (W : ℕ) (l : BitStr) : BitStr := l ++ List.replicate (W - l.length) false

theorem length_padBits (W : ℕ) (l : BitStr) (h : l.length ≤ W) : (padBits W l).length = W := by
  simp [padBits]; omega

theorem bitsVal_padBits (W : ℕ) (l : BitStr) : bitsVal (padBits W l) = bitsVal l := by
  rw [padBits, bitsVal_append, bitsVal_replicate_false]; ring

/-- The two's complement of a `W`-bit string: `2^W - v` modulo `2^W`. -/
def twosComp (c : BitStr) : BitStr := (incBits (c.map not)).take c.length

theorem length_twosComp (c : BitStr) : (twosComp c).length = c.length := by
  unfold twosComp
  rw [List.length_take]
  have := length_incBits_ge (c.map not)
  simp only [List.length_map] at this
  omega

theorem bitsVal_twosComp (c : BitStr) : bitsVal (twosComp c) = (2 ^ c.length - bitsVal c) % 2 ^ c.length := by
  unfold twosComp
  rw [bitsVal_take, bitsVal_incBits]
  have := bitsVal_map_not c
  have h2 := bitsVal_lt c
  congr 1
  omega

namespace Fml

/-! ## Basic connectives -/

/-- Equivalence. -/
def xnor (f g : Fml) : Fml := or (and f g) (and (not f) (not g))

theorem eval_xnor (f g : Fml) (x : ℕ → Bool) : (xnor f g).eval x = (f.eval x == g.eval x) := by
  simp only [xnor, eval]; cases f.eval x <;> cases g.eval x <;> rfl

/-- Exclusive or. -/
def xor (f g : Fml) : Fml := or (and f (not g)) (and (not f) g)

theorem eval_xor (f g : Fml) (x : ℕ → Bool) : (xor f g).eval x = (f.eval x != g.eval x) := by
  simp only [xor, eval]; cases f.eval x <;> cases g.eval x <;> rfl

/-- The multiplexer `if s then a else b`. -/
def mux (s a b : Fml) : Fml := or (and s a) (and (not s) b)

theorem eval_mux (s a b : Fml) (x : ℕ → Bool) :
    (mux s a b).eval x = if s.eval x then a.eval x else b.eval x := by
  simp only [mux, eval]; cases s.eval x <;> simp

/-- Conjunction of a list, as a fold. -/
def andList (l : List Fml) : Fml := l.foldl and (const true)

theorem eval_foldl_and (l : List Fml) (init : Fml) (x : ℕ → Bool) :
    (l.foldl and init).eval x = (init.eval x && l.all (·.eval x)) := by
  induction l generalizing init with
  | nil => simp
  | cons f l ih => simp [List.foldl_cons, ih, eval, Bool.and_assoc]

theorem eval_andList (l : List Fml) (x : ℕ → Bool) : (andList l).eval x = l.all (·.eval x) := by
  rw [andList, eval_foldl_and]; rfl

theorem eval_andList_eq_true (l : List Fml) (x : ℕ → Bool) :
    (andList l).eval x = true ↔ ∀ f ∈ l, f.eval x = true := by
  rw [eval_andList, List.all_eq_true]

/-- Disjunction of a list, as a fold. -/
def orList (l : List Fml) : Fml := l.foldl or (const false)

theorem eval_foldl_or (l : List Fml) (init : Fml) (x : ℕ → Bool) :
    (l.foldl or init).eval x = (init.eval x || l.any (·.eval x)) := by
  induction l generalizing init with
  | nil => simp
  | cons f l ih => simp [List.foldl_cons, ih, eval, Bool.or_assoc]

theorem eval_orList (l : List Fml) (x : ℕ → Bool) : (orList l).eval x = l.any (·.eval x) := by
  rw [orList, eval_foldl_or]; rfl

theorem eval_orList_eq_true (l : List Fml) (x : ℕ → Bool) :
    (orList l).eval x = true ↔ ∃ f ∈ l, f.eval x = true := by
  rw [eval_orList, List.any_eq_true]

/-! ## Fields -/

/-- The bits of a field: the values of its formulas, least significant first. -/
def bitsOf (fs : List Fml) (x : ℕ → Bool) : BitStr := fs.map (·.eval x)

/-- The value of a field. -/
def val (fs : List Fml) (x : ℕ → Bool) : ℕ := bitsVal (bitsOf fs x)

@[simp] theorem bitsOf_nil (x : ℕ → Bool) : bitsOf [] x = [] := rfl

@[simp] theorem bitsOf_cons (f : Fml) (fs : List Fml) (x : ℕ → Bool) :
    bitsOf (f :: fs) x = f.eval x :: bitsOf fs x := rfl

@[simp] theorem length_bitsOf (fs : List Fml) (x : ℕ → Bool) : (bitsOf fs x).length = fs.length :=
  List.length_map _

theorem val_cons (f : Fml) (fs : List Fml) (x : ℕ → Bool) :
    val (f :: fs) x = 2 * val fs x + (f.eval x).toNat := by
  simp only [val, bitsOf_cons]; rw [bitsVal_cons']

theorem val_lt (fs : List Fml) (x : ℕ → Bool) : val fs x < 2 ^ fs.length := by
  have := bitsVal_lt (bitsOf fs x); rwa [length_bitsOf] at this

/-- The field of `W` input bits starting at bit `a`. -/
def field (a W : ℕ) : List Fml := (List.range' a W).map inp

@[simp] theorem length_field (a W : ℕ) : (field a W).length = W := by simp [field]

theorem bitsOf_field (a W : ℕ) (x : ℕ → Bool) : bitsOf (field a W) x = (List.range' a W).map x := by
  simp [bitsOf, field, List.map_map, Function.comp_def, eval]

/-- Constant bits as formulas. -/
def constBits (c : BitStr) : List Fml := c.map const

@[simp] theorem length_constBits (c : BitStr) : (constBits c).length = c.length := by simp [constBits]

theorem bitsOf_constBits (c : BitStr) (x : ℕ → Bool) : bitsOf (constBits c) x = c := by
  simp [bitsOf, constBits, List.map_map, Function.comp_def, eval]

/-- Padding a field to `W` bits with zeros. -/
def padTo (W : ℕ) (fs : List Fml) : List Fml := fs ++ List.replicate (W - fs.length) (const false)

theorem length_padTo (W : ℕ) (fs : List Fml) (h : fs.length ≤ W) : (padTo W fs).length = W := by
  simp [padTo]; omega

theorem bitsOf_padTo (W : ℕ) (fs : List Fml) (x : ℕ → Bool) :
    bitsOf (padTo W fs) x = padBits W (bitsOf fs x) := by
  simp [bitsOf, padTo, padBits, List.map_append, List.map_replicate, eval]

theorem val_padTo (W : ℕ) (fs : List Fml) (x : ℕ → Bool) : val (padTo W fs) x = val fs x := by
  rw [val, bitsOf_padTo, bitsVal_padBits]; rfl

/-! ## Equality -/

/-- The step of the equality test with a constant. -/
def eqStep (acc : Fml) (p : Fml × Bool) : Fml := and acc (if p.2 then p.1 else not p.1)

/-- The field `fs` equals the constant `c` (of the same length). -/
def eqConst (fs : List Fml) (c : BitStr) : Fml := (fs.zip c).foldl eqStep (const true)

theorem eval_foldl_eqStep : ∀ (fs : List Fml) (c : BitStr), fs.length = c.length →
    ∀ (init : Fml) (x : ℕ → Bool),
      ((fs.zip c).foldl eqStep init).eval x = (init.eval x && decide (bitsOf fs x = c))
  | [], [], _, init, x => by simp
  | f :: fs, b :: c, h, init, x => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    rw [List.zip_cons_cons, List.foldl_cons, eval_foldl_eqStep fs c h]
    simp only [eqStep, eval, bitsOf_cons, List.cons.injEq, Bool.decide_and]
    cases b <;> cases hf : f.eval x <;> simp [hf, eval, Bool.and_assoc]

theorem eval_eqConst (fs : List Fml) (c : BitStr) (h : fs.length = c.length) (x : ℕ → Bool) :
    (eqConst fs c).eval x = decide (bitsOf fs x = c) := by
  rw [eqConst, eval_foldl_eqStep fs c h]; rfl

theorem eval_eqConst_iff (fs : List Fml) (c : BitStr) (h : fs.length = c.length) (x : ℕ → Bool) :
    (eqConst fs c).eval x = true ↔ val fs x = bitsVal c := by
  rw [eval_eqConst fs c h, decide_eq_true_iff, val]
  constructor
  · rintro rfl; rfl
  · intro hv; exact bitsVal_injective (by simp [h]) hv

/-- The step of the equality test of two fields. -/
def eqFStep (acc : Fml) (p : Fml × Fml) : Fml := and acc (xnor p.1 p.2)

/-- The fields `fs` and `gs` (of the same length) are equal. -/
def eqFields (fs gs : List Fml) : Fml := (fs.zip gs).foldl eqFStep (const true)

theorem eval_foldl_eqFStep : ∀ (fs gs : List Fml), fs.length = gs.length →
    ∀ (init : Fml) (x : ℕ → Bool),
      ((fs.zip gs).foldl eqFStep init).eval x = (init.eval x && decide (bitsOf fs x = bitsOf gs x))
  | [], [], _, init, x => by simp
  | f :: fs, g :: gs, h, init, x => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    rw [List.zip_cons_cons, List.foldl_cons, eval_foldl_eqFStep fs gs h]
    simp only [eqFStep, eval, bitsOf_cons, List.cons.injEq, Bool.decide_and, eval_xnor]
    cases hg : g.eval x <;> cases hf : f.eval x <;> simp [hf, hg, Bool.and_assoc]

theorem eval_eqFields (fs gs : List Fml) (h : fs.length = gs.length) (x : ℕ → Bool) :
    (eqFields fs gs).eval x = decide (bitsOf fs x = bitsOf gs x) := by
  rw [eqFields, eval_foldl_eqFStep fs gs h]; rfl

theorem eval_eqFields_iff (fs gs : List Fml) (h : fs.length = gs.length) (x : ℕ → Bool) :
    (eqFields fs gs).eval x = true ↔ val fs x = val gs x := by
  rw [eval_eqFields fs gs h, decide_eq_true_iff, val, val]
  constructor
  · intro e; rw [e]
  · intro hv; exact bitsVal_injective (by simp [h]) hv

/-! ## Comparison -/

/-- The step of the comparison with a constant, least significant bit first: the prefix is
below the constant's prefix iff this bit is below, or equal with the lower bits below. -/
def ltStep (lt : Fml) (p : Fml × Bool) : Fml :=
  or (and (not p.1) (const p.2)) (and (xnor p.1 (const p.2)) lt)

/-- The field `fs` is below the constant `c` (of the same length). -/
def ltConst (fs : List Fml) (c : BitStr) : Fml := (fs.zip c).foldl ltStep (const false)

theorem eval_foldl_ltStep : ∀ (fs : List Fml) (c : BitStr), fs.length = c.length →
    ∀ (init : Fml) (x : ℕ → Bool),
      (((fs.zip c).foldl ltStep init).eval x = true ↔
        val fs x < bitsVal c ∨ (val fs x = bitsVal c ∧ init.eval x = true))
  | [], [], _, init, x => by simp [val, bitsVal_nil]
  | f :: fs, b :: c, h, init, x => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    rw [List.zip_cons_cons, List.foldl_cons, eval_foldl_ltStep fs c h, val_cons, bitsVal_cons']
    simp only [ltStep, eval, eval_xnor, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      beq_iff_eq]
    cases b <;> cases hf : f.eval x <;> simp <;> omega

theorem eval_ltConst_iff (fs : List Fml) (c : BitStr) (h : fs.length = c.length) (x : ℕ → Bool) :
    (ltConst fs c).eval x = true ↔ val fs x < bitsVal c := by
  rw [ltConst, eval_foldl_ltStep fs c h]; simp [eval]

/-- The step of the comparison of two fields. -/
def ltFStep (lt : Fml) (p : Fml × Fml) : Fml := or (and (not p.1) p.2) (and (xnor p.1 p.2) lt)

/-- The field `fs` is below the field `gs` (of the same length). -/
def ltFields (fs gs : List Fml) : Fml := (fs.zip gs).foldl ltFStep (const false)

theorem eval_foldl_ltFStep : ∀ (fs gs : List Fml), fs.length = gs.length →
    ∀ (init : Fml) (x : ℕ → Bool),
      (((fs.zip gs).foldl ltFStep init).eval x = true ↔
        val fs x < val gs x ∨ (val fs x = val gs x ∧ init.eval x = true))
  | [], [], _, init, x => by simp [val, bitsVal_nil]
  | f :: fs, g :: gs, h, init, x => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    rw [List.zip_cons_cons, List.foldl_cons, eval_foldl_ltFStep fs gs h, val_cons, val_cons]
    simp only [ltFStep, eval, eval_xnor, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      beq_iff_eq]
    cases hg : g.eval x <;> cases hf : f.eval x <;> simp <;> omega

theorem eval_ltFields_iff (fs gs : List Fml) (h : fs.length = gs.length) (x : ℕ → Bool) :
    (ltFields fs gs).eval x = true ↔ val fs x < val gs x := by
  rw [ltFields, eval_foldl_ltFStep fs gs h]; simp [eval]

/-! ## Addition of a constant -/

/-- The sum bit of a full adder. -/
def sum3 (f b c : Fml) : Fml := xor (xor f b) c

/-- The carry bit of a full adder. -/
def maj3 (f b c : Fml) : Fml := or (and f b) (and (or f b) c)

theorem eval_sum3_maj3 (f b c : Fml) (x : ℕ → Bool) :
    ((sum3 f b c).eval x).toNat + 2 * ((maj3 f b c).eval x).toNat =
      (f.eval x).toNat + (b.eval x).toNat + (c.eval x).toNat := by
  simp only [sum3, maj3, eval_xor, eval]
  cases f.eval x <;> cases b.eval x <;> cases c.eval x <;> rfl

/-- The sum of a field and a constant (of the same length) with a carry in: the sum bits and
the carry out. -/
def addBits : List Fml → BitStr → Fml → List Fml × Fml
  | f :: fs, b :: c, cin =>
    let r := addBits fs c (maj3 f (const b) cin)
    (sum3 f (const b) cin :: r.1, r.2)
  | _, _, cin => ([], cin)

theorem length_addBits : ∀ (fs : List Fml) (c : BitStr), fs.length = c.length → ∀ cin,
    (addBits fs c cin).1.length = fs.length
  | [], [], _, _ => rfl
  | f :: fs, b :: c, h, cin => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [addBits, length_addBits fs c h]

/-- **The adder identity**: `sum + 2^W · carry = fs + c + cin`. -/
theorem val_addBits : ∀ (fs : List Fml) (c : BitStr), fs.length = c.length → ∀ (cin : Fml) (x : ℕ → Bool),
    val (addBits fs c cin).1 x + 2 ^ fs.length * ((addBits fs c cin).2.eval x).toNat =
      val fs x + bitsVal c + (cin.eval x).toNat
  | [], [], _, cin, x => by simp [addBits, val, bitsVal_nil]
  | f :: fs, b :: c, h, cin, x => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have ih := val_addBits fs c h (maj3 f (const b) cin) x
    have hs := eval_sum3_maj3 f (const b) cin x
    simp only [addBits, val_cons, bitsVal_cons', List.length_cons, Nat.pow_succ, eval] at ih hs ⊢
    generalize (sum3 f (const b) cin).eval x = s at *
    generalize (maj3 f (const b) cin).eval x = m at *
    generalize (addBits fs c (maj3 f (const b) cin)).2.eval x = co at *
    generalize val (addBits fs c (maj3 f (const b) cin)).1 x = vr at *
    generalize val fs x = vf at *
    generalize bitsVal c = vc at *
    generalize (f.eval x).toNat = ef at *
    generalize (cin.eval x).toNat = ec at *
    generalize (2 : ℕ) ^ fs.length = P at *
    cases s <;> cases m <;> cases b <;> cases co <;> simp at * <;> omega

/-- The sum bits of a field and a constant. -/
def addConstBits (fs : List Fml) (c : BitStr) : List Fml := (addBits fs c (const false)).1

/-- The carry out of the sum of a field and a constant. -/
def addConstCarry (fs : List Fml) (c : BitStr) : Fml := (addBits fs c (const false)).2

theorem length_addConstBits (fs : List Fml) (c : BitStr) (h : fs.length = c.length) :
    (addConstBits fs c).length = fs.length := length_addBits fs c h _

theorem val_addConstBits (fs : List Fml) (c : BitStr) (h : fs.length = c.length) (x : ℕ → Bool) :
    val (addConstBits fs c) x + 2 ^ fs.length * ((addConstCarry fs c).eval x).toNat =
      val fs x + bitsVal c := by
  have := val_addBits fs c h (const false) x
  simpa [addConstBits, addConstCarry, eval] using this

theorem val_addConstBits_mod (fs : List Fml) (c : BitStr) (h : fs.length = c.length) (x : ℕ → Bool) :
    val (addConstBits fs c) x = (val fs x + bitsVal c) % 2 ^ fs.length := by
  have h1 := val_addConstBits fs c h x
  have h2 := val_lt (addConstBits fs c) x
  rw [length_addConstBits fs c h] at h2
  cases hc : (addConstCarry fs c).eval x
  · have h1' : val (addConstBits fs c) x = val fs x + bitsVal c := by
      rw [hc] at h1; simpa using h1
    rw [← h1', Nat.mod_eq_of_lt h2]
  · have h1' : val (addConstBits fs c) x + 2 ^ fs.length = val fs x + bitsVal c := by
      rw [hc] at h1; simpa using h1
    rw [← h1', Nat.add_mod_right, Nat.mod_eq_of_lt h2]

/-- `gs = fs + c`, exactly: the sum bits agree and there is no carry out. -/
def addConstRel (fs gs : List Fml) (c : BitStr) : Fml :=
  and (eqFields gs (addConstBits fs c)) (not (addConstCarry fs c))

theorem eval_addConstRel_iff (fs gs : List Fml) (c : BitStr) (h : fs.length = c.length)
    (hg : gs.length = fs.length) (x : ℕ → Bool) :
    (addConstRel fs gs c).eval x = true ↔ val gs x = val fs x + bitsVal c := by
  have hid := val_addConstBits fs c h x
  have hlen := length_addConstBits fs c h
  simp only [addConstRel, eval, Bool.and_eq_true, Bool.not_eq_true',
    eval_eqFields_iff gs (addConstBits fs c) (by omega)]
  have hg' := val_lt gs x
  rw [hg] at hg'
  constructor
  · rintro ⟨h1, h2⟩; rw [h2] at hid; simp at hid; omega
  · intro hv
    cases hc : (addConstCarry fs c).eval x
    · rw [hc] at hid; simp at hid; exact ⟨by omega, rfl⟩
    · rw [hc] at hid; simp at hid; exfalso; omega

/-! ## Subtraction of a constant -/

/-- The difference `fs - c` by the two's complement, correct when `c ≤ fs`. -/
def subConstBits (fs : List Fml) (c : BitStr) : List Fml := addConstBits fs (twosComp c)

theorem length_subConstBits (fs : List Fml) (c : BitStr) (h : fs.length = c.length) :
    (subConstBits fs c).length = fs.length :=
  length_addConstBits fs _ (by rw [length_twosComp]; exact h)

theorem val_subConstBits (fs : List Fml) (c : BitStr) (h : fs.length = c.length) (x : ℕ → Bool)
    (hc : bitsVal c ≤ val fs x) : val (subConstBits fs c) x = val fs x - bitsVal c := by
  rw [subConstBits, val_addConstBits_mod fs _ (by rw [length_twosComp]; exact h), bitsVal_twosComp, ← h]
  have hv := val_lt fs x
  have hc' := bitsVal_lt c
  rw [← h] at hc'
  have hpos : 0 < 2 ^ fs.length := Nat.two_pow_pos _
  rcases Nat.eq_zero_or_pos (bitsVal c) with h0 | h0
  · rw [h0]; simp [Nat.mod_eq_of_lt hv]
  · rw [Nat.mod_eq_of_lt (show 2 ^ fs.length - bitsVal c < 2 ^ fs.length by omega)]
    rw [show val fs x + (2 ^ fs.length - bitsVal c) = (val fs x - bitsVal c) + 2 ^ fs.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-! ## Input bounds -/

theorem InputsLt.xnor {n : ℕ} {f g : Fml} (hf : f.InputsLt n) (hg : g.InputsLt n) :
    (Fml.xnor f g).InputsLt n := ⟨⟨hf, hg⟩, hf, hg⟩

theorem InputsLt.xor {n : ℕ} {f g : Fml} (hf : f.InputsLt n) (hg : g.InputsLt n) :
    (Fml.xor f g).InputsLt n := ⟨⟨hf, hg⟩, hf, hg⟩

theorem InputsLt.mux {n : ℕ} {s a b : Fml} (hs : s.InputsLt n) (ha : a.InputsLt n) (hb : b.InputsLt n) :
    (Fml.mux s a b).InputsLt n := ⟨⟨hs, ha⟩, hs, hb⟩

theorem InputsLt.foldl_and {n : ℕ} (l : List Fml) (init : Fml) (hi : init.InputsLt n)
    (hl : ∀ f ∈ l, f.InputsLt n) : (l.foldl and init).InputsLt n := by
  induction l generalizing init with
  | nil => exact hi
  | cons f l ih =>
    exact ih (and init f) ⟨hi, hl f (List.mem_cons_self ..)⟩ fun g hg => hl g (List.mem_cons_of_mem _ hg)

theorem InputsLt.andList {n : ℕ} (l : List Fml) (hl : ∀ f ∈ l, f.InputsLt n) : (Fml.andList l).InputsLt n :=
  InputsLt.foldl_and l _ trivial hl

theorem InputsLt.foldl_or {n : ℕ} (l : List Fml) (init : Fml) (hi : init.InputsLt n)
    (hl : ∀ f ∈ l, f.InputsLt n) : (l.foldl or init).InputsLt n := by
  induction l generalizing init with
  | nil => exact hi
  | cons f l ih =>
    exact ih (or init f) ⟨hi, hl f (List.mem_cons_self ..)⟩ fun g hg => hl g (List.mem_cons_of_mem _ hg)

theorem InputsLt.orList {n : ℕ} (l : List Fml) (hl : ∀ f ∈ l, f.InputsLt n) : (Fml.orList l).InputsLt n :=
  InputsLt.foldl_or l _ trivial hl

theorem InputsLt.field {n a W : ℕ} (h : a + W ≤ n) : ∀ f ∈ Fml.field a W, f.InputsLt n := by
  intro f hf
  simp only [Fml.field, List.mem_map, List.mem_range'] at hf
  obtain ⟨i, ⟨hi1, hi2⟩, rfl⟩ := hf
  show i < n
  omega

theorem InputsLt.constBits {n : ℕ} (c : BitStr) : ∀ f ∈ Fml.constBits c, f.InputsLt n := by
  intro f hf
  simp only [Fml.constBits, List.mem_map] at hf
  obtain ⟨b, -, rfl⟩ := hf
  trivial

theorem InputsLt.padTo {n W : ℕ} {fs : List Fml} (h : ∀ f ∈ fs, f.InputsLt n) :
    ∀ f ∈ Fml.padTo W fs, f.InputsLt n := by
  intro f hf
  simp only [Fml.padTo, List.mem_append, List.mem_replicate] at hf
  rcases hf with hf | ⟨-, rfl⟩
  · exact h f hf
  · trivial

theorem InputsLt.foldl_zip {n : ℕ} {γ : Type*} (step : Fml → Fml × γ → Fml)
    (hstep : ∀ acc p, acc.InputsLt n → p.1.InputsLt n → (step acc p).InputsLt n)
    (fs : List Fml) (c : List γ) (init : Fml) (hi : init.InputsLt n) (hl : ∀ f ∈ fs, f.InputsLt n) :
    ((fs.zip c).foldl step init).InputsLt n := by
  induction fs generalizing c init with
  | nil => exact hi
  | cons f fs ih =>
    cases c with
    | nil => exact hi
    | cons b c =>
      rw [List.zip_cons_cons, List.foldl_cons]
      exact ih c _ (hstep init (f, b) hi (hl f (List.mem_cons_self ..)))
        fun g hg => hl g (List.mem_cons_of_mem _ hg)

theorem InputsLt.eqConst {n : ℕ} {fs : List Fml} (c : BitStr) (h : ∀ f ∈ fs, f.InputsLt n) :
    (Fml.eqConst fs c).InputsLt n :=
  InputsLt.foldl_zip Fml.eqStep (fun acc p ha hp => ⟨ha, by show InputsLt _ (if p.2 then p.1 else not p.1); split <;> exact hp⟩)
    fs c _ trivial h

theorem InputsLt.foldl_zip₂ {n : ℕ} (step : Fml → Fml × Fml → Fml)
    (hstep : ∀ acc p, acc.InputsLt n → p.1.InputsLt n → p.2.InputsLt n → (step acc p).InputsLt n)
    (fs gs : List Fml) (init : Fml) (hi : init.InputsLt n) (hf : ∀ f ∈ fs, f.InputsLt n)
    (hg : ∀ f ∈ gs, f.InputsLt n) : ((fs.zip gs).foldl step init).InputsLt n := by
  induction fs generalizing gs init with
  | nil => exact hi
  | cons f fs ih =>
    cases gs with
    | nil => exact hi
    | cons g gs =>
      rw [List.zip_cons_cons, List.foldl_cons]
      exact ih gs _ (hstep init (f, g) hi (hf f (List.mem_cons_self ..)) (hg g (List.mem_cons_self ..)))
        (fun x hx => hf x (List.mem_cons_of_mem _ hx)) fun x hx => hg x (List.mem_cons_of_mem _ hx)

theorem InputsLt.eqFields {n : ℕ} {fs gs : List Fml} (h : ∀ f ∈ fs, f.InputsLt n)
    (hg : ∀ f ∈ gs, f.InputsLt n) : (Fml.eqFields fs gs).InputsLt n :=
  InputsLt.foldl_zip₂ Fml.eqFStep (fun _ _ ha hp hq => ⟨ha, hp.xnor hq⟩) fs gs _ trivial h hg

theorem InputsLt.ltConst {n : ℕ} {fs : List Fml} (c : BitStr) (h : ∀ f ∈ fs, f.InputsLt n) :
    (Fml.ltConst fs c).InputsLt n :=
  InputsLt.foldl_zip Fml.ltStep (fun _ _ ha hp => ⟨⟨hp, trivial⟩, hp.xnor trivial, ha⟩) fs c _ trivial h

theorem InputsLt.ltFields {n : ℕ} {fs gs : List Fml} (h : ∀ f ∈ fs, f.InputsLt n)
    (hg : ∀ f ∈ gs, f.InputsLt n) : (Fml.ltFields fs gs).InputsLt n :=
  InputsLt.foldl_zip₂ Fml.ltFStep (fun _ _ ha hp hq => ⟨⟨hp, hq⟩, hp.xnor hq, ha⟩) fs gs _ trivial h hg

theorem InputsLt.sum3 {n : ℕ} {f b c : Fml} (hf : f.InputsLt n) (hb : b.InputsLt n) (hc : c.InputsLt n) :
    (Fml.sum3 f b c).InputsLt n := (hf.xor hb).xor hc

theorem InputsLt.maj3 {n : ℕ} {f b c : Fml} (hf : f.InputsLt n) (hb : b.InputsLt n) (hc : c.InputsLt n) :
    (Fml.maj3 f b c).InputsLt n := ⟨⟨hf, hb⟩, ⟨hf, hb⟩, hc⟩

theorem InputsLt.addBits {n : ℕ} : ∀ (fs : List Fml) (c : BitStr) (cin : Fml),
    (∀ f ∈ fs, f.InputsLt n) → cin.InputsLt n →
    (∀ f ∈ (Fml.addBits fs c cin).1, f.InputsLt n) ∧ (Fml.addBits fs c cin).2.InputsLt n
  | f :: fs, b :: c, cin, hf, hc => by
    have hf0 : f.InputsLt n := hf f (List.mem_cons_self ..)
    have ih := InputsLt.addBits fs c (Fml.maj3 f (const b) cin)
      (fun g hg => hf g (List.mem_cons_of_mem _ hg))
      (InputsLt.maj3 (b := const b) hf0 trivial hc)
    refine ⟨?_, ih.2⟩
    intro g hg
    simp only [Fml.addBits, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact InputsLt.sum3 (b := const b) hf0 trivial hc
    · exact ih.1 g hg
  | [], _, cin, _, hc => ⟨fun g hg => absurd hg List.not_mem_nil, hc⟩
  | _ :: _, [], cin, _, hc => ⟨fun g hg => absurd hg List.not_mem_nil, hc⟩

theorem InputsLt.addConstBits {n : ℕ} {fs : List Fml} (c : BitStr) (h : ∀ f ∈ fs, f.InputsLt n) :
    ∀ f ∈ Fml.addConstBits fs c, f.InputsLt n :=
  (InputsLt.addBits fs c (const false) h (trivial : (const false).InputsLt n)).1

theorem InputsLt.addConstCarry {n : ℕ} {fs : List Fml} (c : BitStr) (h : ∀ f ∈ fs, f.InputsLt n) :
    (Fml.addConstCarry fs c).InputsLt n :=
  (InputsLt.addBits fs c (const false) h (trivial : (const false).InputsLt n)).2

theorem InputsLt.addConstRel {n : ℕ} {fs gs : List Fml} (c : BitStr) (h : ∀ f ∈ fs, f.InputsLt n)
    (hg : ∀ f ∈ gs, f.InputsLt n) : (Fml.addConstRel fs gs c).InputsLt n :=
  ⟨InputsLt.eqFields hg (InputsLt.addConstBits c h), InputsLt.addConstCarry c h⟩

theorem InputsLt.subConstBits {n : ℕ} {fs : List Fml} (c : BitStr) (h : ∀ f ∈ fs, f.InputsLt n) :
    ∀ f ∈ Fml.subConstBits fs c, f.InputsLt n := InputsLt.addConstBits _ h

end Fml

end MIPRE.SAT

end


